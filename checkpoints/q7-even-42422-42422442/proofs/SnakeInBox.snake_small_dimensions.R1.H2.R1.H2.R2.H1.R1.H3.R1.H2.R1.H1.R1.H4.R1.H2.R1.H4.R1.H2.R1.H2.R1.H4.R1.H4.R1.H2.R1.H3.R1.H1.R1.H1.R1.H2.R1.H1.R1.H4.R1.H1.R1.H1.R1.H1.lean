import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s25230 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424597) (lf 57349) (lf 57349)) (node (lf 123705863954585) (lf 112163071557696) (lf 123705863954585) (lf 123705863954585)) (node (lf 1026937276696404100) (lf 765693304271880212) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7047274567)) (node (node (lf 92918464454789) (lf 92368640737296) (lf 92918464454789) (lf 92918464454789)) (node (lf 92919941079177) (lf 9298113881832055013440) (lf 92919941079177) (lf 92919941079177)) (node (lf 130305886822541) (lf 1044926379994841126) (lf 130305886822541) (lf 130305886822541)) (lf 1957999)) (node (node (lf 927820697673220230) (lf 8264952076524132401176) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133603213615283) (lf 116009617260582) (lf 133603213615283) (lf 133603213615283)) (lf 974937) (lf 8389615675)) (node (node (lf 3691192343) (lf 7527091329569755938856) (lf 3691192343) (lf 3691192343)) (node (lf 31339638497305) (lf 8560036922513145774088) (lf 31339638497305) (lf 31339638497305)) (lf 794717) (lf 3178789))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 99517413531813) (lf 138553498501216) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 1044925284241702948) (lf 57729796874309) (lf 57729796874309)) (lf 7047028777)) (node (node (lf 2885804043) (lf 98965710602256) (lf 2885804043) (lf 2885804043)) (node (lf 128655344107691) (lf 116007603994632) (lf 128655344107691) (lf 128655344107691)) (node (lf 8781650092016033906830) (lf 11945787440) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1941713)) (node (node (lf 10035389090457605750792) (lf 9298167903037351002136) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638464533) (lf 127558314950704) (lf 31339638464533) (lf 31339638464533)) (lf 2023647) (lf 2072801)) (node (node (lf 10330428896601853558792) (lf 7600977385056530694184) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 105015911276699) (lf 6567707499954620760076) (lf 105015911276699) (lf 105015911276699)) (lf 778271) (lf 3506477))) (node (node (node (lf 7231862348606289805445) (lf 3342703) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1324114368224616454) (lf 8265042163909842763828) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 8560262142083443769540) (lf 130852622024760) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16040960235)) (node (node (lf 5167521805) (lf 6198817661073102192664) (lf 5167521805) (lf 5167521805)) (node (lf 95119232770189) (lf 122605076348942) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912858284177) (lf 1062947375842525234) (lf 114912858284177) (lf 114912858284177)) (lf 7852433461)) (node (node (lf 936836693155217544) (lf 7379508364282998194206) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1499191) (lf 14161674320) (lf 1499191) (lf 1499191)) (lf 729113) (lf 3293449)) (node (node (lf 1269787) (lf 1409068) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 76969572433932) (lf 34638576148511) (lf 34638576148511)) (lf 942187) (lf 3408183))) (node (node (node (lf 40133852274697) (lf 3441021) (lf 40133852274697) (lf 40133852274697)) (node (lf 31339370061863) (lf 112162400469046) (lf 31339370061863) (lf 31339370061863)) (node (lf 59928820162629) (lf 801730897383931940) (lf 59928820162629) (lf 59928820162629)) (lf 16980484331)) (node (node (lf 1171471) (lf 6641602569237720039448) (lf 1171471) (lf 1171471)) (node (lf 1369121227708629008) (lf 1310803) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1990867) (lf 127557308317776) (lf 1990867) (lf 1990867)) (lf 2023543)) (node (node (lf 5704687637) (lf 109962437656616) (lf 5704687637) (lf 5704687637)) (node (lf 1107986125593821334) (lf 76974940848136) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 2056413) (lf 3424537)) (node (node (lf 1302559) (lf 105565196386356) (lf 1302559) (lf 1302559)) (node (lf 12953575585) (lf 134149814779916) (lf 12953575585) (lf 12953575585)) (lf 7315693605) (lf 3195205)))) (node (node (node (node (lf 1106053) (lf 3359063) (lf 1106053) (lf 1106053)) (node (lf 106113677861009) (lf 1572928) (lf 106113677861009) (lf 106113677861009)) (node (lf 6912794631) (lf 81367618945044) (lf 6912794631) (lf 6912794631)) (lf 16040927463)) (node (node (lf 110511187435657) (lf 92368640737296) (lf 110511187435657) (lf 110511187435657)) (node (lf 92919873962120) (lf 123158724870216) (lf 92919873962120) (lf 92919873962120)) (node (lf 8707800064226900869260) (lf 801734195918815274) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 201218077802574)) (node (node (lf 26939175854093) (lf 100065759117336) (lf 26939175854093) (lf 26939175854093)) (node (lf 837769598330101906) (lf 1044951123167608870) (lf 837769598330101906) (lf 837769598330101906)) (lf 581655) (lf 16846315707)) (node (node (lf 10671562903) (lf 7084387486198430908456) (lf 10671562903) (lf 10671562903)) (node (lf 4362543145) (lf 8560090965708674318344) (lf 4362543145) (lf 4362543145)) (lf 8389369933) (lf 3309861))) (node (node (node (lf 4630683653) (lf 3211625) (lf 4630683653) (lf 4630683653)) (node (lf 125906229469349) (lf 8264961099116549947444) (lf 125906229469349) (lf 125906229469349)) (node (lf 99135754527527676485877828) (lf 93469226172458) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 128108608430249)) (node (node (lf 11476770955) (lf 7527109330774125920272) (lf 11476770955) (lf 11476770955)) (node (lf 1417261) (lf 1004410478170505224) (lf 1417261) (lf 1417261)) (node (lf 44535523155985) (lf 127550328602672) (lf 44535523155985) (lf 44535523155985)) (lf 16577896691)) (node (node (lf 88520417992841) (lf 9297915704756752678942) (lf 88520417992841) (lf 88520417992841)) (node (lf 11363446580124630417428) (lf 679992) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 2023575) (lf 3187075)) (node (node (lf 10330573028832560971784) (lf 113260972589096) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 102816351084699) (lf 738678309214519308) (lf 102816351084699) (lf 102816351084699)) (lf 1843297) (lf 3309873))) (node (node (node (lf 2617368583) (lf 3375481) (lf 2617368583) (lf 2617368583)) (node (lf 127004935774343) (lf 112162266251316) (lf 127004935774343) (lf 127004935774343)) (node (lf 8560262142083443769480) (lf 15570567272) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 16846282987)) (node (node (lf 112709673787531) (lf 9297870665461944008728) (lf 112709673787531) (lf 112709673787531)) (node (lf 95119165653132) (lf 950349691261059092) (lf 95119165653132) (lf 95119165653132)) (node (lf 14027432137) (lf 13153894456) (lf 14027432137) (lf 14027432137)) (lf 139104664576181)) (node (node (lf 12013707411) (lf 100066161770526) (lf 12013707411) (lf 12013707411)) (node (lf 93696104730989123407855638) (lf 15839420524) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 15101272265) (lf 3293453)) (node (node (lf 10671579283) (lf 8264952087519248678956) (lf 10671579283) (lf 10671579283)) (node (lf 106115691372703) (lf 97865930522636) (lf 106115691372703) (lf 106115691372703)) (lf 1990885) (lf 3359035))) (node (node (node (lf 79791760533807327459983364) (lf 6198790635077291409424) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57728185999399) (lf 123157516910646) (lf 57728185999399) (lf 57728185999399)) (node (lf 100344827939109294114947140) (lf 1044925280483213348) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 139104127639725)) (node (node (lf 9961376916589078724614) (lf 94568200896536) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1466419) (lf 116012436684880) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632900) (lf 134156257230956) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 16577781943)) (node (node (lf 117110136283283) (lf 123156577386536) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813353) (lf 738678308946083848) (lf 31339772813353) (lf 31339772813353)) (lf 1826971) (lf 3375389)) (node (node (lf 10551960982613777367054) (lf 102266795671606) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 11953940561512800755716) (lf 936836692953399310) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 15906709733) (lf 3424585)))) (node (node (node (node (lf 1204359) (lf 3375457) (lf 1204359) (lf 1204359)) (node (lf 1008911880453079192) (lf 1638472) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13490512007) (lf 97866467393556) (lf 13490512007) (lf 13490512007)) (lf 16040911047)) (node (node (lf 7379382255801213173892) (lf 100065222246416) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127554691563656) (lf 123158993305676) (lf 127554691563656) (lf 127554691563656)) (node (lf 1695823) (lf 1098971775351849002) (lf 1695823) (lf 1695823)) (lf 16040960233)) (node (node (lf 44533509398543) (lf 7600959361861928157208) (lf 44533509398543) (lf 44533509398543)) (node (lf 1089973376620322962) (lf 14161362986) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1827033) (lf 14020088513050675347548)) (node (node (lf 12282159251) (lf 7527136365566029725736) (lf 12282159251) (lf 12282159251)) (node (lf 1531963) (lf 114358336749576) (lf 1531963) (lf 1531963)) (lf 15101305037) (lf 3227943))) (node (node (node (lf 11074084997) (lf 3178861) (lf 11074084997) (lf 11074084997)) (node (lf 810742502202318980) (lf 102266661453876) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 99135754527527676485861384) (lf 1310768) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15638012073)) (node (node (lf 13624270987) (lf 109960827043856) (lf 13624270987) (lf 13624270987)) (node (lf 24741897609229) (lf 1071972718918615048) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 13153894448) (lf 53331750395977) (lf 53331750395977)) (lf 16846315699)) (node (node (lf 114908697043081) (lf 7527046288075924013086) (lf 114908697043081) (lf 114908697043081)) (node (lf 99517816152213) (lf 129756532932664) (lf 99517816152213) (lf 99517816152213)) (lf 5973385289) (lf 3285391)) (node (node (lf 119307817394325) (lf 123156577386536) (lf 119307817394325) (lf 119307817394325)) (node (lf 1126004372998078618) (lf 936836692819181580) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 1585320401457315920) (lf 3277107))) (node (node (node (lf 13355786375) (lf 3473785) (lf 13355786375) (lf 13355786375)) (node (lf 126455112851590) (lf 9298167918430513791028) (lf 126455112851590) (lf 126455112851590)) (node (lf 12175328513094859710474) (lf 747687701318516772) (lf 12175328513094859710474) (lf 12175328513094859710474)) (lf 9224444023324234301610)) (node (node (lf 112711552868493) (lf 6715371531134182948888) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 14161182740) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14027432081) (lf 16375513144) (lf 14027432081) (lf 14027432081)) (lf 139104664330421)) (node (node (lf 1677893651) (lf 112160789856286) (lf 1677893651) (lf 1677893651)) (node (lf 105015642841239) (lf 16376291444) (lf 105015642841239) (lf 105015642841239)) (lf 761883) (lf 3293455)) (node (node (lf 12550627467) (lf 7822338316140471222316) (lf 12550627467) (lf 12550627467)) (node (lf 105565935583390) (lf 1062926485121597452) (lf 105565935583390) (lf 105565935583390)) (lf 133056612319460) (lf 3350935))) (node (node (node (lf 79791760605869320014209028) (lf 9297843639466133225488) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 113262180548666) (lf 57727649128485) (lf 57727649128485)) (node (lf 114912724082829) (lf 129753378816036) (lf 114912724082829) (lf 114912724082829)) (lf 15906676909)) (node (node (lf 87420906365067) (lf 105563317338136) (lf 87420906365067) (lf 87420906365067)) (node (lf 11289920815357227335731) (lf 122606552743972) (lf 11289920815357227335731) (lf 11289920815357227335731)) (lf 134705007206597) (lf 1693418338862825560)) (node (node (lf 117110136283269) (lf 7084360464600666636328) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737953558553) (lf 1044923083607834632) (lf 35737953558553) (lf 35737953558553)) (lf 2056395) (lf 3490077)) (node (node (lf 105014032031887) (lf 138550679928886) (lf 105014032031887) (lf 105014032031887)) (node (lf 112713432342661) (lf 936826793187803150) (lf 112713432342661) (lf 112713432342661)) (lf 16443613413) (lf 3457357)))) (node (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 10773132750418941878276) (lf 138552290541646) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 1035941177416278150) (lf 134150351650836) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 9076870068535266164902)) (node (node (lf 7379454317793767399556) (lf 116557896908816) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 102815948431499) (lf 1004392885984198664) (lf 102815948431499) (lf 102815948431499)) (node (lf 8781650092566125297862) (lf 127554758180906) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16040927441)) (node (node (lf 44533509398537) (lf 112160387203096) (lf 44533509398537) (lf 44533509398537)) (node (lf 64325255864371) (lf 14965735472) (lf 64325255864371) (lf 64325255864371)) (lf 1728711) (lf 1711436585663037532)) (node (node (lf 6715326495144419672198) (lf 9298023796645367906344) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 11585104751532957909018) (lf 639588116121894924) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 16980353229) (lf 3195179))) (node (node (node (lf 13221601413) (lf 3342701) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631049348) (lf 8265006135112823734324) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 114912455598217) (lf 97867272749106) (lf 114912455598217) (lf 114912455598217)) (lf 7315742795)) (node (node (lf 1140957195) (lf 113259361976336) (lf 1140957195) (lf 1140957195)) (node (lf 59926672416805) (lf 1044951121422778380) (lf 59926672416805) (lf 59926672416805)) (node (lf 12396576851988690042896) (lf 16375513136) (lf 12396576851988690042896) (lf 12396576851988690042896)) (lf 68727329415253)) (node (node (lf 7674566190327676371080) (lf 112160789856286) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 99517749035156) (lf 13154017348) (lf 99517749035156) (lf 99517749035156)) (lf 794713) (lf 3547567)) (node (node (lf 972865490711134356) (lf 102266124582956) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1564735) (lf 91268860657676) (lf 1564735) (lf 1564735)) (lf 843877) (lf 3424565))) (node (node (node (lf 13356032135) (lf 3219847) (lf 13356032135) (lf 13356032135)) (node (lf 26940786663461) (lf 102266795671606) (lf 26940786663461) (lf 26940786663461)) (node (lf 15772278987) (lf 93469494558756) (lf 15772278987) (lf 15772278987)) (lf 68726792429645)) (node (node (lf 7527046280383705464964) (lf 8264898033328603856920) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 35737416605713) (lf 14161281072) (lf 35737416605713) (lf 35737416605713)) (node (lf 15101206673) (lf 129755123646526) (lf 15101206673) (lf 15101206673)) (lf 1135041812513849524)) (node (node (lf 3556974613) (lf 94569274638376) (lf 3556974613) (lf 3556974613)) (node (lf 135802505322663) (lf 1099008066416705644) (lf 135802505322663) (lf 135802505322663)) (lf 104576584825608356753915930) (lf 3277077)) (node (node (lf 156136825372692) (lf 123156845821996) (lf 156136825372692) (lf 156136825372692)) (node (lf 35738356228145) (lf 114358605185036) (lf 35738356228145) (lf 35738356228145)) (lf 7047258181) (lf 3506497))) (node (node (node (lf 92919001325703) (lf 6715326490739862650896) (lf 92919001325703) (lf 92919001325703)) (node (lf 31339370061833) (lf 109964048269376) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912724033677) (lf 1044926379994775590) (lf 114912724033677) (lf 114912724033677)) (lf 139104127590605)) (node (node (lf 113810124972175) (lf 1245208) (lf 113810124972175) (lf 113810124972175)) (node (lf 102816619602099) (lf 14966620196) (lf 102816619602099) (lf 102816619602099)) (lf 8117540287063797563540) (lf 1693417238545760312)) (node (node (lf 954862087049461892) (lf 9297969753449839362088) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 3825655833) (lf 8560027915313891016712) (lf 3825655833) (lf 3825655833)) (lf 1810525) (lf 3440927)) (node (node (lf 8191210140627843072142) (lf 123157785346106) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111747289221) (lf 10738630676) (lf 117111747289221) (lf 117111747289221)) (lf 16443547813) (lf 3457359))))) (node (node (node (node (node (lf 90117) (lf 3473749) (lf 90117) (lf 90117)) (node (lf 106113677910161) (lf 116561118134336) (lf 106113677910161) (lf 106113677910161)) (node (lf 1026937276964839556) (lf 93468420816916) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 7047274535)) (node (node (lf 110510650499205) (lf 7379454313390888255504) (lf 110510650499205) (lf 110510650499205)) (node (lf 128104447402149) (lf 116561118134336) (lf 128104447402149) (lf 128104447402149)) (node (lf 130306960629901) (lf 129753513033766) (lf 130306960629901) (lf 130306960629901)) (lf 201218077835366)) (node (node (lf 927828394254614662) (lf 98966247473176) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 133602810945683) (lf 122606687027238) (lf 133602810945683) (lf 133602810945683)) (lf 729111) (lf 16980599027)) (node (node (lf 2080563207) (lf 8264961092519480180776) (lf 2080563207) (lf 2080563207)) (node (lf 3825639465) (lf 74770549178376) (lf 3825639465) (lf 3825639465)) (lf 6241820749) (lf 3195173))) (node (node (node (lf 2483134469) (lf 3342691) (lf 2483134469) (lf 2483134469)) (node (lf 95119098552453) (lf 1835104) (lf 95119098552453) (lf 95119098552453)) (node (lf 44535120437257) (lf 1062939682751217700) (lf 44535120437257) (lf 44535120437257)) (lf 13282128667113555558440)) (node (node (lf 5033287691) (lf 6863008529720864587792) (lf 5033287691) (lf 5033287691)) (node (lf 128654404575370) (lf 122604673761288) (lf 128654404575370) (lf 128654404575370)) (node (lf 1712209) (lf 1062947375842476080) (lf 1712209) (lf 1712209)) (lf 1908945)) (node (node (lf 79724190736521) (lf 123155503644696) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864357) (lf 14161428530) (lf 64325255864357) (lf 64325255864357)) (lf 1826967) (lf 2072769)) (node (node (lf 10330573011789929414664) (lf 7822338313941447966760) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 138001528610995) (lf 666609714423037964) (lf 138001528610995) (lf 138001528610995)) (lf 1843423) (lf 3178801))) (node (node (node (lf 1105927) (lf 3482023) (lf 1105927) (lf 1105927)) (node (lf 10847144912192706764806) (lf 109963242962996) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 7969930299079227113608) (lf 12751994942) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 16846266603)) (node (node (lf 5167751181) (lf 86871619387416) (lf 5167751181) (lf 5167751181)) (node (lf 130303739125925) (lf 14161133582) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206735) (lf 114361155321906) (lf 15101206735) (lf 15101206735)) (lf 68727329300565)) (node (node (lf 1204243) (lf 7527082316872943042590) (lf 1204243) (lf 1204243)) (node (lf 34638441930803) (lf 14966980688) (lf 34638441930803) (lf 34638441930803)) (lf 15101272277) (lf 3326217)) (node (node (lf 253979) (lf 7379508371979579588652) (lf 253979) (lf 253979)) (node (lf 1432179320012849182) (lf 9395634188) (lf 1432179320012849182) (lf 1432179320012849182)) (lf 1594336947366314084) (lf 3424567))) (node (node (node (lf 40134926016521) (lf 3506557) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663433) (lf 113261912113206) (lf 26940786663433) (lf 26940786663433)) (node (lf 44535388872717) (lf 97867541135396) (lf 44535388872717) (lf 44535388872717)) (lf 15906726093)) (node (node (lf 17043571204103) (lf 6715389545532692463640) (lf 17043571204103) (lf 17043571204103)) (node (lf 1369129474381414416) (lf 1728672) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1728659) (lf 129756331606096) (lf 1728659) (lf 1728659)) (lf 974951)) (node (node (lf 83418980840614172431630340) (lf 112161460944936) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 1107989974220062870) (lf 720654014831771656) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 1810587) (lf 3473689)) (node (node (lf 10551960965571011592206) (lf 123157382692916) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 12953567392) (lf 7674728317161321299980) (lf 12953567392) (lf 12953567392)) (lf 7852564549) (lf 3227973)))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 1138821) (lf 1138821)) (node (lf 123705863905425) (lf 113263120072776) (lf 123705863905425) (lf 123705863905425)) (node (lf 12027736546106405347334) (lf 9932505108) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 16577798375)) (node (node (lf 110512261177481) (lf 94567664025616) (lf 110512261177481) (lf 110512261177481)) (node (lf 127554691580068) (lf 138551887888456) (lf 127554691580068) (lf 127554691580068)) (node (lf 8707854109071898132620) (lf 9002812842170206535722) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 16040943823)) (node (node (lf 44531361898509) (lf 102264782405656) (lf 44531361898509) (lf 44531361898509)) (node (lf 1089973376620331187) (lf 1044957720237375526) (lf 1089973376620331187) (lf 1089973376620331187)) (lf 974871) (lf 16846250171)) (node (node (lf 10268893319) (lf 9297996775047603634216) (lf 10268893319) (lf 10268893319)) (node (lf 4362543129) (lf 9127264264) (lf 4362543129) (lf 4362543129)) (lf 761933) (lf 3326245))) (node (node (node (lf 4630814725) (lf 3228009) (lf 4630814725) (lf 4630814725)) (node (lf 99517413499013) (lf 9297978767246163886132) (lf 99517413499013) (lf 99517413499013)) (node (lf 99135164195684672269221896) (lf 11409817642) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 15638241481)) (node (node (lf 13624254603) (lf 9297996761853464100880) (lf 13624254603) (lf 13624254603)) (node (lf 26941055131685) (lf 1044957718224109576) (lf 26941055131685) (lf 26941055131685)) (node (lf 53331750412361) (lf 129749620293680) (lf 53331750412361) (lf 53331750412361)) (lf 16846332147)) (node (node (lf 114908697059465) (lf 92369580261406) (lf 114908697059465) (lf 114908697059465)) (node (lf 11363716797751741530148) (lf 1728568) (lf 11363716797751741530148) (lf 11363716797751741530148)) (lf 9076798002143725928598) (lf 3227907)) (node (node (lf 88520954929301) (lf 8265096200508301541416) (lf 88520954929301) (lf 88520954929301)) (node (lf 138001260109995) (lf 765699906978791436) (lf 138001260109995) (lf 138001260109995)) (lf 12986944728738600517712) (lf 3326257))) (node (node (node (lf 4764852231) (lf 3408249) (lf 4764852231) (lf 4764852231)) (node (lf 127005875298439) (lf 113261777895476) (lf 127005875298439) (lf 127005875298439)) (node (lf 8560262142083443753096) (lf 15839002732) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 16040943787)) (node (node (lf 112711552835723) (lf 86871619387416) (lf 112711552835723) (lf 112711552835723)) (node (lf 129753983303844) (lf 950350790772703252) (lf 129753983303844) (lf 129753983303844)) (node (lf 114912724066449) (lf 13959299128) (lf 114912724066449) (lf 114912724066449)) (lf 134706483601589)) (node (node (lf 12013756563) (lf 102265185058846) (lf 12013756563) (lf 12013756563)) (node (lf 93696104703966975552176150) (lf 15839518828) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (lf 15101272217) (lf 3326221)) (node (node (lf 10671579275) (lf 98967589650476) (lf 10671579275) (lf 10671579275)) (node (lf 105015911309471) (lf 9002812825677532119052) (lf 105015911309471) (lf 105015911309471)) (lf 1925351) (lf 3391803))) (node (node (node (lf 79791760605864921497911300) (lf 83572547584016) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 138550679928886) (lf 57727112241161) (lf 57727112241161)) (node (lf 100344237589254090412032012) (lf 1062939679261130788) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 130307900154029)) (node (node (lf 9961593089371192508422) (lf 98966247473176) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 32439284441139) (lf 122609506451536) (lf 32439284441139) (lf 32439284441139)) (lf 102762089264516544363790356) (lf 135805928259766)) (node (node (lf 99516071190661) (lf 138549740404776) (lf 99516071190661) (lf 99516071190661)) (node (lf 31339772813337) (lf 87970057420808) (lf 31339772813337) (lf 31339772813337)) (lf 1728715) (lf 3391773)) (node (node (lf 86441664369572064459407374) (lf 105565330604086) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 11953940565910847266820) (lf 9529851918) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 16443580645) (lf 3457353)))) (node (node (node (node (lf 1204363) (lf 3408225) (lf 1204363) (lf 1204363)) (node (lf 1008911880453079184) (lf 138552156323916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503843527) (lf 9932570644) (lf 15503843527) (lf 15503843527)) (lf 16040911015)) (node (node (lf 7379454313395251101828) (lf 102264245534736) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1400875) (lf 138552156323916) (lf 1400875) (lf 1400875)) (node (lf 61028331806735) (lf 104465013653546) (lf 61028331806735) (lf 61028331806735)) (lf 1958125)) (node (node (lf 26939175837705) (lf 8265042148516679974936) (lf 26939175837705) (lf 26939175837705)) (node (lf 1482805) (lf 14966669354) (lf 1482805) (lf 1482805)) (lf 1777863) (lf 1711436586065756268)) (node (node (lf 10671546503) (lf 7600923341861002149928) (lf 10671546503) (lf 10671546503)) (node (lf 34638576115755) (lf 127552476479496) (lf 34638576115755) (lf 34638576115755)) (lf 16980386013) (lf 3309863))) (node (node (node (lf 13221568645) (lf 3195245) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631073957) (lf 7379562419573154644020) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 110514274869385) (lf 114359947362352) (lf 110514274869385) (lf 110514274869385)) (lf 1049465172316979368)) (node (node (lf 11476885643) (lf 8265060158517142978576) (lf 11476885643) (lf 11476885643)) (node (lf 59926403964965) (lf 116007872430092) (lf 59926403964965) (lf 59926403964965)) (node (lf 44535388905489) (lf 13959299120) (lf 44535388905489) (lf 44535388905489)) (lf 9224480056519836713138)) (node (node (lf 114909770817677) (lf 98966650126366) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702322573477) (lf 130856044576824) (lf 134702322573477) (lf 134702322573477)) (lf 729173) (lf 3293443)) (node (node (lf 119307817394313) (lf 138549740404776) (lf 119307817394313) (lf 119307817394313)) (node (lf 1126004372998013082) (lf 1062937482385784844) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 15101304993) (lf 3309875))) (node (node (node (lf 11208351879) (lf 3506553) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981128999046) (lf 138550545711156) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 13893214411) (lf 747687701855387684) (lf 13893214411) (lf 13893214411)) (lf 1941613)) (node (node (lf 112711552835717) (lf 7084306412609045069848) (lf 112711552835717) (lf 112711552835717)) (node (lf 129753983254668) (lf 1062972117538930708) (lf 129753983254668) (lf 129753983254668)) (node (lf 15101206729) (lf 1044949469739221048) (lf 15101206729) (lf 15101206729)) (lf 134705544077493)) (node (node (lf 3556941843) (lf 113260301500446) (lf 3556941843) (lf 3556941843)) (node (lf 135802505322675) (lf 1062972120760156228) (lf 135802505322675) (lf 135802505322675)) (lf 1007691) (lf 3326223)) (node (node (lf 837756402512576650) (lf 112161729380396) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 105565935550622) (lf 1098955282677432332) (lf 105565935550622) (lf 105565935550622)) (lf 1876069) (lf 3375425))) (node (node (node (lf 84122371432583) (lf 83572547584016) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833158153) (lf 7527172407557188288576) (lf 31338833158153) (lf 31338833158153)) (node (lf 130305886871749) (lf 134151425392676) (lf 130305886871749) (lf 130305886871749)) (lf 16980484301)) (node (node (lf 113809185431691) (lf 109961363914776) (lf 113809185431691) (lf 113809185431691)) (node (lf 11289920813158069854226) (lf 950357388916310052) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 134705007206549) (lf 1693418338862825528)) (node (node (lf 810731505810817156) (lf 7379508369780556333096) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543159) (lf 6125057697579801018376) (lf 4362543159) (lf 4362543159)) (lf 1663131) (lf 3522845)) (node (node (lf 8191075032088930599054) (lf 1490998) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125908377215173) (lf 114358739402766) (lf 125908377215173) (lf 125908377215173)) (lf 15906676933) (lf 3490125)))) (node (node (node (node (lf 1409359877) (lf 3539297) (lf 1409359877) (lf 1409359877)) (node (lf 10773348927599370633253) (lf 1687630) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 1646665) (lf 765702107344224292) (lf 1646665) (lf 1646665)) (lf 1908841)) (node (node (lf 1006739467) (lf 138548129792016) (lf 1006739467) (lf 1006739467)) (node (lf 129205167038635) (lf 950350789967396872) (lf 129205167038635) (lf 129205167038635)) (node (lf 8191291231262545068174) (lf 129753781469226) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1958097)) (node (node (lf 10035244958226898321416) (lf 113259898847256) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 29140480991253) (lf 679984) (lf 29140480991253) (lf 29140480991253)) (lf 2023635) (lf 16980599021)) (node (node (lf 1253401) (lf 105564391079976) (lf 1253401) (lf 1253401)) (node (lf 11585104751532957843482) (lf 78074720927756) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1135030266232471756) (lf 3244331))) (node (node (node (lf 11074183301) (lf 3162479) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 9298023803242437673012) (lf 1368103) (lf 1368103)) (node (lf 119310502109321) (lf 11946688562) (lf 119310502109321) (lf 119310502109321)) (lf 7315742763)) (node (node (lf 3020005387) (lf 9298167898639304491024) (lf 3020005387) (lf 3020005387)) (node (lf 59926672416781) (lf 1098994316951322636) (lf 59926672416781) (lf 59926672416781)) (node (lf 114912858317001) (lf 1062963868517138480) (lf 114912858317001) (lf 114912858317001)) (lf 8389566565)) (node (node (lf 936828446616682632) (lf 123155906297886) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 134152566751396) (lf 14161576004) (lf 134152566751396) (lf 134152566751396)) (lf 6510288921) (lf 3178761)) (node (node (lf 972861642219094152) (lf 105564659515436) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356244535) (lf 765688906225369100) (lf 35738356244535) (lf 35738356244535)) (lf 876645) (lf 3506485))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833174565) (lf 105565330604086) (lf 31338833174565) (lf 31338833174565)) (node (lf 13893197963) (lf 90163711967268) (lf 13893197963) (lf 13893197963)) (lf 68726792233005)) (node (node (lf 918828891648401546) (lf 9297915701458217795608) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 35737416572945) (lf 14966587440) (lf 35737416572945) (lf 35737416572945)) (node (lf 8265082710607389065360) (lf 114362363281476) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 1103514964915290292)) (node (node (lf 5704458261) (lf 100066832859176) (lf 5704458261) (lf 5704458261)) (node (lf 855784546461073558) (lf 5239505895649074839560) (lf 855784546461073558) (lf 855784546461073558)) (lf 1827037) (lf 3293461)) (node (node (lf 156136825372684) (lf 138550008840236) (lf 156136825372684) (lf 156136825372684)) (node (lf 175926223028280) (lf 127552744914956) (lf 175926223028280) (lf 175926223028280)) (lf 7047258149) (lf 3522881))) (node (node (node (lf 110511187370119) (lf 6862900443329807499280) (lf 110511187370119) (lf 110511187370119)) (node (lf 57728186064937) (lf 112163071557696) (lf 57728186064937) (lf 57728186064937)) (node (lf 121510062301325) (lf 8560090982201348735014) (lf 121510062301325) (lf 121510062301325)) (lf 139104127590573)) (node (node (lf 113810124955787) (lf 6715425574329711493144) (lf 113810124955787) (lf 113810124955787)) (node (lf 100617462112403) (lf 1044957720103157796) (lf 100617462112403) (lf 100617462112403)) (lf 9003002018649834406036) (lf 2056315)) (node (node (lf 954862087250813060) (lf 98967321215016) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953542185) (lf 747672308155727880) (lf 35737953542185) (lf 35737953542185)) (lf 6510321749) (lf 3473695)) (node (node (lf 8191210140077751713934) (lf 138550948364346) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276964864197) (lf 90169885884436) (lf 1026937276964864197) (lf 1026937276964864197)) (lf 15369543845) (lf 3539279))))) (node (node (node (node (node (lf 90119) (lf 3490133) (lf 90119) (lf 90119)) (node (lf 123705863954577) (lf 123158187999296) (lf 123705863954577) (lf 123705863954577)) (node (lf 1630279) (lf 9002776801278559600660) (lf 1630279) (lf 1630279)) (lf 7449927719)) (node (node (lf 92919001325701) (lf 7600815242275805528080) (lf 92919001325701) (lf 92919001325701)) (node (lf 128104447402121) (lf 112163608428616) (lf 128104447402121) (lf 128104447402121)) (node (lf 8707854109071898132676) (lf 93462246850602) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1648378493627318350)) (node (node (lf 1187857) (lf 7084369463003828371480) (lf 1187857) (lf 1187857)) (node (lf 102816619585683) (lf 14161330214) (lf 102816619585683) (lf 102816619585683)) (lf 679959) (lf 16980599019)) (node (node (lf 3691241495) (lf 9297978760649094119464) (lf 3691241495) (lf 3691241495)) (node (lf 3825639449) (lf 9127198728) (lf 3825639449) (lf 3825639449)) (lf 8389369941) (lf 3227941))) (node (node (node (lf 4630618117) (lf 3506535) (lf 4630618117) (lf 4630618117)) (node (lf 125905692598437) (lf 2064508) (lf 125905692598437) (lf 125905692598437)) (node (lf 57729259970569) (lf 91270202982438) (lf 57729259970569) (lf 57729259970569)) (lf 15638257865)) (node (node (lf 9597722763) (lf 9297978747454954586128) (lf 9597722763) (lf 9597722763)) (node (lf 1053944578930204810) (lf 14161084424) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 44535523156041) (lf 1098976173398310960) (lf 44535523156041) (lf 44535523156041)) (lf 130857723298000)) (node (node (lf 88520417992845) (lf 138548666662936) (lf 88520417992845) (lf 88520417992845)) (node (lf 64325255864341) (lf 14966734898) (lf 64325255864341) (lf 64325255864341)) (lf 2023623) (lf 1843393)) (node (node (lf 10330573028832560988180) (lf 112161460944936) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105015911211163) (lf 81373255860236) (lf 105015911211163) (lf 105015911211163)) (lf 1827023) (lf 3211569))) (node (node (node (lf 1006706695) (lf 3178869) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 7822338320538517733428) (lf 100616656707719) (lf 100616656707719)) (node (lf 8560226109437932765320) (lf 13154648132) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 15906726091)) (node (node (lf 81000834017446539126980612) (lf 6641539518842936737816) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125901) (lf 14966439950) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573265) (lf 129754318340146) (lf 123709085573265) (lf 123709085573265)) (lf 68727329169461)) (node (node (lf 3422724115) (lf 98966650126366) (lf 3422724115) (lf 3422724115)) (node (lf 31339772796967) (lf 15570985064) (lf 31339772796967) (lf 31339772796967)) (lf 14564368585) (lf 3178765)) (node (node (lf 483355) (lf 7527082324569524437036) (lf 483355) (lf 483355)) (node (lf 106115691405495) (lf 936825693676109836) (lf 106115691405495) (lf 106115691405495)) (lf 1892581) (lf 3506487))) (node (node (node (lf 40134926082057) (lf 3539325) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 116560447045686) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162573) (lf 11006312484) (lf 59928820162573) (lf 59928820162573)) (lf 15906726061)) (node (node (lf 43432789811215) (lf 7527046284777389129752) (lf 43432789811215) (lf 43432789811215)) (node (lf 1369129474381381648) (lf 1310815) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1744981) (lf 129757942218856) (lf 1744981) (lf 1744981)) (lf 974903)) (node (node (lf 99516071190675) (lf 113260972589096) (lf 99516071190675) (lf 99516071190675)) (node (lf 9076653868811560468630) (lf 639585917098639368) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 1827019) (lf 3490073)) (node (node (lf 10551960982613777399830) (lf 138550545711156) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 666610813934665742) (lf 1613893) (lf 1613893)) (lf 7852564517) (lf 3342661)))) (node (node (node (node (lf 1204357) (lf 3359067) (lf 1204357) (lf 1204357)) (node (lf 864779649745617040) (lf 116561655005256) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13893181639) (lf 1062930883168043028) (lf 13893181639) (lf 13893181639)) (lf 15638257863)) (node (node (lf 110512261243017) (lf 94567664025616) (lf 110512261243017) (lf 110512261243017)) (node (lf 1044928033423917192) (lf 113263388508236) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8707854107422429315212) (lf 11408965674) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 16040911055)) (node (node (lf 26939175854089) (lf 7822284261949826400280) (lf 26939175854089) (lf 26939175854089)) (node (lf 1089971177462849682) (lf 1062972118746890278) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 103367511432038938879508502) (lf 1135045111048913082)) (node (node (lf 12282175639) (lf 102265856147496) (lf 12282175639) (lf 12282175639)) (node (lf 3825541145) (lf 1044909887320424456) (lf 3825541145) (lf 3825541145)) (lf 1024093) (lf 3162407))) (node (node (node (lf 9463472261) (lf 3309929) (lf 9463472261) (lf 9463472261)) (node (lf 125906229502117) (lf 100067638165556) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527523827993837576) (lf 1062942981286101034) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15638241449)) (node (node (lf 10403045515) (lf 102264245534736) (lf 10403045515) (lf 10403045515)) (node (lf 26941055131661) (lf 1062965519663857672) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535523123217) (lf 134148203675696) (lf 44535523123217) (lf 44535523123217)) (lf 16443662515)) (node (node (lf 114909770817679) (lf 94568603549726) (lf 114909770817679) (lf 114909770817679)) (node (lf 11363716797751741530132) (lf 1826872) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1777753) (lf 3252619)) (node (node (lf 88520954929289) (lf 116559507521576) (lf 88520954929289) (lf 88520954929289)) (node (lf 855786745484361882) (lf 87970325856268) (lf 855786745484361882) (lf 855786745484361882)) (lf 1585320401457348696) (lf 3162419))) (node (node (node (lf 9597689991) (lf 3424633) (lf 9597689991) (lf 9597689991)) (node (lf 100066833784966) (lf 8265096207105371308084) (lf 100066833784966) (lf 100066833784966)) (node (lf 1663051) (lf 15973220462) (lf 1663051) (lf 1663051)) (lf 16846250155)) (node (node (lf 95117487743109) (lf 92369177608216) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 1004396185324437524) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15101206733) (lf 15570108472) (lf 15101206733) (lf 15101206733)) (lf 139104664461525)) (node (node (lf 7748434236364146507923) (lf 7600959365160463040542) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730989123407757334) (lf 15973638254) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 14564270233) (lf 3162383)) (node (node (lf 12550660251) (lf 100067101294636) (lf 12550660251) (lf 12550660251)) (node (lf 105565935583414) (lf 9395699724) (lf 105565935583414) (lf 105565935583414)) (lf 1990887) (lf 3522875))) (node (node (node (lf 79791760605869319544422404) (lf 6715299469142098378768) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061861) (lf 109963645616186) (lf 31339370061861) (lf 31339370061861)) (node (lf 100344827939109294114947084) (lf 114360215797796) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16980484325)) (node (node (lf 9961593097067841052682) (lf 100065759117336) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 63225878470707) (lf 129756533358700) (lf 63225878470707) (lf 63225878470707)) (lf 102762974726248130400632852) (lf 7986913337)) (node (node (lf 117108257235077) (lf 1376296) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825655861) (lf 87970057486344) (lf 3825655861) (lf 3825655861)) (lf 2056403) (lf 3440925)) (node (node (lf 88521357615247) (lf 109963377180726) (lf 88521357615247) (lf 88521357615247)) (node (lf 11953940565911115702276) (lf 936826793187737614) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 15638241477) (lf 3293515)))) (node (node (node (node (lf 80273610948740) (lf 3440993) (lf 80273610948740) (lf 80273610948740)) (node (lf 1008911880453030032) (lf 1671244) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893165191) (lf 1044916484390191124) (lf 13893165191) (lf 13893165191)) (lf 16577781927)) (node (node (lf 7379454317793297612932) (lf 109960827043856) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1342104577746755594) (lf 138552693194836) (lf 1342104577746755594) (lf 1342104577746755594)) (node (lf 100948774286038799349235726) (lf 107763548586026) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 16040960209)) (node (node (lf 44531361882121) (lf 109961363914776) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579237) (lf 1004410480452206634) (lf 31339638579237) (lf 31339638579237)) (lf 2023641) (lf 1711436586065756252)) (node (node (lf 12282224791) (lf 7822284270745919422504) (lf 12282224791) (lf 12282224791)) (node (lf 11584834533905444192282) (lf 129751499767816) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 14832804045) (lf 3326247))) (node (node (node (lf 10000375941) (lf 3244397) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284316102788) (lf 7527136372163099492404) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 128106595147913) (lf 127554087092272) (lf 128106595147913) (lf 128106595147913)) (lf 1925227)) (node (node (lf 13624500363) (lf 9298077826646756917264) (lf 13624500363) (lf 13624500363)) (node (lf 59926403964941) (lf 14161117196) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750395921) (lf 15570108464) (lf 53331750395921) (lf 53331750395921)) (lf 2007157)) (node (node (lf 114909770817673) (lf 100066161770526) (lf 114909770817673) (lf 114909770817673)) (node (lf 134702322573461) (lf 14161526846) (lf 134702322573461) (lf 134702322573461)) (lf 5973385241) (lf 3318163)) (node (node (lf 720660063086346376) (lf 98967589650476) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1126002723126591642) (lf 738667308461096972) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15101206689) (lf 3326259))) (node (node (node (lf 13355835527) (lf 3539321) (lf 13355835527) (lf 13355835527)) (node (lf 126456052375686) (lf 7379535399074901999670) (lf 126456052375686) (lf 126456052375686)) (node (lf 15772262603) (lf 8560036937906308562980) (lf 15772262603) (lf 15772262603)) (lf 68726792478797)) (node (node (lf 774698310208405636) (lf 7527028270378879615000) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 35737416605737) (lf 122606553661476) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709085524113) (lf 1071971067906097208) (lf 123709085524113) (lf 123709085524113)) (lf 1135041812513980628)) (node (node (lf 5704425491) (lf 116558836432926) (lf 5704425491) (lf 5704425491)) (node (lf 135801968418983) (lf 1062977070374420584) (lf 135801968418983) (lf 135801968418983)) (lf 614427) (lf 3522833)) (node (node (lf 156132396138508) (lf 113261241024556) (lf 156132396138508) (lf 156132396138508)) (node (lf 105015844192414) (lf 104463000387596) (lf 105015844192414) (lf 105015844192414)) (lf 7315726437) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 6346391609265000529936) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999397) (lf 7600959383852160712768) (lf 57728185999397) (lf 57728185999397)) (node (lf 130305886871693) (lf 91263223595046) (lf 130305886871693) (lf 130305886871693)) (lf 16980484269)) (node (node (lf 87420906365063) (lf 123155503644696) (lf 87420906365063) (lf 87420906365063)) (node (lf 11289920815357093109778) (lf 122606552809508) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 134704470204565) (lf 1693418338862694456)) (node (node (lf 954846693886673028) (lf 7527082322370501181480) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 31339772715033) (lf 738665108900970504) (lf 31339772715033) (lf 31339772715033)) (lf 2056347) (lf 3359007)) (node (node (lf 8191210140627843104918) (lf 105565599039546) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 117111478853765) (lf 127552879132686) (lf 117111478853765) (lf 117111478853765)) (lf 15906676901) (lf 3359055)))) (node (node (node (node (lf 2483101701) (lf 3228003) (lf 2483101701) (lf 2483101701)) (node (lf 10773348923201055662084) (lf 123159530176596) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 57729259987013) (lf 90170691289124) (lf 57729259987013) (lf 57729259987013)) (lf 7047274569)) (node (node (lf 2885787659) (lf 1179664) (lf 2885787659) (lf 2885787659)) (node (lf 129205167022219) (lf 122604673695752) (lf 129205167022219) (lf 129205167022219)) (node (lf 8781650092566125297806) (lf 134151828045866) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1941737)) (node (node (lf 10035389073414974177288) (lf 8265096191712208519192) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412517) (lf 1728560) (lf 64324987412517) (lf 64324987412517)) (lf 1728663) (lf 16980549869)) (node (node (lf 31337759301641) (lf 7527172394363048755240) (lf 31337759301641) (lf 31337759301641)) (node (lf 11585104749883086422042) (lf 7674485122781442850828) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 794719) (lf 3309867))) (node (node (node (lf 13221666949) (lf 3244399) (lf 13221666949) (lf 13221666949)) (node (lf 1324087979945549830) (lf 105565196386356) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 128106595131529) (lf 1310776) (lf 128106595131529) (lf 128106595131529)) (lf 7449960491)) (node (node (lf 1140957189) (lf 123154966773776) (lf 1140957189) (lf 1140957189)) (node (lf 59926403915789) (lf 116009215311886) (lf 59926403915789) (lf 59926403915789)) (node (lf 14027448525) (lf 11945836594) (lf 14027448525) (lf 14027448525)) (lf 8389566549)) (node (node (lf 936836693155233932) (lf 138549069316126) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134152566751380) (lf 14966882372) (lf 134152566751380) (lf 134152566751380)) (lf 729161) (lf 3211529)) (node (node (lf 972865490711134344) (lf 116559775957036) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 35738356244511) (lf 93467883945996) (lf 35738356244511) (lf 35738356244511)) (lf 942181) (lf 3522869))) (node (node (node (lf 1122313) (lf 3391869) (lf 1122313) (lf 1122313)) (node (lf 22542605918217) (lf 109963377180726) (lf 22542605918217) (lf 22542605918217)) (node (lf 1679437) (lf 11006246948) (lf 1679437) (lf 1679437)) (lf 13429788191944845590572)) (node (node (lf 918828891447050372) (lf 92369177608216) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 11215908654132547092496) (lf 10738098232) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 696403) (lf 127556503011396) (lf 696403) (lf 696403)) (lf 9298262528114529304756)) (node (node (lf 46732801155093) (lf 102265856147496) (lf 46732801155093) (lf 46732801155093)) (node (lf 1107989974220161190) (lf 720652915320127496) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1810643) (lf 3375385)) (node (node (lf 1279072873453092876) (lf 100067638165556) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 175926223028272) (lf 129751768203276) (lf 175926223028272) (lf 175926223028272)) (lf 7852630117) (lf 3547567))) (node (node (node (lf 110512261111943) (lf 9297870661063897497616) (lf 110512261111943) (lf 110512261111943)) (node (lf 57727649128457) (lf 8265069192104676802624) (lf 57727649128457) (lf 57727649128457)) (node (lf 130306155323533) (lf 11140530214) (lf 130306155323533) (lf 130306155323533)) (lf 139104127393965)) (node (node (lf 711647915559436422) (lf 7084360455804573614104) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 133602945179827) (lf 122606686961702) (lf 133602945179827) (lf 133602945179827)) (lf 9002984002601856041108) (lf 8389615731)) (node (node (lf 1237015) (lf 6863008542915004121128) (lf 1237015) (lf 1237015)) (node (lf 35737953542169) (lf 6567788562548890320904) (lf 35737953542169) (lf 35737953542169)) (lf 6510321741) (lf 3490079)) (node (node (lf 88521357598865) (lf 1523770) (lf 88521357598865) (lf 88521357598865)) (node (lf 954875284611965060) (lf 747678905762365460) (lf 954875284611965060) (lf 954875284611965060)) (lf 1892455) (lf 3211601))))) (node (node (node (node (node (lf 1161938600137375748) (lf 3539285) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 123708011454623) (lf 138551351017536) (lf 123708011454623) (lf 123708011454623)) (node (lf 5302198343) (lf 801722100888240148) (lf 5302198343) (lf 5302198343)) (lf 108203214782563847118569510)) (node (node (lf 92919001391241) (lf 8264898028930557345808) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447385737) (lf 113263120072776) (lf 128104447385737) (lf 128104447385737)) (node (lf 8117504253868195217548) (lf 11408900138) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 201218077835342)) (node (node (lf 9346855575561) (lf 8264961083723387158552) (lf 9346855575561) (lf 9346855575561)) (node (lf 133603213631667) (lf 14966636582) (lf 133603213631667) (lf 133603213631667)) (lf 974919) (lf 16980598971)) (node (node (lf 10268893331) (lf 100066832859176) (lf 10268893331) (lf 10268893331)) (node (lf 35737953443865) (lf 1044909887320358920) (lf 35737953443865) (lf 35737953443865)) (lf 761941) (lf 3260709))) (node (node (node (lf 2483200005) (lf 3178857) (lf 2483200005) (lf 2483200005)) (node (lf 99517145063557) (lf 7084369478396991160372) (lf 99517145063557) (lf 99517145063557)) (node (lf 57729796874249) (lf 11141382182) (lf 57729796874249) (lf 57729796874249)) (lf 15638257833)) (node (node (lf 10403029131) (lf 100065222246416) (lf 10403029131) (lf 10403029131)) (node (lf 128655344099466) (lf 14966390792) (lf 128655344099466) (lf 128655344099466)) (node (lf 53331750412365) (lf 458800) (lf 53331750412365) (lf 53331750412365)) (lf 7852679219)) (node (node (lf 114908697059469) (lf 92369580261406) (lf 114908697059469) (lf 114908697059469)) (node (lf 64324987297813) (lf 1071972721737187378) (lf 64324987297813) (lf 64324987297813)) (lf 1630359) (lf 16913268928)) (node (node (lf 10330573028832560988168) (lf 8265069178910537269288) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 138001528610987) (lf 9002677717688710758412) (lf 138001528610987) (lf 138001528610987)) (lf 1826975) (lf 3244337))) (node (node (node (lf 2617319431) (lf 3252619) (lf 2617319431) (lf 2617319431)) (node (lf 127005875314855) (lf 8265060178308352278580) (lf 127005875314855) (lf 127005875314855)) (node (lf 8560262138234951729288) (lf 13959954512) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 15906726059)) (node (node (lf 95117487743115) (lf 6715326495137909162008) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 1004417075643023374) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448465) (lf 134152364916786) (lf 14027448465) (lf 14027448465)) (lf 112434676543674628493180980)) (node (node (lf 10403094675) (lf 9297978755151535980574) (lf 10403094675) (lf 10403094675)) (node (lf 34638441930791) (lf 15571083368) (lf 34638441930791) (lf 34638441930791)) (lf 14564368537) (lf 3195149)) (node (node (lf 3959676955) (lf 7822230229749414133804) (lf 3959676955) (lf 3959676955)) (node (lf 106115691405471) (lf 801717703244398604) (lf 106115691405471) (lf 106115691405471)) (lf 1925349) (lf 3178809))) (node (node (node (lf 79790579942186610048679940) (lf 3383707) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31338833174537) (lf 9298167919530025418806) (lf 31338833174537) (lf 31338833174537)) (node (lf 59928551661581) (lf 936838887815708708) (lf 59928551661581) (lf 59928551661581)) (lf 139104127639757)) (node (node (lf 43432789794823) (lf 7822194189957278826520) (lf 43432789794823) (lf 43432789794823)) (node (lf 11215908654132547092496) (lf 1826976) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 64327135043605) (lf 130857722298476) (lf 64327135043605) (lf 64327135043605)) (lf 16577880247)) (node (node (lf 117108257235091) (lf 116559507521576) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737953558581) (lf 78074452492296) (lf 35737953558581) (lf 35737953558581)) (lf 2056415) (lf 3522841)) (node (node (lf 10551960982613777399822) (lf 1474612) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 87970460073998) (lf 46734412161093) (lf 46734412161093)) (lf 6778560549) (lf 3293511)))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 1138823) (lf 1138823)) (node (lf 1008894837821472912) (lf 123158724870216) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15503794375) (lf 1098959680723877908) (lf 15503794375) (lf 15503794375)) (lf 15638257831)) (node (node (lf 6198790635083801870468) (lf 98965710602256) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127554691580040) (lf 116561923440716) (lf 127554691580040) (lf 127554691580040)) (node (lf 8707854109071898083468) (lf 1062942977796014122) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 131407344877774)) (node (node (lf 44531361898505) (lf 105563317338136) (lf 44531361898505) (lf 44531361898505)) (node (lf 1089973376486105234) (lf 1071972720931880998) (lf 1089973376486105234) (lf 1089973376486105234)) (lf 1777875) (lf 2072701)) (node (node (lf 10671546515) (lf 7379562412976084877352) (lf 10671546515) (lf 10671546515)) (node (lf 94298575369917379513745432) (lf 107761266884616) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (lf 15101305045) (lf 3211559))) (node (node (node (lf 10000343173) (lf 3342697) (lf 10000343173) (lf 10000343173)) (node (lf 125905692565637) (lf 7527109350565335220276) (lf 125905692565637) (lf 125905692565637)) (node (lf 99135754527527676485877768) (lf 10737877040) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 128108474212521)) (node (node (lf 11476787339) (lf 105562780467216) (lf 11476787339) (lf 11476787339)) (node (lf 59926672416811) (lf 1062972116733624328) (lf 59926672416811) (lf 59926672416811)) (node (lf 53331750412305) (lf 12751192112) (lf 53331750412305) (lf 53331750412305)) (lf 16577880243)) (node (node (lf 88520417976457) (lf 6641602572536254922782) (lf 88520417976457) (lf 88520417976457)) (node (lf 11363716797751741415444) (lf 127558314950712) (lf 11363716797751741415444) (lf 11363716797751741415444)) (lf 6510288981) (lf 3260675)) (node (node (lf 88520954912905) (lf 9298167911833444024360) (lf 88520954912905) (lf 88520954912905)) (node (lf 1126004372998078634) (lf 10738565132) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 1585320401457348688) (lf 3195187))) (node (node (node (lf 11208302727) (lf 3449251) (lf 11208302727) (lf 11208302727)) (node (lf 126456052383911) (lf 116560312827956) (lf 126456052383911) (lf 126456052383911)) (node (lf 5302231115) (lf 16375873652) (lf 5302231115) (lf 5302231115)) (lf 15772246187)) (node (node (lf 112709673787525) (lf 6641584554839210524696) (lf 112709673787525) (lf 112709673787525)) (node (lf 129753983303820) (lf 116008409301012) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085556881) (lf 15838576696) (lf 123709085556881) (lf 123709085556881)) (lf 139104664461493)) (node (node (lf 1220629) (lf 109961766567966) (lf 1220629) (lf 1220629)) (node (lf 105015642841255) (lf 15973736558) (lf 105015642841255) (lf 105015642841255)) (lf 1007709) (lf 3244303)) (node (node (lf 12550627475) (lf 102266124582956) (lf 12550627475) (lf 12550627475)) (node (lf 864796144299327646) (lf 936825693676175372) (lf 864796144299327646) (lf 864796144299327646)) (lf 1990891) (lf 3244351))) (node (node (node (lf 79791760605869320014209030) (lf 6862873421732043227152) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 112162668904506) (lf 26940786647049) (lf 26940786647049)) (node (lf 100344827939107644646129676) (lf 127554355527716) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 15906676941)) (node (node (lf 9961593097067841052678) (lf 102264782405656) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 11289668611578937106450) (lf 1004393987374891044) (lf 11289668611578937106450) (lf 11289668611578937106450)) (lf 134704738771141) (lf 7852597305)) (node (node (lf 117110136316053) (lf 6715425583125804515368) (lf 117110136316053) (lf 117110136316053)) (node (lf 35737953558569) (lf 10738532360) (lf 35737953558569) (lf 35737953558569)) (lf 1728667) (lf 3473693)) (node (node (lf 105014166282383) (lf 123157516910646) (lf 105014166282383) (lf 105014166282383)) (node (lf 117111747322053) (lf 9529917454) (lf 117111747322053) (lf 117111747322053)) (lf 15638241445) (lf 3391821)))) (node (node (node (node (lf 1089541) (lf 3490145) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 123159127523406) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 129752305074196) (lf 15503777927) (lf 15503777927)) (lf 15503777959)) (node (node (lf 7379454317793767399558) (lf 113259361976336) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1342130966025822218) (lf 950340894362599432) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 131405532684431) (lf 114360618450986) (lf 131405532684431) (lf 131405532684431)) (lf 1958121)) (node (node (lf 44533509398541) (lf 8265060162915189489688) (lf 44533509398541) (lf 44533509398541)) (node (lf 31339638579221) (lf 1099000916034355242) (lf 31339638579221) (lf 31339638579221)) (lf 1777815) (lf 1711436586065690716)) (node (node (lf 12282159239) (lf 8265006128515753967656) (lf 12282159239) (lf 12282159239)) (node (lf 11585104751532957909034) (lf 720654015100207116) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16980353237) (lf 3162411))) (node (node (node (lf 11074117765) (lf 3309933) (lf 11074117765) (lf 11074117765)) (node (lf 1026919682362613892) (lf 7822284277342989189172) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 128107132035269) (lf 129753110380592) (lf 128107132035269) (lf 128107132035269)) (lf 7449976939)) (node (node (lf 1155085) (lf 112159850332176) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 14966423564) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750363153) (lf 15838576688) (lf 53331750363153) (lf 53331750363153)) (lf 8389566579)) (node (node (lf 720655664502898824) (lf 102265185058846) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322458773) (lf 14966833214) (lf 134702322458773) (lf 134702322458773)) (lf 6510288969) (lf 3350935)) (node (node (lf 7969714099905612644488) (lf 100067101294636) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 9224227823600260169882) (lf 90169349013516) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 8302034753247350751392) (lf 3391797))) (node (node (node (lf 11208417415) (lf 3187075) (lf 11208417415) (lf 11208417415)) (node (lf 1384489) (lf 7527109351664846848054) (lf 1384489) (lf 1384489)) (node (lf 13758980235) (lf 765702100364902436) (lf 13758980235) (lf 13758980235)) (lf 68726792478765)) (node (node (lf 918813498284261508) (lf 7822176175558769311768) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 26941055115281) (lf 116009618112550) (lf 26941055115281) (lf 26941055115281)) (node (lf 14027399313) (lf 114361960628286) (lf 14027399313) (lf 14027399313)) (lf 1135041812513980596)) (node (node (lf 1677893637) (lf 138549069316126) (lf 1677893637) (lf 1677893637)) (node (lf 105015642742935) (lf 1071986468652433516) (lf 105015642742935) (lf 105015642742935)) (lf 1007643) (lf 3178773)) (node (node (lf 1279072873453092876) (lf 116559775957036) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 1581121) (lf 107761535320076) (lf 1581121) (lf 1581121)) (lf 7852597349) (lf 3440961))) (node (node (node (lf 110510650499207) (lf 86871082516496) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112224777) (lf 8265042170506912530496) (lf 57727112224777) (lf 57727112224777)) (node (lf 130306155323589) (lf 11140464678) (lf 130306155323589) (lf 130306155323589)) (lf 15906480301)) (node (node (lf 113809185431687) (lf 138548666662936) (lf 113809185431687) (lf 113809185431687)) (node (lf 11289920815357227327506) (lf 14161313828) (lf 11289920815357227327506) (lf 11289920815357227327506)) (lf 9003002018649834406084) (lf 1693418338057388088)) (node (node (lf 954862087250813074) (lf 8264952085320225423400) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 3825655849) (lf 90169080578056) (lf 3825655849) (lf 3825655849)) (lf 9224371956932425629850) (lf 3408159)) (node (node (lf 8191210140627843104910) (lf 112162668904506) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377247941) (lf 129751902421006) (lf 125908377247941) (lf 125908377247941)) (lf 16443547845) (lf 3440975)))) (node (node (node (node (lf 4630585349) (lf 3260771) (lf 4630585349) (lf 4630585349)) (node (lf 10773348927599102173188) (lf 1736788) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 57729259986953) (lf 11007164452) (lf 57729259986953) (lf 57729259986953)) (lf 7047258185)) (node (node (lf 5033271307) (lf 6715425569931664982032) (lf 5033271307) (lf 5033271307)) (node (lf 102266125508746) (lf 950357387037261832) (lf 102266125508746) (lf 102266125508746)) (node (lf 8781650092566125265038) (lf 97860293378096) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 15906709713)) (node (node (lf 10035389090457605750796) (lf 116558433779736) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412501) (lf 1826864) (lf 64324987412501) (lf 64324987412501)) (lf 1827015) (lf 1139548161054703836)) (node (node (lf 31337759285257) (lf 7600959370658021179432) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015911276715) (lf 666609713886167052) (lf 105015911276715) (lf 105015911276715)) (lf 778319) (lf 3326251))) (node (node (node (lf 13221798021) (lf 3285391) (lf 13221798021) (lf 13221798021)) (node (lf 1324114369164148775) (lf 7822320306140008218676) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 128107132035209) (lf 107762877497400) (lf 128107132035209) (lf 128107132035209)) (lf 7181262891)) (node (node (lf 3020038157) (lf 138548129792016) (lf 3020038157) (lf 3020038157)) (node (lf 11068532857727317475340) (lf 122606285078542) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14027448521) (lf 936846584397103154) (lf 14027448521) (lf 14027448521)) (lf 8389566517)) (node (node (lf 936836693155233928) (lf 1294366) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134152566636692) (lf 13959323728) (lf 134152566636692) (lf 134152566636692)) (lf 5973286937) (lf 3227913)) (node (node (lf 972865490711117960) (lf 138550008840236) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 35738356211743) (lf 801717702841729036) (lf 35738356211743) (lf 35738356211743)) (lf 876647) (lf 3359031))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 57727112241189) (lf 8265060179407863906358) (lf 57727112241189) (lf 57727112241189)) (node (lf 59928551710733) (lf 1044925280483147812) (lf 59928551710733) (lf 59928551710733)) (lf 13429720636300764741676)) (node (node (lf 918828891648401540) (lf 94568200896536) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1369129474381414440) (lf 14161281080) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1745107) (lf 129755526299716) (lf 1745107) (lf 1745107)) (lf 1135041811574325428)) (node (node (lf 5704425477) (lf 105564391079976) (lf 5704425477) (lf 5704425477)) (node (lf 1107989974220161174) (lf 630578717843881992) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1810635) (lf 3408153)) (node (node (lf 156136825323532) (lf 102266661453876) (lf 156136825323532) (lf 156136825323532)) (node (lf 175926222979120) (lf 130851279847436) (lf 175926222979120) (lf 175926222979120)) (lf 7315693637) (lf 3178821))) (node (node (node (lf 84122371432581) (lf 86871082516496) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728185999369) (lf 113262583201856) (lf 57728185999369) (lf 57728185999369)) (node (lf 130306960629957) (lf 936839987327336486) (lf 130306960629957) (lf 130306960629957)) (lf 9298226494919463764140)) (node (node (lf 7600770206283894702214) (lf 7379508360984463310872) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 102816485367955) (lf 950357389050527782) (lf 102816485367955) (lf 102816485367955)) (lf 9003002017000365523092) (lf 8389615723)) (node (node (lf 2080579607) (lf 7084369471799921393704) (lf 2080579607) (lf 2080579607)) (node (lf 4362543157) (lf 747672308692598792) (lf 4362543157) (lf 4362543157)) (lf 8389402717) (lf 3522847)) (node (node (lf 106113677910169) (lf 109964048269376) (lf 106113677910169) (lf 106113677910169)) (node (lf 1026932878649892996) (lf 6567806583544469602324) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7449944167) (lf 3391829))))))
set_option maxRecDepth 524288 in
private def p25230 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x13ea1aec6f506ba21726e6c3bd02fe0f6c6e68dec9cf337bc3ea4e778b1a05647178e759b960692730c5411cc139ce72486f49c9f13740ad8e4e9ce305c40b480149cdf169c0ca81cd03f539b635f8dde9cd707147174e698b2e1c7a733c0c103ad399622985769cc71ba41b14dd58a7233e43608dd49cc306946dc86f49cbf05842c386c11bc10d7642f884a86b70d6c294835c9cbb1dc440c88629cb71c0472cc6bf0e29395e0c68e558a8e06e2729c5610ac60ec2728c4dd1c9f1af42764df78b4e37da726c5471c3d38162b1855b1c09392e0448d1e9c93346c4254e4780fe01cc00a4ddf8b3a14e42bf8dde8f830d241cc87c10f97217c3e547bf90ce1efa722c84b0de9202643388090a191f6e3ee87da8ff3210c3fc4e4382b61af46f14e4180c2069a71fc15b034938f635f86f499fb1b941b68cfc9c7714e42c085ac9c730eec1ed4e3785d61ff227dc16f09f538d617c833c9c6713842bb4e31898e127a717c15903b138b62f7823299ff169c1e38cfe9c5716046fa4da589be36923bfcdf502fe206c0f287dd0efd38a661e8c4f0646307a713c591099e16da3e1c84f0f8538962c0853b1bea0694711c8151c13213c3b04dcf9b9e07923bace090ee9388601a81730026037270fc4df0b2a13ea70ec4df09f5386e1f784f69c33076c05b81369c2f137c27b4e159032205a184c1490611384e0e281d89c2307646e5c76b0ebd02660e1817f1b96079204bc097001202626f0c4dd1bc1383e17c83ac9c1b1c0438a4e0b85f20ec2704c8671021381e2d383c91c0b06540fa4e0390321dc40ec4e01839603c40f94de38a6a13746f14dff99f237f61ed8dfb902e20643ec4df985f20d7a6fbc3cb032a33fa6fac53b0b5937ce0e387010b42061417583c107321f2c42f877703c937c668887149bdf217c42e4ded8b420ef40e381e49bd7218440084ec9bd3204c67c4de7900a2064431871496bb03040308b5c9003213c4004de589ba14bc2768d1d19f1378e27681a50fff1ffc42f875e9bc313b4400884f0eda07626efc7150b5a3446688885c9bbb06340dc4ddb8d6a1c523bec8190ef937661dc81e49baf344c0ec476b90be1daa6eac6f51ba7205c40c88529ba30efc33d8dcf87b637363ba88670fa5372e0ec8dc98eea219c3b44dc7831233fa6a2c5a31a893716203842a9b8700ac10e4dc18b2a0fbc27c4dbf871615040d34dbd815235223c6c06b0f1a215c39d46178c2e18542954d8d8c2e36326ddc03501b936e64298db790321d926dac0a901a936ce32380a9058a0a926d8c2dd0f2f1e5c3c14da3868e18146d14daf8c1e362206fc0b30aed036e06d800b01bd36b6309864b1ab209526d5c647054136a62fb86d69b4f028414b4da58b1e13ea6d1c25b047d368605782a287db119c1f64d9f9ab61e026cec7910f01366e06e8d9988ea120c2bb4d97829200d40b94411882200526cac4e707d5364e2e585cf04aa00441884d91801e004c12a85cd0621197631b865c9b1f151429546658cca17426c6c05904a520ae423882a9b1707440e780149b13014c12a4d8790ce21226c2c0530546172c12a4d8382120b726c0c1cf076135fe3c688570f460b726becd7105c935ee24084029af3178c27383ec9aef151427d47ad88fe11cc2bb47578eae1d9e42b87ac8e73069c39c87669aeb15c42454d7380b214aa41cc7971065208e02982508e8f1d1c3cbc8590f491cde39b88388f23215c3c6472d807e17ec11b46118e5a1e4224bc5c30e6e208a02ac055092e184420c47298f2e1ca43d182de8c8b190c32285769ae31e3442b87a29adf174400a824b0ba200543748d6d832e0d8a6b5c01305320c3a6b4c7a305c1359e2fc86ad047200341864d658d5a1b5a6b1c3d905bd35863c7879990b21e626afc009001609442e582a28f63191c15142ef828a0bba398c7310f611f1e3d688570f8d1d166ad87449abb00fc2fd83fe8eb700fc2fd84008e6b058c39a875a9ab7215c3cb47af90b21eba6acc00f0545123e28b83628913123c2af84889aaf115c2454d558a9a11223a4c80f0e911f8e42387e29aa71ab41874d51807e17ec11a4d4f906a1e1642387849a9b193c05a82a49a9717e4356830f001a08e240ec72d103a170a6a4c64b0545351e3cb8857106135162c785430b6d350e02482409a83219c3ba4d3f8d5a0ccc36d4d3d87120dcc1c588d09a770ddc1c689049a73011c69bc603048134d635685eb0da934ce30986410d1d34c6426884f0fad34be42187ea9a5b168c2a484d50b6d34ae2d184df0a8614aa684c5a51a1134a632682a29a4f0ed4692c70b0e121742691ccf703f6112e0e58014888b112c28984449a4315340dd4d1f8a9a06f268ec8131a37217c3ff4d1983ae345e400884f0ed934562c081d70b56344e3b58d1190be204a687c44f08d5343622d84a09a1705bc0dd4d09881a127a683c7070e3d341622984849a072dec5c18269170d340632582a68ffb07141cc41bf8c9e15da0dac1bf0a2e06d21d7c7e110b21ff21d6c3af0aea0eb267bc18f039207ea33cc37f07b5199e33386790ba119ee2d081c319ed19a6334867b0ba133fe0e681f499fb0bac1a44cfb8a820de437a4cf7877e33da67cc59d0a5e15ec2d64cf7830a079267ac57d096a11aa679c0a7015615da678c5c719df00ec11c4ced82920c32675c03501ad) (q (ReplayFast.packedGroup 6 0xc1c3594f398a26149c0dd4f3782fa078a79ac5fb08053cce28484949e630f040e38eda9e5f013c1454f2d816e017408d4f2b83020de471f4f29870a1bd2793c03907fd34ae20b8d2a8fef38243fb4f25814a0362783c7e9085510c629f86b509fe0f942188f0708553c8e2b8848c9e43091c37486188ff300cc048477b8ff21dea78fcebf0aed3a5e35a8e969e3b0e140d28f1b8a161bd278cc03501a91ffe3ff81a09e2f1b9c17e86b29e2b073417c8e6f07620eb43858da0901b20344144f13883a1bc2788c1cd03f53c3e01780909e1b004c0b94f0b8b9a1b52772c1911dc93c260578d488fef1de43fb884e9b733c0c6dc8cfa9e0f142437781a69b0f1ad46c34ead86f23ab2782c457090d3c0e0c08379034d3c0620384949dff00cc1fe4efd8a2e07ea77dc4550aed3be605280dc90af065c42b4d198b1a056c68c8e4e9def05fc0e181e29deb15ec35e8cf91a3a13a2779c5810b5a070c4088d4103c53bc668d88130b593bbe2758d1b1ddb204c2d54eeb831e0052774c1f3039a0f32773ce890e293b9617d814c9dc717dc1ff4ee19c9213a236fc45309311b6636f85c90db1391629a86bd0b0a13b46f18d1b0a1639126d8cdb104393b7e22784949dbb176c10e4ed98af61af42d58d1d09d93b560c7814c9d9b0ee40fd4ea789fe3a8e6ae833e8e5f1ccc397441f883e202271dc5ed07fd38c6704880b0a823a9c71f4e2f8b1a3832712c54102b6393c3ff81a29adb09146b64e01815203726f2c03f0bf608e26e1c41f0ded34ee3b5882e9a73160476c4d2385f20d6a68ac14f1c3d1c4635a87109a1700bc01984f890cf0144295485f8d6a053c27e4859807613f242bc1910029213e2cf8ed4909b151c70048478b0e3a8a421c59d1c4902662d080989083169c691483f8b3a345241dc54d1d9920ce2bd8de4905f163471748258b4a38c2410c5e71b85207e2ce8e3a8cbb175432e43ed8bbe0fb240cc3891a75203e1358d388fbb151c68541e78b42079a2d8c59d0b6112562cf849489db137427644e989ba13a22d7c59d0b5d07ae2d081ea83c716840f141e98b4207a23e6c7dd0f991ef63ee87bc8ee320643b8472b908e1caa39fc8470e7d1f8642c87e08f0721643c1480d90b220ca3f8c8430fe11436427850c9017213c42647b9909e1ee23f7c85f0fdd1ede42f87b68ab3219c2ac47c990ce1f223e8c7d110811fb63e8882e8fcb1f443f24451901e1142205c80f08151d4640787508e83203c3a04759907e1d623f3c85710751d3642b874c8c0f209430345c3903e170a397c8210b85156640685588a1b202c28644518fda1142205c7e70815001e39780068e571cac0034edb830a07962d081e49db314ec2d5c59d0b55386e2a285951c3533ee3728cfa9d03165c7404e278b46389a6e3c5a71b8d35e60148d789a7f17e469f4d4b8666352a6b3c3331acd34362d28d0c8d671384359414d89c605322dbc5a30b6d13fe26f84fe89f3137c27c44fd89be13f224dc5a5093512762d2849c8933169424c449f8b4a127a250c5a5094107e62d381f883e7169c0f941f58b4e07d20fbc5a703ed39be1e58e6e99ef169c67b41fb8b4e07ea76bc40f0a553b560f185550929130620684c108913b4e229848a8e731ce440d4ecf805a023a740c4df0d9a3a0227bc62109ed38ae192832718c938060dc81bd02ce391a6fac5a71c0137ae1e5819506bd1d96362876490a3163470948178d8a3b3a3f9c86310321fca3b2c4dd0b1a1d923f5c80510c51d9638a81611bd51d862ce8df5102e205440c884f10a61d8475a47638b3a38aa27bc4df00ca15041c688510a16141c0d387630eca210c40c87eb10a610b437c83e50d6a13da768c0f101ea0052727c5410b1a393a75ac541071a01943108eb49d9f163475145ad8b3a16b2766c4d7011206dc29384489d970ddc37286f49bbf1c046ef485189be15041c686211d961bdc284885110a6210c40c87eb0eca10b40d083e5029e13e2765c541071a019431081a71b721bda764c5730ca13b1e1008df69d8b212c3784ec382de395a760c58702b6384a73ec59d1cf9361e0a78e1c8feb361c3fa4ebf8e0a1c0c2e84ebd8ac615d438f47e9909e1fa275dce230341198633686609d731f5c1ed4eb79036384c3b9c7dd0ee53ad675381a68cc319842e84eb39ba61bda758c13309093abe1bb8ead8dca1bda27dc54709f53aae067801489d713742754ea98182076a753c50b0ded3a963b587d49ccf162c7334de18b0e3782751c1611bc13a5619d8e9506793a8618f81d88e67001c40787329d3f16040e1877f8b421dfa27dc6d109f53a760bf81a48dc316843704dd98112135c09f46e18dc2142c6ec835e9d37053c0ec4e9985f20cea74bc4dd029e13b274ac03b04693a4e2a68089028204fc05280dd007200d42218e918a4e06da402c81910091d563ee87549d1f0e1c1bd88e09d1b219c3fa4e8b8e0e382a0d4c02d01a906860d4850303413a262ab854f03b13a1e70487d69d0b137429981610d82161c2764e1b89be386a6e0c4df1b813a0e3ed83de9bf7167471d8dfb0cf13a061f984f69aef137c2cb86d11aed38fe29a8e3e89f7137c2cb84fa9cff06242d381fd03e606f40dc80f11cfd340e63c827f1a0539fe0b28e469cfb38ec40b88190fb20f7a684c4bf1a1139ee0ad81d89b9f16846e7485d89be) (ReplayFast.packedGroup 6 0x2bc029810295f72bec5978b1904e22bd267bccf707c207ca837c32118e52bee57d8b2104ea2bc257dc26d04f62bea836c33b09ea0ce2835c01d043941a62fa82c320cf1c8c33f4d4f8bc2419c6a7865ea0c70274831506780460872832cd5d07fe00cc14850638c7a0b847ddcfbb052d418602490608e8f0b843a380c4a0c3180c82fc2e11ae2090282ec5b90b7e197a82dc7e50e85416604e82969c4f152c1058e26a0af101c2558494861b1ab4186482d805a048c41650558d1a104c24c50538b2a114c25e866f07ee121278fc5991e3d414621e85ed0066100221ac527086a06da2d5c537095616aa827c4c70d4941360ca83c9040607e2825c54700fe05b40db50498b0237f42d650479786317415e8cb6a08b0a8415380a905a539d601985ed087a0ffa5bdc2c1006e03725bcc38306da0e14468425d84ba31a462a826716f1097612e825b04e62e0212ecb8d04ba32025b9cb7b04e2099413e8b7296f739d413b825f16f539d673a8b7498f7326463782ab19692e266378bdb056e32d25becb8904ee097c5be4b8998f609745c45043867e05241885037a08640dc5de82b3176d40de15a9036a0872f7463882b11935410612f821aa07f002c0098174a07b00240088174a07717d411a50398eaa206a119c5f9046522a606180bf11511ef636087bca06f0af462c5035806e08c2660c109022e3cfc0f14c61878224ca5e3c2ab055e0ab46308cc11fa62f1a819ccf31e3140c668981da9ddb1dac77647bd9d0a058440387bd065d40be32582a09ceb09ac6284e039f2a39aa3ddc53b1ce90cb61968e030f7540b60098178a05733cc76880d49cbf14cc72f50298bea08ca6c4c03502f1077e3098d8883ab07542a881dea04f18c42065025807220b605280d688171804205882d0c45408e01d84fe9d6700ec01f84f89cc33acc2d54d87901638246c34dc18a8a386c6e086b5029e3982810c5410349361e2a08cfb1b0e0692730c6e51cc1407e2f886d6a02f385c80b8e1ca03b0734107501b8dae17dc27c50199c3a385c0a49017807a05ca80ac5610ac60eca809cebf1ead404630b8254908333dc80781fb108215cc20a849aa01f149c0c9849b201b116c00a500b893e1274293857303f540262a28dc09da300d401c84f888973fec7688ffb03f207dc0c9844aa00f020403a80149fa700dc7e95005814a0402801c53b0b59400631187ed0f153ffe1e381cd07613e167c28eda9ba733ec6e987629ffb105407b849a9fc3022c7f04ffb8392063c0fa4ff98d8a20ca778c57b1de13fde26b81409dab072476a4ff582fe351a7dece8502c20bac7de4ff38c4601ac7f8c74110593fbe0c08d469ceb05642c08e751cd53fb60c088429fd700b406b47c59d0a287a3bec7c50efa3cc26f1c15d1bc53fa60e7830c9dd7064c7754e7380c206822a4c54909aa112267ec6bd1ce613a23e2c18519f91df63be87c49fcf1afc6ef4cfd878233f26f1c5851bc5379e2c286bd1bce13b27f2c4ed1f7b3ef41964fe38cb61c5a7f0c63109ae11121aec6bf06b93f7e33a82d29fb33f647f08fdf190d3f8615582b717793f7e1588bc29fb331747ec8c589fbb0aac15c8c9a9fb70acc65b4fd9855a2eda7ebc03b1fab17e411c460d8a72183248ec6750595100e01e84028c1b14cc2a0891c8c171834305852a9fa717d416382389fa31b944534fcf830206927e6c3e709d53f2e37289089f931b945344fc78a82202c70486f70a1606927dbc0e51f6d3f161d88d2907593f0e00582a29f830b143d84fbf85361742730c1811cc13ef640287ba94571af4515435d86ba396a7ddc7990f493ee60e2858d03b53ede5cb8b6302262f9a206c40d097e11227dac5810a723d6a7a4c5811e913ece2c0881f1a263d224edc18d1a3d26f64ed89bc9a8f056442145dd8c76177432f8d47052d3e460ac8f909f630f1417c8e5293b726ec39289da9a3b34747424de980be06820bdc76b1bd105de0bd800d02ed3ebe02e82909f5b056c4214fab8d7a1bd27d4c60f04a9276e4dd872313b53e9e35e87149f4b134409d49db91d2276c7cb89d89f4738bc6f787769f43002c0484f9f82b20e144214f9d806e03527cdc0af002936160578d849f330f2478a4f9799f2204c68d8e4e9baf056c2c381c31bae1d8a7cacd130ec53e4e35686da9f230dac0d24f8f8d6a202c67d4f8d897a1272794c6bf1e513e2e2fc86d49f13374c67c4f878af616aa7c2c77519f13e0e30485eb0ba13e063278f7f816a0a8a6fcc5170a2a0f146fc4e8b839a3a2a7bec5f51ef700dc11c462f8c5218bc2e84f798be23dde32085d09eeb15542364f7381ca078a7b8c8151c1220443df8181034a069c0a7805d067a0a3c7b7c2e904760d2a7b6c7e307d13dae2f983fe9ed3070c0f24f67883214aa7b2c0e51e013d8e2748e499c921bc27b0c7010ab13d7e3b48d411d1a3cce79981e297c70f9c5f147cd8b9a1b5a1ccc3990f9a21927aecf491eb7344c2d64f599c2a16b27abc6ab0dad3d5605280d49ea70db437a4f518a4a11227a7c18d03793d3620684989dcf1dac6f78ee69e97154c2364f49838607627a3c52903713d162b9848a9ddf15ec29784b107ce3bba778cef109d93d0e20085f309153c8e791871e9a0b12f468246398c7215627a0c6f1084210945c84f3f8eea16aa79ec08703693cee04381bc8d67))) (q (ReplayFast.packedGroup 6 0x2a6458a8afa8acb16942b285a30ab6269c4cf84b115522684242869d168d26b616e8aa7079e0f5c0018ac70d2e1a4c57d908712b20ccc81d42dd85ba2c841e783d7015226b216ed08116420f3c1eb85a30a46169c2889075025e04948448015006a0b72844c51f0a46169c02d824507a5420655383d70ad2168c29185a705fe42040a6508581523f0283fc6510ba141e609886a4a0bf012482f408f809e023a554c42708422aa2553c3d70b4e0f445534af985562be283ac3d7211540ee5a58b1f05722be257dcafb006e08d42fa85f9210d2cde01b903a965f171c11a4aa787ae2a9c59b4b1781520a7a58ac5ef15e300dc11a43cf879e2b145738b1507ae2c842b485670b4e2cb45978b1715e12c5658a8ae6a0e7367c83a4b15962a0f3c1eb8ac5165e2bc459b85690ace169c83c8b1786622c5c1da907320fe0f4a83ccb2f00062a644ac907913590bd635382f4965b2adc5968af89b0709c415b8958965b0adc58f4af58bd618ca577c5ef1b050f3e5738b2101c20f5c1e78aef0bea422c00185a30b4e2cb40188af504692cb684586a102752bc62d185230b4e144416e4aef95ce2cb40708ab707ae422c00185a30b4e2be458f82b704da2564108808721390f3e55b83d715de422c0018af1079e1a8c2f7813b1b070a1c83143cfa11614842d185230b4e14448438333066e0d841e78211158e360a578d08b0006168c29185a70a2242241a7908521361a9409a8af1210d426e2d38ac707a1421635185ef050604ec831c03104692bbe1eb85a721360f5c845800320c6427409a85a707a2418c1eb8003158e1a945779085050a2562563c5670ad20ed45639084a13b04ec54c86a30522256284dcb1721330be41e9506395f20af45a54b21962a2cda57ac08704211e2603587410f112bc619b82dc95470ab48314a9d8d4604fa54ccaa315322bc41398a9c953309e41368a9895472c6457a826f15452c0e21f809295fb2c0c58c8afd04d22c82597c12921152c2e198836096072c2c5818265165d2c2e130827b1615425e33a871e8b7b16f417950958c760a5a83fc5210a460d8c1b0907f1359424e309824e95a7014c1264aab95a6424c5554ad384fa09e45974aa7941227f42d383bd127d000e0018aa7163e2b4c596509384f609f45514e0b8ad2159c7055091805e024a6c1c6a5026a06ea5abc60f0ba12bbe57d8aef1b062c6412d827316ad2bbe57d825715e22bd4130827915de2b0454c4d8384ae0964136826f16062b045514b5784ae2bec57e8ac115392c1e027825095ab013c1264ad384c22c1a553c257163e2cb413c827b154e2d1c560c04f157f183c1284003800625b2557c92712d23a7c466400395822d5c00180b705520c4c11082c9155e2b4c1f08abe95a72b5483a87830f4a0f5c6c18ad2955f41cc0578aaf05112b064b6822115f22d5c4b682a900060f5c11080b705920f8c83c831320ea1e0c3d28ac11b062c7a83cc0af20f1423e2ad851106620ccc70e50798b4a169c8398289025241e2560c2df158142366ce8ada962b2c5458f507f8b4e0e7c1e84b57800602dc5ab907ea117168c2d38212a113169c1e9507f8b463f7c3934b57a0fe15a42b38b57135a0eca842c5690ace148429185a707620d841e94b578ace156c84282c316ad421e2b3855b16af1c7c5ab5085a0fe15a42b38333066e0ed414c85690a4605342d185a70a222b9c10882131c8e06ea841c24b06c141fe110907f162e2cda840c165042141fe4c6899b0b4e0ef4495500187a20d7a7c3c047167934de0278b598c2609425aac347047d2d4e3c187a505c12c5e2d383d0955f16942d3804d020507a63c8823e80070aa40f48b1f156e0c4c0018aaf055207a458f8ab70626000c16f83d70b46169c1098ae6962b0f645964acd8c7a0a5a557c10505c1174e2ed85ff2002086a201c5ff0c45000e15487a70f461e146ad88210432086c001801d004e174c2dd85db0bca178455782c5052e2c545668b17090213d42014aaf955e2d5256dc049167926b62d389ad07a52b4e1f08ada955f2abc5698b5916a613d48284ad587c22b525abc5a30e4d2cf63028240935b26b41e84b25814a03fa0f4c1e915f12c360248d36958f1694325907e8e5302bc68041e983d20b0455b41e983d22ada2d8c1c30b02075a16ec1bb042107a658f8ae704420b740f487290b6126b62b4856716191ca62d289a9111204cc0688125134a129c56345b18442168c4d841e985ba2c4c110872903d2071c2d285a30a4614444d889a9095e16c4408881b1a821d540f381e3023a0e4c0bf805d164a237419881ba8b63168c4d885390b6107a611085a50ad2159c2d1855b0a2226c44d4898d095e0ed41d982f906620ccc1dc89871c3a06140f489ac961b0be41da41e98a5e3e1c3ba81e88e53169c110892685bb2b9c11082dd025e22042d285a7124e03944b242dd962602841638ae70552169459e83d70e5204147dd82dd0c6a16fc31d863d0f4e2d5c3088d43161a41fe309868e8e532b9c5898b3d07ae02841638221055222040868aaf0c761ca414b4b3d8b46169c10982c7044208b42d185a70266034459e8210a0fb1c7c3934b3d8a3e148c28881bb02de100c2218b4b154e2d0c59e842308c2267283dc73f0f4d41e602680fe9f773eec16e50778c26208a83ac023043141ce2d285a720e3) (q (ReplayFast.packedGroup 6 0xfdc5a14f079e0e205278dc0a502813a0e2c681d89cf315fc2d64a13865e284a3fbc17f0fed36a6741885498831afc1bf83db0fae202c41e909f0aa2373a41ec5031e351ee627c8da91c390cbe19789e688d3162438b855308d11d9672e81da88d7078c0ed91251b7d0cbe1eb9133144a1d940e18a231a8a128c34d8c411eca1afc1bf8589018239e40ed876d0ede1dac3b987b910161fc43ea88650a020f7c72c85ff05b6154c37f846b0d060f9441e8a990f0a053c410832e9ecb445444e4c4186fe31027afc0e5089e3d7c0ed47fb81823d940ed87730ff538467088ac4949f056c47548478a661b0442347658eca293c89a86d90d7e313a89aca950ecb279c3b291349fef42247fb5135a26a279429988478386211a89ac6c113c93b7e2538edea26716a43935131947a0e0c4cd5027811a409a76bc6e91dad44be16080d8a25b342c0dd4dc3831a06ea286c50d1016370a895c18d1fc7023469045838b123f8a214c53d0b060f9c27486ef08513d8e2998f62a25334942bb512785f22a9a237c7f308dd446688c846e9ecb12cc2278f64a24b038405b805d026d39e616c8e78a247150c6d24e798cb639e41ef512185b2270288fc6bf13cd44762a18ed121dd1fde03080e5080e1fdc6df511b898a3ff288cc3e50d6a2d0a88bc6310d49445626c8d44a2271b941b986f4a223203c023878ca21f08847ef40f781ee005284cc3b521320eca1dfc3bf13dd1b3639987928cdb1b34336871ea1bb437439d40f790ae091403a80f7221b105402d510b806e42fa3e6c5c50f9937361c58dcca213319465e831b18250e661cc8e0c9b5f0a246d78290a20f0294881510585820ed2881c04d01f93fde0448ff69e6b00fc79a5101807608da87fc14f0f8543f6045828ea1f700ec86250f984420cfa821d043067543de05280fca1eb171c2e4870ca1e71ba41b050f1849a093c02b8616a1df150c6d28ee3153143b6128805706bd43ae21c8d0b07fd43a642b852a816b02d415350e78c8e0a92872c075048a0a22871c22105a538ee21b8e3aa1c305241d850df8a66394286ec7910479436e1c688e0a1b317d411b50d78a2a145c1af50b58a2e145485a8360a1ab1aac38650d38b8e173c36b50d18b8e173c36a50a9851642a414850cf8a2215da866c6ad2155432e2f885f309fd3d862d08f60a1931afc85750c780ba04fa862c5f50471036605480d8a1870a641d950c18ca60b3a85fc5f9046d42f62f886d48f870de4372880b0f8633ec1a490bb8d6a42e6174833c892b12cc2038494a16f18842c183e71dc142d612280149e5f3cbc14850b39a223832247c515091d3cbe7978090a163171412a50af8a7216b440a880b1c123c727a9c6e51ea542b60278092a15717e436b4ea79c3a151475350a9809e0952853cf570dae0c1c1d850a58d8213b2851ce9d1c46400a850cd0b036d23fe1bf838b11fd427e1ed8dcf0faa155c6f78e589cf339e4389509d9cf20f723bdc009001603f224ac44f01ca078c3bd84949997332c61e509b85b20f7a7a5d08b1895153e2a78f4aa11716d46714ccb8b6a332a540c6e514b528ee51d86bf0d7a28da51dca3b0d822a02844c0c7019a0052770c5331dc1421e17f814c9e8f171c2e58632829b061c0a64e918a2a3d1a658c69d1fa60a4237cccb11972139c60546f38a263a42038c16f1e7901be037800100e1140637985010df13b8677086f89ec3071c7b05081831a3cea83ac33f06721ab4188506f898a16dc2898517093641862b981f29f9b160c7e645d384e2174a6a7c2bd1a9d378e13290608d8b1b146f14ea98b163aa27c8c1811f2136e62a08db8a0b30ab482c50698c8e41a267bc18f19ed41062ed9040a08b0c9483744358a2610d27edc2ab1fb53bd62978ef49d5b15047564f038a823c0a1cbc5f7072d2dee0548b7aa04302bc14f4e8b87963a2a1f6c02507d93d760c48f5c9533150c54c4fd7866e3f5a740c5451d014036174839d05260b3a721c58d1c853f061b98dd08ecb14cc3b24d3982c234e224fc49f093a10548064aa985f208a41138aa89ebb07fc67f4d8f89be363a282cd410b421c046f681c70a0a156276cc5270a2e18c434d8448935b063404687dc80a301442198418902f26b419f4765902e155c3b24e6b839a169c38385990aed379e0e681f29af707f40c481bd1bea391a69cc57b0a5e3d7266bccd707b2332a664cccf179a119c6644bc1999e33a41918c7096e709441b04b4f8a5e379a5a3c3b907c52d0e2a1858f1c2d09765b9825c874b0e942bb4b2fa08a0b2a590c54d08852bee5e08bd1055e2eea57ccd391a2639aa563c22105212b161c5902095530d6c12282471b1634941d84aa784420cea22dc0f308b6126a54cc58f09f11c6605f80c112610e5e27a8400872b0e5c2ab83948c93182432485d08e271c4c2a78718934f14e476c451f934e147a50bc33f0be226b619c86ad0da9269e4d08b2d01523f0481d49a1963e2be45894999807217cc6bd4995932a1af44cc456581ca285a28fc00313810f3e14f82a100162cba16ecae707ae422c4d68b4f05ba0f3c1eb80030a3e14440978133024a2d0c562849315321594224869d00060f3c16e812f0266147c2888b43024a2b144d68b4f09260f5c54c856508922c5481d89588acb16942d189a712b2267c2b284b11aa22684240903a9533) (ReplayFast.packedGroup 6 0x34762c08f5b0b6113b672484ec95bb104c2954a659a3a33e20efc1df1411143667980dc8a0f056c777446b9c3a13fc2a28d5c87a715ec0ae86c1215d0f461598c2a877f0de44bf41df87a211ac28381df07a61c847e080870a1a0efc1ed87d91c2a207c69643bf9f82070c1df8a2d0b02207c7d988471022204c0a78a651a821dac2a381b71e6e38621e9c3d10a0e11ac8408f3d0a960f4a4f1c1490ef300ec0bc450d86fe3cf48928a2887a7151c0a78fb313c50f461e9850708d6021c2868f3d029e077c1e887211f6629a21e8c1e107a21c1c71243d187a230f2286c53d0b42061437283730cf62db456e850d0ef111ae0ef872108d523b61b988ec88d7288c47c881f102a3824409876b102235042c081c302fe11aa476c38b11d90e5e01e8396986f0af461b43d190060f446214e25943a3edc043908105f242d40e89099015e02a409b4d7185c235c411e4d778fa21e52697c14f1c25141e283896c99fb13e47718e1c885312c4214450799fa077c3908a230946070c1c483d30c4214f42c0881f1022204c40a8d410ed6202c3f486f70a16141c0f1842f01c2017470c4cfd83be1c8451181c307120f4c310853d0b02207c4088813102a35043b5880b0dee142c0f180e1218d28367ac87d88ccf0e2473e45498cce1c7a1e9c3d30e42077a1e9c549141a33f41e94d2d9f8229a21e9c54d011207847a783bf07a6310a50ec165210d278e50e884713c533f65068549103e20446a08cfd1a3319ec4f94cfd8a9a02240c69125036d283e2a6816d008128365068a0e95133a6c70e4a0d8a9228340438c3d07122582506c549224a06d24edc7d50ed63a22489c775103d164e04489da8a93077c2a485931a5a284247fc6b5224515262a48a229093098c7c345498a9223e241dc1c303cd200e1ec8c308a930e2c2a4817f1a8e279a2a4c549071605fc0ef88031f5a287a401c17f1aee053c42145b78da239a22a4c549141e23cc67c88151c1205fc1c58e3e8a93152454488ff122a05fc6a38a428a932a24506854903be16dc41d8a6d1006390a41dc5970da21a8468345b78a92207c40888151a8238242db8803871624522dbc1c311e605fc41d45498a72150448941df83be4552215c0530029077e68c81df1c4e1c9a202c67705a5077e07f8a010e4e34642c4915d01fe13642158a8114061af42028a7907ce3d8c30d86211336021c147813f02820a4405281df0a9232c435245499f6e3892202c5330d7a2a042a58589011215244258d1b1ca2053c79e84048a930224378861b1c96149c2a444058a661af426e8a810b42266c52d8ecb06ee0614424840519f910ae3938d190a9613642db855f22ba03fc0c6908122c210ac7258a79150644c485b899a885742040c6858903c23d3c6ee805d00fe01cc044814f02ca29e429e8a831ca20f9c4018d2f085629fc8af80148857101c252842aa2c3457407f86bd1505457e22d90550a4a09441b0836305f20f428aed1150e4d10161f28809080a110a8adc5f30be2385a8acce57029e3d228a8c6bf1ea5346668c91509e6f038479b5157806a05d268cc0ff1a32281a72ec58d1cb9389611080dc9a33070c0bf80ff22ae13646a28a031a32389405b805d0281455e07f91331409397632d8e831cba1c5a8aac0ff140d454e6d0813ca2a303fc478514f8d6a13f28a6cf951f71214e8a688528d8b0e0c362514d9c2a437a642c65315f60ad415d8c84a2970fe424351498d7a377a8a3c4cb07de121a8a2c6cb1e2d1dfe2bf877ea14715fc851513d809a00527d5c5331f55447626881409d4b0f7475281daa18f44f40ed5087839e421a7a1cf43090d427604381bd05220a240c58fa89f6f02140b581b49dc3133c6a24e838b16030c0ed40ff81fe2892721c3bd2091286650c80e5113536960399089027916162c286bd1c192d76268848894c70bbc39ac1450e6920ee0f181a701c2431a24ac3f709fd10d6156874681ff03fc197c3d70e4d03fe07f854b151a03fc2a5832f0a661af40e18de1029e37747e08585092a298421a88a70182076c3b6877310022194274871308c2311a21acddd1e7a261c1c490b714ba20ec044861b086a110c1f28ee0892b152c6ee81c309b2130c26981b902fa29844538a63092a2972197ca1f1a8a133407f854b065e35142c7816f153238742fb90eb03691cd639a87b28ff70b641ee40ff81fe13346a287fa951f35043704a87817e076a3fbc3bd213903fe07f8919071605fc5438d45222a128c26184d30fed2a1e7218a8e81ff03fc3fdc8f9071605fc7218a1e81ff0cbc6a291150986134c3fd8541071635142c7854303c23a0c0a78da5153243bc88e86d321d6002400580ff150e2d7444e4a8791623edc54347fb8b1221cc48d891503861fea8a1c08b0281450602980fca27f3b4406b404187ea342c7688eb3008144f605b813c8eaf058c3ab82f29d073a746e58e82a1bf14e473c4a8d8b222a32741c1c31d05284e2c290de865f279c1eb832f0e4d1b163108500865f1b14542832f22791b16509832f865e1644362854b151b13342db46c5950a0dfc47c817f0d8a287a542c4cd1a891fde45b8a850fee2a3289ec84715290cbe1978a14a27714642bb513987de15142088077088544de3088b3ca26b16147065125829e3eca84ec701213a1c5226ac4d51a89427e6c585769ecb)))) (q (q (ReplayFast.packedGroup 6 0xd0418842f5828a0bd21e8c3d11895474e0198f6aa3a3473460dd1d118612eae60d8bab05562ea260dc2b7055a306a8e8cbaf055a30aa8e7c5cf0cfd473615480daa39702dc16951c98416077a722c15b1c89471e1be8d46a38b354427e51c3840a37da6c3c1811b0d408e01f9022826f021c09b51c186e638e278bc7031e2d46fe2c080bf05b2047a88cc15b09d51fce35e8ef08fe31fcc38b476f8ede1dcc3f888650e2e1c4c2a99118a37b080c1f151bb9d06155c2c150c98b1a0564864404182e201028dcc00f01ad10c62c3815b03ad068e2568f00833b10c40a781a103461bbc0ce51398b2e15da7afcd411ed13c8e0e6818903fa07d26f3c18903fa379a738c0850375047e08f85ae82433c1c09044a9838603042548f5e941f05f40dc44cb810e06ea1f8c3f10ae6158c2659009228e283c0a38ee9019244e473843f18ae6158c26583f1019e121a33ec5990cfa3c8a823c5f9208d45c62ec9170a32f181431e91969eeb16541f78484907f03047ba883ea1230e1c298c15b00ca14c275dcebb0b5935361e283e2854b353432380df054937f66fe87629fbb041c0d14fdb829e448a43cc18d06c606f40dc804f21211f9607f887880d31f943a1806890cf062c4334c29983a30a41588bac98b331647ee8fdb190d316662e8c71055e31623f5c6bd1c5e1fac50951b7878e0f241884e2b9c56304a18ec31d06320c8c631431d98ca0c7465e4e2b9c563342187c14919da0f1418750c3802a362c86151b5831208046f351b3853200523fec7010ff946c61b383da941b28341ee4efb9df617421ccc7010731347e0c5807b1a3d06960c08379034916ae33785d081a714dc20385aa8197032c0698014a35f310c401c8031879432e86584ff1c3a12042a28f26a35b183c411507f89c215ac2b6907ea3572fe46278325187946a62f684009b4f18ec6d351a788c2108c1f451a5886e0fea8d1cc43072630aa846c6770911390621e8e4094fb423410f48978222124c44b4a7794ee12b453e51a1801e002c0494cc785862bba18dc31b18220c7460c431b864e0c6c663519f82162eb28cec6a705e517962f28327004e087a8cdc5db043d46663ca879f232f090400282969f9f0dc47e7519584123fdc7494e418bda18ca29fc53f1c81460e2a68411002a01ec2214d9381f2131c8c147ff809a40120e4c1c903e5185617c8d2306be185441145318ffe14c2262c4c51b253c160c581fd01ea07ca507c0890a9a16541f790090996283c22181670822032478251938bee3c9a8c8c33519d9116622c84a0a31f051c0e94ff78412463c0c581871fed463e1048e4a9cc314e4730518d8ed6204c2d75039841202240da411fa072047a6edcddb2245462e2ec842500de416c1f451899a2621428c3c031230b17bc11b50a18a8e05b48505183831237d40f9813f0392391a0f5c1c7030a0f040f54eed8b1203047768fb8a08f0cdc88042a7815e0a9a5dbce71224510be8238bb6833b14fc284819d085d21762a3885c80831514020429d878a2aa417c83ad06b60ce419d8247048a39c436986cb053a1742554c3c515512d561308b5495d7331c639831519a12ba65748aeb0aed46066678345198945fe2a0838b0de945f62c6876b1bde21448bc8e0c8ed31da442d917b90a238bc8bcc14f11fd406e2a385952036387a688ccf91a2238ba8bbc6470c860eca8bac499093a105407e4c698136031262dcc5b18d209946295047a2ea411c15b8bdca2eb0af415c8bc2976f31c45db90469ecf185c7b351738c9a0a822bec57d096a16ba774c14702e507e610081891dd207e26c9c0f91b2608142af85630936149c0f941f9831208040fc5171884a0fa28b7c39f1a0145b616190c49cff39fc0e48d7aa2d7191c6d05169841242028b3c17f1f3d459679887758eea437a7c5cf8b0679458e39189bea1db16042d650b39b163992837c35b0b9a1b9c8764fcd838e0ef40f34d93840a41ba427c1cf109d1ace37386b28a6314c47e64cf7839233da05ac64f016936461a7839f1b22364c1534d8786f2361a815c4df20553c762a08f1c9b830de46e0500f831e403a328c4550ca138962bf90b31cf11b7619986ad0db91b7e22987070ce612f436f8d050e3e17dc7125161815e45028afc14f10654576351869d0911455633b913b8992122a898c5f90db92ede15d8bb6a25f17bc6774e239c46068a24acfd5092a08e25f6c6fb0e292e765ce811317d9428e29d90a28dbf1c2c34585a508a612f489d86de8af714e42bd50c79e8e1a92315c62b218d44a601b912ea24b088419c50ff938208844b64e5b8afe396a863c6250ba142960d7828e9f173e2c19c509994da44ac4c64a75895e29d2843cce9193a0abc65c5001831a4002829c0791b85213e182814c81cb0394257884e9a4301ec6904fad88a612727c6c0e1027515ee2bd90a49ec71c042bf8e791eb7344438b4f5989c613841884e3d86fe38f279bc453097a122a799c2d905b62562783c05d03753b8e2298f8c9c33137c2d28453097a415470c4e658b4a399274dc4af01ca3a346a085570aa63cca73ec3f909f134162d28453097a4154682866f0cc634b2734d0ff1029394631183e91c931f844144e3388aa0a8a25dc45309763d32712c5a520aa34b270cd053225134b62e88d251c6526061c68379130116ae2558f070b55) (q (ReplayFast.packedGroup 6 0x256413d8279168a2bbc55249d184ae0a045758aa491cf045c5a048d78d3604ea3ddc14515a11e7e011826d04311d1613d82de847b35e41f280b70bde2c442b584df0aba0ab446b848d047a1d145568467213a08d44e8803b09ce2a5a3a2c0b716220ab416780b70aba0f942b5848d09be08d44ac803b04f22b3c7878b30847b235c58882ad1af2009404e8aa5022608f459884670f761d14062423d962235e41108aa5055a137c28e850f047a053c273819f0376239a11ecb110bde0a0c55282570bc60094270879f0c12174431a8b0502260ab404e804720b23eec3cd86110e7e08f41b8806691af2c441568d790bc6027426f851d0a1e3bc446b825705060884550879f029e139c0dd88e7033e2b2c5588605159a26f43cd83710c2208fa3cfc28304ae2c44156809d169a18f4566879f219e2a5c54d8331092e1a9c54f50cf855a02741d38b0495432a8459983a71601235e5958d791622235c15690cf220e2562867c2791549235e273814f0a1e14740dd84df16562a9473e827911ad35e65888aef0552433c7789119227602746bc87df1ab62b345a6513b88c61a7c5a05119a19e2bbc5889107813a3bc415485e309c22b445a683310c7a2c8c14b86a70f3620742fe8664a19f2bbc84ec0b7059d41162338da69f473cd489d875a9f0f13242244f778f2221226bfc84904c635fa794c4df0a32143c223844908f23cd23bcc4df09c61de212fc5db04be180c3114ef18c123bc2787c4e708ce2742778c4e10bd23dda776c045021a01aa75ac02d09c63a76052913c9cfb2b440cf8aa495972a6c0cf8aca8973143c86743af87d20ebc25c4c878b2a122a642ccb717860ad46434afb990a2bec1568c8e995732146554e2b9aba411c70b4cbf85e232fa6b0c22d06752f8e0529140896712cc5f140fd815e03f260cc80b1c123ad2191ce2b208a2fec1918c18874f18f47c38d61052d0e961d383a4985305240ba4bab975630a2406c5d50bfe197440686229cef06bc8dc8f0e9b4f007c8c54d95896a3bb236fc5990dbd340e2978ef0834b15040d248f3815e23ca09bc209026d32a629a91189903177c8d34c79855e369a17ac31f05e931d6091910698bf178c6ca40ff8e1e03fa59bc2c7166d1f0e0c087c298b7420484e44ed8a6613b224ac595092931562a08f28880b03442024c538a763a72628c595228d19b62cb866c97533e8c7984ba78b0239da2c4c0c10b121dac6f78ea903aa155c0a78dda9747070c5434b8d8312412c2254b87805a3d52359c7090d652e0e1e682eb07a92e0615c82bb17512dfe2ca8e7c84d309a45bf8d0304f609e45c04b7f84d22dfc63a827d190109a61348b8304c609945c64b8384d22e0c1358ca884d309841348267170d096e5d1825b18b609841348c5e97472e8c8f3826d04ea31e25d1cc5318a209ec62a425b84b2097c12d4ba197462e9c18c8ba082f305e400a818b1099482e2c380bd02be075a16ac2d50ccd48260c685471e75481e17c8aa70545481637281811011480e70b833709f14806198833309fd47fe0b984fea3fb0f1c8de51fb82b242ba8fcc3c707c53bc60ad8ef09cd739ac393485f99f6217c0d251f785f23e2a5bac27b04ea2dd2783c14f1e0d46461dc8f689f9f056c7e74d3b9a76204a8c3c4e7182d39ee2c08e7aa26b0f241f15103829e1ad4706508d83fa062472550318faa47027cacf951d8138362c688510ee621947064fab89a203448464f3f95323f5c5a14ec58e2a37bc7624e87817e40c2575c11315450c7618e8aea9cef3cfc7b44e698e0216347dc88510e2e008404e80c50e8a425272ac54123823a1c7e74bd19f561af44258def22692eee2a384f88fe714e43f94bb58a8e4642344c287230d0f461e88c1e8107020c0a042b3976a2eec1598bd08d0f1a1c2df868895f3160457c4e3f8a820e1473b49618266036a338c0c3017e22da332c6710cc91b762fc86dc91e707bc88147bb8c76416206bc47901ad0bae39282ea80bf017c031c8cd00c2258202fc05f00c623ca175c3e1078e27f43dd8a2303120f1c1e482eb18721c8c50f9149144930e60b78e5485d727cc4f3836d1c7e0bac61c8a1f061239523ddc3c707921eec4f788f506f230f23ddc8f9077227cc734818113fa279c1b587baa3eb0b3c46f4e6983020de43b18e69108547ce3918a24a3e31c9451144978c0a125a730c3771cc13ea61448fa9052147be3b188de9e2f287400a425b84b632a2364c6c91e2d47b683b8362883f06043728ead083e3c0a8f5c6e7060e0d7a7decfbd0af9344e060857d1a2607528c8c16f09f939161c58e4490eb465477f81b48e331c6443a4f679d663f526b9cd731ecd37260e18f491b9207927decd131d5106fe0df83b69eff1ab48c84c258b4e0f1c0e685771efe0eca5b6cb6d15aa309271fc6c106da3ef26e5c37103023b046e58e3ea2e3007c8b84f3b84123cea8f4c0870425479e640827118e9465601e83fc9e9b2b4c09f4e198b2a38622bdc4d7232912fe25f8f4c82bb05742bd458b8466408c11844a98b1612a273bc1c302fe39da8f2c73f00cd38ee23c8e3aa3c717b4793406d833e006c03651e18f22203a034c045003e177c21191a7021e01a28efc5471c2d47761a2823ea3b730ac1578c309b2b00a46ca4243808e180c1358242a3b3165481140918122475e00780d4a3ab) (ReplayFast.packedGroup 6 0xe6c31f80a30096180427485d90e5d26168b2895a8efb25ec3be898d130e37cc495477d931624a43be8984898315342604aff878a2bce10483e2816b19dc7d580d109a21014167875b016a321a565c009044e3ea23fdc581150e1fec8df81c1159518e637f86390e2d2bae2ab8fa68d9b27443664acf8d6a053c4e84acb81c23b32564c58d1c212ac62c08eb719f12ab60bb8c2906752a861518f81054207442bb42bd85660ad415e8c56952f33cc6dd49d18b1a3b9a4dec333217d26de05781009347268c088811916c5268e5b5810f17cd0efe1df8d3d11a50efe69e83be843b176c13b821c933b09ac00c9110921b476c5d98c2d0562308a473c5951da51fc62c0918d03a911b62aa85570fe211b2471c6d31c3921a663089dc86db0db46684765838a16343b28e2e90a7468c61d48359eaa0024802480d8a063d7a3f1c67701a2122a3cfc24706c51e660b0815912191d2e0058f0c86cb35cc1b247378c2e0d9239ac5390d7e214c7a946cd9026207a304c5811c05164e10485928bdb0eec1b98539209117860a280210e6a46722e9c6bf1cb2218c4308db710163c722dfc5430f7110de2a387b887f702a421742958faa0f7211fc7c90fa508f627084df1069031630484370626031414a85bf04321e0c3d2823d0d42239c170423d8c1216fc11f823d1692174c1fd84671675174e26f83fb08ba11942f68b4087f7353c31b8b4c847b2d243048437018a02dc1698313052a16fc10c87830f4a1e2c39b823f047a2c441d383130bc2137c5a68b45158618dc3a585d31a9e2cec20d845d07f6171c6d045ed8bda46922dfc0c515ed10de06285be87db012436640c587da08fc11e8b110a32146c062843705521e6441b4437818a182411e8b1112b20b0c5a48609018a256411683ed086e137c270879e886f157411e8b110c1203144ac82c30e1e08fc1f680b70ad6137c5a68b45101a106c3ad848d1676119c50a40c5886e1f8c41b82210c1208fc2b6851b0a3a157443489bf0e3e0ccc1b08281018921a611483ed09c2137c387879f8daa1e7a21bc7e3044e182411f823d1622138c21b80af002a0134062c0b70ad6137c2ae8fa3018910de21b8b2a8cd7042482f44378fc620dc1f6851d0a1e10dc33581ba886f1f8c41b822109be10dc4de466b850219aa41bc2bb16911f8e11484e109be1f8c41ac71d0da91f8e1f6879f968a2cac3778b508f3317d430982351abe186221bc38b06e6238a1f6c0b70aba1e642b58437091a182411f84df07da0a1c57782a916922b445a68b3b0bbe1d2c0108467106220d44d187910fc6139c1f48b5113a2106c5918b2b15ea183c55043ed816e1e6421b8609047e03165a48aa515a22d3459d82bb022600642ef84670e9620d441b87e30e7e1d241f680c5000a056c03347998c1208f458880b70ad613842ae86470c260b0c66386270c561a7c6a88487154a2cec5a0842308c62672304c60904c22caa304c60916091d2e31b84670cbd1826304874b0c1e2bdc1388b448e97182412b8b0715ee09bc55246098c121eec5528279165510de2b584df0aba3cd43ad84370915184e27086470bea1742304c60f168a09ec59545fd84ca2c321d3c10905c108fe595823f05761a4c5a4423f847e08f4588864b09c20e9c30985d1045208b42fc90931c6a40ba1d3c23f047a2c4432584e10bfa1744114822d0bde0e9c4ac45fd960a1d2c304823f047a2c443cc8f090bf91e661d3823d1622138c161822104560a6400a85fd009a143c28e81bb016e15ac26f855d168a2d245528e7d15c6044c8228869167604b42458f348e97182411e8b110e5219ae58285fd958618445a243a784c209ec584423f816e08fc154833f05a61e642fe8613074e0ce411e8b1106260e7c335879f15ed19ae3c08791160a2d5459a43a7847a2c44325833f074e08fc05b82d30f32184c12d85fd05520c4c3948af70f3e1e043c88ac31a862c12308c1091bc508fe11e8b110c960ce419f902f05f236b41d3823f0b7f0adc57b43a789c23e0a11fc28b04b6256211ec23f0d3608f214ac02300422b2211fcad1047a0ab404e8021047e2d045a481170c761194062874b0d2e1cdc5a285d50cbd08fe349823d8c222c8c11f866b06660ab404e829309be2c145a68b51165609844db83a7168a2a9411e9051167508fe57b866b0626184414a8313047d0a56156809d164e2bfc5798acd04b241ca11fc2ad004608fc3c0879f04320964580423f855a027427084e30f22356c5668b33161e09b482c82950b7e0e448ea823e8cd7184459183130cd62744156809d169a2cac57b8acd1b3e1e7a4e8c33316a119ae14984e109be26dc4e88b450c1e0a0c2f7823d20fe174459d8f350cd635424e8c6b5067d26de3778b2a8c23184410b82e906711e662708f788c232bdc59582e9055a0a4c05b84e10a3a143c3088799067a2d342fc86130ba21eec32081bb1cfa47d23ddc281160d1e6659582e90a3614741b08611160a1e641a282ad052602dc16789b68f330d1418984e10bea2d3432085d10bfa2a5c3c787af0f3241642e087bb05e5184659582ad013a2b343cd861113a22a865828a9f84c20d1454dc605047d2a5e13091dc93a302741568acd0f3a274454b8a9b0c1e0a4c05b8b45059e09ec55181170d422d0254dc09d15a200840a287330086094254bc9d1055a))) (q (q (ReplayFast.packedGroup 6 0x8848e545e184563f7a166c677031213447d580d103fa0b322d7c5610ae2121a166ce4b059a050409e90510e521a92166c75b0599034e03080d28b57071454343719022204c3e4876b1bde0dc22c8c1fd1bed157e33185aa8a630dfc1ef45259f561cb420245078992445a262c81321d913060648eaa870f02fc0ea437ba01a0cf21bac08909810dc60e287fd0b1a38bc4288fb91d4217821b7c1450ead0da658b842e86b30f24225435786ae0d646b941b79aba480a09cc54b040206240db40f78b22399203fc0f900fe03dc2639007196204ea03fc0f901ee04e4101807f098e0dbc1b4838706e21a4484982bd06ea0dec4bd4371898e03e41c38203098a3b8c68488251b1a0dd434e82bd06f625bc4b988cf06e2127c6338cd317e231fc66a80170bb629f21bdc32306f60c34884438782e6261401a813a86d301fc09c80f704060da21bad0d9205200c42d7436981f2065426384c50d3a1a4c24e88250abe144c2928415082609441b482bd202e25ec0bb8727064619d4814436f80fe04e407b820301f2131434e8693104a1054209836f1cde094415e897111a6265c304898886df094c15e897f12e2234c4cb837b1fdd0da67378d5316e50af612d82690062436207bc13900fe03dc15e8369040603e426384c502760dd434b8ee3093a3424412855f0a2610542098af5202e05dc191836f070e42247c0438798b20b2c4e3895911c2270c84889c486eb00dc8c24369840604bc4c28689085e0b4c34b80f912b226ec7478689098e1314771900b093a3424412849f0772157c289841315ea342c191837513910af680380f9098e04ec07b862d057a0a0c2d78f7a857b0af407c84c701ee04e410184c50d2e12742af857120f90af607c84c702760af41548c591f0236f424e42bd81ee03e435a84c7027601fc26282bd019a1a5c24f42bd936a276446f858123f503de09c8203098e0af4352868d06d203dc803829086d30af480384c70272080c15e829101f21314803813b06d21c9a07bc0f901ee17e48038e6f039a349409d830d220a25721b4c0f7006e341c00a855f1ff903de07c9007027600dc42080f707990af609c820300fe03e426384c50de6413c34587d90e5a3eac1b48d01059e04bc066910b2112111442081731ffa0ee42af846b070e0af41bf891f18250e1e4bd836f0a620e1c475436f91fa28d451c8a330a0e28da1b4c07f02721bcc827868b0fb21cb47d582a9040603e426381051cde315c2d7812f130a00c41678841002a42fc8b78ffd0abe11ac1b78a3d16261e64468836906f523465fe8c151bc62f921b7c8d106de0dec4bd48d1994e333463e8de317dd1f6607c84c705a62cbc0978e6f18ae16ba379c4c70de604bc3e586a5085e1a344ac8b0704b51bce26386f313fe1a943468dbd04a240d412e8c5912b11bce07c84c7027504e607c84c70fb2131c61b407f81f2131c0fe818903e615cc5b18c3700fe412c09c8d890de51f6609f802d02790dee1bd837d06ce23421bdc97f06d6234a1b7c36f06f62be22d7c0f902760334844900f221914c61ba8a4d1482291c298890086eb0f6c3ec8e150b0237fc2d78a3f096229121b4c37507020da44824375944e0dd447e4c57a12636344124af9870e23ea4ffcffd08a6308a15eca0513ea23c44ff8a0109622be2159c53b1d750ac615e8c8f05660ac46354c3781f2005480790611ff930b66398cb9056e2f824bbc4df1da214324b9c97712e612c44ba4c09981231b2614c2091e792c361328d7d1619308e004800f01b9303e02386031fe51d4e38383b48b771d3c3a987850fa2087c2dcc5b90b761a12604cc97055632ca603cc2b055630c2602cca7179a0aec6674c0185fe36025d4c0a91751126e24c8f091f02126a5ffcfc304692fe66328c8d0556329a5d3c4b1174d2c7e65c8be1055a3272589cca718160c5c6504ab7963e2c4c1568ab6976732145d98bf9055a2f725fccc9b17670aec1578bbc975b004c00680dc955f096c5574ba9805a03725c0c4df22712d8e263849a966b135c74943d187a202a4599cb331702308c15b8bb29667307461b8bac81670a7c81080b303e52cc62cb84fe964f0ab46038c0f0632302248fc16102b2247a0ddc18d037614541af4b0f961e3004648831f19112c3e5878c05062e322a587c32506322ffa57dcafb19552c267b38e16960300340a58d9a8c17185c305825a9357004c00680d49317002c8164985835e00bc0b9495d8bf23dea46ec51d0a360d7a407c2831c591f2e01882308efb04640868b9c8e5f1714785463f8372061c83a4601829e42ea2d0c16f036913a630b8b06861f168418784e923560034186430f8b420c3c7bf85c9220238a22d0cc3d18760c5418c8317189e307c8238bf889d346ac85f8c3d183e0c845fc43c18b023ed40ed42378b9208da1a5c97b1256237471f89b285eb165c683423f841201fc0da41eb8316348204cc099124d028e1dd8e37047e46c204cc09912b9001e3728dd306f23ab40a88f03008a001c39987310f260bd4407834a8133256c38781e1130a1df42c683c1014626ac274809911b205bc0f544e98782053c0f5cba90d6a3cc43bb87cb02bd071e301872e82bf42e43fe40a38dca16341e081c70e0206142d084dd0a661af43f58e2f1d8a0e640af815510b6218c1768d410f923d84404880503d6) (ReplayFast.packedGroup 6 0x434c35686a91e6e1d9c2df8c77083235cc17b83b910ce414c1958c4116fa24aa0ecc37313e506fe07b8201095a27ca07bca25115603dc47c81bf13fa373449f41bf840a065e1c5819707be28f415489fd038a45f43af889d147e06fc1108a1501823aa43b2876d0d6a325c891861b029e0a4402e81a0837f0e2c2c785430ede324460a8c971422186c27b90ff1e5d065e1c587d50fae45f44058e09115a162450a81970d6a448c70d814f1ce629b20cbc38b13a220f40a7853f201229b207bc8ab07ae23e407b820d0b6a163c2a184ad13e60be40cb8a15037e0ee41f889c105e2383c5a186b305360a64903896d09ee28441f981d90ba10fc632d8453038624fa178c6cb0da60ee417c858f0a86383c14d82990ba2076450884f712da091c1ad41d98a86168c26f862b081e110476b83f510ad06fe1c583910b1a0c4c1ed87d50fae1dac6f7880b037e1ad4891814f1d12075438b8465199506fe2c687130e2a45fc32c86550aae1bf437185c303b61cc423282f11985065e64585430ede12b44f982f90b1e168c26f81d90772187436583f10b3e15c42ba896d037e13dc0cb819114221304628461d8772322c2a1876f0b1e168c26f8e1b0d6628442cf84f712d90fc61dc8c8b0a861dbc17c858f0b46137c365859f12da13dc50883f10761167e17c835b048e09146c58c6683b3322c17c838b072216342c785430b46137c1ed87d50fae1dac6f78e0903b2376c5fe87150e2e053c05b86b50ca62b143598a8915ba05f46338bb70dd234aa0ecc38b07b61f5c64b8e0910161f543b581d906261bf437f8e89029e448c80486b5129e20f430f861d1b7e170c2138731197d12b67e0893e81ef081445588f901ee0ac650a838b0b1e150c2818e6f0b3e12b42e3915b0da62d0c1f990250bf622c427b8889224e3684158888c8b3f140c17c838b0b121f541ef8a3d147e2a9c36984ac8a0727cc2c785431b0e1db444e80c10b120754425814f11fe33ea07bc8ab191603dc256c1cd0b1e150c2d184df05f206541e581bf080f1c248a240f7840a227426688f907ae03dc4f98541071637040c08a11143614fc20384ad0b3e1d7459f920483b3070c2c683db1b9e1f543eb85030a161dac40581d90de922ae51285d391f2174c4f348a590e6174c45040f79c3215d40e680f704190d962c785a31532448c1b283f70f9a434c2df473786ae43cc63341bf837e1ba439b45bf83a2115c69643658b1e150c2d184df224616fc5bf86e70d5a215c1b2487190e2229465588aa99eb45f48184cd58ed20ef414a87651a82042441d4cd390fe3f044534cd186fe279a663c3731121227e1b9837f113d32ae2c785431b0e1f5c8e04c43a2fa0ef46214c9790163f1c8bc8500992321843b6917a991f27042178de51e7d2b2646189330ba70e2c35f85d302b2155c4e88ac9109620f2645c6d31ec9213e10591148edf05c45bf441989be40245bf841921d1133e0b3884e88a71634061876f1d05076635a8fdb03b10a561de917d052903de267858f09be114c07b911b039e13048a58d8a991302dc79b4bfd8b1a1dac6f78bfd1bb5321e2648c85990a3dd256ec4d11aad16962d286e915b9321622b900907de13240b39182894b113c2524c7f8042298a63bc18d06bd19a633485b6814705640514c7387de12220dfcd25037e17423f1c6b51a29160e6e889f28aab13443f144a5894a3c02237c65b018639742c1855508dd31b60b68b7e98d70eb47f483b2898b3d246e4876b0a0613124edc17f238d028e1dd80a313b646c22bec57d1a263ef46358813029e155c1f28def229e1c52635c0c10afa3ef440985550fde33d2633cd251df52a262b181c1151101fe22d807e98c300540b3814c98af27ec30489e498871f541ed48599bca216261bc3d7079a27246214c15a012440c70d4c13946238bc529411b9e0e046a5fec14f03a92fc628b8f1082d703d410581891bea391c00a816b02712fbe0e4807e97cb158c2ba909693b3276419d4b7385f2383c1ad90d711ba0a6c30b85d096c70a6c14c85d1002a1ba484146cf8d9e3582589c0b71fbd2be62a690268bc328740fe81cd031237d478290890bc2005253ed1e91b85293614d82ca948f05ac1158338948b021c6e14a41842646ba216c4e7085927264e489f2947f0b6c4b648b3818622ca51ed121113928e6068867c946f02047d44a35829e3772519c18b00e606f2513c221154e276674b833893930eec4fe49c7848e0a2a29ac5351f9d270e6a08fcc8997145429484ca931302cc61549858b8a18b4854497f82d639c2238c47108f615da4bdcdf11cf125ce1dd889284e709cc62e4971994e32bc1a38c7692df384c7a48936923f02644d7484582c23fe23e0c39d0d8f0ad473445d38b1a05642e9444b83fa42042898f3d010e06346fa8fb702ca112c85a8015069e03d402d463b838a076a176c2ed0bae1b1c8f08844838f1b940c0858d071607143808e39077639543e087d30faa1f5c0ab815105da1efc3e4876b1bde202c704834d07363ee471787171d5a3c0c023809d0d7618ec0e3490583c2083407f48fd84fa3aba470cf1b027d234e0b5823e91a300248dc48cf870237a2428c5710ae60ec2420cdef0ed646ea3fec20322691f660e28e828f33038409b4757999e0ae4632472987c232ba379c2eb07c51a4614990c08d13)) (q (ReplayFast.packedGroup 6 0x27c511420b9d161c9a100ca1f0d6a07e633a82f483c7034488e41bd9fce240a0dbc09f065d065e39a88c6813f1c8404f416b892e1e5207fcda5027d027e51280ff037a027c1eb819703c503fe04f81bd01fe05ac1ab854b0402082c0db81f9129506de105854b037a06dc16d8863100a28d450942db8d7a39fc60942018a9621fc456820103f328d43f5416b836e0f5c21a83cd02d61b941b98bd113f905ae4538949145a082c0fc8ffb02d503fe0de86bd013e14cc0db82db01fe0d5e0f181bc81ff03fc88988550fb60c6e1b983db113a24fc1dc8f2285b706f472286bd013e0d0416d854b1d8e063443f8e27041606fc50a8389216e392c4a742db813e06f443991c306ad03fe4538949145a379c50e816a813f28940de831b01fe027c4fe40ff8d7a161c2c287f70eca216c08489c2813f06dc4f381c31f8227cc29986bd1bc2053c17c809f05b60b6487f8338813f0f5c0828905036e279c50e81c31f8227cc17c854b0a661af46f0814f1b86063407f8587089e0e244b68fe320a6021450880151b16114c04f85b30b6a12b450a8eff018212ca256c4571e85114e05b80a91d4a076c1dc8773076e21945f6444f87be114c54787d28637289418d81bd0d7a113c49f44a98cca088414c82ca88a736a437a444f8a9608045468a1501821d944fe8ec7040227cc1b98c3c886b39147e5890912160dcc5e84357919639144ab431b837a28940f1ce4511f106de04f81b7108e287a0dfc92b210225220dbc721013e06dc0f183130db206fc1008c4e83c71b0435f8a94837f027c4aa85871d0a397c400855710c239644ab41bd813e287a0dbc37f013e287c299858702c21b043de8fe505d21c8418981770db20c6a0cbd1c91139054e75f866882733efc1d9409f8e42027a05ec3db1a6245fa04fc1e3013e06fc05e813906fe065c7618d4509b2223a09cc1b7032e163c04f8d4509a606fc0c690a10a862a3467e816709861a8c35084d9027202f426f85a3116e054c0de91af00f20d5c00a828b039635740f980a51991054e2a1858f1c56054c05980db206e22320cbc09f1a8a136409c80bd032e229220fc1fd171910660168e7681af00e406b43f581922b721f9c1251ea9087600e821c87e3048c5c3423d8be208f21cdc33321990d9609488f286bb161c654432d803e3202195c54718d90bde01c8e3a85e3150420f419d8a7a0672158c54110bd0a561e28614840b16345d141bf813e44540df80bd013e1f947e081b710f906fe04f858f0a8606fc0c490a1040a3b8426a8df519fa05bc0b38178840b06fc0c480bd013e081461c889e840b04e405e809f0b1e06fc0c490a11a8a150c54684d319fa05bc45f88b10b1a3f4429e88ad06ba22820dfc8ed013e445409c80bd10e204e405e81bf0b1e150c44889731b0e3ae20dfc86f19ea21b20cbc19710e504e604f8d4509b202f444d809f027237dc05e81be827304e40f1c0bd013e351426c889a837f03fc43b41b7813e03fc05e8d4509b221fa09cc09f1a8a02f409c84d919a504e605e809f1a8a163c2a18139031246d485080e1151a136426984c319fa3f440b7888f142a22c445c853d094a1fd471e4139817a027c5428d4509b222941588872817b041404f8d450b1e150c54684d30d4202f40db813902a7163c2a182d3059602a489f41399382036c59940bd817a027c6a286a318921a6c62685ff0d42312c31b81050a862a340a982a90271054e06d8c8e8273197441887e70d0502f605e809f1a8a150c54684c30272027c07f858d15c22b944a581c50e021da42ac8953089e254209cc09f1a8a134c2a18a8d027202f42c78189214243bc0a7816f13fa447c70641398ba602f4082819711f102f604f80ff0b1e02f40a9885d02de1b4c54c8d450b1e150c546893f21d604e20a9c0bd013e03fc2a18a8d127e28546e38ec70b120ee43ea83db0cf203de1b98a2c817b027c05e80ff020a150c546893f056223e205ec09f017a37dc07f8ac8817b027c0828543151a285428188f8813f289407b8201109e163c2a1858d017a06fc42e816f0d6a054c1c481e319a622b443f8889031a07143808769077a38343b28295135a25fc3e48505013e0084877839b08ba10d20f1c0f7040202f40df858f10ba1ad449f8cd513f906fe66880f7040202f40a9c9fd188624fa05ec0f7109e06fc0a980bd071206342c7885d0da61b2c2a1816f1b86342c4b689ad20a643bc17c858f0a86168c26f8d8b0b3e386439b40bd913a150c2c7816f1b86342c54c885d0d961b4c35a82f90682066c2d184df09ca02f43ea884b07b60f7c28083b9147e186c4d6859f20c902f618983910b1a1dac6f789d10e2a155c0ed80bd14c632f20a9ccd1037e163407b8201109e163c2a185a309be22744f381530d7e19e4298909b138228fc49f81c3040a28542c480c109523aa43bb884b14361dcc41e84c310ca078c72c81110df62f3c679913e840b070c07b83b90d7e06342c68543099a31b433b8c85142214f4102814f065a2744174877710961b8471e42058a8631b42c784df1532448c1b2905307ee1f3480990b282a71f5c40587d51bde1edc3b580f7037e06341a083910b1a08042c785430b46137c4f385890d7e396450a89d10e2614042ab86fd0dfe053c0a986530baa186c54381db0cbe2a648918437201202dc41883f70f9a) (ReplayFast.packedGroup 6 0x1b440fc431b844a2612090c6e506e61bda058c31b024202c41de89fc81630b6c18d881f10261dac0e18121083e20446a0883b01c216040ed80b711f20e241ed808710361f6c1ee8fa5089e02c44b7814f09961f241eb84ad20020ba41ca82ad1381113e4dc8e8313ed107e09082db103e20446a0831b083e142c6f689fc883f0e240db844f06350f6e090831b03860b6c40f88130ed616041ed841f077a224c54389b8883f0b6c1ed881f10361f6c51e83dc87b702c404f83d7042606dc1c4831b05b6207c4088d41089e46bc2859190824312b418d81c305b60f6c47c8389103e107c27d88130ed6160429c84531d062a1c50f8a1502422272229c31b083e12b40e182db07b623e41c4818d103e20446a082f90dc2113c4e0441f87b623e41c482db103e20446a0831b0cf6070c40a880b10261dac2c080b1013e0f5c4f9818d05f21b8422989c11f663a0c543814f1fc6107c50f8539144a285444e8a110d7a3bd426880871e81114e1ed82db0636207c4088d410cf627cc17c88f90712204c68d85810a72114c892816f143d0e26257831b05b60e2429c8e4313f912be25683db05f206dc47c84fb0636070c16d881f1026346c3b585810a7212bc4e082d51d062a1c0ed896712c6220405b89d90ce635445ae44af895e0e261c4896c895f0f6c47c84ad031a06dc36482f90d9e291c18d81c305b6207c4088d410dc2287440a880b0a721bd435a8be516c61d4a256c2db103e20446a08d190635114e17c8a26889f0f6c47c82db103e205440588130ed614e4058809f07ae0884887891d016e16c40a790f906721ad4378861b05160a446c880871481112e52685d0886b1bbc41943f7844a0b4a1edc9e706360b6c7d9814f108e0f6c05888f9013e0f5c1fb8a1f083f151c53e8e5687ef06dc16d881f10261dac2c0831b0386076c05b8fb3029e211c47c8a1f12da151c2cb82d509f227043968fde87b70b6c18d881f1022350433d89dd06360dfc2c1431b816224fa090c2f9143a166433983f51a0e1ad46f0814f148a0ce411390b482370a0c35240fb813e24ea07bc6751a0d02ce5c2810717d502c647c80fb05b603dc0fe81050162207c409876b05aa16040c480b302360484709814f1e7a25b208dc0b101ee07f461b40f781ee02c444e881f10361f6c409876b05aa16040c480bf0ff616ac0ea84b7029e426207bc0b1103e206c3ed811b01ee331c1ed411b903e206c3ed88130ed60b542c08189017e1fec16c85ab03aa12dc1ef814f06e625f47f18a5481ef25cc44840b1903e206c3ed81e1016204142c8831b13e502c620f80f7143a073440f881b0eaa204c6f7876b0b0214e41548189147a28341dc8f1101c210d474582f91a4637ac86b8247048a1b9c4bf8f55023622fc4208015142a02c4057855f076e158437d8d25091a3e9c1fb8898823702fc08d81d4886b207c40d87db055228f41ef8373083e204c3b5818903c2113c05f87fb03aa12dc0a78fe314b903de20f881f10361f6c409876b0552062451e853101ee228405f87fb03aa12dc0a7912b1485107e16a896c878718f4023860504820d5e6bb868281670aa405991db1312312c1a0cc3105520aac1568c1f1efa2eba17ac6ef19690b3605f88b283b3036c2ca902a823f3dac16940fb81f60b6c47c811f138223e40ec881f10261dac2c081b70cea13ec4fe863b113a07f484682cd1896285443a84671889076640f88131a36227421a83b913ce107c3e24121915a112c4c6411f9382076408f8121103e204c3b5858105ea28fc4fe8221162618ea17ac11f0242076440f88130ed6160433389fd0c7643fc58941d9903e204c6f7876b0b0214e44fe8a251c2616146ca8ddf029e287c50a86b51c990486082881f10361f6c40a87e9102637bc68d876b0b0214e44f38e850a6228fc4fe8a3d143e071472d8e130c76151c7de8a25029e02dc0898117142a19d42cb912b09f23cdc50883e51b8a286a08fc9c9103e206c3ed81d907b503ee16d88f905ea03ec2c8889c81f739bc07083cb0b22073440f881b0eaa204c6f785810a7206242d3811f1d160be450e90d711ba348c30b8053104625fc1a08a3d137e005407d80af13aa0edc25786fb02423e9c0b789d686830be468d9127224a289c35a814f02de274454a411f8b22207c40d87db023e28f429889ca823f39bc07083cb0b22073440f881b0eaa16041a0870707620ecc18383051ad60f0c02989b70dbe285425a80c1023e047400a8a3f00ba088c1ab8cd687870d0438383cb039a0ecc14d83b1060e207c4098d1b0312279c7428a1f0cda398c2e8434186820e4440f88151016204c6f785810a72078421a89e7144a0f0c1bf8e591c7a1afc3e786ff0dfa1b8c28084530e25125e110828a88a7175440e42f585b623e40db82f5103e206c3ed81e108a604142f0831b1399114e0db82f5103e206c3ed88151016204c3b58539031207842278453147a28fc11089f31fbe444c05b86b503aa053c87c4453903e206c3aa87db0b0214e4506866707be0ee41b98f11139a261c07082211fbe3cb46d742f5903e206c3ed81e105ea0414791831b077237ec51642f5903e206c3ed80f7036e20544058539086a28f41ec867513e6279c37291131baa1ad417a8a1e889f0c6c45340f78a6203dc1ef44359bf6279a1abc6a305210cbe70f8d5c85b7))))) (q (q (q (ReplayFast.packedGroup 6 0x1442da46ff8336206213bcb6b186a09dc60e46fd9f0215da234c3e50fde37bc23446f58222045c5ad4115822a2e62237c58d08dd1b8e2138789043913363f384cd02011ace0bf853b1de5185630a86b28dc317142e5867e8dbf048c3ff46cf9356074a360cc951806139c64e46b399c22e442128cda8d0b1acc34286c08393063c0e446b38d662e6a360cbeb021632ca336c6470cda36aa359cbc302222f62348c00f1f411a1608b810917e519ee1e282a08cf32bdc58e82b7156919b63838aa086d70dac03346698b0a2c72333cba517ae139c5f045838b062e145e18115196507be092805303de43da29ac535196a329c13f8b848a6714cc62e8b8504ee32d22eac1ef22c1140e28185d517091986141843f006242b232fc5c50b8e356412842118422312a32ec00923ad152e15482a28167152c0594659825e3faa32acd7d109118ee05482c11f3914de29b8ba68c6f0de448045d58baa32ca315c12f18950066023801884cf2ee45e6826716c1187e2b08d74883f158c7a2430ba0860c2a02fc05f083e21aa30ac61519ba109c5c7461d894e267a30ac42108462e4a18ac31518c60c5c5fd4315862a0c8460845ed849e09342e280090469178650c893c816702cc5e145d5821e2faa2e9c08d041d16d60d981ad0a5516ce007800b0129163e6ae88e70eb5160e2c785828b630aa415042d79e660b5c4af45a39dd607ea2cfc90f06f2296a2c7c11902262f62281c503172204445b343bb87760a42047c031011d006600c806a8b131af450f4585818a2ad22c1cb61022e2e422a5c54316c204245b34543821a044c5cd45418232311a29fcb511676139c568453d9ab6465a29ac535172609e4666453584fa09ec5c545338a662ddc13e8c6e8a6709c41378b928a6333641b2c365189514161d28b16898710942614503823204345f943e98266312a120c797095900063018623104e20a43c887e1048200041f445019c92100a142c2852359024e026809289ef07bc63a44d58222417c170883920b9134e163813101b5133624886848997014c4db44c3803e17647768ff1080512ce0168131160512be30186230fda4662256c10d05c1024e095809288a71e446b4444f8bb2100a21bc64d054d107e44a806511010f7e05f80c311690f76326870c83bb161c509880710021dcc4308aeb03b90f6e0b98ee921c10f4e8ed8c4a877b0adc60f4091805a02421ddc02d1e5d0e2e50f898b053e0eec7eb90fb07150eee7ec8cb118b10e563e58231007606d21c5c6c1210d08ce119885904610e261018df686e717248e7434d830e2132194c5471bca3d9c8ef42ed98e20c54662418b819221340c3818b09810bae1958c8685bb02dc3cc42db8e5230c216ac09f13e904e66928138851b02dc348423b85d646f2117c009044628da105c6e7060e37aa0fac6bf02b22744425875f1e39071e2a3818d086e387437386ad06bd06de04f89e08243288c07dc72501eb027c50440b1813e22ba051c8f1013f02c407a82db103e0e2c40d87db07be0f5c04f819b03c208440ef80a3147903d607d809f0162066c1eb80f504220e2c4018dfc81f703d407d40f7994e0adc63240f581ea0b6c090881f10261dac2c080b10716027c1eb80f705aa37f41dc89c9032a25b439386c902a6198405180b10716066c04f83d7036e07040e581db053e02dc57d41b783ea07ec10a9021024a2bea0a9c6e90f3d048607b81cd013e0f5c105881f10361f6c058838b07be0b646fe83b905aa205470488131a36160416e80a3036e1c1c1d98f811702287c0ad8f2b06ba38c4159889112b60f942128fe113d903de05189c081eb0b6c11782db01ea24cc04f80b103360f5c108881f10361f6c409876b0b02028c1c581590a620acc0ea805d022602dc49680c310ee447449c40f593ce07342d3881f10361f6c40987b70ed620542c080a301620e2c1e98dfb02b214c450f83b905663f1c0ea805d0c3606dc3838b811f020edc1748329042e0a446c140f19d02151476b8152814702c416d80a31bae287c1c585411c8603c40db81f913f9028e051893e81e30f5c04f80b10336028c10880f103be24cc16d83d7013e02c40cd80a3042203c40ef8581036e0f4c0ac8609215e287c35a859701ee252a078c2db13ce207c40d87db10261dac2c080a3036e02c41c583d313b6056430490af0a62287c15981d50d6a165c08980f710f5028e0db81c70cea0b6c1b98ebd103e204c3b585810146065405885410716066c04f83d704764124709863b1d820ee40a780b7143e07d40fd8ee516623f7c10a80f101ea048211dc1b7038e028c74589fc838f06dc05180b10336027c1eb81c705b608be058820193fa18244f341c78cea065438383cb039a39bc6fb83b10766085418383051ad60a6c096812501ea3f7c00a8223045e174437491ed06c62d5c3524121807e005205ed0c913bd028e10080a30bda27ca051c09f038e27bc3878201016215041c586e5014606046e591c1077602f43e987d70f7e202c7048349069a04841768f02838f080404f89ef016215041c586e5014606048e083bb0fa61f5c3df880b1c120d340908f03047609ac30d805d07120a34058809f038e26ba146c22105190e26058809f038e29421b9c0b10d6a1b446818a1e840306dc16d89f3103e205470480b11ba614d410089fc83f3) (q (ReplayFast.packedGroup 6 0x30a40da8e91073201cc1748361067a1cbc12841f39a2222fa0ebc0a3126506de8a4887c8347028c49e41a18fb623244a383791fd90656051818f831e3e54464418f81461eda0b9c3e7085230fa0b0d14912490576100890281e3028c49b40b58b0215f2051c06101e9020e8a48a5280ff279c512873513e5018603081ff0de5018e004801102e5018604f80610106028c3b180630a7602d2031c5a900fe018410a8df70106028c04f80628147028c030c723031e05840ae80f10ec6205470488130ed601840ac8387119e26fc1e38763102a382429d8f9102b207344f8896b032a054c10583850272068431682251f5d018603089e4831f058403f889a82c303c4864808282bb05740308c5701e10576078807f00c20574069d0c90ec6204c6f7876b0a7616045188f971b2a1e5c2d58fb91c5e287c524814f139602dc35a8595182a13fc33b8f3714860f940698a4a82bb22b430488a081e31c8c078815d124a1cd4484415d81e205740e6807f1cde03844398925108a207c73686bf143e204440985570aa61bec4e884df1d1a3ef40a789190b2a402473289150346246a0aec8ef0e4603c47f388f6823b299450f40f982c22ac203fc0f900fe027c0c7811d0a761d8c05ac8151c1202d207cc07f00c2169c2c0809f023a1d8c40888131d1a346c0eb81cd1cde038407c81b702b207cc3838a7f1f3e0574857850915061ad476f8b8114f6113470d905714f107ce04f90c9140d075e03f811d013e018c0c7c07f00c206da08ec09f11e201fe030820311f2020c03f8cff02fa3e7a03fc763102a382429d8f910c1201fc4f4408380c2279a03fc76310261dac10187230712381c0e0807f0c1220bc4fd407f8406413407083c91c0a0e243b188131bde2044746853b00fe1c8c5298a31149645343cf87971c5e0d6405b8a1f029e1ad404184ff14860fe42528a4880ff131c08e8527031e01fa08ec0f91bea2fba078c06111d502d67c889ea80c718244fa406180c20d243b08e8b05c61d8c40a8e0900c607e41df8a1e80c3018c04f89f50ec201841a480630b520f341718675016a08541ae8ffb143e1b442db8be50e061c140fb8311054e214a05ac7610692018c03082e30cea1d8c409876b079a07142c082b3143e1b442cb85b7016a2f943828b2f044211ac0a781d7016e0b3c21b81fb02fa0ac4421406180c60b543b083490cea065403185a70b52027c1718763102a206c3aa840d042a0d7450f86d117ca07cc07088af01e229e460c84b700c2266c344811c86bb1d8c4098d1b0ed6071404f8d0302b610c41ae86b5016e0f9433e83cb142910363b082e3069219d40ca80630b4e160404f82b3143e16dc3828b2f044203c437f42b38ec6204c68d876b102a19d40e28581013e340c0ad843106ba1ad405b83e505a628e41108a151336118c7778467071a29e471882b309ae09f465d43cb9cce22ba05acfab07de02d208fcd5d023d0d2633981cd013e018c2d383cb05c61d8c40887bf22661c1c2068a1f09be165c2db866d0ea60ecc17483b914b606042cf8a8106910f2e1e58f148ce71d841718063013e1d8c4fa88130ed6027c4dd8581038a1f643b681db0da2165c05b8a010ce61c7c8b98bb28ec3018c89946ff93361d8453c440d8ec6205470483bf813e3cac4f542e380c6028a158c6ff077d018e391806314490a566a8920080c723e403187f513e60b8c031415f8fea27ca031c15f078e0a543f288f90b02437c40988150fde346c4058e091c9e287c8fe89f31d5a3c0c3b9861b00ba22240318dc10a8a2694158840d096a03041f28d0f13511dce781805d1d5a186c13442e382be1c3c7cc9127053a082c35a8a1f22be47da04ec5810e021d8c4098def0e2e1dac40887c90a761e5c0a787730d6a45340e2859d013e177419e82e9073a0ad404e8e69212a117c6ad85590f460b8c58d415f91f227f42ee815e8c03204c86f415f8ec6204c6f788110f9214ec30087971c5e46f40a786b50772057a2eec53b0b0207143808d951c4a1d8c3cb914d0d6a2044409814f017e02e419e87c91bde0ba438b85dd073918063b188131bde1dac40887c90a7616040e287010f2e45347178717029e1ad419e82e9073a0ad4445828d8a7216046ef87970c0207147dc87010e2e0a341ce47f58ec614ec3728dd30d6a1fae40a880b06f23ab430d8f708ab316342ac47378afe1cda367c0a70d9d115e22b8e3285af0aa416b44c384fa130a269c47d09a51b264ff865c883304bc20c408f8502023a0bcd08f0a3d001e00381a482e705e40b9430f86260c3a31fc013160115466ee863e84d709ac607446d8aa211b20fec1fd1b250af612b82bc81e3137c36480f0852b065414a8e6e83270f1c1108fa91b5e064a3f2cad3049a064e0c98f108fb7056c46447d78cee0344268841e8fab357427e47d381022b2a3e7d165114d1f163b288a68f7b253c4a487bd0dca188473047bd929e12ac4a9408389ae020a3dbc8c30f3f14bc3cf435984060d623cfc15b0f2d1e661048ec28f2f462473c4777985226323b9c57f12f51db63b68a1e8edf056c47a476d838a39ea3b4cabf0d4905ee0a7816f1e9205ec50f4767829e05bc5a78a1e8ecb163474390de8ebf452450f47379eb6437a0ced0df1bbe12dc03088150fd238240ce45598e0207142ac47159492246471f895080a3) (ReplayFast.packedGroup 6 0x39405185391bbe1cdc86f87970d6a194c4088813029e1f243b58fb9016e012c5da833f067a35741749039073a0ad41bd8718809716a429c879721be204c3b58fb90b3a20440a78ddf0d6a1c0439b80a30096119c22f84650ab22b8459f8b39041e135c75140bd818212d43f7858101a6038a04ec0a3126e026605e819b0132027401080e509ca028c07390df1fce4594434837081cf03940e185391fce1e5c0a78e57041229247de88a0817b026404e8fe702b9026607280bd0a8e027401080a301ce437c0788813102a1dac40589df0e6a3d240a78099016a228a04cc6bf0b5215ec52a86c518520262073c0e5017a151c01090df10261dac7a48a6f01ce053c1048e56817b027405e40f1945e1cd452b40e7816a22b204ec1c30042027407889fd01ce03e47de87ce81f3459453040e781ca05bc2a38209207215441f18d5d07722ed435a80e681a737bc3f7854f0e22034a078c09d038600840728ec3041228547de889c813b27f438081c3004203c472e809d11d2437c40888130f921dac6f7828c81e31c040e189190a7645346ef87630e6e1e5c35a88111026053c19e87c90ed637bc174839d0bba1b1a073ce2f1c4a203442d40d3829e11a427e404b814624e2010c04b13f6012c078802101ca165406981c30b02207c73687651022204c74d89cf0ed629c433b8c8903b5034e02580e713bd012e51280e70042039402580d3037903c60518937014624f4078804b01c903c6073802101ca16540518c151fce25040ce88c481cf289407380e50b2a217435a8ddf13f9039e512802101ce03c42d480a3020a083c07c83e281e3177447c40e7804203c405185dd1195008607389fb02a2039c01088930a7243b440a880b10261dac0b9817b13be454452c417b841245640724173841214e487688111a8203942a3816f141e2d1c7b4415181e2039e07280210a8e14e42c080e721da05cc40888131a821dac79888bf14d608246978e5681cf028c49e80e50042012e2a3853902e500864fe8a2503061d8c40a8e09102637bc3b588110f92350470a8609038a14e422e87011bbe45343cb87370d761adc010815102f645940bf8ef70d8e026c1ce82f30f661ed439887490e661f4463480e7008a012c02486870cae069c2e186ed0dde181a0bdc53903061e5c0a78ddf0d6a182422e80a302f60ba419e8944830723dc29c845d01ca1394380818521da45947f38ddf0f2e1cdc40986b70ed6060c7dc4185814614e422e8fe71bbe1e5c46286b5029e0cf4174817a8307008438088131bde1dac40887c9038a1b1c1b7839c82f707142c0881f10261dac0ed8def10221f2438087c10e6d02f605e890a82e738943f1879682c30aec65941559a761d8a072c7230171038e2c0883e8173287c05c8d39143e02e442281a28173279c041ca2501ca070c0418a1f0a5e13742c0859d0b5a204440a8d41101602e40c28ef31ee6038c35e8ef50dca3b2c37888090bb2107420540b981ca27cc50f852f0b0216b44098d1b02c202e417c83c5032a41bc0bd91f681cb028c49f40b9817227943af89df017328940418a1f02e627f429785810b5a204c3b582050386482c6f788111d1a1f246a084dd0b3a34443cb87011b2a3d847dc86b50d861ae40a781550c7202e419e82e9073a0a5c3cd879d0e5620742288183081203920b9c0a3127a028c3af893682c3058450f852f010633e447c88151c12204c3b588111a82070c0ad817f1dee3f74218416182e6287c04185a9014604141078d4d02c2160450f852f014616b44098d1b1c9e230a0b9ca1f0146063c49b4083943e2994041411d8b321522041c08302e6223a041c11d0e46287c0d28cf9102a202c40881730a5e13742ce8083036e082451681850dca3bcc40480e11bb214bc5298a430d7a3c4c77a41b78e4633e440a8e09036e3cac47541b791f628ac68140838e46287c0b98083078a2bcc52787f314a506960b9811d03ad05ce44e8083143e079c67c8815101620446a081c30e4614bc0d2820915fe05cc1f183b91db63da40be850b1c96261c5358a5d0d7a188437841a58e46287c67c88151c12204c68d8581036e23e40ad8e4f034a29aa0dbc3c5036d079e3918a1f014616040f388d30412287457f895712921af437281f3010e30a40a789a709da128c30d88e1027e10ac14741f38146252435e852f12563e2476541e7943e028c0f983c503cd07ce50f80a30b0206dc0f3c1610d7a340c46141b7943e14bc17c8df91a46382c46e85ad1026346c0ca89d920de47dc81e803b04a205d40c886168343083c6a641738412070c0b9419585f22aa44ec417398520f8c0a783b91a3a0b740f3416181460682041c083143e03c4449872313f633e440a880b102235040e1852f02c208241f183b91f0a079452c850b0b261af43f98a6d0de2053c310877682c333e44098d1b1c9e242a07cc3b91d3e23ba041c72302c2287c07c808282c31c8c0b08195143e05cc0f986bd117d05ce0e28a1f11a608241f183b919f2204440988151a82346c3f481e503ce05f4284850b01c2392c8a48a8b036e134454983fd02e506de67c88150fd2202c297813d027e02dc02e80871a3a26cc310842d0de105863918a1f02c21e7c51241958e46287c0518195036e028c10483e307aa028c49e8209031a0f8c1dc81c5143e160438087670d7a))) (q (q (ReplayFast.packedGroup 6 0x131207fc139024103ce00984c701e603fa09cc0030e46008409c8aff032e279440f88151c121c8c051815f0706028c492895702b2314a0cbc0030e46008409c8aff02aa028c0d141398e46065c0d28925027227920d2c1970e460554051893301462de40d34197800608241f1830f13cd064e5c191bc832347f40014185a02e40640c8835e830718dc51441818b2a477a0afc20122ce24a209cc3851fea065a080c3db09fd03e62a3872d1d6642fc8ef40e780c2248a001c7230005027607288bc8007000c5124085863a0c2419140038e4a000a03fc7cd0db20e6c6c58d2705323182001c1f900fe02740018085078e383c14c8d23048a39bc080824705f2449410591271f62073411081850272438c2fb8d0519d5021603f809d000601847e4819300ba0c6c7ae81cd044227bc04288f5027206041bc8f030d6a189c3ae8aa705161efc7b740859b7223d2001c07f013a000c1e28d4d05f2348c707820f148e091414c8f16800701fc04e8003041e0f8c1dc8a2300ca14e440f80e7040a230a001c09d00fe02140018a22817b104c68640038442000c07280e309be151c0b78339073e0e841d182cb0592194c6cc8539103e204c43f80bd12a1021603f809d07c603e404e807f0172287c110831b102e053c0d78ac70c36021207cc3e30006137c2a3815f0da61b2c0c18ac7092e01e40d69010810b163435e8fc909d901fe0e281a5013a01fc6a6820f02420f140728237099e02140b680f90e121b9c6b690c281f314e44a2818d02a61994042814f1a3a02dc1fb80f8810b151c2678dc3038e414c0428561218508de2a3858d103e39b435f88130aae1dac6f789d103b61c4c0a780b70ca644ac0e382d30b2a394c1cd87d480ff01fc090422b867e052419d42058dca20547c787ea813b02744b641f383fe018446c41e7899231ca04ec725013904e61e38d2502720c047ff409d813a06960308120831f059417d8f8a813b04840c7893f144a00841e280e5013a079c0d281c3103e205440588130ed614e42c0889d13ce1afc41e8cc103b5079e01083c501ca027465381a58706279a0c7c1f91446079c10783e101ca207c29c8815101606944f9854709be3abc0c7861b15aa2aac87841a587c206941bb838303e624d20d2c81f102a202c29c80e50a8e137c58c90f1031e24d40d2807e831f3abc765861b0d6a063c12d4099878a05ec04e82f90132276450f41e783ce35340e241e78e4a079c4b64201814623040aa88da83cf079c10082050042241c1c68c3c840b0ddc61e4201a3f2079c1f183b9040229a451280e781ce2522100c6e506ee288c6178539103e205440586f711fa09945b641e78e4a079c0fcc021144507de010891e83cf35347ae8725127e0f8c1dc830f03ce29a40f9c1a51459079e0e18edb1a82204440f8a22831f057c0c741d7817226c20e2c021024106f60108968836f028c090419d84ee06745b4827d1841069e46589491fde25120d2c0751449068e46581f51289065601783da831f151c0ca818e833b09dc138826f16e1065e05181970a76028c2c085ad102a202c0cb81591a8e3fb42858c55128d065e0cb88c8832b1cb482390bf09f200341868e52831f151c39691df09fa394c0b6823719d9061634e89c70cc9060e34b869d0c4e174409c8d2505363b220aac0e3038623e40aa89e682f70c1c83741698ed6180207cc2cf05a60a6414d82230ba2215c0a940e383860394032816f00ea038c614889d0eca2702071c0e500ca151c0b7807501a61ad4010817301f214e486f8815101605a4071417382de151c17c8fb11b860ce4471829d20c5038e0e187c5139901d603280e502de00842a384df000603e4060807521f2088489286cb02e60ee41cf82c9059619dc4688fa91fd612a4313828b202205f4071417381ca05bc87c86b50442000c2a384df07c614e486f8815101627cc37286f10c36125c56390a9035a185a03ac0e5004203040e18173077201d20b9c0e500420194060815f0d6a14e486f8815101627cc0b4cecb12d9057e50e816f0a8e217419f833d0ac208ac07881eb218503e6072820918720f8c0be83b901c71dd47b440d3867e038c19e4075a1be20446a08edb13e5019647c80d300ca16a405181c30efe0ee42c0900310261dac35980e107c6083c4e080f902d2017403a40f9871a057c4b64075994e076c15b82ad057602dc6328c8d199e3e9483440658386028c2d48065041e05cc1f1406581a6070c010877f168e1604032805d025e05a407c838d029e25b43e98221224a01d416482ff236501960018183030a428c0a7817b0b02400c40a8e09101603944b6806509be27cc50887730a8a43c20c2c53b071a067c4b68d1d158e02dc34e90e2830716040b480f9029e0e344b6817b84422b1c89289850d3a189c180844a82e70ee43bf41698a7605fc39c900282bb3e046a484a082a3016c00a40f98a7605fc711900281e30cc419784fc81cf070c3bf88f881c70cc48e240d38042437c40980e5078a0be41ad8e0f01820a746af865f046a3a54567833881830f1404ece0f05360a6417c840701320ce419d817102d21b4c6b740999c1e0a64705822b045a215c5b9404b878a0be44288e0f1f6213442aa804b053a3544836404b890a42142434021944a008404e809901463f9c4994021813a1c040e280990042) (ReplayFast.packedGroup 6 0x2702003c15703b602ec00340638412000c614808700c604047d490b119dd018e007806282030a3c897828881ff2ecc16789c081e70b1470040dba3b6312c1a08c2a816b0b4481b89c0813311543228484812f128424d84c722c102061578c99193a01fe3778c8c80eb10cc21d852a80d3027c4af4061965a40ec4d0839f1b65012e8c78d98801b1c8c010872300c20034554804b001b01a40068389016a279447b876302b2204c3b58f49127901861e2800300ea3ec402580810171012e1e282f911ba3ec47058e0f000600344df806906720cec0a786b51066287c02581710da6018203ac00d016a000c03a8099001a02d403a8003137e279404b807e816b2bfc034c06900063e642d481a1000601a40b980e480d3028c2d480690341025e1c088f680eb028c4bc892922ce236a034c00d0006458c39183c5031a47ac07285470336028c006800300ea0f8c04b8de501fe03048558181202a216427e80db07be45b40a781af214a45843f88bd716c22f740348b9a80eb000c072854704660f1400680750ab615842b18595202a0764217869d22ee19fc4b5865f057901d61e2800d01ca35340018547046606340e38075035e065c34e853312d501d62a38074801b1c3c00680b88103064414a90d680ff329c07c8c650d3a09c4666406180c21c2c694867f07f501862868aa10c8e10ba006c00d0e1e000c0108df905f23ec4030829d0321018619d83390d6a053c366400d8e1e0084040800d00c2000c03f920902bd01fe0068061078a000c03f815e81030034030800312b2020404cc7cb1c5a14d2040c00d078a02041f180030412256405a8c65194e09c41378259199a2e2c63e869d0c1e39040978b5d19920262040c003001a0f142d483e3041e01fe0c691eb0a8e1c3c03f901b029e05a409c400d801a1c3c010400d80c2003202fc0af1f0234a42bb400d8006017c0ca85a91a9a083c1e2870f001a02040d18de50182158407940ff9bca203c316848f19de0692040cde509a216545ae848512ba00dc2b88100801b000c6f283c5218a002c00687b1075a405407f405f832a16a46a6820f00be43941e2857f0e1e000c040903b085e316405b812f01523e0414882a31a5218b431890d302aa3884793832309fa14b473c88130ed621040d3415589be1654067909e81034394387869d05160a4412380811b1605548bb867f030a068e2968e791026210438a415589be165433786630abe34940aa419580be0f143878003031a151c8b491eb1a9a06541948de52156156c2b0859509fa07640d78cf1202a3684059888f0d7e19c45f041959a9a0f1402f818d23d61c3c04bc18d02a6151c8b48003032a10bc06d81a3012d06562a3869d203e0a442af808d035e474c27e417b85762eba07cc757194d017e02f80031a9a082407c8de504661f2c11890291c5a14b401b8e7916ba204c420853512ea432446a40f980be353410483c50afe1c3c00180f902f610bc62c80b7175a308c710812f0152005401c8195034a14b42a2848f1cf2183c4098af50ed6210419181a783b6070c4a141a589f213f42b185eb214d06563878535069505ee38786e10d3a05ec2998b07057906162f985f122b615840ca84fc82f71c3c1a540f98e1e165407c842f18b20fd4067885723d605ec3dc90d707560ea47c084b882f734a41ed40f98b2a137c2bf870f0ca6198c07c85110a2e14b486b848f23d639e4182855f1026092c6f784c10e2e3f6437d8aa081f305ec2ca901f0abe1ba40c2405f8b52068402f8d4d078a06348f580030a8e08cc06d870f085e3f6434e901f0c8e19fc2f984fd035e14cc3d880af0166222202fc3c50e1e16a402f820f031a47ac0d18595078a06348f580f90006025e1958097032f10bc6da8c58812f151c0c684df0abe407c37485a503020d8c6b984811659017e2ca83c50e1e000c0cb805f0a2e14a4119818521a605ec3dc901f0e963c64151890c80bf1c3c0cb83c5000647ac02f90091c361d2c80f8f1903cd017e3878197012e017c5b741978b2a0f1426f8003031a151c1ca90a123d6065c0d1c2eb203e386a0cbc3c5031a47ac7a781b9000621e485691a10a421ba41ad8f190abe24341d583a90df903c619980f083270da462c41919aa2480a0becb89162e31ea07fc39b01fd057e8f788130ed626d409c815911bd055618391eb076e148c55041399e923a24736892e81ff408c8ff40f39ca60e6c27e885907b503066f28b08816b0e0c86d40999262271471f88e480ff274c05a888c80eb05b48964003a3e2000c03a8203226a06440c94075a3e61c8c010857f00fe1c94001807515fe0be40608a1f0c1a33e44098d1b144e026203ac0750e46055449f407580fe000c1048a1d00ea088404382911b5e2a7203ac0030e4601fc1048ff70afe02e403a85a11256391c07987bc80ff048439180ff13ca1c8c07f807f0146055449940ff8e46008403f80ff0e46064449e872322ce23da07fc19100fe1c8c0aa81f5119501fe391802100061c8c07f8209010e0f8c1dc8f5d00fe078c7fb80b90a8e3cec0be8945148614dc524407f8e460084001872301fe08241f183b91eba01fc05c85471e7605f449e81c31226079203fc0030e4603fc1048aff045e0c6c7ae8257027202e42a38c5b146606fc03f86bf06d904e600180ff04120f8c1dc8c29029e)) (q (ReplayFast.packedGroup 6 0x4440858b5e820f043c0834115973a046408a43818962129c4a6437b8962129c488410998662ec40848be886ef19142f981b886e7135c8a143719a2e0e1a083c77d173a041c5e242a38bde0a8c07f436f8b96115478f436d89a20c7c0a041bf8bea071c0df4369995e2f541568c9286c71a4c30c43618bb210842ff8e5085531764212826a83430aa40d040d5855203520c6c2a903190d7e154837286bb0aa481a405f8552017a1adc2a90b1506461548190812f0aa404b417d855205f2060c2a90181065e154819686b345544e040cb8196270214ac2a905290576154815c8007000c4e0411f823e27021a6c2a90dc10d2e1548f2486931f5c4e04091855202420d4c2a903510d06154865e865f0aa45d4432b85521972194c2a90cf50c7e154906286370aa4578430f85521b3a186c2a908ad0c261548cee860f0aa478c43058552141217dc2a912ed0bd615487b085e30aa45ff42ef85523be2175c2a90f950ba61548bac85c714944e042dd8552308a16ac2a9152d0b4e154903285a30aa44ae42cf85523e72165c2a915410b2615483f0858f0aa44d542c5855218fa152c2a905490b0e1548b1685830aa41f942bd855220d215bc2a921cd0ad6154896085670aa48b542b19f562702155c2a91bc90a9e1548c2485470aa47bd42a1855245ca14fc2a91f010a6e20289c085330aa424a429785523f52146c2a91f890a2615490c484ef0aa487d424d855236aa06cc2a901b1092e84489c0848f0aa4577424585522c5211fc2a91e1108e61548d48846f0aa47aa4235855240a2119c2a9204108c61548fd6845f0aa474a422d85523882112c2a91b09088e1548da084430aa46dd420b855236b2104c2a91b7908161548d5084030aa46af41fd8552352a0fbc2a91acd07d61548d2883cf0b1c4e041e5844627020f1c2a90471077616089c083b70b0c4e041d9844227020e3c2a904690716154823083870aa414f41bf8cee27020dcc2a90cfd037615480dc836b0b4c4e041ad844a27020d3c22d1381069616489c0818f031c4e040cd819a2702068c0d11381068e1e28e0e834315bc2b48575014e40cc0d481b481ab197406a8d8b01520eca0cacb11163a0aac57b418f8df21b04157918719bd063690180c08317260446a418991b20de44c1416986860bbc3e3838e810305a4843808102ff333c3778ce482db2c7c37c8667055a300c2738c9482d3421c0b3c2f5194d04de051888681cf1e4429e40e38df2199c15d8c1719be139c67440d38006020c4e040b98f12087a041cc4b183e0ae4618406580e6001e512872514461c94031800701ce0034465890900ca1cd448140078b3a003400380b90ec6028c40888151292202c70483791b82253c59482f0800f00342bf8003138205fc8018811102620543df876b10163824071802121921acc0e18f490722001c51640738e4a018c48c8a91152643240518a4901c62542031c06300e31c8c0e24063800627041048073010e30a40a787230e4a0f8c1e2806300e2287c09b80d30106077405b80c3223a2a4209bc72301a601cc10483e3078a018c038872501062882069c31301a6018c03940d380e608241f18313010e30a400189c124120f141c5407382d21c8c39281d7026e08240c58209026e447403984d1027a0cac00189c101a62eac057834d1f3504de09b87230e4a05a40eb4137826e059c069c5470412000c1ca88d302de034c369823482cf082400189c107a22ccc0c68dbb047d04de1048003166a151c392872302d204dc11f81b91ed6062427e8167136225ac071892682cf000c1b9901e826f000c391837302de048467681368243003409041378a8e05bc0b38d7b000605b439186e1041228cc392816903ee362c09b83b51a4e15848ad413781e604da0c6c00313820f4406e8b32826f08240018195218a33c41ca813701fd06165ac86a482d306840c687250e46095c10480030346063c0c283e311a61e640b4859b046a17bc1e785c50bea43d407f8c2301ba094405380ab15fa12e42bb8ddd0a362c2a0d1caff0341063e26881a10e46095c1048003030a0f8c469879902d208d42f783cf0b8a171c2e485f501fe063c35284c10d921a3a0d0c2570412000c0c283e311a605a411a85ef0b8a171c2fa81a104ae0f5415085ed03fa03fc134868f20f10686104818507c6095c0b48a1d0006234c11a85ef0bda09a472385f50b8e17142fc8d51176a1c943918a1f034202dc09886a50d1e116c28985270372053c189808303ba28820d0ca1f15fa0c4c3918003138203fc6028b5d1f02166c1d28b5101061af41bb8a6682b3000c0ac418584ae082400183950309064e0018193138106161f181698412000c4e0819502d20f1458b80bb17f21a7463d827504f631720b4c209032a061410481950006068405d80a90546172c0d186a302d1068e00182a30c9e192c104813f0d4a40847a38f5d097e347c08141a18d3a1a847a6825a832b000c4e08fd9085e191c3509152830b02240398723000604c40c28013032a02ec151864b218d065634e824d04b506160398e47098202a405d869d0dc2094c12d41738006419a0b8c117154504e6587813902ad05a6127825a82bf165480f84fe82b32eac4e04139864a0c7c09c4157964e2e8209bcda1026d05560018b1682732f1c64f41018cea270205dc2cb18b2) (ReplayFast.packedGroup 6 0x1da0d3c4df0a32143c44c81a708862d0475a81111585069e26f889903fa03cc0d383b505b2003450141a7962207c428c850f03ce069c5a48c7903862b0c75a844683fb03cc5bd407780ee092a0f9c66903e3138426f81f10bf21b6a0f8c77909be14fc50f41c38d32189483f417382722c420abcabb15661bbc55c4139956a0ab458e40f3899215ac28c855d0a1e121424384430882091c0f34085849a000a025c3251749005e09c8b0f02ae005c1568ca5062e32b200bc13903862f4a006c0850ca6012c0b980170e46000c1af81a50bea06e432180f307c2000c1ef81a50e4a0b34006853903e63d8c45440178d26005a0e1c13917420c5c5e540178d3a07c40e18251001a000c0258173002e2f345ed8bbd04b60da4391872506be093c4f38aa90dde2c7c0fe8bc9072627e2127c3130dae093a128c08507c2094212dc3e1010909460018173009607c40e18bcd06d21c8c34e835f0372190c0f98251177a2f241a1839314b109460018bdb0e462f341cd824f8dde2c7a0f9c003075a4054635839b06623a9c50f8f3502d9005e0f8800303861c8c0e3834d063e0f34042804b001209445ef8bb9179a099c00b8bc3174a2d84424819f008e1e4c46681f30e82018c3bd854300cd07c62fa81c382e6012c0d241738c8e012c0b985f50bd217c40dec003185a2e2437780f781ee2f32042c04b000602143238723037217d4055c2b7000502161f183b90d42000c04285f50156012c8e88141063e066612b8171989a0b6c6238c2b02e22eba0acc003059a03ce0618072810b021400140ab8c82012c00181590bea1c8c0dc409582da287a042cbab0097000c025802d01ba02ac8e68131025e0b243918693093a021459b91f1011601cc62384a70962282a042c003239a012c097802d065e0f8c34e872306be0d3406e813100c60ba416e802107920f1c6fa91b72152021428b8527012a42f480f906d0881012e025872300060d3459b872505ba1a741478255001a288a025c0030e460d341af80f3239a012c3fe802081e7191c07985d1006a17c40c5404b80061c8c8e682e91342065401086a1040623841f1813f04420f1c0f8818b20ea093a010c00301760694025871d037a00841a687cd08ba120c24081a300ca06620d1c16f177506660de802101761a840d2804b0e3a000c1a6847520aa12043e6869d18121c940ca89a10386068c1078198833b09fc5ba419980060cac163819904ba3b3c0ce825a84bb0a2c1dd85450c2d096e59289b11d9e11144d188850956220a0e1c1a5069a17342e5819513421c341878d98837b02ec02585f10e3a000c0ca81a513421b6436a81c30d56120c00382d3142d008600180bb00961c740ca81a5134206f4127825b000e1c9451180bb00961c7400189a1034a06540de824f04b617c40dc80730c8a13cc0318539001a000c05d857900961c742d68813102a00844209015124a29ac1dc87c284b7000c8e686cb0abd093e2f8901f1eae36641af41bd800602ec392804b032a06944d085630aea06f4169824f09022eec12d820f01b5096e2f88663077a0ce2127c1a5239a000a0dec00301761a84604869d009617c4349871d034a26840de81b921a601cc12784b1094e029c2ba85730ac6000c06e82dd05f6003401680410a260a4424c825304ba267a127c0bb00961c7400185f10372434c0d280a70d3a1c9406e82dd05d200b40e982910346094c12e89b0837b02ec025871d000d053e19f89e6809702ec02581a500064734331866f0902120c34e8c7b0e461c940ca89a117f206f419f833b029e0b4c1c18d2507460f8c10781af035606c40c082910c16287c21a89b0837b47344f383dd064606044c5830683170cfc1ea404b87ce0cfc1f3872500c6000c0ca81a5134202ec0c5833b0e461a74025834d06be06f4821834f001a0a2c12d89b0837b0ee41e290a9049e2aba025c0c90cc6012c1d183a11b31062e1f181a5006a0f9c3928063000606544d080bb026604bc0928c0917f208ac34987230d3a127c14883f1069a0b7406e8251014e09740de8003202a068c1bb818903161114258861c87e31c8c003404b8706012a1f3c9e700c606941eec313063a365c19143db8aca24ea1eac32313cd0f4619d89e6828f138c0a387ac82a3147428c84e302a1016e289851700b50f3e6728b9504fe333a1e6c5f50076071a042c003010a279c82185cf06be16c405d41c386be42f206fc29f0542037c0e143cb8c8e0efa184c3090b9233b21b7c2f5001645b21adc0a90a950aa62e3836e83e7081c0f94085862602120c8c01f055103060c880c0852b0a541ad430d861a000a0f2c6b103c90ca61948002877f152c00143bd8d5a17421dbc265095d0b1627182c4836b10bc0da41a59fb206920a9c6930d3a157c790852702a50ed658883b3963a0abc5a4439d840a06fc244438b806e00c42c141e983d2209a15cc33104ed08360db820c846b1cb41ae8235091107961d583dc82172bdc5a482b916390426084810b172e045c5f3410b8222467a083c10717220e2c0858b64822b07940da4107820e04521cccb95170a0ae45bb42b798620ef45d741db856e076a1cac0af051a08ca1b0c01f06c10e3e023878d10910e2e1c5877d17210e3614f857687171df437a4389847e04f21c3c6a1056604f21c1c6b10e19043e0d782148217)))) (q (q (ReplayFast.packedGroup 6 0xd4c2af8ab702e60a3c30c80750a26387c7a14029800601840698205012a003401482fd02a500a6030809507c6000c0698205001a11dc23f845d0d3a1c9434986630296003c009802907063d6418885cd0d5e021455b81c3039602b47d68255051e0144032820e8053018404a80d30d3a1c94349814b0006003419880990602157c0148007001900a6006866308fe11dc1f1800308e600a458f807f02ce0ab45e686ef17b501fe03f8c9880530744001820503ca12e470f875b0052103c15385d30891052e006866307c6000c102803f02960c0417f855f002a105c1248619051e14a403c9007009a3c44107414b801a11dc001838303b63d6455b87ad0296074c0f682030271034e04a80610662000c006809901a6287c0b6814f05e9055607288ba829f000c50f816d0d420034057845d00ca04e6342889c826f0c4400981da81a716549004095801a018400180990512476413b82ab012a02ae1b78002813308c435683330e3a44c4155815e80c3000c0558061034a06d433c8b2d0c8e1c7400685f1077a1cbc0f285950595018605586ad00060264069871d07c601848428021078e46dc09c82c481a7034c04cc0ab0132003400182dd239a04bc39181370732000c0f8896c826f0a443168d351aca064c14e8fa8813302ac3568003013202ec81d810b015204dc1d583a90a96029e22a80a6826f02640aa80ba814f171c2bb82a90b2a1b5204cc0ab00061c74241848108fa053c6d989a1032a029c6cc809921a9029e6d980210406000c5fc80a703da06a434e82070406000c0be8291033a140c09b414f8006053c0fe81cd0041053e2408483015617c438e83e1000645dc1de869d0e4a1cbc3e6823d0346147c19a82f9029e402427c802117f231ec28b8203012209740ce80a30311053e6d983ab1b3102ae0c5800d000602ac26f8595029e0f840c185a7040606840d28481219600d41698e17046e15d477e41a1829e060c1f0818b001a02ac2ca800303fa068470b851704b5060e055818b0042060c0d0c00303fa00342ca84df090211cc5968577075602120c1c0210006093c055818b001a165470b85110006008432384df0595053e0c5800d0156165426f80030de60084323814f1c2e14441f18243073e1ac4152414f89020ada055c1a10e4a062c001814f01560f8c1ee908500422fe41e4825103060c0c8ab833e815702ac0a7c1a10e4a062c006814f210a099c19f8aad007a06f2133c00301ee05dc1918121030703940c1425b856607ea0a7c1a1000600840d2820307ba0b1c8ab814e84a30f1c1e4830a84870f8c1cf8329061506860c5800d0342120c23f81bda2ba06f20d0c00303420694121824f87560a82121c18b034206943238003165a19e416541a183164214006847d0902068400189a10042065404c8f5d1b321c6c1c141a180c6000c2b181fd004206940ff81a083fb15d42b4856f0ac60ea415241f3864e31c20c5c0bb03260ea41d581b50152000c085903b031600d4183822100c62ab42ca838c83e303e413c827283031d2c0c0898a83cf0e2435241c38f5a0dda0dfc08705d5069e023878d048503a639180648137026c074416b8146281208ac0370bde078a066c0cd0229055e05780a50169054604f89968273190c3864127994e0c646504101806e0d2a065c0770672279a062c0a3132d01f653b84b714e901ee81f8f8a80ef0c548844029805200fc26f8f3500fa06fc01484df00f6414403e820500ee077400185fb163a2a94062860f02010316582826300d101ee014807d040a01dc26f8f3509c6032c0688479000611747948eb5009e01ec106856f0ada15ac2ae8ae915ae2af456c8aed15be098426a4077805201f410284df00ed01f609c8029007e137c79a856b09c615740938151018a18c4147843900fa122c054801482a3049c09c802909be3cd40a88631051d05462b584e30aba10e403e80cb0915049e09c802909be3cd42b5855d13320d6401485190a36031409383630c2504e626f80291e6a1464287828305023e1a093c029040a0314314861282031a5c83f40c589be2c441da8999027101de79a856b0aba0d62014cb1d165600a413d827904c22d14582860f0f762a92014c10103e201dc0ec800300520cdc26f809f018904062b681f1005201dc19b855d02021c7a062c99516a101de03b8029018a0f34079c0f31569031628d850f03e200a419b80c50a321104223807702722c44140815701e607cc30940f3906e2c72062c029007617bc31881c680ef00a401d80f30a32143c06283b5225202a403b81270262054422382830489031601483cd03e20cc419b84e116762d4458e8b230bc61a9c06282471de218bc1418aa5169a18d4582816b1091031628c850f088e134c2204029963a07c40d38333083603140e18b1103fa3ad40f3824f087e2b4459d8ac316922d0401485df18f211847b6879a849f079c75a83b3168a2cac5618b4904f631e46ad87a30497027c16f41e79d6a079c59b824705022b4459d8b4516462b0c5828029028a02841f685fc83fb16140f841c3838607c20f9c6950c3103160f880c5038707f433440c583e2069c28785190886111c062869f076903160628ab50bf2079c0e141a796a22c7459d81f308362b4429f8c5f0fbe356c0d3807702662b8a03bc4e30a32143c2218441048e) (q (ReplayFast.packedGroup 6 0x17c638829b013a2e5400e80b7017e01b40cd8cb7017609bc0a58697019e03460928c4a819f339c5fb80450926019c39d87e70d0d032604f8992817f017c0da40b780be06d400381e100be31c404e8b95003a0a6c2688ce3020a2d2465b80bb016e09bc0928bf7008a052c34b8ce70926029c3a7874d0b761cfc3d1806705ca0df407c40b78536134407d80bb027e08cc14f8e6a813b017c042c62b0369017e07d81b700be027465b808500d9017e0db80fb08ba041405b8b9500be081466f8b5d048a01b4672819b079e369a02fc0b7172a06dc2688ce301f611740828257196e017c003806d0336021405f8cdf0846369c0378ce50e761a5c141879119ce212464140bf89a2033c06480d1017e1d6a068c5070c623b646aa8fe302ca104205fc0fb09f61c9a02fc0b709a22d245a580ff16ba107c0698fa5007e1a9428391a90b2a017a05bc1b701f602dc043806c816f00c4268862b073902760db84d101f60344158834903b2187c04e80b719ca41442ca85b700da0fd442e839b02de053472340b7836e027465b80d101fe0ac426880fb020a186c35280b717ee378c69b8c82816f0134057810300da0dd42c7409d996e03445ee84d119c604145ca8fa5013a3394352842720ee2674641409d813a1a5c8d68ce71906114c424409d84c609f464191ad19c902160cd84d119c604144f3808505c6095c0438b9501223394213806f0e821ea404f82e68123095c34b828319ce333c6418d7f008e0d9c6b840858336134422e8105055606fc11a8cdf16ba2e5412b8da701b501b61088007800e22740368b95000e020c65b8725000602fc5ee91cd059200b45fb81970222338c23d84bd099211e404881ff03660f6c0c680e480db001c65b800300da02fc08c810d17ba338c5fb91cd097a0af2036c89d000f001c0418cb7199e085c0368293010a000c5ee80c301d10216082800307ae02dc092812f057e2fdc5ca87a1008a09e43b882e503aa1e9c00d819f23c901b60828083199e32dc00183d7193603fc0928133025e2fdc6718b950142011413c82e50f4e1e8c39f874d01d6124c673869719ca109c0368051810208c460b40078e46000c03080bb036a032c0548035000e037201ec09d19d100a62c3837109d500862f882310042069459686790c8e1c740dc808502a203dc1868029074a0f8c39786d50d421a7434980891a4a16fc3548397007a051c25d841102ea01446aa402980421c7404280f70052020c1f08e5281ef08c4010824d03490226350830d090d02161188021034a191c2f8871d037219e459686a1010a106c1cb85af02a61a8434e808508360e5c0448614810b08c401081a50c8e1c7435085f1037219e45968085072e16bc07b815389e60b2a07bc085004208c434e8b8901ee0224148819d027b027c4c74089846200840d286a102a60acc17a813d035e40fa042c1510112054c01082310d3a2e2407b819d010905461188021034a191c38e86a10be206e433c8b2d09ea13cc2d782ca810b08c4010869d01f6022404281530522028c0a841538462008407d810f056d02261188021034a191c0a98089207e152a0a9c23100420694323871d0be206e41598fa4810b084c15b40218e3a08c484289a1032a059c0af80fb0f9a0cd40a9872721aa021401041538e3a17c40b381b9090608c40a941678e3a17c42e786430cc60b5427986d482bf1c742f881b9090608c4842819513421744355815385a6054c11d802082a71c7407d8726822b05d47c540db822a0aac66e8fd319ca00dc0e28257196a054c670815f01b604940978bf50c2a2e4c00f832d20b63bb20afcfd3022a339465a82af0c7632620a9c1151fa6339465a82af193218ec08a81331891036e01b81e30b8e0d6c06d414f863a0f420a5c2090d4904de24c849f082a3e6a08ec02d1d39042600e86e281bf14547a840d988f200e406c401380260a7c06f81f5039e15da077c1971da206d2076c0030796038a069c23f11ad02b604f816a814f03b400280ee813b32e415d8be0813303fc05d8037052e0a8c0404095817603fc18d82450bf20202042c3c70759020e0428095210a021404a80a90006020c5bd82cf08ba026411883bf0b96173c326811d00c902660018085012a02a4041803707c60efc2e381e301320cf41cf82c28133000c0428083012a02a41f183bf0c9e19342e78ae716f62b8c053856306090256042800307a6003403a848108fa11746188c07183e311c61d8c45166e095c61e809516de0a1c1408c49184e17642108603068a07a4311409584ae311c2a0801f084602546138047068a437403540958846007c12b8283189217641b083af189a124469940858006306c0018ae315ce0254042800d061a026439286a1015a16541e580af02120272056c3a507c50266001824d010902560018085070e000c15b80850bea00341b68003010a0f8c1dc82570d421a4c0b84085989605ec618407f809a0a3a03ac06100ea000c00680990572120c865872501ca288a03ac723005300a41f0800300c2034c1028257001a11fc04a869300ea138418086b100fe2b9c152407f87c20ee4006847702e101d60018061001a026404a833101a600fc10280290d3a1a4c03a847700fe0f841dc800300c20664102407f873e04da03ac00d0cc611dc239847f00060bf4194834f06a2) (ReplayFast.packedGroup 6 0xac00c401b97ee32dc00a8b95036a02ec002801f003500b6002819f060e305a015ccb717ee00545ca81b5000a02ec00fc0d919be130c3518ce48037128c002800318963d2c10a4019843a208467282f719bd005665b81b518e2006c00a8043009e320c12c8b3d0f1e1e0c00c882119be312c17b84790872464c20c8ce519d2305c0f99040803300b400c4015803606d401680bb015232dc6388005002a1a8c672827101ae337c16388210f061e94125401b97ee32dc6718681036a02ec00d8fad000a225a00dc0a9010d0066002819680230014058400f872e305a002c00f0022001400c8abf0309003e0078cdf00362e543518ce50d3632dc67384c317ee04b46254011801e337c00d8b95000a014c5fb80110d46339434d80db196d004600d800500a632dc6718bf700b2003c5ca80190022000c00f869719ce209424980250191007e5ca8cdf19c6108c672844504fa04f2008c01b000a014c09d805f05b9003e00880050032003c0158184801f006c5ca801119ca32dc13e801f000a017c082804300a6016402b8bf7008e135c6ae8c71017600740368f270b8e003c2a54047972a339465b827d1696338c0238c710176052c08440479aba3cd406f8d8e80570fa400f4011800a006455f86a3003e00e465b869719ce338c00d8b95000a00640088053093e2fdc2498965004b09e4667401f8036001400c8025003e33948d6813a804b017c26b8d5d0369007e30d80050032007c5fb90770d49007e7c6801b803604d4625401b8036001402780190ed1006e002804f00322d62002cc8300362e54315805f1906006c5ca800519be39d46728cb704ca180c00c8105036a081482f806e800b320c0028ce500362e5400c805f196e099400f8bf7024604a40958bdd01fe079c67184630006027c4c8401f84ca1764301801b172a041402485fd161a1e4c3ca83d70ea21fb4311842119c604c409a8bdd03be026a002cc8300362e5402f8105000a31c465b80bb036a09641978b53104100163518c8300362e540828cb7000a18ac5ee4005848e338c23180250d2e339c0028261199d00163a382e1000a44dc3d3401b8036098c65b401b8032017c082801b0056106c00f8cdf1aba011c672842719c60fa40da404780be35748f181b4803f04140c8842319ca1a8c671401b808e007c00e801b19be31c460b872d040a0cc46678cc5196e0d146b8402b808e0064082806b0e861fb40158ce50322097c13581a719be31c42eb803f19d226f48c0402b820a32dc1c780be8033017c0828257196e006463881b500a2339431686310d463c9c6718cdf0bce00ac0428b950846312c0928bf7008a3bb405c873d0fc20fac2728313199e2f047c982ec810b00640424051803206d4315861b00a22fdc00c81b5017602a465b805f172a022c0a5820909ae339c2618cdf1e4e171c2a5408b80a22fdc00c8c71003a32dc12b806d84823b72028c01901a206d200cc0190122339200cc08b172a01b402880ff17ba32dc12b805f020a18c41418d5d1906337c3518ce30276108c11f801919ce3ddc39d409181162e54036805101fe32dc02f861b051e02445fb813b09ae357406980e8812308fc1128233015e1a946fb84c720e1022e036805101fe32dc0828281050e320c672809f161a2fdc11f812b0d4901b60288bdd196e01b45ca8281050e320c672861100df2fdc0948c4a80db07644f381ad019a32dc12b805f020a01b417387a70e7e333c037809119c901be045838500dd01b666781d919a1014602881d900da279c1bf8cce80a301443158b9480a301440678cde80a3027c063805f020a357420d84d70d4a027465b8257041202dc00d8050819f007c0638ce5084a027c65b8257020a02dc04ec09d17ed031e65b825700be041431882470506478c5ca8c8319be011c00f86970d46339c671884908461e3205fc69719cd01b602f806d196e095c08282e703b21e9c4f3873f017e18c4143828323c62e546418ccf19be011c00f836b1ae102fe65b810504ae0b9c3d3873f00da07644f380c7035a00dc02f8ce5010e2e54067808b883610941ff8cde810f1964625406d996e095c02f810518e202ec0da80a9017e33942ed80dd1b6200ac00e802719be2e5460b8131010e022c80381230cb246540e48d4500d9037605f8ce5017606d40548cb700be0cbc06e809d172a00e45fb820901d3337c06dc4c319cd02fe05d81b518e232dc12b805f020a18b43188f2719be179c0158db1065e2e5404e8bf70d46338c21180b785ca41ec776409d996e095c02f8105013a0b9c3d38785016e31c40da8821105a337c5ca821d19ca18c48f140b7813a32dc082825705ce1e9c39f80b7000e017c5bd81d913ce02fc094812d172a338c0488ce5084e033e0378385199d02fe65b810504ae0b9c3d3882b019a017c1b9811f19be02fc351869b025633946738b95084a113a05fcbdd19c60504231828714e6108467240b781a203fa04ec05f013a03fc05d803705dd027665b825700be041411f8ce7013a320c32a8b95065e04a409581b5050e079a04ec09d047e001c1128233044602bc6fb806d0e4213646a290d10d4a33a41418e99147502be092812d023606d204ec23f19ce02bc65b8257020a021c5ca86551906089411980530b22040c2638c4b0d4a049414181b480bf041407d84d119c6))) (q (q (ReplayFast.packedGroup 6 0x18c401e8033000d00ae059889c8053006403a80ff002e0ccc198802f05fe000c01480631eba2ed42a38205007e03c470f8af903d60f7c2f08f9b173500a600b802f00ea000c60282f9003b27c41bc89248033000c00b807501fe0cc401782f90602011c1f28205007e17ec79a84010a0e18c4325820b051e00640468029003a0552014c017066600aa00ec60d143e000c072802902b6248200bc723008a005c50f800305561b744f1816d0156038a00bc0030e46279c0228a1f0556005c00180070db2007200bc2770512002c36c800301da005a022c1210092001c0258003180a07dc18489e7007a0c9402282bb1815012e0248003180a001c01889e7003a0c5c1188c0b05762e92024c72300060aac017800d04ee165427f839b002a02241d640478006287c69f80e2808b012c01e40438002300c1578c0a807300040b08bd880671bbc5ed82bb196900c65e482bb194100be39181f8805b056452f8343179100ae00185890079009e1a3897105762ee2012ca6706f22482011c003000e1ca415d8bd4803f063c14c8a1e803b301401e812706320aec5e4401b80ee008418e40198c5e43f200ac3e1010500463518582801f153426d4001800e00440008ce70d3603ec0008ce7196e338c08b8bdd02222fdc08c8b95189613dc66c811d000e00145a48b4b021e0b1c10a8213199e3b541ec869719ca09ec062808d00aa01f42da868b0d1a1abc2e881ad130a0d541454001803a006c6418cb7003a00540008b950caa0f5c0084001800200640078681048e1a9200eccb700320004671800f000a045c088838b17ba08dc5fb401b800200540078681000a046c44040198002000c3408019172a1a940078015050e01a200cccb7003600060078005196e00045ca8c4b003e044c0868bdd17ee0294011802519060a0c00c8053199e339466c83d90bfe00740ee874519361e8c31e84cc803b003c011802519060a0c6728001172a32dc00f810d17ee044c5ee8015000a040400e845d19be45c42ec84250a0100960008b95196e007c0898bdd021a2fdc0078037000a08dc65b8001172a003c00f811317ba077464d80150785008e003801500d100660f785d501fd0006003800f196e005400c8c9b004a320c000828719ca333c01180e703b21e8c4f3837f0e89008e007801901fe008c0028031046d00060128c830046013465b8019193618f407f800f0062005400280930966106c21c8ce519be176400083b708ba0402012c00f003203fc011811d006200145a48b4b0502023c856854d0049008e00c8c9b001e00c400a800517ee02840118c83050242b4330841b0872339466f85d90806209c6ad80951599008e5fb8c9b0c7a005430283571a85006600c80270046320a013c00f03ba2f740188cb7002a00145a48b4b0502013c04790ad0cc2153420d843919ca337c2ec84030fda1eac1d38bf71f3600960c384e88047003c00c81dd17ba32dc00a8605004619ac5fb40238032008c3c887a3196e333c00a83651ac63362011ccb70c0a333c00a8b5515b633641b28bf68033003c65b824719ca006466780230dde33a2011c00f0062091c6728ccf0502320c0118bf7009a3e6c0028231052e0ccc76a80fc804717fc00785fd0f1e1e543d787d10dde33a41188297182e0c4c1998cc5068a051417985c10d05006665b8015000a0b5c4404015996e095c00a8b95199e09ec1308ce51582320a00ac025196d003e6388015001e00640118b95009a06d412b84b319ca09d4667402384de32da00cc023190606d400a8005004e31d487b8b9506560062013cc4b002a07b40118c83189600540ab81b50176003c5a48b4b004e00640fa84710569009e5ca86df097a20b2011c015000a312c00781b517c6001c251908b015900660da8cb7001e31c44248d9d0031007623c80390695003e6388ccf001e09b465b400f802a00745ca8ccf008631c40028023182e009c05d802b005a1794007821f19d2179c66f905109e213bc077402d803a2e5400a8285190631c43c087911b4614c2015c0bb18e2008c60b8027002a00745ca8ccf00860134671800519ca176c2ff919b13ce1e1c3c5833f0eb21fb4311841b0842337c01985f708021fe47cd84e50336050c0b14023999e00ac672802d0f0202ec00e8b95005e0054021804d050a3e6c6418143029233141a28a9b0f1e008c3d785bc805b00ac672801d172a005466780430f220a1464189e7005e333c00a802d066a331454f8cb6805b0134115802c8057005400e8b95199e010c6718c710c36176c2ff80230f161fb4311817f005633a2011cc710436087c01182c917b9010e0268c7105da0c8460b802f029200b67cd811d016900ae20d8421072e337a007cccf18e2208476e821919be33945e08321087a003a00fc005000e02c200eccb7003600540ab81b5017601743408005003a320c8b084cb0466089414f84991bee144c1838dc3000e083200ec01b002a06d4638826f19c6046400e8005071e108c66f8039046d006e67181190006004200acc7117ee06d465b80bb002a2e5400e826f0036338c249801f095a1e9c3d187850fce16e4835401f996e2fdc054801f005a333a00fcce3092604340228681000a019c39d874d014e078444b829f22e9006e5fb8cb7002a2e540868c7104de007402281b50036066c033873d0f06) (ReplayFast.packedGroup 5 0x1c8c008801901fe01ec2a540118bde17d4001800f8c760202003c0370076006419e4001802a01c40038aa9000200dc0418003058218ec1d69015066207dc392800f10ba38745f8820e801f000c000863b075a01d40038aa903ee421c1988a1f006e0354384870b031e1d6c3178080800f000401b800305563f4c168863b059e47348438181003d00063928017045200bc00887090aea00641d6831307221c8c000808304ae000c01282310daa1394107819b000e1a8400740078106000c1eb8c050046001c01580291946009c606402b977e05a45cf402980622f0c6058027868631fa003c00307ae001c15d803102d22e92012c017045200bc0088d250c4e00642b3856d0002020c19e820f036242940d586168003020c001820703fe00bc00c901d075a0e540418207005e004438486fb00320eb400b8aa9044e08a40ff901d000633dc2d18f110a2e00041058649051e1a440418207005e00647298723002e07fc00181150d2606341f78c0500460f9401280a308de00b2000c083040e00bc78885290a4e005c11480111a4a000434e86a10c320a04083889c801f0e5409c4001802e08a401780111a4a00641d680030aea0e54326854b017a005c114802f0022349431386a50946000c6028019075a19342a586fb1ca62aa400085270a521864140800f07ea00ca007c003005e00641d680110aea0e540154001802e08a401780111a4a189c35283e300320eb40018575072a21447298aa9044e3c4400780290502000c60283e30002008c01389f2801f00bc00c83ad000600442ba83951e22128c00b8c050452349437d85670ada0f8c5548033041e136c0078fe30c2e4292019c7230006018c03980c3003a397432d846c8023005c1f18019005e214472983ad1552089c114872300063ffc1d88c01038215bc2b481d11b1600cc11c82cb05ea172c2e78011051e014c02b805902ba1a94375852b0052003c03980c30782288a007c00f041d00a67d2848d0a0e083c3ee840080230a0c0018017005e00641d881d1075a0bd4729856f0ad20b2c2e7872304520f8c7ff8c01044e362c019823910a200a435186310072122c1ff80110346063480e805b00e60384511837b0d660e02008c017044e1c8c00c81150022018c44e4033a00e01e41074029826e10543518459012e01fa00cc7230031009605180248033005c017807501fe0eac1d48003180a03cc17c801902f200a4019803d053e15dc2ca80a3000e196c48b837914bd00f600c80290066005c0bc802f00ea03fc1d583a90106083c00180f301fe0a7c2bb859500e6196c0034033802e000c03a8c0506662ed42a3820501e2)) (q (ReplayFast.packedGroup 4 0x43928009002e000c602802f15521c8c03987230002018c001801d0cb60012003c009000e2dec005c72308ba01940004007800e000c04a80070006026400180070e460024392802f002a0eb41cd90150002020c0998331060208a4021800f0d4a189c0058d250ba21944235400f80060024392802f002a0eb4391839b0d2e0202003c725005e01d4003400b943e1c94000806301ca1dba004c725002a020c000800b036a04cc001810b01760024054802f0a3e0004031800300c2394c428833904421214836801322ad002e0018061019600840a74009802a00bc4f380830002018c00180611ca6214400d831d00ee06d40bb84f51d6208b2000c00100c2000c065814f004206d401a8196800f00541d640018e4a00bc00180010e46005400385f90736071c0058009039a0a32004c0010006001c2fc81c700121c9401780150e460e6c729831f046200440418205041e068c0dd8f390e5e075c12982690c661a8c590400780021c940088015005e000c003800f0ac2394c06a8018801f1c940008011002a00bc0418003040a003c14a8bb51c2e0eb480e820f0a2e0e540fd401180060d7400b400f943e1c940018001040a001c0e385f50bde004400f800f01c5007e04185ef035e0004391853503ad00460008003000e071c2fa85c90b8e) (ReplayFast.packedGroup 2 0x1ea005400580070e4a00bc0048017000a00641d68e530e46000c4b68001038e0c7c11782f10402434413480411e8d000600280010e4a00bc003896d0012005c00c83ad1ca61c8c03180030b8e17242f783410a9609a403d85b30a8a0302002c00d000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25230 : (runProg 6 (evenMask 217) (s25230,get4 s25230 0) p25230).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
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
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2600 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6259 := (m.poolC false [15, 29] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h60 h63 h64 h78 h87 h88 h92 h94 h120 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u17 := (R (R (R (R Z4417 u23 23) u63 63) u87 87) u127 127)
  have u81 := (R (R (R (R Z4418 u23 23) u63 63) u87 87) u127 127)
  have u33 := (R (R (R (R Z4419 u23 23) u63 63) u87 87) u127 127)
  have u97 := (R (R (R (R Z4420 u23 23) u63 63) u87 87) u127 127)
  have u14 := (R (R (R (R (R Z5114 u23 23) u63 63) u78 78) u87 87) u127 127)
  have good : Claims4 f s25230 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3710,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z810,(R (R Z5543 u23 23) u87 87),Z810,Z810⟩,⟨(R Z1781 u97 97),(R Z7217 u92 92),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u49 Z2578 49)⟩,⟨⟨Z179,(R (R Z4785 u23 23) u87 87),Z179,Z179⟩,⟨Z1018,Z5777,Z1018,Z1018⟩,⟨Z1988,(R Z7526 u92 92),Z1988,Z1988⟩,Z2787⟩,⟨⟨(R Z349 u87 87),Z4986,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1287,(R Z6362 u92 92),Z1287,Z1287⟩,(R u43 Z2213 43),(R u45 Z3115 45)⟩,⟨⟨(R u43 Z522 43),Z5355,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1427,Z6801,Z1427,Z1427⟩,(R u45 (R u14 Z2333 14) 45),Z3488⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z920,(R (R Z5579 u23 23) u87 87),Z920,Z920⟩,⟨Z1849,(R Z7302 u16 16),Z1849,Z1849⟩,(R u60 Z2648 60)⟩,⟨⟨(R u1 Z206 1),(R (R Z4837 u63 63) u127 127),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1090 u81 81) u87 87),(R Z5990 u92 92),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z2048,(R (R (R Z7634 u30 30) u88 88) u94 94),Z2048,Z2048⟩,(R u128 (R u120 Z2880 120) 128)⟩,⟨⟨(R Z378 u16 16),Z5049,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1321,(R Z6476 u88 88),Z1321,Z1321⟩,(R u107 Z2236 107),(R u128 (R u120 Z3304 120) 128)⟩,⟨⟨(R Z586 u16 16),Z5390,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1504,Z6906,Z1504,Z1504⟩,(R u45 (R u43 Z2395 43) 45),Z3533⟩⟩,⟨⟨⟨Z87,Z3825,Z87,Z87⟩,⟨(R (R Z959 u17 17) u23 23),Z5620,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨Z1884,(R (R Z7359 u16 16) u92 92),Z1884,Z1884⟩,(R u113 Z2708 113)⟩,⟨⟨(R u14 Z262 14),Z4921,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1127,(R Z6124 u88 88),Z1127,Z1127⟩,⟨Z2082,(R Z7693 u92 92),Z2082,Z2082⟩,(R u60 Z2962 60)⟩,⟨⟨(R Z405 u88 88),Z5238,(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1360,(R (R Z6578 u30 30) u94 94),Z1360,Z1360⟩,(R u60 (R u43 Z2252 43) 60),Z3357⟩,⟨⟨Z618,(R (R (R (R Z5430 u23 23) u63 63) u87 87) u127 127),Z618,Z618⟩,⟨Z1584,(R (R Z6972 u88 88) u92 92),Z1584,Z1584⟩,(R u49 Z2499 49),Z3574⟩⟩,⟨⟨⟨Z159,Z3876,Z159,Z159⟩,⟨Z994,(R (R Z5686 u63 63) u127 127),Z994,Z994⟩,⟨Z1955,(R Z7434 u92 92),Z1955,Z1955⟩,(R u120 Z2762 120)⟩,⟨⟨Z300,Z4953,Z300,Z300⟩,⟨(R (R Z1224 u23 23) u56 56),(R (R (R Z6257 u16 16) u30 30) u94 94),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z7782 u30 30) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2999⟩,⟨⟨(R u14 Z478 14),(R (R Z5331 u23 23) u87 87),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R Z1410 u92 92),(R (R Z6722 u30 30) u94 94),(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u109 Z2316 109),Z3434⟩,⟨⟨Z724,(R (R Z5511 u23 23) u87 87),Z724,Z724⟩,⟨(R u128 Z1661 128),(R (R Z7007 u30 30) u94 94),(R u128 Z1661 128),(R u128 Z1661 128)⟩,(R u49 Z2529 49),Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3716,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z820,(R (R (R (R Z5550 u23 23) u63 63) u87 87) u127 127),Z820,Z820⟩,⟨(R u43 Z1804 43),(R (R Z7228 u88 88) u92 92),(R u43 Z1804 43),(R u43 Z1804 43)⟩,(R u113 Z2602 113)⟩,⟨⟨Z185,(R (R Z4798 u63 63) u127 127),Z185,Z185⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z5810 u63 63) u127 127),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1992,(R Z7578 u92 92),Z1992,Z1992⟩,(R (R (R Z2812 u23 23) u56 56) u63 63)⟩,⟨⟨Z356,(R (R Z5001 u63 63) u127 127),Z356,Z356⟩,⟨(R Z1301 u81 81),Z6382,(R Z1301 u81 81),(R Z1301 u81 81)⟩,(R u43 Z2223 43),(R u109 Z3150 109)⟩,⟨⟨(R u107 Z545 107),Z5363,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1431 60),Z6834,(R u60 Z1431 60),(R u60 Z1431 60)⟩,(R u45 Z2337 45),Z3495⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3794,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z924,Z5593,Z924,Z924⟩,⟨Z1858,(R (R Z7320 u16 16) u88 88),Z1858,Z1858⟩,Z2664⟩,⟨⟨(R u65 Z226 65),Z4851,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1095,Z6004,Z1095,Z1095⟩,⟨Z2053,(R (R Z7647 u88 88) u92 92),Z2053,Z2053⟩,(R u113 Z2921 113)⟩,⟨⟨Z384,Z5206,Z384,Z384⟩,⟨(R Z1328 u30 30),(R (R (R Z6533 u30 30) u92 92) u94 94),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u107 Z2240 107),Z3318⟩,⟨⟨(R Z591 u16 16),(R (R Z5402 u63 63) u127 127),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1509,(R Z6917 u16 16),Z1509,Z1509⟩,Z2435,Z3550⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3858,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z972,(R (R Z5631 u63 63) u127 127),Z972,Z972⟩,⟨Z1888,(R (R (R Z7365 u16 16) u30 30) u94 94),Z1888,Z1888⟩,(R u113 Z2718 113)⟩,⟨⟨Z277,Z4935,Z277,Z277⟩,⟨(R (R Z1142 u88 88) u94 94),Z6174,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨(R u120 Z2087 120),(R (R (R Z7734 u30 30) u92 92) u94 94),(R u120 Z2087 120),(R u120 Z2087 120)⟩,Z2979⟩,⟨⟨(R u65 Z440 65),(R (R Z5257 u63 63) u127 127),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1383,(R (R Z6586 u30 30) u94 94),Z1383,Z1383⟩,(R u107 Z2273 107),Z3378⟩,⟨⟨(R u109 Z657 109),Z5438,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1604,(R (R Z6983 u30 30) u94 94),Z1604,Z1604⟩,(R u113 Z2508 113),Z3589⟩⟩,⟨⟨⟨Z163,Z4735,Z163,Z163⟩,⟨Z998,(R (R Z5701 u63 63) u127 127),Z998,Z998⟩,⟨Z1964,(R Z7448 u92 92),Z1964,Z1964⟩,Z2769⟩,⟨⟨(R Z321 u23 23),(R (R Z4965 u63 63) u127 127),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1254,(R Z6270 u16 16),Z1254,Z1254⟩,⟨Z2176,(R (R Z7792 u30 30) u94 94),Z2176,Z2176⟩,(R u107 Z3045 107)⟩,⟨⟨Z495,(R (R Z5335 u23 23) u87 87),Z495,Z495⟩,⟨Z1415,(R Z6764 u16 16),Z1415,Z1415⟩,(R u109 Z2321 109),Z3451⟩,⟨⟨(R Z749 u16 16),(R (R Z5521 u23 23) u87 87),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1754 u33 33),(R Z7062 u16 16),(R Z1754 u33 33),(R Z1754 u33 33)⟩,(R u113 Z2549 113),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3758,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z826 u78 78),(R (R (R (R Z5558 u23 23) u63 63) u87 87) u127 127),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u107 Z1819 107),(R (R Z7239 u30 30) u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2613 113)⟩,⟨⟨Z189,(R (R Z4814 u23 23) u87 87),Z189,Z189⟩,⟨(R (R Z1041 u88 88) u92 92),(R (R Z5831 u63 63) u127 127),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1996,(R Z7595 u92 92),Z1996,Z1996⟩,(R u120 Z2867 120)⟩,⟨⟨Z363,Z5022,Z363,Z363⟩,⟨(R Z1306 u81 81),(R (R Z6414 u30 30) u94 94),(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R u107 Z2227 107),(R Z3179 u64 64)⟩,⟨⟨(R u107 Z554 107),Z5374,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1466,(R (R Z6850 u30 30) u94 94),Z1466,Z1466⟩,(R u109 Z2357 109),Z3501⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3810,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z930 u81 81),(R (R Z5607 u63 63) u127 127),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1863,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z1863,Z1863⟩,(R u120 Z2673 120)⟩,⟨⟨(R u65 Z233 65),(R (R Z4875 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1101,Z6018,Z1101,Z1101⟩,⟨Z2060,(R (R (R Z7653 u30 30) u88 88) u94 94),Z2060,Z2060⟩,(R u113 Z2937 113)⟩,⟨⟨Z392,Z5214,Z392,Z392⟩,⟨Z1341,(R Z6554 u92 92),Z1341,Z1341⟩,(R u43 Z2244 43),Z3324⟩,⟨⟨Z604,(R (R Z5411 u63 63) u127 127),Z604,Z604⟩,⟨(R Z1515 u94 94),(R Z6926 u16 16),(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R (R Z2460 u16 16) u64 64),Z3559⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z985 u81 81) u87 87),Z5645,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨(R Z1913 u33 33),(R Z7399 u88 88),(R Z1913 u33 33),(R Z1913 u33 33)⟩,Z2731⟩,⟨⟨Z289,Z4940,Z289,Z289⟩,⟨(R Z1146 u94 94),(R (R Z6198 u30 30) u94 94),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u120 Z2091 120),(R (R (R Z7739 u30 30) u92 92) u94 94),(R u120 Z2091 120),(R u120 Z2091 120)⟩,Z2991⟩,⟨⟨(R u14 Z460 14),(R (R Z5291 u63 63) u127 127),(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1398,(R (R Z6594 u30 30) u94 94),Z1398,Z1398⟩,(R u45 Z2301 45),Z3388⟩,⟨⟨(R u109 Z664 109),Z5482,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6997 u92 92),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3613⟩⟩,⟨⟨⟨Z167,Z4749,Z167,Z167⟩,⟨Z1002,(R (R Z5737 u63 63) u127 127),Z1002,Z1002⟩,⟨Z1973,(R (R Z7457 u30 30) u94 94),Z1973,Z1973⟩,(R u120 Z2773 120)⟩,⟨⟨Z328,(R (R Z4969 u23 23) u87 87),Z328,Z328⟩,⟨(R Z1276 u17 17),(R Z6304 u88 88),(R Z1276 u17 17),(R Z1276 u17 17)⟩,Z2198,(R (R u60 Z3073 60) u64 64)⟩,⟨⟨Z505,Z5342,Z505,Z505⟩,⟨Z1419,(R Z6774 u16 16),Z1419,Z1419⟩,(R u109 Z2325 109),Z3456⟩,⟨⟨Z764,(R (R Z5530 u23 23) u87 87),Z764,Z764⟩,⟨Z1770,(R Z7131 u92 92),Z1770,Z1770⟩,(R u113 Z2553 113),Z3675⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3763,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z904 u17 17),(R (R Z5570 u23 23) u87 87),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R Z1833 u97 97),(R (R Z7263 u30 30) u94 94),(R Z1833 u97 97),(R Z1833 u97 97)⟩,Z2626⟩,⟨⟨Z193,(R (R Z4820 u23 23) u87 87),Z193,Z193⟩,⟨Z1076,Z5972,Z1076,Z1076⟩,⟨Z2043,(R (R Z7600 u30 30) u94 94),Z2043,Z2043⟩,(R u120 Z2872 120)⟩,⟨⟨Z372,(R (R Z5035 u63 63) u127 127),Z372,Z372⟩,⟨Z1311,(R (R Z6456 u88 88) u92 92),Z1311,Z1311⟩,(R u107 Z2232 107),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z559,Z5380,Z559,Z559⟩,⟨(R Z1489 u30 30),(R Z6889 u88 88),(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u109 Z2363 109),Z3519⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3817,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z934 u81 81),Z5612,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1876,(R (R Z7343 u16 16) u92 92),Z1876,Z1876⟩,(R u49 Z2687 49)⟩,⟨⟨(R u14 Z249 14),(R (R Z4888 u63 63) u127 127),(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1108,Z6082,Z1108,Z1108⟩,⟨(R Z2072 u56 56),(R (R (R Z7658 u30 30) u88 88) u94 94),(R Z2072 u56 56),(R Z2072 u56 56)⟩,Z2952⟩,⟨⟨Z401,(R (R Z5227 u23 23) u87 87),Z401,Z401⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z6573 u30 30) u94 94),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u60 (R u43 Z2248 43) 60),Z3339⟩,⟨⟨(R Z614 u92 92),(R (R Z5420 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1572,(R (R Z6950 u30 30) u94 94),Z1572,Z1572⟩,(R u49 Z2490 49),Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z990,(R (R Z5662 u63 63) u127 127),Z990,Z990⟩,⟨(R u109 Z1930 109),(R (R Z7414 u30 30) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2751⟩,⟨⟨Z296,Z4947,Z296,Z296⟩,⟨Z1215,(R (R Z6246 u16 16) u88 88),Z1215,Z1215⟩,⟨(R u120 Z2095 120),(R (R Z7772 u30 30) u94 94),(R u120 Z2095 120),(R u120 Z2095 120)⟩,(R Z2995 u124 124)⟩,⟨⟨(R u14 Z471 14),(R (R Z5313 u23 23) u87 87),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1404,Z6696,Z1404,Z1404⟩,(R u45 Z2312 45),Z3417⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R (R Z5502 u63 63) u127 127),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1630,(R (R Z7003 u30 30) u94 94),Z1630,Z1630⟩,(R u49 Z2525 49),Z3618⟩⟩,⟨⟨⟨Z175,Z4772,Z175,Z175⟩,⟨Z1006,(R (R Z5760 u63 63) u127 127),Z1006,Z1006⟩,⟨Z1982,(R Z7507 u88 88),Z1982,Z1982⟩,Z2777⟩,⟨⟨Z335,(R (R (R (R Z4978 u23 23) u63 63) u87 87) u127 127),Z335,Z335⟩,⟨Z1281,(R (R Z6316 u30 30) u94 94),Z1281,Z1281⟩,Z2203,(R (R u60 Z3078 60) u64 64)⟩,⟨⟨(R Z510 u78 78),Z5350,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u60 Z1423 60),Z6788,(R u60 Z1423 60),(R u60 Z1423 60)⟩,Z2329,Z3463⟩,⟨⟨Z775,(R (R Z5537 u23 23) u87 87),Z775,Z775⟩,⟨Z1775,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1775,Z1775⟩,(R u113 Z2557 113),Z3684⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3712,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z811,(R (R Z5545 u23 23) u87 87),Z811,Z811⟩,⟨(R Z1782 u97 97),(R (R Z7218 u30 30) u94 94),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u49 Z2579 49)⟩,⟨⟨Z180,Z4790,Z180,Z180⟩,⟨Z1019,(R (R Z5778 u63 63) u127 127),Z1019,Z1019⟩,⟨Z1989,(R (R Z7535 u30 30) u94 94),Z1989,Z1989⟩,(R (R (R Z2809 u23 23) u56 56) u63 63)⟩,⟨⟨(R Z352 u87 87),(R (R Z4990 u63 63) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1290,(R Z6364 u92 92),Z1290,Z1290⟩,(R u43 Z2214 43),(R u109 Z3137 109)⟩,⟨⟨(R u43 Z530 43),Z5358,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u60 Z1428 60),(R (R Z6819 u88 88) u92 92),(R u60 Z1428 60),(R u60 Z1428 60)⟩,(R u45 Z2334 45),Z3489⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3774,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z921,(R (R (R (R Z5580 u23 23) u63 63) u87 87) u127 127),Z921,Z921⟩,⟨Z1850,(R Z7303 u16 16),Z1850,Z1850⟩,(R Z2651 u56 56)⟩,⟨⟨(R u1 Z207 1),Z4838,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1091 u81 81) u87 87),(R Z5992 u92 92),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z2049,(R Z7639 u88 88),Z2049,Z2049⟩,(R u128 (R u120 Z2883 120) 128)⟩,⟨⟨Z380,(R (R Z5050 u63 63) u127 127),Z380,Z380⟩,⟨Z1322,(R (R Z6498 u30 30) u94 94),Z1322,Z1322⟩,(R u107 Z2237 107),(R u128 (R u120 Z3305 120) 128)⟩,⟨⟨(R Z587 u16 16),Z5391,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1505,(R Z6907 u92 92),Z1505,Z1505⟩,(R u109 (R u107 Z2409 107) 109),Z3545⟩⟩,⟨⟨⟨Z88,Z3830,Z88,Z88⟩,⟨(R Z960 u17 17),(R (R Z5624 u63 63) u127 127),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨Z1885,(R (R (R Z7362 u16 16) u30 30) u94 94),Z1885,Z1885⟩,(R u113 Z2712 113)⟩,⟨⟨(R u14 Z267 14),(R (R Z4923 u23 23) u87 87),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1128,(R (R Z6134 u30 30) u94 94),Z1128,Z1128⟩,⟨(R u120 Z2083 120),(R (R Z7699 u30 30) u94 94),(R u120 Z2083 120),(R u120 Z2083 120)⟩,Z2963⟩,⟨⟨Z406,Z5239,Z406,Z406⟩,⟨Z1361,(R (R Z6580 u30 30) u94 94),Z1361,Z1361⟩,(R u107 Z2269 107),Z3359⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z5434,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨(R (R Z1598 u23 23) u63 63),(R (R (R Z6973 u30 30) u88 88) u94 94),(R (R Z1598 u23 23) u63 63),(R (R Z1598 u23 23) u63 63)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3575⟩⟩,⟨⟨⟨Z160,Z3878,Z160,Z160⟩,⟨Z995,(R (R Z5692 u63 63) u127 127),Z995,Z995⟩,⟨Z1956,(R (R Z7435 u30 30) u94 94),Z1956,Z1956⟩,(R u120 Z2763 120)⟩,⟨⟨Z305,Z4954,Z305,Z305⟩,⟨(R (R Z1225 u23 23) u56 56),(R (R (R Z6258 u16 16) u30 30) u94 94),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z7783 u30 30) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u60 (R u43 Z3007 43) 60)⟩,⟨⟨Z483,(R (R Z5332 u23 23) u87 87),Z483,Z483⟩,⟨(R Z1411 u92 92),(R Z6732 u16 16),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u109 Z2317 109),Z3436⟩,⟨⟨(R Z746 u16 16),(R (R Z5516 u23 23) u87 87),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R (R Z1672 u88 88) u92 92) u94 94),Z7016,(R (R (R Z1672 u88 88) u92 92) u94 94),(R (R (R Z1672 u88 88) u92 92) u94 94)⟩,(R u49 Z2530 49),Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z821,(R (R Z5552 u23 23) u87 87),Z821,Z821⟩,⟨(R Z1807 u33 33),(R (R (R Z7229 u30 30) u88 88) u94 94),(R Z1807 u33 33),(R Z1807 u33 33)⟩,(R u113 Z2603 113)⟩,⟨⟨Z186,(R (R Z4799 u23 23) u87 87),Z186,Z186⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z5816 u63 63) u127 127),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1993,Z7586,Z1993,Z1993⟩,(R u120 Z2816 120)⟩,⟨⟨Z357,(R (R Z5011 u63 63) u127 127),Z357,Z357⟩,⟨(R Z1302 u81 81),Z6384,(R Z1302 u81 81),(R Z1302 u81 81)⟩,(R u43 Z2224 43),(R u109 Z3151 109)⟩,⟨⟨(R u107 Z547 107),Z5371,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1432 60),(R (R (R Z6839 u30 30) u92 92) u94 94),(R u60 Z1432 60),(R u60 Z1432 60)⟩,(R u45 (R u14 Z2338 14) 45),Z3496⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3795,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z926,Z5596,Z926,Z926⟩,⟨Z1859,(R (R (R Z7323 u16 16) u30 30) u94 94),Z1859,Z1859⟩,(R u120 Z2666 120)⟩,⟨⟨(R u65 Z227 65),Z4857,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1096,Z6012,Z1096,Z1096⟩,⟨Z2054,(R (R Z7648 u88 88) u92 92),Z2054,Z2054⟩,(R u113 Z2924 113)⟩,⟨⟨Z386,(R (R Z5207 u63 63) u127 127),Z386,Z386⟩,⟨(R Z1329 u30 30),(R (R (R Z6534 u30 30) u92 92) u94 94),(R Z1329 u30 30),(R Z1329 u30 30)⟩,(R u107 Z2241 107),Z3321⟩,⟨⟨Z592,Z5403,Z592,Z592⟩,⟨Z1510,(R Z6919 u16 16),Z1510,Z1510⟩,(R Z2457 u16 16),Z3551⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3859,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z982,(R (R Z5637 u63 63) u127 127),Z982,Z982⟩,⟨Z1889,(R (R (R Z7366 u16 16) u30 30) u94 94),Z1889,Z1889⟩,(R u113 Z2720 113)⟩,⟨⟨Z283,(R (R Z4936 u63 63) u127 127),Z283,Z283⟩,⟨(R (R Z1143 u88 88) u94 94),Z6178,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2088,(R (R (R Z7735 u30 30) u92 92) u94 94),Z2088,Z2088⟩,Z2982⟩,⟨⟨(R u65 Z449 65),(R (R Z5267 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1384,(R (R Z6588 u30 30) u94 94),Z1384,Z1384⟩,(R u107 Z2275 107),Z3380⟩,⟨⟨(R u109 Z659 109),(R (R Z5442 u63 63) u127 127),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1610,Z6990,Z1610,Z1610⟩,(R u113 Z2511 113),Z3591⟩⟩,⟨⟨⟨Z164,(R (R Z4737 u23 23) u87 87),Z164,Z164⟩,⟨Z999,(R (R Z5707 u63 63) u127 127),Z999,Z999⟩,⟨Z1965,(R Z7449 u92 92),Z1965,Z1965⟩,Z2770⟩,⟨⟨(R Z323 u23 23),(R (R Z4966 u23 23) u87 87),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1255,(R Z6272 u16 16),Z1255,Z1255⟩,Z2177,(R (R Z3047 u124 124) u127 127)⟩,⟨⟨Z499,(R (R Z5338 u23 23) u87 87),Z499,Z499⟩,⟨Z1416,(R (R Z6767 u16 16) u88 88),Z1416,Z1416⟩,(R u109 Z2322 109),Z3452⟩,⟨⟨Z750,(R (R Z5522 u23 23) u87 87),Z750,Z750⟩,⟨(R Z1755 u33 33),(R (R (R Z7109 u30 30) u88 88) u94 94),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R u113 Z2550 113),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3759,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z827 u78 78),(R (R Z5564 u23 23) u87 87),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1827 107),(R (R (R Z7248 u30 30) u92 92) u94 94),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2614 113)⟩,⟨⟨Z190,(R (R Z4815 u23 23) u87 87),Z190,Z190⟩,⟨Z1042,(R (R Z5837 u63 63) u127 127),Z1042,Z1042⟩,⟨Z2006,(R (R Z7597 u30 30) u94 94),Z2006,Z2006⟩,(R u128 (R u120 Z2868 120) 128)⟩,⟨⟨Z365,Z5024,Z365,Z365⟩,⟨Z1307,(R (R Z6416 u30 30) u94 94),Z1307,Z1307⟩,(R u107 Z2228 107),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u107 Z556 107),Z5375,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1477,(R (R Z6851 u30 30) u94 94),Z1477,Z1477⟩,(R u109 Z2358 109),Z3505⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3811,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z931 u81 81),Z5608,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1867,(R (R Z7337 u16 16) u88 88),Z1867,Z1867⟩,(R Z2678 u124 124)⟩,⟨⟨(R u65 Z237 65),Z4878,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1102,(R Z6062 u92 92),Z1102,Z1102⟩,⟨Z2062,(R (R (R Z7654 u30 30) u88 88) u94 94),Z2062,Z2062⟩,Z2942⟩,⟨⟨Z394,(R (R Z5222 u23 23) u87 87),Z394,Z394⟩,⟨Z1342,(R Z6558 u92 92),Z1342,Z1342⟩,(R u60 (R u43 Z2245 43) 60),Z3325⟩,⟨⟨Z609,(R (R Z5417 u63 63) u127 127),Z609,Z609⟩,⟨(R Z1516 u94 94),(R Z6928 u16 16),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u128 Z2477 128),Z3560⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z986 u81 81),(R (R Z5652 u63 63) u127 127),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R u109 Z1918 109),(R Z7401 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2734⟩,⟨⟨Z292,Z4942,Z292,Z292⟩,⟨(R (R Z1147 u88 88) u94 94),Z6220,(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨(R u120 Z2092 120),(R Z7754 u92 92),(R u120 Z2092 120),(R u120 Z2092 120)⟩,Z2992⟩,⟨⟨(R u14 Z465 14),(R (R Z5297 u63 63) u127 127),(R u14 Z465 14),(R u14 Z465 14)⟩,⟨Z1399,Z6640,Z1399,Z1399⟩,(R u45 Z2309 45),Z3390⟩,⟨⟨(R Z665 u78 78),(R (R Z5487 u63 63) u127 127),(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z6999 u92 92),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,Z2522,Z3614⟩⟩,⟨⟨⟨Z172,(R (R Z4750 u63 63) u127 127),Z172,Z172⟩,⟨Z1003,Z5753,Z1003,Z1003⟩,⟨Z1975,(R (R Z7459 u30 30) u94 94),Z1975,Z1975⟩,(R u120 Z2774 120)⟩,⟨⟨Z330,(R (R Z4970 u23 23) u87 87),Z330,Z330⟩,⟨(R Z1278 u17 17),Z6306,(R Z1278 u17 17),(R Z1278 u17 17)⟩,Z2200,(R (R u60 Z3074 60) u64 64)⟩,⟨⟨(R Z506 u78 78),Z5343,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u60 Z1420 60),Z6779,(R u60 Z1420 60),(R u60 Z1420 60)⟩,(R u109 Z2326 109),Z3458⟩,⟨⟨Z772,(R (R (R (R Z5531 u23 23) u63 63) u87 87) u127 127),Z772,Z772⟩,⟨Z1771,(R (R Z7139 u30 30) u94 94),Z1771,Z1771⟩,(R u113 Z2554 113),Z3677⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3764,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z905 u17 17),(R (R (R (R Z5571 u23 23) u63 63) u87 87) u127 127),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨Z1837,(R Z7294 u16 16),Z1837,Z1837⟩,Z2628⟩,⟨⟨(R u1 Z195 1),(R (R Z4824 u23 23) u87 87),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1077,Z5974,Z1077,Z1077⟩,⟨Z2044,(R (R Z7601 u30 30) u94 94),Z2044,Z2044⟩,(R u128 (R u120 Z2874 120) 128)⟩,⟨⟨(R Z374 u16 16),(R (R Z5041 u63 63) u127 127),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1315,(R (R (R Z6457 u30 30) u88 88) u94 94),Z1315,Z1315⟩,(R u107 Z2233 107),(R u128 Z3186 128)⟩,⟨⟨Z565,(R (R Z5381 u63 63) u127 127),Z565,Z565⟩,⟨(R Z1490 u30 30),(R (R Z6892 u30 30) u94 94),(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R Z2381 u78 78),Z3521⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3818,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z936,Z5615,Z936,Z936⟩,⟨Z1878,(R (R (R Z7344 u16 16) u30 30) u94 94),Z1878,Z1878⟩,(R u49 Z2688 49)⟩,⟨⟨(R u14 Z255 14),Z4896,(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1111,Z6094,Z1111,Z1111⟩,⟨Z2076,(R Z7674 u88 88),Z2076,Z2076⟩,(R u60 Z2957 60)⟩,⟨⟨(R Z402 u88 88),(R (R Z5230 u23 23) u87 87),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z6574 u30 30) u94 94),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u43 Z2249 43),Z3351⟩,⟨⟨(R Z615 u92 92),(R (R Z5421 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1573,(R Z6961 u92 92),Z1573,Z1573⟩,(R u49 Z2491 49),Z3569⟩⟩,⟨⟨⟨Z139,Z3873,Z139,Z139⟩,⟨Z991,(R (R Z5671 u63 63) u127 127),Z991,Z991⟩,⟨(R u109 Z1931 109),(R (R Z7424 u88 88) u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2754⟩,⟨⟨(R Z297 u78 78),Z4950,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1218,(R (R Z6248 u16 16) u88 88),Z1218,Z1218⟩,⟨Z2097,(R (R Z7776 u30 30) u94 94),Z2097,Z2097⟩,(R Z2996 u124 124)⟩,⟨⟨(R u14 Z472 14),(R (R Z5328 u23 23) u87 87),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R Z1407 u92 92),Z6713,(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u109 Z2313 109),Z3418⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R (R Z5508 u63 63) u127 127),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z7004 u30 30) u94 94),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,(R u49 Z2526 49),Z3619⟩⟩,⟨⟨⟨Z176,Z4773,Z176,Z176⟩,⟨Z1007,(R (R Z5767 u63 63) u127 127),Z1007,Z1007⟩,⟨Z1984,Z7517,Z1984,Z1984⟩,Z2778⟩,⟨⟨Z341,Z4979,Z341,Z341⟩,⟨Z1283,Z6332,Z1283,Z1283⟩,Z2204,Z3105⟩,⟨⟨(R Z511 u78 78),(R (R Z5351 u63 63) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1424,(R Z6794 u88 88),Z1424,Z1424⟩,(R u45 Z2330 45),Z3464⟩,⟨⟨Z776,(R (R Z5540 u23 23) u87 87),Z776,Z776⟩,⟨(R Z1778 u97 97),(R (R Z7193 u30 30) u94 94),(R Z1778 u97 97),(R Z1778 u97 97)⟩,(R u113 Z2558 113),Z3688⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3713,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z812,(R (R Z5546 u23 23) u87 87),Z812,Z812⟩,⟨Z1784,Z7225,Z1784,Z1784⟩,(R u49 Z2588 49)⟩,⟨⟨Z181,Z4792,Z181,Z181⟩,⟨Z1025,(R (R Z5795 u63 63) u127 127),Z1025,Z1025⟩,⟨Z1990,(R (R Z7568 u88 88) u92 92),Z1990,Z1990⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z353,Z4992,Z353,Z353⟩,⟨Z1292,(R (R Z6366 u30 30) u94 94),Z1292,Z1292⟩,(R u43 Z2218 43),(R u109 Z3139 109)⟩,⟨⟨(R u43 Z531 43),Z5361,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u60 Z1429 60),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u60 Z1429 60),(R u60 Z1429 60)⟩,(R u45 Z2335 45),Z3491⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3791,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z922,(R (R (R (R Z5586 u23 23) u63 63) u87 87) u127 127),Z922,Z922⟩,⟨Z1853,(R (R Z7310 u16 16) u92 92),Z1853,Z1853⟩,(R u120 Z2660 120)⟩,⟨⟨(R u65 Z221 65),Z4847,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1093 u81 81),(R (R Z5994 u30 30) u94 94),(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z2050,(R Z7641 u88 88),Z2050,Z2050⟩,(R u120 (R Z2889 u88 88) 120)⟩,⟨⟨Z381,(R (R Z5056 u63 63) u127 127),Z381,Z381⟩,⟨Z1323,(R (R Z6500 u30 30) u94 94),Z1323,Z1323⟩,(R u107 Z2238 107),(R u128 (R u120 Z3310 120) 128)⟩,⟨⟨(R Z588 u16 16),(R (R Z5396 u63 63) u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1506,(R (R Z6908 u30 30) u94 94),Z1506,Z1506⟩,(R u109 (R u107 Z2419 107) 109),Z3546⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3842,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,Z5626,Z970,Z970⟩,⟨Z1886,(R (R (R Z7363 u16 16) u30 30) u94 94),Z1886,Z1886⟩,(R u113 Z2713 113)⟩,⟨⟨Z270,Z4924,Z270,Z270⟩,⟨Z1131,(R (R Z6136 u30 30) u94 94),Z1131,Z1131⟩,⟨Z2084,(R (R Z7701 u30 30) u94 94),Z2084,Z2084⟩,Z2965⟩,⟨⟨(R u1 Z414 1),(R (R Z5246 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1362,(R (R Z6582 u30 30) u94 94),Z1362,Z1362⟩,(R u107 Z2270 107),Z3372⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z5435,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1599,(R Z6976 u88 88),Z1599,Z1599⟩,(R u113 Z2506 113),Z3578⟩⟩,⟨⟨⟨Z161,Z3879,Z161,Z161⟩,⟨Z996,(R (R Z5697 u63 63) u127 127),Z996,Z996⟩,⟨Z1959,(R (R (R Z7444 u30 30) u92 92) u94 94),Z1959,Z1959⟩,(R u120 Z2764 120)⟩,⟨⟨Z309,Z4958,Z309,Z309⟩,⟨(R (R Z1226 u23 23) u56 56),(R (R (R Z6259 u16 16) u30 30) u94 94),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨Z2155,(R (R Z7787 u30 30) u94 94),Z2155,Z2155⟩,(R u60 (R u43 Z3009 43) 60)⟩,⟨⟨Z488,(R (R Z5333 u23 23) u87 87),Z488,Z488⟩,⟨Z1412,(R Z6736 u88 88),Z1412,Z1412⟩,(R u109 Z2319 109),Z3437⟩,⟨⟨(R Z747 u16 16),(R (R Z5519 u23 23) u87 87),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,(R Z7043 u92 92),Z1731,Z1731⟩,(R u49 Z2531 49),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3733,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z824 u78 78),(R (R Z5553 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u107 Z1815 107),(R Z7234 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2604 113)⟩,⟨⟨Z187,(R (R Z4812 u63 63) u127 127),Z187,Z187⟩,⟨(R Z1038 u88 88),(R (R Z5822 u63 63) u127 127),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1994,(R (R (R Z7588 u30 30) u92 92) u94 94),Z1994,Z1994⟩,(R u120 Z2819 120)⟩,⟨⟨Z359,Z5015,Z359,Z359⟩,⟨(R Z1304 u81 81),Z6388,(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u43 Z2225 43),(R Z3153 u127 127)⟩,⟨⟨(R u107 Z548 107),(R (R Z5372 u63 63) u127 127),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u60 Z1433 60),(R Z6843 u92 92),(R u60 Z1433 60),(R u60 Z1433 60)⟩,(R u45 (R u14 Z2339 14) 45),Z3498⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3799,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z927,(R (R Z5597 u63 63) u127 127),Z927,Z927⟩,⟨Z1861,(R Z7328 u16 16),Z1861,Z1861⟩,(R u120 Z2667 120)⟩,⟨⟨(R u65 Z231 65),(R (R Z4858 u63 63) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1098,Z6014,Z1098,Z1098⟩,⟨Z2056,(R (R Z7650 u88 88) u92 92),Z2056,Z2056⟩,(R u113 Z2928 113)⟩,⟨⟨Z388,(R (R Z5208 u23 23) u87 87),Z388,Z388⟩,⟨(R Z1330 u30 30),(R (R (R Z6536 u30 30) u92 92) u94 94),(R Z1330 u30 30),(R Z1330 u30 30)⟩,Z2242,Z3322⟩,⟨⟨Z596,(R (R Z5407 u63 63) u127 127),Z596,Z596⟩,⟨(R Z1513 u94 94),(R (R Z6920 u16 16) u88 88),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R (R Z2458 u16 16) u64 64),Z3553⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3860,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z983 u81 81) u87 87),Z5638,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1890,(R (R (R Z7367 u16 16) u30 30) u94 94),Z1890,Z1890⟩,(R u113 Z2725 113)⟩,⟨⟨Z285,(R (R Z4938 u23 23) u87 87),Z285,Z285⟩,⟨(R Z1144 u88 88),Z6184,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u120 Z2089 120),(R (R (R Z7736 u30 30) u92 92) u94 94),(R u120 Z2089 120),(R u120 Z2089 120)⟩,Z2989⟩,⟨⟨Z455,Z5278,Z455,Z455⟩,⟨Z1385,(R (R Z6590 u30 30) u94 94),Z1385,Z1385⟩,(R u107 Z2277 107),Z3382⟩,⟨⟨(R u109 Z660 109),(R (R Z5453 u63 63) u127 127),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1620 u87 87) u127 127),(R (R (R Z6992 u30 30) u92 92) u94 94),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,(R u113 Z2512 113),Z3596⟩⟩,⟨⟨⟨Z165,Z4739,Z165,Z165⟩,⟨Z1000,(R (R Z5724 u63 63) u127 127),Z1000,Z1000⟩,⟨Z1967,(R (R Z7455 u30 30) u94 94),Z1967,Z1967⟩,(R u120 Z2771 120)⟩,⟨⟨(R Z324 u23 23),(R (R Z4967 u23 23) u87 87),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1267,(R Z6278 u16 16),Z1267,Z1267⟩,Z2178,(R u60 Z3056 60)⟩,⟨⟨Z500,(R (R (R (R Z5339 u23 23) u63 63) u87 87) u127 127),Z500,Z500⟩,⟨(R u60 Z1417 60),(R (R Z6769 u16 16) u92 92),(R u60 Z1417 60),(R u60 Z1417 60)⟩,(R u109 Z2323 109),Z3454⟩,⟨⟨Z752,(R (R Z5523 u23 23) u87 87),Z752,Z752⟩,⟨(R Z1756 u33 33),(R Z7112 u88 88),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R u113 Z2551 113),Z3668⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3760,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R Z829 u78 78),(R (R (R (R Z5565 u23 23) u63 63) u87 87) u127 127),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u107 Z1828 107),(R Z7252 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2616 113)⟩,⟨⟨Z191,(R (R Z4817 u23 23) u87 87),Z191,Z191⟩,⟨(R (R Z1063 u17 17) u23 23),(R (R Z5862 u63 63) u127 127),(R (R Z1063 u17 17) u23 23),(R (R Z1063 u17 17) u23 23)⟩,⟨Z2018,(R (R Z7598 u30 30) u94 94),Z2018,Z2018⟩,(R u120 Z2869 120)⟩,⟨⟨Z366,(R (R Z5028 u63 63) u127 127),Z366,Z366⟩,⟨Z1309,Z6424,Z1309,Z1309⟩,(R u107 Z2229 107),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u107 Z557 107),Z5376,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1487 u30 30),(R (R Z6852 u30 30) u94 94),(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u109 Z2360 109),Z3506⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z932 u81 81),Z5609,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1873,(R (R Z7338 u16 16) u88 88),Z1873,Z1873⟩,Z2681⟩,⟨⟨(R u65 Z239 65),Z4881,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1105,(R (R Z6066 u30 30) u94 94),Z1105,Z1105⟩,⟨Z2064,(R (R (R Z7655 u30 30) u88 88) u94 94),Z2064,Z2064⟩,Z2946⟩,⟨⟨Z397,(R (R Z5223 u23 23) u87 87),Z397,Z397⟩,⟨Z1343,(R (R Z6570 u30 30) u94 94),Z1343,Z1343⟩,(R u43 Z2246 43),Z3326⟩,⟨⟨(R Z612 u92 92),(R (R Z5418 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1517 u94 94),(R Z6936 u92 92),(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u128 Z2481 128),Z3561⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z988 u81 81) u87 87),Z5654,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨(R u109 Z1924 109),Z7406,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2742⟩,⟨⟨(R Z294 u78 78),Z4944,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1212,(R Z6236 u16 16),Z1212,Z1212⟩,⟨Z2093,(R Z7756 u92 92),Z2093,Z2093⟩,(R Z2993 u124 124)⟩,⟨⟨(R u14 Z466 14),(R (R Z5302 u63 63) u127 127),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1401,Z6676,Z1401,Z1401⟩,(R u45 Z2310 45),Z3399⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),(R (R Z5493 u63 63) u127 127),(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z7001 u30 30) u94 94),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,(R u49 Z2523 49),Z3615⟩⟩,⟨⟨⟨Z173,Z4769,Z173,Z173⟩,⟨Z1004,Z5754,Z1004,Z1004⟩,⟨Z1979,(R (R Z7502 u88 88) u92 92),Z1979,Z1979⟩,(R u120 Z2775 120)⟩,⟨⟨Z331,(R (R Z4974 u23 23) u87 87),Z331,Z331⟩,⟨(R Z1279 u17 17),(R Z6312 u92 92),(R Z1279 u17 17),(R Z1279 u17 17)⟩,Z2201,(R (R u60 Z3075 60) u64 64)⟩,⟨⟨(R Z507 u78 78),Z5344,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1421,(R Z6781 u88 88),Z1421,Z1421⟩,(R u109 Z2327 109),Z3460⟩,⟨⟨Z773,(R (R Z5532 u23 23) u87 87),Z773,Z773⟩,⟨Z1772,(R (R Z7140 u30 30) u94 94),Z1772,Z1772⟩,(R u113 Z2555 113),Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3769,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z906 u17 17),(R (R Z5572 u23 23) u87 87),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨Z1840,(R (R Z7295 u16 16) u88 88),Z1840,Z1840⟩,(R u60 Z2636 60)⟩,⟨⟨(R u1 Z200 1),(R (R (R (R Z4825 u23 23) u63 63) u87 87) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1088,(R Z5984 u88 88),Z1088,Z1088⟩,⟨Z2046,(R (R Z7603 u30 30) u94 94),Z2046,Z2046⟩,(R u128 (R u120 Z2877 120) 128)⟩,⟨⟨(R Z375 u16 16),Z5042,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1316,(R (R (R Z6458 u30 30) u88 88) u94 94),Z1316,Z1316⟩,(R u107 Z2234 107),(R u128 Z3195 128)⟩,⟨⟨Z573,Z5382,Z573,Z573⟩,⟨(R Z1491 u30 30),Z6895,(R Z1491 u30 30),(R Z1491 u30 30)⟩,(R u45 (R u43 Z2383 43) 45),Z3524⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3821,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z957 u17 17) u23 23),(R (R Z5616 u63 63) u127 127),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1879,(R (R (R (R Z7353 u16 16) u30 30) u92 92) u94 94),Z1879,Z1879⟩,(R u49 Z2694 49)⟩,⟨⟨(R u14 Z258 14),(R (R Z4897 u63 63) u127 127),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1114,(R Z6106 u16 16),Z1114,Z1114⟩,⟨(R u120 Z2078 120),(R (R (R Z7688 u30 30) u92 92) u94 94),(R u120 Z2078 120),(R u120 Z2078 120)⟩,(R u60 Z2958 60)⟩,⟨⟨(R Z403 u88 88),(R (R Z5233 u23 23) u87 87),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (R Z6576 u30 30) u94 94),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,(R u60 (R u43 Z2250 43) 60),Z3352⟩,⟨⟨(R Z616 u92 92),(R (R Z5425 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1575,(R (R Z6962 u30 30) u94 94),Z1575,Z1575⟩,(R u49 Z2492 49),Z3570⟩⟩,⟨⟨⟨Z141,Z3874,Z141,Z141⟩,⟨Z992,(R (R Z5679 u63 63) u127 127),Z992,Z992⟩,⟨Z1943,(R (R (R Z7425 u30 30) u88 88) u94 94),Z1943,Z1943⟩,(R Z2756 u56 56)⟩,⟨⟨(R Z298 u78 78),(R (R Z4951 u63 63) u127 127),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1222 u23 23),(R (R Z6253 u16 16) u92 92),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z7777 u30 30) u94 94),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2997⟩,⟨⟨Z475,(R (R Z5329 u23 23) u87 87),Z475,Z475⟩,⟨(R Z1408 u92 92),(R Z6715 u16 16),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u109 Z2314 109),Z3432⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R (R Z5509 u23 23) u87 87),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z7005 u30 30) u94 94),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,(R u49 Z2527 49),Z3620⟩⟩,⟨⟨⟨Z177,Z4782,Z177,Z177⟩,⟨Z1008,Z5769,Z1008,Z1008⟩,⟨Z1985,(R (R (R Z7522 u30 30) u92 92) u94 94),Z1985,Z1985⟩,Z2780⟩,⟨⟨(R Z347 u87 87),Z4981,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1284,(R Z6356 u88 88),Z1284,Z1284⟩,Z2205,(R u45 Z3111 45)⟩,⟨⟨Z512,Z5352,Z512,Z512⟩,⟨Z1425,Z6795,Z1425,Z1425⟩,(R u45 Z2331 45),Z3465⟩,⟨⟨Z808,(R (R (R (R Z5541 u23 23) u63 63) u87 87) u127 127),Z808,Z808⟩,⟨(R Z1779 u97 97),(R Z7205 u92 92),(R Z1779 u97 97),(R Z1779 u97 97)⟩,Z2575,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3715,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z813,(R (R Z5549 u23 23) u87 87),Z813,Z813⟩,⟨(R u43 Z1789 43),(R Z7227 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2600⟩,⟨⟨Z184,Z4794,Z184,Z184⟩,⟨Z1031,(R (R Z5801 u63 63) u127 127),Z1031,Z1031⟩,⟨Z1991,(R (R (R Z7569 u30 30) u88 88) u94 94),Z1991,Z1991⟩,(R (R (R Z2811 u23 23) u56 56) u63 63)⟩,⟨⟨Z354,Z4997,Z354,Z354⟩,⟨Z1293,(R (R Z6368 u30 30) u94 94),Z1293,Z1293⟩,(R u43 Z2222 43),(R u109 Z3141 109)⟩,⟨⟨(R u107 Z542 107),(R (R Z5362 u63 63) u127 127),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1430,(R Z6824 u88 88),Z1430,Z1430⟩,(R u45 (R u14 Z2336 14) 45),Z3493⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z923,Z5588,Z923,Z923⟩,⟨Z1856,(R (R (R Z7311 u16 16) u30 30) u94 94),Z1856,Z1856⟩,(R u120 Z2661 120)⟩,⟨⟨(R u65 Z225 65),(R (R Z4848 u63 63) u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1094 u81 81) u87 87),(R (R Z5996 u30 30) u94 94),(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨Z2051,(R (R (R (R Z7643 u30 30) u88 88) u92 92) u94 94),Z2051,Z2051⟩,(R u49 Z2902 49)⟩,⟨⟨Z383,(R (R Z5194 u23 23) u87 87),Z383,Z383⟩,⟨Z1327,Z6522,Z1327,Z1327⟩,(R u107 Z2239 107),(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩,⟨⟨(R Z590 u16 16),Z5398,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1507,Z6915,Z1507,Z1507⟩,(R u109 (R u107 Z2421 107) 109),Z3547⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3854,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,Z5627,Z971,Z971⟩,⟨Z1887,(R (R (R Z7364 u16 16) u30 30) u94 94),Z1887,Z1887⟩,(R u113 Z2714 113)⟩,⟨⟨Z276,Z4925,Z276,Z276⟩,⟨Z1140,Z6148,Z1140,Z1140⟩,⟨(R u120 Z2085 120),(R (R Z7703 u30 30) u94 94),(R u120 Z2085 120),(R u120 Z2085 120)⟩,Z2971⟩,⟨⟨(R u65 Z437 65),Z5256,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1365,(R (R Z6584 u30 30) u94 94),Z1365,Z1365⟩,(R u107 Z2272 107),Z3373⟩,⟨⟨(R u45 Z634 45),Z5437,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1601,(R Z6982 u92 92),Z1601,Z1601⟩,(R u113 Z2507 113),Z3581⟩⟩,⟨⟨⟨Z162,Z3881,Z162,Z162⟩,⟨Z997,Z5700,Z997,Z997⟩,⟨Z1962,(R Z7447 u92 92),Z1962,Z1962⟩,Z2768⟩,⟨⟨Z318,Z4960,Z318,Z318⟩,⟨(R Z1227 u56 56),(R (R (R Z6260 u16 16) u30 30) u94 94),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2175,(R (R Z7791 u30 30) u94 94),Z2175,Z2175⟩,(R u107 Z3041 107)⟩,⟨⟨Z489,(R (R Z5334 u23 23) u87 87),Z489,Z489⟩,⟨Z1414,(R (R Z6739 u30 30) u94 94),Z1414,Z1414⟩,(R u109 Z2320 109),Z3439⟩,⟨⟨(R Z748 u16 16),(R (R (R (R Z5520 u23 23) u63 63) u87 87) u127 127),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R (R Z7056 u16 16) u88 88),Z1742,Z1742⟩,(R u49 Z2532 49),Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3756,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z825 u78 78),(R (R Z5554 u23 23) u87 87),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u107 Z1818 107),(R Z7236 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2605 113)⟩,⟨⟨Z188,(R (R Z4813 u23 23) u87 87),Z188,Z188⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z5827 u63 63) u127 127),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1995,(R Z7593 u92 92),Z1995,Z1995⟩,(R (R Z2839 u87 87) u127 127)⟩,⟨⟨Z360,(R (R Z5020 u63 63) u127 127),Z360,Z360⟩,⟨(R Z1305 u81 81),Z6390,(R Z1305 u81 81),(R Z1305 u81 81)⟩,(R u107 Z2226 107),Z3158⟩,⟨⟨(R u107 Z551 107),Z5373,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1434,(R (R Z6849 u30 30) u94 94),Z1434,Z1434⟩,(R u109 Z2356 109),Z3500⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3800,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z928,Z5600,Z928,Z928⟩,⟨Z1862,(R (R (R Z7333 u16 16) u88 88) u92 92),Z1862,Z1862⟩,Z2670⟩,⟨⟨(R u65 Z232 65),(R (R Z4867 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1099,Z6016,Z1099,Z1099⟩,⟨Z2058,(R (R (R Z7652 u30 30) u88 88) u94 94),Z2058,Z2058⟩,(R u113 Z2934 113)⟩,⟨⟨Z390,Z5209,Z390,Z390⟩,⟨(R Z1333 u30 30),(R Z6552 u92 92),(R Z1333 u30 30),(R Z1333 u30 30)⟩,(R u43 Z2243 43),Z3323⟩,⟨⟨Z602,Z5410,Z602,Z602⟩,⟨(R Z1514 u94 94),(R (R (R Z6923 u16 16) u30 30) u94 94),(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R (R Z2459 u16 16) u64 64),Z3555⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z984 u81 81) u87 87),(R (R Z5642 u63 63) u127 127),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R u45 Z1892 45),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R u113 Z2726 113)⟩,⟨⟨Z286,Z4939,Z286,Z286⟩,⟨(R (R Z1145 u88 88) u94 94),(R Z6194 u92 92),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z2090,(R (R (R Z7737 u30 30) u92 92) u94 94),Z2090,Z2090⟩,Z2990⟩,⟨⟨Z459,(R (R Z5284 u63 63) u127 127),Z459,Z459⟩,⟨Z1397,(R (R Z6592 u30 30) u94 94),Z1397,Z1397⟩,(R u45 Z2300 45),Z3385⟩,⟨⟨(R u109 Z663 109),(R (R Z5463 u63 63) u127 127),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1621 u127 127),(R Z6995 u92 92),(R Z1621 u127 127),(R Z1621 u127 127)⟩,(R u113 Z2515 113),Z3609⟩⟩,⟨⟨⟨Z166,Z4740,Z166,Z166⟩,⟨Z1001,(R (R Z5731 u63 63) u127 127),Z1001,Z1001⟩,⟨Z1968,(R (R Z7456 u30 30) u94 94),Z1968,Z1968⟩,(R u120 Z2772 120)⟩,⟨⟨(R Z325 u23 23),(R (R Z4968 u23 23) u87 87),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R Z1275 u17 17),Z6296,(R Z1275 u17 17),(R Z1275 u17 17)⟩,Z2195,(R u60 Z3067 60)⟩,⟨⟨Z501,Z5340,Z501,Z501⟩,⟨Z1418,(R (R (R Z6770 u16 16) u30 30) u94 94),Z1418,Z1418⟩,(R u109 Z2324 109),Z3455⟩,⟨⟨Z758,(R (R Z5527 u23 23) u87 87),Z758,Z758⟩,⟨Z1768,(R (R (R Z7128 u30 30) u92 92) u94 94),Z1768,Z1768⟩,(R u113 Z2552 113),Z3672⟩⟩⟩,⟨⟨⟨⟨Z35,Z3762,Z35,Z35⟩,⟨Z883,(R (R Z5567 u23 23) u87 87),Z883,Z883⟩,⟨(R u107 Z1830 107),(R (R Z7261 u30 30) u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2617 113)⟩,⟨⟨Z192,(R (R Z4819 u23 23) u87 87),Z192,Z192⟩,⟨(R (R Z1065 u17 17) u23 23),Z5962,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z2041,(R (R Z7599 u30 30) u94 94),Z2041,Z2041⟩,(R u128 (R u120 Z2871 120) 128)⟩,⟨⟨Z369,Z5031,Z369,Z369⟩,⟨Z1310,Z6444,Z1310,Z1310⟩,(R u107 Z2230 107),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u107 Z558 107),Z5377,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1488 u30 30),(R Z6885 u16 16),(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u109 Z2361 109),Z3517⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3816,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z933 u81 81),Z5611,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1875,(R (R Z7339 u16 16) u88 88),Z1875,Z1875⟩,(R u49 Z2682 49)⟩,⟨⟨Z247,(R (R Z4882 u63 63) u127 127),Z247,Z247⟩,⟨Z1107,(R (R Z6068 u30 30) u94 94),Z1107,Z1107⟩,⟨Z2067,(R (R (R Z7656 u30 30) u88 88) u94 94),Z2067,Z2067⟩,(R u60 Z2947 60)⟩,⟨⟨(R Z400 u88 88),(R (R Z5224 u23 23) u87 87),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1353,(R (R Z6572 u30 30) u94 94),Z1353,Z1353⟩,(R u43 Z2247 43),Z3328⟩,⟨⟨Z613,(R (R Z5419 u23 23) u87 87),Z613,Z613⟩,⟨Z1518,(R (R Z6937 u30 30) u94 94),Z1518,Z1518⟩,Z2483,Z3564⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z989,Z5655,Z989,Z989⟩,⟨(R u109 Z1925 109),(R Z7413 u92 92),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2743⟩,⟨⟨(R Z295 u78 78),Z4946,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1213,(R Z6238 u16 16),Z1213,Z1213⟩,⟨(R u120 Z2094 120),(R (R Z7770 u30 30) u94 94),(R u120 Z2094 120),(R u120 Z2094 120)⟩,(R Z2994 u124 124)⟩,⟨⟨(R u14 Z470 14),(R (R Z5312 u63 63) u127 127),(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1403,Z6692,Z1403,Z1403⟩,(R u45 Z2311 45),Z3412⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z5498 u63 63) u127 127),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨Z1625,(R (R Z7002 u30 30) u94 94),Z1625,Z1625⟩,(R u49 Z2524 49),Z3616⟩⟩,⟨⟨⟨Z174,(R (R Z4770 u23 23) u87 87),Z174,Z174⟩,⟨Z1005,Z5756,Z1005,Z1005⟩,⟨Z1981,(R (R (R Z7503 u30 30) u88 88) u94 94),Z1981,Z1981⟩,(R u120 Z2776 120)⟩,⟨⟨Z333,(R (R Z4977 u23 23) u87 87),Z333,Z333⟩,⟨(R Z1280 u17 17),(R (R Z6314 u30 30) u94 94),(R Z1280 u17 17),(R Z1280 u17 17)⟩,Z2202,(R (R u60 Z3077 60) u64 64)⟩,⟨⟨(R Z508 u78 78),Z5347,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 Z1422 60),(R (R Z6784 u30 30) u94 94),(R u60 Z1422 60),(R u60 Z1422 60)⟩,(R u109 Z2328 109),Z3462⟩,⟨⟨Z774,(R (R Z5534 u23 23) u87 87),Z774,Z774⟩,⟨Z1774,(R (R Z7141 u30 30) u94 94),Z1774,Z1774⟩,(R u113 Z2556 113),Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3771,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z907 u17 17),(R (R (R (R Z5576 u23 23) u63 63) u87 87) u127 127),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1847,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1847,Z1847⟩,(R u60 Z2642 60)⟩,⟨⟨(R u1 Z201 1),Z4826,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1089 u81 81) u87 87),Z5986,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z2047,(R (R Z7633 u88 88) u92 92),Z2047,Z2047⟩,(R u120 Z2878 120)⟩,⟨⟨(R Z377 u16 16),(R (R Z5046 u63 63) u127 127),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1317,(R (R (R Z6460 u30 30) u88 88) u94 94),Z1317,Z1317⟩,(R u107 Z2235 107),(R Z3209 u94 94)⟩,⟨⟨Z579,Z5383,Z579,Z579⟩,⟨Z1503,(R Z6905 u88 88),Z1503,Z1503⟩,(R u45 (R u43 Z2393 43) 45),Z3525⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3823,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z958 u17 17) u23 23),Z5619,(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨Z1882,(R (R Z7355 u16 16) u92 92),Z1882,Z1882⟩,(R u49 Z2700 49)⟩,⟨⟨(R u14 Z261 14),(R (R Z4903 u63 63) u127 127),(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1120 u30 30),(R Z6108 u16 16),(R Z1120 u30 30),(R Z1120 u30 30)⟩,⟨(R u120 Z2081 120),(R Z7691 u92 92),(R u120 Z2081 120),(R u120 Z2081 120)⟩,(R u60 Z2959 60)⟩,⟨⟨(R Z404 u88 88),(R (R (R (R Z5234 u23 23) u63 63) u87 87) u127 127),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z6577 u30 30) u94 94),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u43 Z2251 43),Z3353⟩,⟨⟨(R Z617 u92 92),(R (R Z5429 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1578,(R Z6971 u88 88),Z1578,Z1578⟩,(R u49 Z2495 49),Z3572⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨Z993,Z5682,Z993,Z993⟩,⟨Z1953,(R Z7429 u88 88),Z1953,Z1953⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z299 u78 78),(R (R Z4952 u23 23) u87 87),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z6254 u16 16) u92 92),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z7778 u30 30) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R Z2998 u124 124)⟩,⟨⟨(R u14 Z477 14),(R (R Z5330 u23 23) u87 87),(R u14 Z477 14),(R u14 Z477 14)⟩,⟨(R Z1409 u92 92),(R Z6719 u88 88),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u109 Z2315 109),Z3433⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R (R Z5510 u23 23) u87 87),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z7006 u30 30) u94 94),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,(R u49 Z2528 49),Z3632⟩⟩,⟨⟨⟨Z178,(R (R Z4783 u63 63) u127 127),Z178,Z178⟩,⟨Z1009,(R (R Z5773 u63 63) u127 127),Z1009,Z1009⟩,⟨Z1986,(R Z7525 u92 92),Z1986,Z1986⟩,Z2785⟩,⟨⟨Z348,Z4982,Z348,Z348⟩,⟨Z1286,Z6358,Z1286,Z1286⟩,Z2206,(R u45 Z3113 45)⟩,⟨⟨(R u43 Z519 43),Z5353,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u60 Z1426 60),(R Z6796 u92 92),(R u60 Z1426 60),(R u60 Z1426 60)⟩,(R u45 Z2332 45),Z3467⟩,⟨⟨Z809,(R (R Z5542 u23 23) u87 87),Z809,Z809⟩,⟨(R Z1780 u97 97),Z7216,(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u49 Z2576 49),Z3708⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25230 ok25230)
