import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s13019 : Store4 := (node (node (node (node (node (lf 155655) (lf 34638576082975) (lf 3318163) (lf 14161084424)) (node (lf 112159649513604) (lf 130305886871749) (lf 3449251) (lf 1310780)) (node (lf 3959676955) (lf 974871) (lf 83570937561112) (lf 3959676955)) (node (lf 4093943821) (lf 1892455) (lf 954863182198341686) (lf 4093943821))) (node (node (lf 4630683653) (lf 1613893) (lf 3326245) (lf 14161576004)) (node (lf 149534520999944) (lf 114912858267791) (lf 13086752814) (lf 11408998442)) (node (lf 10738630796) (lf 8120967257) (lf 900806793335734302) (lf 10738630796)) (node (lf 8929061901273685835922) (lf 1049465172316979368) (lf 927843783054721082) (lf 8929061901273685835922))) (node (node (lf 13355786375) (lf 57729796874309) (lf 3195205) (lf 129751499767816)) (node (lf 14295441557) (lf 62128917192781) (lf 7516717091) (lf 129755123646526)) (node (lf 1351843) (lf 14094516378) (lf 100059853537326) (lf 1351843)) (node (lf 9076626847213796245654) (lf 131407344877774) (lf 109958679560256) (lf 9076626847213796245654))) (node (node (lf 110512261243017) (lf 1663051) (lf 3440993) (lf 10738581518)) (node (lf 12282224791) (lf 1728659) (lf 837753101091291160) (lf 12282224791)) (node (lf 128104447402149) (lf 1925351) (lf 927851479636181038) (lf 128104447402149)) (node (lf 34638710399019) (lf 8121147447) (lf 954873079682203720) (lf 34638710399019)))) (node (node (node (lf 1597573) (lf 12819325087) (lf 3457297) (lf 14161182740)) (node (lf 5301985295) (lf 114912724033677) (lf 3219847) (lf 15839002732)) (node (lf 1532059) (lf 2023641) (lf 86865713938462) (lf 1532059)) (node (lf 25841409253391) (lf 16040911015) (lf 7822320307239519846454) (lf 25841409253391))) (node (node (lf 13221568645) (lf 97926681115943859833552900) (lf 3195187) (lf 15973638254)) (node (lf 149538950184968) (lf 1071971074416656582) (lf 13087211566) (lf 127554758180906)) (node (lf 10551960982613777399822) (lf 8120901657) (lf 86868935573534) (lf 10551960982613777399822)) (node (lf 12416491669) (lf 16040943819) (lf 7600959380553625829434) (lf 12416491669))) (node (node (lf 7305658333200028598407) (lf 99135754527527676485877828) (lf 3424585) (lf 78074720927756)) (node (lf 1237015) (lf 6510223433) (lf 13087211584) (lf 129756331606096)) (node (lf 10773348921001831055364) (lf 794719) (lf 100063074762798) (lf 10773348921001831055364)) (node (lf 66524816023607) (lf 1657386792662138960) (lf 113257751363648) (lf 66524816023607))) (node (node (lf 10403029131) (lf 15772262603) (lf 3539297) (lf 114358739402766)) (node (lf 10330573011789929414664) (lf 102762089264516544363790356) (lf 7600959361861928157208) (lf 10330573011789929414664)) (node (lf 3959808043) (lf 8929278100447367282850) (lf 954875276826345518) (lf 3959808043)) (node (lf 104466155389082) (lf 2023607) (lf 109959216758856) (lf 104466155389082)))) (node (node (node (lf 1204363) (lf 1441187619047702584) (lf 3293461) (lf 950373881590972452)) (node (lf 927828394254614662) (lf 936861435992506508) (lf 89620399128600) (lf 114359947362364)) (node (lf 12550627467) (lf 1728663) (lf 7379517371482252951582) (lf 12550627467)) (node (lf 32439284424723) (lf 66528037642313) (lf 7822338321638029361206) (lf 32439284424723))) (node (node (lf 11074183301) (lf 8412670170696942895236) (lf 3350935) (lf 950373883738456132)) (node (lf 7748434236364146507923) (lf 1712209) (lf 100066497790006) (lf 11945869362)) (node (lf 855771900802187414) (lf 119311240331416) (lf 6863008542915004121128) (lf 855771900802187414)) (node (lf 101167016476820) (lf 7584194637) (lf 7822338323837052616762) (lf 101167016476820))) (node (node (lf 4899151881) (lf 128107132035269) (lf 3457359) (lf 93467883945996)) (node (lf 3691241495) (lf 114912791199944) (lf 711652311524687896) (lf 1044942872669356092)) (node (lf 56628540203047) (lf 12986944728738600517712) (lf 927843783054671918) (lf 56628540203047)) (node (lf 66524816023593) (lf 2007157) (lf 8053981248) (lf 66524816023593))) (node (node (lf 11476787339) (lf 15772246155) (lf 3285391) (lf 9932603412)) (node (lf 101715631349911) (lf 972894631594852500) (lf 900803496411463704) (lf 101715631349911)) (node (lf 1053944578863022218) (lf 15906709733) (lf 837769590544482358) (lf 1053944578863022218)) (node (lf 35738356244535) (lf 13872496543863466033208) (lf 954875278705459276) (lf 35738356244535)))) (node (node (node (lf 7158066364012550996100) (lf 565315) (lf 3359007) (lf 14161428530)) (node (lf 1006739465) (lf 100948774286038799349235726) (lf 954870333990141982) (lf 127554355527716)) (node (lf 10805747853) (lf 6510288981) (lf 900806791725056030) (lf 10805747853)) (node (lf 12282388627) (lf 108807751456828358694338600) (lf 100063075106870) (lf 12282388627))) (node (node (lf 4764803079) (lf 13893181639) (lf 3506497) (lf 90169080578056)) (node (lf 1243039678253408260) (lf 7583965263) (lf 107214866743354) (lf 13959299132)) (node (lf 303139) (lf 614427) (lf 92366493450280) (lf 303139)) (node (lf 31339772796967) (lf 1957999) (lf 918844280247222336) (lf 31339772796967))) (node (node (lf 110511187370119) (lf 8560226109437932765320) (lf 3359063) (lf 114358605185036)) (node (lf 12282175639) (lf 696403) (lf 7379517368183718068248) (lf 12282175639)) (node (lf 31338833174537) (lf 106994141370981130044981282) (lf 112155286831150) (lf 31338833174537)) (node (lf 12416639129) (lf 2007283) (lf 7822347338732888768584) (lf 12416639129))) (node (node (lf 1155085) (lf 100344237589254090412032012) (lf 3277173) (lf 936838893184614436)) (node (lf 7969822190145161576596) (lf 974937) (lf 954846690329395224) (lf 7969822190145161576596)) (node (lf 7315218469) (lf 15906676901) (lf 837769593765707830) (lf 7315218469)) (node (lf 35738356211743) (lf 1999084) (lf 113257751642190) (lf 35738356211743))))) (node (node (node (node (lf 1106053) (lf 34638307647519) (lf 3547567) (lf 14161117196)) (node (lf 1171471) (lf 112713566560397) (lf 3506553) (lf 12751994942)) (node (lf 1302683) (lf 103367511432038938879508502) (lf 83570937692184) (lf 1302683)) (node (lf 7315365925) (lf 7047274567) (lf 100063074844726) (lf 7315365925))) (node (node (lf 9463472261) (lf 46734412161093) (lf 3162407) (lf 14161674320)) (node (lf 1225023080049508360) (lf 131405666967695) (lf 109964249595950) (lf 104465013653546)) (node (lf 1302559) (lf 6510288921) (lf 900806794409476126) (lf 1302559)) (node (lf 12416606373) (lf 16040960235) (lf 954865381221597242) (lf 12416606373))) (node (node (lf 10134610055) (lf 44535120437257) (lf 3260741) (lf 882780298319200264)) (node (lf 10268876933) (lf 6510223437) (lf 10939662400) (lf 114362363281476)) (node (lf 1368227) (lf 6510321749) (lf 900819985864507438) (lf 1368227)) (node (lf 9076653869361651826838) (lf 62129856946281) (lf 109959216431168) (lf 9076653869361651826838))) (node (node (lf 900803497552822404) (lf 5302231115) (lf 3473761) (lf 936836692953399310)) (node (lf 12282159239) (lf 1744981) (lf 837753101628162072) (lf 12282159239)) (node (lf 101716168319113) (lf 1990891) (lf 109957605818414) (lf 101716168319113)) (node (lf 33539064487979) (lf 2023667) (lf 954873080219074632) (lf 33539064487979)))) (node (node (node (lf 1138823) (lf 12819292319) (lf 3522833) (lf 1728672)) (node (lf 113810124955787) (lf 130306155323533) (lf 3416479) (lf 16375873652)) (node (lf 10671579283) (lf 1777815) (lf 900806791724908574) (lf 10671579283)) (node (lf 61026049810471) (lf 9076870068535266164902) (lf 900819987475267638) (lf 61026049810471))) (node (node (lf 10000375941) (lf 117111747322053) (lf 3326259) (lf 16376291444)) (node (lf 3422724115) (lf 936862535504150670) (lf 837769597188259894) (lf 129753781469226)) (node (lf 10551960982613777367054) (lf 14564368585) (lf 819747494782418984) (lf 10551960982613777367054)) (node (lf 16443187365) (lf 16040943787) (lf 900822186498523194) (lf 16443187365))) (node (node (lf 1122313) (lf 99135164195684672269221896) (lf 3457353) (lf 81373255860236)) (node (lf 2080579607) (lf 7583965257) (lf 109962102440008) (lf 134154378182736)) (node (lf 15369314469) (lf 778319) (lf 102258876825646) (lf 15369314469)) (node (lf 31339772715033) (lf 1657386792527921232) (lf 116555749425216) (lf 31339772715033))) (node (node (lf 11476770955) (lf 13758980235) (lf 3309923) (lf 129751902421006)) (node (lf 10330573028832560988180) (lf 102762974726248130400632852) (lf 7822320290746845429784) (lf 10330573028832560988180)) (node (lf 102266058326154) (lf 7852597349) (lf 113257751363630) (lf 102266058326154)) (node (lf 102816283967642) (lf 66528306077753) (lf 927853679867445324) (lf 102816283967642)))) (node (node (node (lf 1335435) (lf 175926223028284) (lf 3424537) (lf 14161330214)) (node (lf 113259295359110) (lf 1062963875027697804) (lf 107212987285534) (lf 93469494558756)) (node (lf 10805797013) (lf 1630359) (lf 819742001116659742) (lf 10805797013)) (node (lf 63225878470707) (lf 66528037642281) (lf 918834387058524214) (lf 63225878470707))) (node (node (lf 13221666949) (lf 8412670172895966150788) (lf 3375425) (lf 76974940848136)) (node (lf 1220629) (lf 53331750412365) (lf 107214598438966) (lf 12348522552)) (node (lf 855771350710796430) (lf 761931) (lf 7527091329569755938856) (lf 855771350710796430)) (node (lf 134152768077972) (lf 15906726093) (lf 918836586081779770) (lf 134152768077972))) (node (node (lf 40134926082057) (lf 128107132035209) (lf 3539279) (lf 9395732492)) (node (lf 10268893331) (lf 14027440332) (lf 900803493190025240) (lf 1044949469739221052)) (node (lf 88859811084653856798556166) (lf 1585320401457348696) (lf 954865381221548078) (lf 88859811084653856798556166)) (node (lf 66524816023577) (lf 66528306159701) (lf 7822338331533634011208) (lf 66524816023577))) (node (node (lf 13624270987) (lf 8634004080183119200394) (lf 3457393) (lf 114359142055956)) (node (lf 101715631349909) (lf 1098997070630109332) (lf 7822338305145354944536) (lf 101715631349909)) (node (lf 1053944578863022218) (lf 15638241445) (lf 7379535399074901999670) (lf 1053944578863022218)) (node (lf 35738356244527) (lf 13872496543862660726840) (lf 954875279242330188) (lf 35738356244527)))) (node (node (node (lf 1409359877) (lf 1614019) (lf 3473695) (lf 14161477688)) (node (lf 5435940877) (lf 100949364644900102929465358) (lf 107212987695134) (lf 129753378816036)) (node (lf 10738679956) (lf 8120901717) (lf 86868935311390) (lf 10738679956)) (node (lf 16308953267) (lf 128108608430249) (lf 100063612108854) (lf 16308953267))) (node (node (lf 2617368583) (lf 13490512007) (lf 3522881) (lf 93467615510536)) (node (lf 10268876947) (lf 53331750395977) (lf 107214866874426) (lf 15570108476)) (node (lf 319523) (lf 1728715) (lf 900812290893873192) (lf 319523)) (node (lf 93696104730989123407855638) (lf 62129856700463) (lf 927851479636181056) (lf 93696104730989123407855638))) (node (node (lf 110512261111943) (lf 8560262138234951729288) (lf 3318163) (lf 127552744914956)) (node (lf 10671546515) (lf 1745107) (lf 819738702581776408) (lf 10671546515)) (node (lf 57727112241161) (lf 1892581) (lf 116553870213166) (lf 57727112241161)) (node (lf 101717107875993) (lf 2007269) (lf 927851480844189768) (lf 101717107875993))) (node (node (lf 630797) (lf 100344827939109294114947084) (lf 3309941) (lf 11409817642)) (node (lf 7969822186296669536392) (lf 729111) (lf 954846691403137048) (lf 7969822186296669536392)) (node (lf 4093992973) (lf 16443547845) (lf 900819985864589366) (lf 4093992973)) (node (lf 35738356146207) (lf 2023615) (lf 116556286394452) (lf 35738356146207))))) (node (node (node (node (lf 1138821) (lf 105015911309471) (lf 3211529) (lf 116009215311886)) (node (lf 3154370575) (lf 130305886871693) (lf 3539321) (lf 13154648132)) (node (lf 1269907) (lf 1777875) (lf 819741997224280094) (lf 1269907)) (node (lf 7315169293) (lf 7047274535) (lf 100063611715638) (lf 7315169293))) (node (node (lf 10000343173) (lf 97926681079912863791333380) (lf 3211559) (lf 15570985064)) (node (lf 149538950201356) (lf 113813078204559) (lf 13087014958) (lf 107763548586026)) (node (lf 10551960965571011592206) (lf 8120901705) (lf 900806794946347038) (lf 10551960965571011592206)) (node (lf 12013838485) (lf 15906726091) (lf 102262098100282) (lf 12013838485))) (node (node (lf 11208351879) (lf 57729259970569) (lf 3342661) (lf 936823494652952584)) (node (lf 1220741) (lf 7583965261) (lf 7516741696) (lf 129755526299716)) (node (lf 1400995) (lf 6510321741) (lf 918834384642424878) (lf 1400995)) (node (lf 1515577) (lf 62129856946257) (lf 954875276826345536) (lf 1515577))) (node (node (lf 900812293645844612) (lf 7181279307) (lf 3490145) (lf 93468018163726)) (node (lf 1253401) (lf 64327135043605) (lf 900803493190172696) (lf 1253401)) (node (lf 128105521160357) (lf 1925315) (lf 109958679560238) (lf 128105521160357)) (node (lf 105015911276715) (lf 16577880247) (lf 109958679756872) (lf 105015911276715)))) (node (node (node (lf 1204359) (lf 105015844192414) (lf 3195157) (lf 116012436684880)) (node (lf 113810124955783) (lf 130305886822541) (lf 3383707) (lf 101165807665208)) (node (lf 12550660251) (lf 1728711) (lf 6863008537417445982238) (lf 12550660251)) (node (lf 11142328850567594819598) (lf 1908841) (lf 900819988549009462) (lf 11142328850567594819598))) (node (node (lf 11074117765) (lf 112713432342661) (lf 3359031) (lf 116012436029500)) (node (lf 10403094675) (lf 1071971074416656526) (lf 878304194132918326) (lf 134151828045866)) (node (lf 88521357615247) (lf 14564368537) (lf 837761893560336424) (lf 88521357615247)) (node (lf 16443187349) (lf 15772246187) (lf 900822187572265018) (lf 16443187349))) (node (node (lf 1677795333) (lf 99135754527527676485877768) (lf 3391821) (lf 10738565132)) (node (lf 3691192343) (lf 7584096337) (lf 116561319755860) (lf 7674728341350577111096)) (node (lf 1026913085091496068) (lf 778271) (lf 900822184887795758) (lf 1026913085091496068)) (node (lf 66524279136297) (lf 7852679219) (lf 116556286296128) (lf 66524279136297))) (node (node (lf 13624254603) (lf 15772278987) (lf 3211625) (lf 10738630676)) (node (lf 10330573028832560988168) (lf 134704470204565) (lf 900803494800850968) (lf 10330573028832560988168)) (node (lf 128655344099490) (lf 7852564549) (lf 116555749425198) (lf 128655344099490)) (node (lf 4362575931) (lf 13872496543863466164312) (lf 927853680941187148) (lf 4362575931)))) (node (node (node (lf 1597579) (lf 175926223028280) (lf 3490073) (lf 14161362986)) (node (lf 113260302033034) (lf 1062962225558880396) (lf 878304192522305566) (lf 11006345252)) (node (lf 10805797005) (lf 2023575) (lf 837756396404949022) (lf 10805797005)) (node (lf 11289920815357025861650) (lf 66527500509225) (lf 927841586313281590) (lf 11289920815357025861650))) (node (node (lf 13221798021) (lf 1630279) (lf 3440961) (lf 78074452492296)) (node (lf 1243006692703223812) (lf 5436465229) (lf 102265520652346) (lf 12751192124)) (node (lf 10805829785) (lf 761883) (lf 819747498674798632) (lf 10805829785)) (node (lf 134152365310100) (lf 15906676941) (lf 954865383100809274) (lf 134152365310100))) (node (node (lf 79791760605869319544422404) (lf 8560262142083443769540) (lf 3391829) (lf 104463000387596)) (node (lf 10671562903) (lf 14027440328) (lf 83570400280600) (lf 10671562903)) (node (lf 100616656707719) (lf 1585320401457348688) (lf 102262098051118) (lf 100616656707719)) (node (lf 66524279021593) (lf 1675405039932162148) (lf 918844281589432392) (lf 66524279021593))) (node (node (lf 11476885643) (lf 1679437) (lf 3482023) (lf 129752305074196)) (node (lf 119309428072601) (lf 1098995421161226388) (lf 918817894384107544) (lf 119309428072601)) (node (lf 4093992997) (lf 16443613413) (lf 7527109351664846848054) (lf 4093992997)) (node (lf 35738356244511) (lf 13872496542763149099064) (lf 112157703012428) (lf 35738356244511)))) (node (node (node (lf 4630618117) (lf 1630403) (lf 3490079) (lf 1728572)) (node (lf 5435940873) (lf 100949364644900102929432590) (lf 107214597963822) (lf 11140562982)) (node (lf 10738679948) (lf 5973385241) (lf 7600959365160463040542) (lf 10738679948)) (node (lf 12550824083) (lf 128108474212521) (lf 900822184887844922) (lf 12550824083))) (node (node (lf 9597689991) (lf 13893165191) (lf 3547567) (lf 9127297032)) (node (lf 1220755) (lf 62127843418185) (lf 107214866939962) (lf 15838576700)) (node (lf 352291) (lf 1728667) (lf 900812291967615016) (lf 352291)) (node (lf 93696104730989123407757334) (lf 16040943823) (lf 954873077803057216) (lf 93696104730989123407757334))) (node (node (lf 92919001325701) (lf 8560262142083443769480) (lf 3375457) (lf 129751768203276)) (node (lf 12282159251) (lf 1728707) (lf 837753097870065688) (lf 12282159251)) (node (lf 57727112224777) (lf 1925349) (lf 7516717102) (lf 57727112224777)) (node (lf 12416524441) (lf 2007253) (lf 927851481917931592) (lf 12416524441))) (node (node (lf 13758472331) (lf 130306155323595) (lf 3408249) (lf 936842191719497770)) (node (lf 7969822190145161560200) (lf 974919) (lf 954846691940007960) (lf 7969822190145161560200)) (node (lf 7315365931) (lf 16443547813) (lf 918834384642506806) (lf 7315365931)) (node (lf 34638576148527) (lf 1958079) (lf 116556286525524) (lf 34638576148527))))) (node (node (node (node (lf 1204357) (lf 12819325111) (lf 3375377) (lf 14161133582)) (node (lf 5301854223) (lf 130306155323589) (lf 3187075) (lf 13959954512)) (node (lf 1269899) (lf 1777863) (lf 837756396002197534) (lf 1269899)) (node (lf 7315365901) (lf 16040927463) (lf 7600959378354602573878) (lf 7315365901))) (node (node (lf 11074084997) (lf 97926681115941660810297348) (lf 3359023) (lf 15839420524)) (node (lf 149538950201352) (lf 131405532717199) (lf 13087146030) (lf 114360618450986)) (node (lf 10551960982613777399830) (lf 5973286937) (lf 7822338308443889827870) (lf 10551960982613777399830)) (node (lf 16443138213) (lf 15906726059) (lf 7527172404258653405242) (lf 16443138213))) (node (node (lf 13355835527) (lf 57729796874249) (lf 3293511) (lf 1044909887320457224)) (node (lf 1745045) (lf 62128917192777) (lf 13087146048) (lf 127557308317776)) (node (lf 1466531) (lf 6241820749) (lf 954863182198259758) (lf 1466531)) (node (lf 35737953558553) (lf 1657386792662171728) (lf 112157702848576) (lf 35737953558553))) (node (node (lf 9597722763) (lf 13893214411) (lf 3514795) (lf 9529950222)) (node (lf 31337759285257) (lf 102762974726248130400632900) (lf 83570400428056) (lf 31337759285257)) (node (lf 128104447385737) (lf 1925283) (lf 109959216431150) (lf 128104447385737)) (node (lf 104466155454618) (lf 2023655) (lf 109959216627784) (lf 104466155454618)))) (node (node (node (lf 1597575) (lf 35738356260921) (lf 3277077) (lf 14161313828)) (node (lf 86871016292486) (lf 1062963875027697860) (lf 107212584632344) (lf 104464342564924)) (node (lf 12550627475) (lf 2023635) (lf 819741997895434270) (lf 12550627475)) (node (lf 1466419) (lf 66528037642341) (lf 900819989085880374) (lf 1466419))) (node (node (lf 13221601413) (lf 8412634141899923931268) (lf 3424567) (lf 950373883335802942)) (node (lf 12013756563) (lf 1071970524325265550) (lf 107214598045750) (lf 7674728333653995716650)) (node (lf 105014166282383) (lf 14564270233) (lf 900812289283047464) (lf 105014166282383)) (node (lf 16443023509) (lf 1941613) (lf 900822188109135930) (lf 16443023509))) (node (node (lf 2751668233) (lf 99135754527527676485861384) (lf 3359055) (lf 90169349013516)) (node (lf 2080563219) (lf 114912858317001) (lf 7379409281792660979736) (lf 936856480001851452)) (node (lf 1368103) (lf 12986944728738600517712) (lf 918836583665713198) (lf 1368103)) (node (lf 66524279136281) (lf 1108019665060905138) (lf 7516979264) (lf 66524279136281))) (node (node (lf 10403045515) (lf 13893197963) (lf 3342697) (lf 93468420816916)) (node (lf 88520954929301) (lf 1098997070630109380) (lf 900803495874592792) (lf 88520954929301)) (node (lf 128654337392778) (lf 7852564517) (lf 7516979246) (lf 128654337392778)) (node (lf 1564735) (lf 13872496543863466164280) (lf 954875277631717452) (lf 1564735)))) (node (node (node (lf 1597587) (lf 175926223011896) (lf 3522841) (lf 950373881993625642)) (node (lf 113260302033030) (lf 1062963875027648652) (lf 107212987432990) (lf 114360215797796)) (node (lf 10403094669) (lf 1108004269683425430) (lf 7379535385880762466334) (lf 10403094669)) (node (lf 12550856883) (lf 108807456308923179341512744) (lf 954863184077553718) (lf 12550856883))) (node (node (lf 2617319431) (lf 98531217785703672605851654) (lf 3473729) (lf 10738532360)) (node (lf 1243039678052057092) (lf 6510223439) (lf 107214866481210) (lf 13153894460)) (node (lf 10805821592) (lf 680011) (lf 837761893963087912) (lf 10805821592)) (node (lf 134152767963284) (lf 130307833233612) (lf 102262098362426) (lf 134152767963284))) (node (node (lf 92919001325703) (lf 7969930299079227113608) (lf 3473749) (lf 107761535320076)) (node (lf 10268893319) (lf 14027423944) (lf 6863008534118911098904) (lf 10268893319)) (node (lf 1384489) (lf 1585320401457315920) (lf 109955995140142) (lf 1384489)) (node (lf 12416639145) (lf 1675403390463279188) (lf 918844282663174216) (lf 12416639145))) (node (node (lf 13624500363) (lf 100344827939109294114947140) (lf 3195253) (lf 11007164452)) (node (lf 6789122479188201341064) (lf 729159) (lf 927825093638864920) (lf 6789122479188201341064)) (node (lf 2885984269) (lf 15906676933) (lf 7822257256844736544822) (lf 2885984269)) (node (lf 35738356211759) (lf 2007277) (lf 113257214640206) (lf 35738356211759)))) (node (node (node (lf 2483200005) (lf 1663171) (lf 3522847) (lf 14161526846)) (node (lf 5435924489) (lf 131405666967755) (lf 107214866432046) (lf 114360350015526)) (node (lf 10335977612) (lf 6510288969) (lf 7822320294045380313118) (lf 10335977612)) (node (lf 133603213631667) (lf 128108541542600) (lf 918836583665762362) (lf 133603213631667))) (node (node (lf 10134560903) (lf 1646665) (lf 3178821) (lf 114358336749576)) (node (lf 1253525) (lf 5436448841) (lf 13087014976) (lf 16375513148)) (node (lf 417827) (lf 1663131) (lf 837769590141796398) (lf 417827)) (node (lf 9076653869361651925142) (lf 16040911055) (lf 109957605818432) (lf 9076653869361651925142))) (node (node (lf 110511187370117) (lf 8560262142083443753096) (lf 3408225) (lf 134149814779916)) (node (lf 10671546503) (lf 1990867) (lf 7379535382582227583000) (lf 10671546503)) (node (lf 92919941079177) (lf 1990885) (lf 8053588014) (lf 92919941079177)) (node (lf 1531963) (lf 2023543) (lf 927851482454802504) (lf 1531963))) (node (node (lf 13758472325) (lf 114912724082829) (lf 3424633) (lf 12349341752)) (node (lf 1269787) (lf 581655) (lf 83570400690200) (lf 1269787)) (node (lf 7315218445) (lf 15369543845) (lf 927841584031465526) (lf 7315218445)) (node (lf 34638576148511) (lf 16510730430) (lf 8053981280) (lf 34638576148511))))))
set_option maxRecDepth 524288 in
private def p13019 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x21c3bb8148888b01e407f811e8843111421043bd877e0ef41b4478d84420a523c5c73b06a51e260ee80f68f0f08bc08f478584720aa23c1c44d08920bf23c0c34306320aec111848a8eff1bc408d477d840e0ffa183c307062603ea399c0830e660aba243c37f090d114622884628ef707fc08083508ef30a6c0a482ff0eef0ce4092477584720b4a3b9c3a3076d08be017822e849f019c04040e9849e093417280e8835b06b408d4771818e047a3b6c3e904160ffa3b5c08302651cc6228841a87cb0a2c04043cf86020fc20cdc3e503360f3a20ac0690101066637584150e31037606e81988e5b01c409e4721875e0f1a153c3a9054e09ca38cc1cf0ed91bee070820b07d2070a377c32b05e51bae06681cf01d91b76243837706f60fe2246c6ef05cd122e174845508be0bba06dc0db00311226191819483330664058448186f608ba23fc339053111ee17786ef05d511d617a8707036d0bf617e83ec88df03b43a0846e88e31c640ca42fd85fa0922237c461032909f604b845d032900a613e8340804b009401482f08083010418b446b86921b7222dc3490e590d5e1a4873086ab0514375434b86861c82112c14508f5056e0ad86fa82530d34094419586920d5a09fc13f0329054e09d815284330864112429986960a62175c2d905d50b9e16c82e6853b0d241aa4125869a0492095c34d02550a6e1a5829c82930d2c14d413982720522220c48908811036244840c881311d4204444d890211fa223c48b0899109e2468426886310c423744458862111211bc45b046d103e238840e86b311ac1ac4237888e08da1a7c349069d0d460688127869a049a177c34906a104c619582ee81ab040c09a80d502611b961f086e4845300841144477828a11da387c1450e1d1bde0a286f684bf0e2412f4231843608c2058c2e1016105360a0814c82d705140b542f585b60bd2178c2db05e109ce10f8272845f086c117416d828a05b20b8c14502e105be0a2816e8343051c0d0472587c60f3a0b9c14502e51bfe0a286fe8dab01e405444838206082c070813288cf0c8c1a480ed0e861b52200c3230dc2100423442f385b6031c179446584c201e4149441385ca18aa1d0c3730741014e1a4872508ca118423384810906104c19481d500a60e543b546e781aa1b9a1a9c34906a503e60ec80f88edf0d34065812688931204224476b8ed603b20e6c1cd0edb0f841f94769865a1da2174c2d905d11d561a6875488330d3410a8433086a1234240841908fe049c3b5c30107e51c5610387148ed30f7438b413d828a04f23b3c0cb01d51d96088826b068110f602780ec881710f4205444f891a113a384c1450e111d8e216843285df0b6c177471385b61c4a3b0c43b042d11ce23a84728e2b065c38a473987b60fe237ec3e90dfa1cfa38bc2db0e711c560ec8714842307d406582110e2e1c8a38ec34d010a1c7410946fd840e043437e80e10ebf0434099475d84ce0d023adc1090e5d1d6613083408eaf01a4236808081f3030406c832d01f10bce1ee82f28dbf038410586de8eab049c3a9c71704291c0e16d87028ea3008c040442d891a10b222cc10902350c0e246845906051d3e1f183e706d11cae39582148e9b0b6c060832d05e510ee21e843a88a311d4228474b84ce0aa237ec6fd03d11b9e10486e68e930e441f9434f863e0b1c1a7474780d20062074c2ff01d11cc62198439091a119c20c84650e62049a20fc43d083d10be240842e8e8b03ac3a1c4610e831204209472d886610e4246846708321194093833506a51ca63968418879f0b7c1e7441d883a1ca4109473f84120ffa39ec2db05e50bbe11582ee8e3b10e438e81288e77119c232473981820bca39bc0cb0e451cd61ff873387720f22398c2fb06a51cbe0cb81e68e5b123422e472b88ca1ca623384388e4f02fc08d472586460d4a391c34d03ea0404093472185b20c6417586ef0dc11c7e06a80f8837f081c0cb81be8e3b119c20e471b8096029a38cc46508ce120a38bc419091a10ca38ac0d907d206fa138c11104e20d02389c22b05e11c460e9832901d91c3e035813c882b120c23384148e1b01d41a0447b874e05b2021c043062d11de038816e88db0a141a0428385060d020b9c06b02e5105e11d8018844f08641728226880711dc244846c8467086c1468232845308641b682e504510a061408340880303b4201841687af0f5c05b840108f5121e10d823288f3110c23884788847121c211470b874a0d02384c3a702dd1c1e10d803506fe08ba208c21b006a0dfc118440188021042214c425091210a2382c6f1023d1c0e19582f28e03050401a837f02991bfe1d6807702e11bf6038813d875605ba01dc13d007606240a94097891a106204ac0950016025a37dc037070a054a37cc07706811bde0388173874e05ca225c21508fe120421a43c188ea112a12fc3ab0781096612f830704b10ea61d483408deb09b41a046f3865e03ea378c105020e0062377c45f08ab122c22a46ed8472099c16782aa8dd705ac0b780fd82120eb41a040f781fa0c2c07b410b81b6042c09946e987660ed41b446e7821a04c2372c329039e0fc2371c1dd01f51b861a4831906860d4a36fc10302611b761a282c306a91b6e1a282c304f11b661a482cd06460d5a36bc34506920b0c36ac323069d01a6034806d0681) (ReplayFast.packedGroup 6 0xc6e18d834705cd0c961f4877c85fb0c9417e470381b2076c07d46f987fe1bde38781e88db7036403081db0de51b5e084811e8d9b0f6c1ec836888fb102438d4457860204aa1e0c08509a50bf6173845708aa0f0423e82fc85f30e4c17c444b88960fc2357c1c901a21d4a317c0870149105e119811e843b087420b46178f2e155a217c125010a152a214c2c500f60ec413d42118df20d5209dc1d3089a1d0421787190dca1f3c38881bb037a0f34055813a827f074c108413b827e10a409d453983a6146e0658752898b1d0421a8214857b0e4415e83c88987041c1a044c1867a0c5a246c03d011d121e01a848688eb0ec41e5446785ea1c0c175878687a70bd4381812105d608ba1c1c0c702410d8e1af83628333013c1c98198847708ec02d825a8533021c14c42a780460a9a1a4c6ff06810bae1ba837705e90ab611d825c854f01ac040424b8e061fba0f0c0970f2d041611e82ae81bb041406e40e9810a0292051c06b0a3500e60658794804b009401c8053826a040c39340398b9e139c01c85c100a61c4c2c14053868a1704029853903ae09d402880a308ea172a051c321068a0aec17784610e821124156822301d2092c1f582ff08cd00e601285cf0642139c0518583039e00e4059848c807303340e783e1047e0c841a2834909821314081835308ba117c23082c3091a111c22684670e321b941b583d10e06172c16c83d305ca0c0c1c18039023e01e436d40a3804a173c1a2832106a6117c22a8103014602cc06385cb05d60f4410285a501c2173c13a82c3041604cc1f483ff07f21e9415386f70c2e18bc0f0862c8147028c37785ca8147009407085cf06420d14273810304ea047c03c835308d20b0c205820b0266020c03380a3009e14e40eb84c307a206dc28dc02d0101130e02585cf06420d4c230844d08be115423d82e70442039c1f882f907be0e3412c87a507fd123606687a0890312c42598018804b173c28d848d0902130c01283d10dae173c246851b0902130c01283d106420d142e082bb05de1184224827504461e0405981d9036e06cc383819705ae16943f686cf0d9a040435783eb03c21ec4124402586420d142e082bb05de118406c8275055a00942e544c38b9e146c246848106420d141a98469081602fc26146d584b61dd412c44c3865e036426384c303b203ec025805f00b20b0c36a46d78e9a172a240c58306420d141a9839588ba025c3cb855c804b0bc419680c109020884012878301f60e540ed8538891b173c28d84e70ece160c36b845d012e12323b3c4e70a36173c36b84610e82117404b8321039e1dec3b385a5016604dc22c47f38dde08cc12c448d8e5e16943b782010ab90ab615d8223091a0bba11cc2ad055e08e416b47f185b60d523f7c70705e906c60a081b08fdb1eb41fc4475818e0f7423a47eb875e0f441fc47e980f602923f3c3eb04291d4e04281fb0ea604aa3f2c2150ec71d8c0dd421183da08423f1c32903a60fca20ec10103ea07b420e47e18d3605e43554751843a0b7418b471787620f1a240c2f1065a120438b419d833a1d4232fc65f05ca192a3a8c0d30161050e0a3814303810fd635b86bf05ca19c21f7c107017e07743a880f685f30fbc17c83f489570fa425541d5865207520ccc32903311c760fd871c88f70d0c23d44fd8bf613f23cbc0d10f2d1c6619487188dd70ca437542ed86f60bb23adc07102d51cbe103875a840b0814397448b86320d0c245441d883a04a21a7c34f058e118c23983ca8fbf0b6c153c34100e60a9a0dfc3e9037d1c7e09a871e895f0144053449d893a12840fe84ae893b07cc0f8849c8d071a0c107867e8fbb0f741fc47db817e04823ecc2dd043a1f461f487d08faf087c16e810906811f56199814885e30cb417847d3843e0b7408183408fa3036418b47cf83a60d6236ac6d50e090bb617682308007000c0058080846700bc1bb82328f9b015c07d47cb809602a23e4c147028a07aa0adc06b0e1104ee09d815a8f8f02ac00d83cd07ad1f1622d821486cb05140b8836500311eae01687aa8f870d740a647c180d605aa3dfc3730f7b00b40a647bb879a04fa3b7c1010edd1ee61b981670f6f009c0a6440d881a10123dac0bf026d1e6618c879888ef0e9c23b47b3810e0adc13e8128863f0c7c0ca47b185ee0bfc1778729024d1ebe3298695030a1af23d6c3a70d330de41db42f181820bc21cfc321032a0e7c23144ad8d761a640ba86a8895712ac256874e8f570de40a6447b863211ea3d4c40b08d11d261d5816c8e870b0c16684f48e270c8c1648051032a1d0c375447186420b1c2388748873f11cc1e343618476095a1acc32901d50cde084811c84cb0cac389426386c20e7a11bc103023900e619b826304ca0c0c1ac8039046d1e9e185831304b51e9615182d28f470acc131814881b7037c06d436386c60eda0bbc7a302ee1a840c0865082ef05d40bb86528f471a54327817b0d2505e60ba81790d791ab635f865f02f61ab22fdc32106360ca427c42eb868e0baa27ec4fd064617ea3d0c7450dad1e7e06680ea8f3b0ca4226874107e60c04075479b859a0a7221ec10903cd018e002806283ab075421e479986860bba3cbc2030f2b02140954793868207a41d6c3ad00ee05ba3c8c20102511cbe086872e873b0e6c1ce83688f1f001403e87048eef)) (q (ReplayFast.packedGroup 6 0xc1e1008570860704240f482110e1e0c3c1ff42f986a611a420587e885b30b643bd87f485b31e442b842c78ab21e5c2be42658ab21d1c2cf424d83a21e0a0e1c0f3038506c61f48143040e0c940f381e9033e070c1d581b081a31b5c067c3e9040e03441ff40a18142033c1908123026e1da412686e1032a1074166856c849b028405d80ce843b10ec1e140bb83ea11a421d878a814302ec39783e9019e0c840918137017e07643b48265052e1b8422e846108d2118c04b84490876102c23980a101fe0cfc08a8129024e0bfc19087b3010a15542a882cd0e4215341c8824d0e66012c18340a181b2050c08f807900fa01fc06c82150c5e074410e8085014a028416682c900961bcc2d6421d893e15442968267043a0d0214bc5b5052e0b340ca845d08d2025c205844484cb02ec091813703b20fa406c81430ed202fc39780cf03de07ec0e183ff07120ee42a98555093e1b84166877d08c2118c1e8844d08e609941e4852d07221b6c2a64297810a154a132c1d105f1097e3fb86d684bb0b2416685c0843b0c14170821d003108d614a829704ce0b5210ec0570e0506fe16c85a283630e2412f86e906d2099c1fc837b0529051e12e859c81a3042437b40cf8642033c3e180cf017611742308463012e113423980d1028e0b1c1c8810106420fa41e58301024e07bc39a414788ba034404b830281a3118c2398461089a117404b80cf08f602fc190814707220b1c06886d7023e03fc1e58301085d051e23d80bf046a034606780bb01a211ea083c1470361034603c84690816076406c81bf059203a42a540cf88f602fc19080cf0dc2065416680d104ca172a068c7690b79033e05d847b03b2036405f845d012e0344067811f020e08741a6845d012e0974068421d83b203641f48143017e037412e832f043a130408f40cf83b2036405f80dd00fa01fc1f4814304ba0cbc37987d9019d09763a3855681a30974231847308d2102c23d80bb01a2076406c80bf0dae167416686f30096029c39080870b41097622e8097060609721a6c05f0de50c0e3a3855c85b31d1c2ad425d817611ec05f80d1046b1b5c2d240d183b2036405f80dd00fa01fc0df84b7096a167437980cf80b2006205dc0cf01a20c843fc80ba845b072419080d10f8902ee067832108f60e5405d81cd859a065205dc3950ed202fc1f080d106420d3422e846108c6025c22684730ef6073405d8537096e12d42d182cd03ba0b64181823507960e341c8859d065e0184379825b04ba035c11682890e090f2e1f683d107f20ebc1e540bb86421184226845d012e02fc1f081090dae02ec03e807f0fae1f2400c80d708e2185c197821d00b21bcc0e283f307e20e341e8825d05160fe2238c0d706420e4423883ed038a0f441fc81b7076a11b40a683050f990e563b485cb072a1b8223dc123026d114e37087c685cf032c3e7423d83a6135a067c123026e08f42bf876901ca09d41908453059a065422e845f08d2118c04b8455087611cc37680ff0f1a0fe41d783b507660f1c1e583b9071e0e4425582150aee049c1f5834308f6033c1738021043202d43fec40f088512ae0f781f509560ffa3c6c7fd07ee1e323fec3d10642114c166819508d210ec22f845504421d842bb87cb86860b9a3b0c1f50d1d1bb6190876908a60b340ca8469081610ec05f811f00f203a41e1853e8b03099c3b082ae88a715e42cb8581020207d41a184528b0307b42bc457f824604dc3b4823d0ae21604370845d012e1fd21e1c1f50f1508f608480bf0dae1f243eb823d07f20ed41d9828b050a11b43a7830d0df20ff415487fb0c4508f608480bf0dae01e43b480bb00fa01fc3e487d7003208f406b83f707860d04133827f0ff60d5420cc6b90d9205f435343c380f20c84182830f0df207bc1fe86290c3a189c2bf82cd0786065420c8469038a102c3e580fa8aff0c1409185490306021430786070356123407d423d8b06160416686e108d2118c2058473014a020c043857f04ce08f43768733072215ea3fdc2cd056e16522bbc78b0aed18be15b862e8ff307243e2c1f90f891fde16d828305e11fd63a385408fdf018437947c385920652237c2c900a211ba2e3c3dd0b8d1e3619f81150529122e05981190f1a122a3bbc7c3056e1dda3bcc0870ef11c5e1dc87168b8f042416d85c7018e0a0c17a40dd817a0372214c33908511c8613382cf0f420a4c1dc87208f870bfc14d47a5818e0bd23a3c1010e8d1e8613382cf0f0907860f0845c8f2b05040bb47918f2e152a177c33505dd1d1e04287908b8f031c36b434f87220d3a02ec1dd00b90bb618880d70e8d07361c981cc804b00942e3403380660bb23c5c1ed0425114e1ab82128833106422982148efb066c061c6e907f102ee05d80c28d1f07e43be445388720cd43c5420f841e1a021e9c6830d1d06763978590821f031c1ee83d30fb903de229841f0249010e19880470085030e087819c80bb017406180f68eab07e406887548f0f00b403587c302dd1e0e1a1835704291e06234843b0ee902a616480a88efb07ec29f475383a6032c3a985488eeb07240fc82148ecf01a41394045808a023a115c22b05e11d8618683408e370b2418f44858ec212121e7c2fb079d1c4e0e88214868f07e42bc42fd868e088c1c882fc8e230214222c129088a029220ec0850839) (q (ReplayFast.packedGroup 6 0x1664190810f0a26040c133845d08be1184234844f08aa1d0421d840b042a07bc05485970686048c2c683ff077201fc041808b014a029c03c804b023e02cc3e7879d05d20bfc1c682210536096415185948117043c2898599096212cc15882c3011501fe2cb85830b36088c26d81d30b32043c28981030266042c18580c906220c4c06f8359080202cc025811f03c201a403f848083c30ffc1a08069069a078412b412388de048c064876a8153099c234840b0b32088c26d810f0a26040c3b886ef00f2163402880a884cf1664370871b0b2e1bbc2c64223821e014c289408b8ff6022c2c9410f8b32160c2cd802504e6164c23584690876043c2cb826708b215e4111813f0e26046c26d853507de0482087c025021d09ce2cd826d0b2e171c2c18579027e1da426d426d804a160c37084690876099c22c857904461e2a133c5830dc211843a080b305ce02fc26d4261821a08240f4425f8cf61a040ba8676849307cc3c541718dfe0e9c386817081270e4c1e4407380e6024a116c0bf0f1108ae3b0822b0a1a07cc282422b83e207dc283422383ea0d1a107c06903c20d020ffc54b0a1207fc2a040d381a60bb20f0c3a9053e09ca0bcc109042103d634a81790d410256097809481e303d4078831683bb04d437340eb819a073c075408b82061d74133830d05c20b7c15482ab077a023404583b5003201fc14941d986220c1437141d187a61a0c107868c82730bac17a873d051a0cac117401f86de007c09c41cb838e1e7a05ac0ab0169071636a82d6836309b4157419f858601ec23581438f520292095c14302550656086873f0e5a07a20c2c60d068102ee15b80ba828f0c840ca4143828619740c087ae8287060c0c2865282571a6c32781870f5d048e16484ae820f07dc10a40f387d20ffa06ec2b701e611740a180dc820b04040fa812881ef04ac09482fb05dd03ce22780970ef1037614e8195066603da02cc2b700b2117406e40d184fa1dba067c5c7028d02ee16682c90bb9021e3eb847b0212021c06c80d1019e03cc0d84087820a1f5c08487c908f60094043875d05be02ec1df83bd0dd21ce205dc109004a11ec08280870eba0c3418781230b020ffc3a581ef0562020c1888305017e1b5c03c807d014a123420480fb086e071410a4087820e02ec1668123012a021c08480bf0dae181c0cf4087810e02142b5419f868211b4108827f083102ee2cd85fd0bf207e405d41078212030412f41058fae04243e4847b004a174408282cd07d2081c19281cb03ce0ee422e819f089e041c2e482670eba0efc16d80d10dd2122c2e641058b0a174416681050395037604382b701ba065419a833305ee04a43988298808b01c402240f785f603da0e5c6e1063e173411585c282870cd414e40f7810e03dc0a44107810e1f540834127817e1b5a083c087056e037414e81ef08ba0ffc04b844f07721dda082c45d012e1e5c2af40dd856e0a7402c845c81771b8422e82b700b102863a286d880c307843cc405f84ce0412027c04f039603b202cc44f012e021c095812905fe11fa012c143004a02840918137017e02ec197806101ba03640ec86db0fb2041c379805900be1c1400c806700d2049c0f6861c824f181c30d808503a214b2030c0bb00c207d408080bf0642049c1a2835306ae11743c08713012e1c8c3a380c90a5606fe0ee87ee824f07d4080832f0ed202fc11683430dc20d5c22e87810e26025c29981bf0e45018605d832f0ed202fc1908279068a0d4c22e845f08d21e0404b8447087615e43478713042a14c40e2806101f603242148126817709dc1118321068a02ec1a9422384ee09ec190834506a611a4205843b08be1154223845d012e0b0c14b82bb0446098419c8248857702fc388854c852f02fc3b4829684f70c841a2835308c611cc34781ef07d20ffc1dc81fb0a9a0af42aa427784ee0aec3b4832104f60d0c2e982c9032a117404b87470ad10aee13b8769064216c42d383430dc216cc22e846107220d3c04b844d075e0fe42a783d1010a115c1f6427b82020d5c3c542798b6215d43c086e084ef07ec0fa854e84931ec437084610892117c22a82c906421f2c3f3824884c30c6c3f5827682870094050847b028e02fc36b8079069a1cbc1308321068a0d4c3c0814308c611cc234840b08760b0c13c81ef0e2603a42a4852b03ba018415d838d08e909e605f826586061b5a0a1c321068a0d4c234840b08be111c08482d7058609940a180e90a850996074854684c308b437084690f02102c2c982cd01d21512116c22d0b2106fe0ee8061019203ea0a3c109018e0f7423383f882870d1413c402581420c84163847b017e1da4132834506a6117c231844708e609ec06e83e901b207640a180250582051c19786f30fb2016402f80190e0a1bc4033806d00d20c3413082d30e2e0aba0a3c02505820c841a2835308ba025c0df83f9075e0d3c0a341bf87a206fc17e814684f70b1c19080a108f609941a2835308ba025c16c42658ed21714370845d012e0992130c079068a0b041d8827b04c2188c1a0434d805e1b72163c0a108f6009438a80bf0dae01e419082c7068a0b041a9845d08be11a404b844708160d3418183b103de09ec19c8350869b03a42a042c78e2a1da42e286e108ba025c16342bb865e1e9c07d42798576088c13c86310eb1) (ReplayFast.packedGroup 6 0x1661fb8503009e0094273849105620ad41db83ff03de016427b87a109de0b2438d807308d2087427042b18a06013c01283a703bf0ecc085412f8eba1604097861e809f0ac417485cf0ade077c175852900a613fc02785fe85d715bc2ff86af0b9d0ac62e7856f0b6e07b41588529020605a430e82110d410ac62e785b703da0ac42b742e98e5e012a173c51903da145a16ec6150c3a05d4307429b8cde05ec32541178056045c3ab421f8c6605ec31d41e78d5a0fd414d81e681870eac10f40098012030a099c00902650b1600486cc81b7002406d40d38012034a161c00907390afe004877e857300241de42b580121d3a156c0090e0909b600486f0843f00241b440198012006210dc17d0d4903fe31084130c1103863088340802f038400b82b5056e17d2070c2b9058a0b342f540178bee0b0c2f64015828a1e52007c0cd039e0b9a004c26d0fa60b7410f834101fe1f5c00484bf0972126c0f6871d01c1002600780170fae005400483650fa60b7410f834104360afc24b8499092a0ab40f6829d02260fd4172c3f702fd0afe00780170fae00540048365057e0ab416e821f06821f5c10d829d022600940bf84cd097a0fdc0f683f4855b1f5c085867b01921a040f6817b0976193414582ac857f132426384b7059a080407042ad843e0b74166829d0d0d05e6351817d0d81030617880c105b604240f0811e811f04240bc407382120cdc1fc828b050a0612023c07300de011c047429b82f619bc17286a4853305ec351427b84f603d2141c29b0506179415f85f4852b016c156423185b61d72117c28d045d02a606680a882a30d140a8416d8dfe08940b6816b0f8201d414a835d000a0a6411842e786b2114c375420b85ca1a1206ac20b01a90b661a282f8816b13843a384d48037006c05a40e781ce18da131c35d04c5027e04f864885830b942de42bd85820af2168c28b05ad0af63698645048a1b3a031c3a702dd002e005806284a7019c1f2412184a60482133c63d0ca6027c35c4253823e040c09b415d8d2a18f40ae86ba847b18f415e86b8808300fc0204065804e08f412982d500ca099c02f428385960a0a163c11f00260cf41aa42c185821b4412386428583090412186468447088c32942bd813a199a099c0db02650ace3b3829d822a0d0205ac0e70169099e01e8064847b094c11e401f803e1084133429b85860a6a13fc06b06a901c60388354847b0e1c0b383a0845f0ddc11742238c7a026433341ff839206720e5c1c9047906f61f081c9089506e61f081c9090a0fc2009c00b00250556084879281c7038c0aa81c08363071c0fc827e82a30acc3d18451053904ee0d882d0825f04bc305404f8652074c0fb80cd07c2088c10a81ff089610cc21a842d089a1d040de87e30396013c0a8836b027606e421541078392041a0a4c3bb057202241e38149014a0ebc23241d58726075418087e2857708e4169419d86420aea094c19d0a4e04a42e2419d833a014c279419d8be206742d885f30b8a074c2f78321039a11a421d82790ad10aee39581cc833b08240ce80d509e506760ce85c50be6074c1f080cd041210f40c781ff0ad104a62f78129004a17ca158c1010e3904a62f885ef059a17cc0a38469081604a42d8833700f203a42b441298be217bc16681f5025215a213dc7c1025501ce023830d068209ec03942af8d4e1a5c0ba86b8855718f40ba863a84571adc32b817b0d4903d607a822b0d3605f4349422b81ea060c3f0420382ca1efa100c2010251050e16681430db104a6042810102521ca40a341ff83ee1f920b7c16f075a05b4088834083fb08ac0ff82ab03fa080c28a42ab860e143a086c20902190a4e27e85fb06320c74280425186760b6c243841104a20a4a154c14505be0b741d3837906d10a9611482bf033d0a8e19e811e853f1824073860082ff0a7c0bf865102fa194a0bfc18702fe1a8214fc65d0d5605ec35e429b85920b342eb429985b60d0214bc5bf0b86009428c4283858a0b342ea427b861a0a941a041e78cbe195a086c10d03cd038613d84a9094e129416684a1028e118c2398469087607b42508213042e07bc24e81f503a60fa40798493091e03841dc832f07920e4425141ff845607fa0cac209032903ae19480ea80270054009419f86da067a009c0130f1d03de2038409012e118c07b427f8eaa085419a84390e761e6a13ec3c5009509ee3eb849e84f307cc10a4277839207c410a4273865e1f42136c0c704360f7417a40e181c21d42133c36b048a067a125c0310299089e0e3810682f305e40f54223819a088a054c0a90869088e0288327038e03b626280ec84430d0413f8414835b03043a6832d026a040c0d6871e809f0334027405581ce006c02a41e1805e0a0c20a41b988620e5a0cfc021044d03ee114802105ca03ea09dc0ab0f75048e063824a8217042c087c67b0c9a05ec340410b81be097a07dc7fd0171037e01680810c1601a2064c67b0d1205f434040a987c204ea053c0c1065a03ea045c61b0c3206e4309407f83a60f3c3e7404b8b36012c2cc807f0a261da4136859680ff014c025c04b0b36160c2cc807f0a26040c26d81d306520f8c1f383df062a0c2425884b305e6165c3708461089a0fc41e883f907f61ba409985930106067a03fc58309b61d4c2cd404b8b06166c11184db03a6)))) (q (q (ReplayFast.packedGroup 6 0x10cc21a80ed07a210b42268741009a0fe40dd871901d6063c0c98191071e02cc1eb81b5023e0b8c208814b01fe066a0a7c5bf009e179c02984ed03a6120c3b680830772158c0f98215086610d4213844d0e8206340ea814f0a76075c37d4107820e142a0d4c1f30a15032e2ed80cb0bb206a406383dd024206e609c83f8819716ec2ef86e108d210ec0658587020e1582065c5df0b7606a427481d30196147410285a904f215820d4c0cb00a61472065c0cb0b52177c2ee82cd04021582065c1a9019613a20d4c1090bbe009439340cb8b76032c0fd85608197032c191845b0b761cbc2c382270ac1068e345820b0cd9067e01180270255031615784ad048e0312099c103026502c613680b0830f061c1fb812a830f0b940d782c6828b05040a2813a81df03bc08f401785a6005a0bdc17b0ce105f6320817d0c7505ee0bd8674802f005c36486b9030e196200dc01b081a01520cac66b02fa19920c2c26b0985004e1f08012827703d40bb82dd050a0a7412f408d827605da02fc08d0572017a0c1c115044105d61048311061e06543af4159819a089c0fb876282770b7408b40e1874e077c07083b3074e045438582dd061a0e8c0ac8001027503861d283a301c21e141d38175022a025400082dc82eb0e941d180e10f0a0ecc1d383670006005c0c28183005a09b2073c66d01ce19fa070c3b301c20a0c0dc802d038d03860d183b3074a0d741d38283033e066c07081750c29068e1d983a5074e0a0c316829d0305067e08a8182832f04dc12f418b805602020c4c33d021205aa0a9c15301e900760118067003906060b187b682f705f433741798d4e05ec32c40af815e196a0b8c11d066e05c20b2c6b5053219520a9c06b01bd028619180a081e70b543ae82d681c70fa40e040df81360d52047c08f0691030e38583b6817307bc07981fc816f05040a280f4815700b412740958e1611b4159408b87f206bc36b40598c7a016435940498c0618740c0860e803b00f400c401383a60c840fb800e8003004c00081ab016e069c00e86268003004c000803505b6121c0a081af0115004e0008049002605943804013800200d402482db090e050438081a900250126024809500920b6c000833d034a105c05540b780021c0405b839b055102ae02480ab032e000412887c1013d02ae024800101560b8416f81a106fe0c3c05b81e501860ffa05bc2db0c2a027c119821c8157012404ac1a5000200d416d84870282022e3808013867a0b84182811f00260a2414a801880930004024870102ae08fc16d862b0c36186431383cd0466087430a82a907020e6c31283eb06d60e6420183d480930ebc1fc401d80021c041d7803505b6121c1bf814105be0b841878305013e0074301828900d6188c00c80e3052a0584061808b04fa18a2010c603003b18740c386268003008410e8615000206bc00e87ec8043000400e811901bd000619e830d061e0c44182800106fa069c0d5802104b61bcc30e82a300921ef430a81eb0c3618640b0829f03c6070427181cb09b9008600081a70042186430e81ab06fa007419e830d061e0c443db87b902be184c0e0808b0ee618a41c582a903d618540f1818b0a7d008630e8627013e061c0248602800318ac1518049003a08fc07f86090c42067c010843f0886108c20786090c2a00b404f824f0f56181c0ab80b9016e000405586190346186c14f87b902be189430983850312054a024c0a3003b0cf400e811f003a085c1678141067a0b7c187802d051605e43dc83730f7e058404f806b0186046c024809507fd05e610b828b005a05041708305013e01ac0bc8018803b06bc00e83f882f308ec3c3401d842e050416f830d060a0a2c0bc801d04b60b0c1d38065843a185200ec1af0352085c14581a504ea08fc03286030c4218ac30d86190c4a0db400e83cd07d6086423c83d4843b180c0bd861c842f0c3418282570f7209520d9c6d7023e05c619e8170815f1aa40bd86ba815b02bc05681b2838f0cf420a41b98c461c2a0cdc70b08da0eda0c1c67d0d2205d433c404986220c34170804882f30de4125416b875a1c340b540078022001c040400f819a08540de8433086a10e4216844d0e821cec0dd83f306d6003a0b3c1c70e55030e0a280c282b300b4129406582ce0192062c2ab0c71027e30a861d02fa189a024c0490031026e307861d0306189a04cc0990c7e026c31a40998132027a05ec0c5017a0062098c601068104be312834081870e1c061409b813618ca04cc09d0131027e04f866881e30b34164852281bb03c409b40d186460342058c0b10031026633480990cb1033e0bc86b4811309a41a040098012134427380b50922013c04486fd0096140c19081c90372085c1e884390e761c6c23586e109de13d409884fa8113002426884e709c213540f98169020602d40678083011213dc35086ff0e9204bc11c40cf8d421d6c3038210816b002426884e703da138410280cf0a060a4c025804f09f60d0c1a984690876041c26a405982b21a72004c4910a0601641ad835f07b6002427a804f06421d0c16c808509a901660278059016a0e8c1dc850309ce124406e84f7077e0ae426a82c503361abc02540b580b20ee424883f907b2013c15c80dd09ed0166281804f004a01641fc87dd07a213ec1a586e10166117422c80970169) (q (ReplayFast.packedGroup 6 0xdc400d80390c3a1a0408a819a800b00dc35b80390036019c35d86950c7a057414580e1076e0dd435f8005010200ac00f8670800b006c01c861d000a01e2033c28b00b30dc402ac0e1076d00de00d8039051600b4040861d00d1006e30e8055019200e401b802d0306006a02ac27f007100de0a98038803700e411e80670036026c041401b80721ae434081150232021411f8001010e18f40bd80930f7e080c0b080590d661a7401b801b00aa069c20286bf08820a940f086b6812700e43408085000204540f0804c810f021401c823d0002019c1aa40858012021435c804f8592013a042c2cb0d71020e1aa80f480ff1c1c377848680e307f410681648073099c01c8071050e09d430e8223030e11dc08786ad005204b409b811301ca1adc07d867080e31874111807102fd00e6111803902fe01ee3ad808b025500e611180390c3a0de43d683b707ee1c2c329807b0216048c089848703ce04a200dc6710d62006c359407985161052039c20f0575018e06d80d3026d00ce019817e80c31adc10d86c480a708340fe80ce809b096415e8008809305dc02480628097035c13680d301de0472023c02d0f561ce40a64045843e0914115403988ee05da019c11501910096140801385b60004208400f818a0964004c0250026148c00780530011003e03980130bd20ca401c804b03920f8401985ad03e2003c0264039802617a403980250a46040c06a8009009a074c01c821508721cec37081470bc20a0c11880ba8073004c03980330b5a07cc2b24025802617a4009804d00e6009401c8009006616b408081f509961da402e85e1049a14f201cc073009a004c01985ad0e6e025c22e86e10bd2178401280c707060f740dc4033802617a40098045006600e40658109009a009415b80f30d0d00e6009810900661d741a0826f00720116054852280730424026802508b2062c08e4033802601340ba8523004a182a009c045006600e40398013009a014c28b80c10a3e0c640e684690876041c29240138072011c267804d0072149403980330026142a023c0a900e6013401980450b5e137c009854c808b01340398045006607c402981ff059a13c40b38488808b01cc01981f1007201340ff8524806700cc01c85110a8601140548572808b01340398033007214440f980470b121b84234843b00a6085402284d8808f01340398033007214440d684d90db211a421d8045042900e60268073008e07e40ff82cd007213c43b485e300c2159a023c033008e150a02ec727045a01740494047806600e426c804d059a01cc0fd808501ee029403c858f004a1f6a01cc0730066013436c845d012e06c401c8542808b074c2c7403983f600e2019c073009a00cc022807f0a4a0b3402381f501a101fe0228033009a01cc39781d300fe020c28b407f80e6011409f872f008a02542a6404580660114043807e812b14e403940878066021c29280850acd021e0198073009a0c8404380bf039a11a421d850b012a07bc0f982650a2d0256019807304261c541734087809a009404280868127015c1364087809a0c840198073039a11a421d8087064a02e43c5854c810f01341908073039a118c23982cd07720ff4049852f03b6074203fc3c1099d0116022807f0066133c0268137059a181433182d505ae13c43ae84d30212080426f407f806601cc026866100fe03c429280bf028e11a421d840b014a01e4043407f809a009403f87690bc501fe039804d0dc2117404b8105008f1cbc2d7404580660134166804508d21b840e6879b028e0bec19a84f10a4a0494023847d0835011e1f480d90bc6011c16d80f901ba029a022c04d059a00cc20f843b0816029403c807f01b201cc01983e9009a1f6c04a8025020a16bc084820703d21b5c02281c2812b00cc03980bf010f1b5c28b82490a15020e0d4819c80ff01cc09b84cf020a0cdc26f4033809a040c24180d501060b3403f876d09e20ee40a3839f08d20ebc20583f9014a0f4403c8121016600cc1a582350fbe13aa03fc04d00e61b64231847308c21d0422684830106050c03c82cd01aa040c090876d01660ee41e383af07f20f44019834b00fe08d43ef85e280e701cc043805309c9021e2e085c3010e01cc081811b01661b7c2bd804d019a073c05040878b8601cc04382d50196013412e813509ca1224231847308d2102c22e844f0b8202542bd84830eda020c1dc81510b7205242ab4095809a01cc09a84e5091211843a0844d02061b9407583d101660fe4090822f012a04e41608630810f01cc04380a9841205d40aa40878aae013412e8073020616740b4808705ae1d740b68614810f188c10886a680e7013412e80a90a3201cc2dc846b08d2102c2ab80e900f20a5c19b4073809a097405481090a32021c039811d08b20f440d7807d01660d2c09d87f10b7902a62ab859d0a3201343a3809708ba09740a385c2809b16fc07f85210296162c0fc80ed09da179c0e9804d0a3602a43ba414b809a16ac07f80ed0212081c1f481370df2047207fc04d0b561cbc02685ab0b7e03b4086818f0bce13b40e9858b07c205642b140ed809a16ac07681dd0a4103b62b185bf009a16ac2f386af0e5e162a026c5bf03da013429085bf02021c742b1404d8b7e040c02984ed009e179c0e98329029e162c0cc81f104ee0f8406681bd0a76) (ReplayFast.packedGroup 5 0x2c1fb800f015a006402b81030041003e38580290d31002e0028065030a00140bb837900ca1dcc34c83a50e1601bc15d4007800a000c0038379001e002c032876504e20eda005c11100ee0d0400081270015003e3848007000a1b5c0d2802a801305e435c4007809200160ad8003000a051409d8023006e1eac1da807d000e016c03c8018800f000c002813b05160a3414280070f56057c0ab87b904ea013c36186a70d3e1b1c1c280090cd200ec212844107ee045c36582290ce500260028003027600dc1da814500f20072003c7b90002002419e86210c46090409740058006008c040803900cd000e0028003000e005c00f815b00aa0ddc1b8800f05a207141978261032d005e0038003013603d407e800301ea026c0b74007800a000c13d8173000e04ec02c4007800a000c1fb817302760b740468415000e0d8c017800f05a2071419781970206083c3b681a10369001600180490255000e0a08003002e061c1fc837907660ad40028237026a040c0908025006206940638725021a08940328185005202f404c8083008500160018017030e0fe400281b30f6a05c2002c0030042001405f811e800b000c00b80210fb6061c3a680e5000a0fe41d98275005a021c11586ad022603ec14d402d867e0504148810f006a1c042088113009606fa00bc003002e0de43d683b70ee601941d2870b008a00b404c878500de042c096813701220cbc03f8360805b005c00187ad00ca0de41db870b0ee60e9415d82d3054201140848103004209cc0384021826e043a00bc00302fe01ec001809902fe005c19f8075027a0aea00bc003002e00840bf86f502dd000e0028033014602ac01c817d00a2027c016808100da0504001826d00e5014620c809d032900e61bc8054806700e4019828b051a0a1402f8686807300cc145828d050a017c03081170f56050402e83f70f4a001402880090fe6080c01c80b503460b3427c4051800a0b2c05a80510c6d01860008623009f0024165804e80bf045414e80010c46002409882430c4100ce02f802d000a027c0be83f907b200cc110808903c2020c00484190486018202fc06b005a05040ad83f907b206bc1be81a7008e062408d808f062200040ec80130162013609b805f05a9004e19d8013051d0116022804c81070504041825881170fe40d3802a810f0ddc14383b6808b001400487070f5a0112042c021025605fc045816a81070dcc161814c80f30b841fb80ad0335019e16e8068809b0de43d683b704c602ba01cc1b70f72039a01bc1630f5500ae08481ea803702f41564005803600e40028377051a015200fc15b02750016002804d0036))) (q (ReplayFast.packedGroup 2 0x1e07a815f013e067c05b803f007a016c02b80e30662014c02083fb0265001600280070449001600281770006009c00a8009001a004400d4009800a05dc1bc8003004e019400a80090032061413680c280130014005800902ee0de40018027029a016c027400b800a05dc1bc80030302009c0a68065002a) (q (ReplayFast.packedGroup 1 0xdf40d3804707b209fc188833d00260004058811b00ae0132003c00501ea022c04f8003033e02dc1fc8069035e06ac0d383dd008e001c0588063057d) (ReplayFast.packedGroup 0 0x28085000e01ac00280df000e001400182a700d60fe40cf80b7035e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13019 : (runProg 5 (evenMask 217) (s13019,get4 s13019 0) p13019).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1_H1_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 15] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  intro h8 h16 h22 h24 h64 h78 h87 h90 h94 h110 h126 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u124 := (R u128 (R u127 (R u126 Z3291 126) 127) 128)
  have u120 := (R u128 (R u127 (R u126 Z3292 126) 127) 128)
  have u112 := (R u128 (R u127 (R u126 Z3293 126) 127) 128)
  have u96 := (R u128 (R u127 (R u126 Z3294 126) 127) 128)
  have u88 := (R (R (R (R (R Z1251 u72 72) u86 86) u87 87) u96 96) u120 120)
  have good : Claims4 f s13019 := ⟨⟨⟨⟨⟨(R u1 Z9 1),Z1586,Z3326,(R (R Z5982 u24 24) u88 88)⟩,⟨(R (R Z296 u72 72) u86 86),Z1975,Z3861,(R (R (R (R Z7334 u16 16) u24 24) u88 88) u94 94)⟩,⟨(R u45 Z634 45),(R u43 Z2224 43),(R (R Z5048 u112 112) u124 124),(R u45 Z634 45)⟩,⟨(R u22 Z1112 22),Z2575,(R Z5666 u96 96),(R u22 Z1112 22)⟩⟩,⟨⟨(R u1 Z44 1),Z1731,Z3496,(R (R Z6466 u24 24) u88 88)⟩,⟨(R (R (R u8 Z374 8) u16 16) u24 24),Z2029,(R (R Z4384 u87 87) u96 96),(R (R (R Z7569 u24 24) u88 88) u94 94)⟩,⟨(R (R (R u78 Z723 78) u94 94) u110 110),(R u43 Z2248 43),(R Z5280 u112 112),(R (R (R u78 Z723 78) u94 94) u110 110)⟩,⟨Z1306,(R Z2677 u120 120),(R Z5710 u96 96),Z1306⟩⟩,⟨⟨(R u65 Z118 65),Z1849,Z3633,(R (R Z6825 u24 24) u88 88)⟩,⟨(R u78 Z498 78),Z2063,(R (R Z4573 u96 96) u120 120),(R (R Z7663 u24 24) u88 88)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),(R (R Z5522 u87 87) u96 96),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1410,(R (R Z2836 u87 87) u120 120),(R (R Z5757 u96 96) u120 120),Z1410⟩⟩,⟨⟨Z187,Z1890,Z3760,(R (R (R Z7056 u16 16) u24 24) u88 88)⟩,⟨(R u107 Z557 107),(R u109 (R u107 Z2141 107) 109),(R Z5008 u120 120),(R u107 Z557 107)⟩,⟨Z1019,(R u113 Z2511 113),(R Z5552 u87 87),Z1019⟩,⟨Z1468,(R u43 Z3009 43),(R Z5803 u120 120),Z1468⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u127 Z1614 127),Z3395,(R (R Z6186 u24 24) u88 88)⟩,⟨(R u8 Z310 8),Z1982,Z3868,(R (R (R Z7339 u16 16) u24 24) u88 88)⟩,⟨(R u109 (R u78 Z654 78) 109),(R u107 Z2229 107),(R (R Z5225 u87 87) u96 96),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1160,(R u113 Z2614 113),Z5674,Z1160⟩⟩,⟨⟨(R u65 Z65 65),Z1756,Z3555,(R (R Z6482 u24 24) u88 88)⟩,⟨(R (R (R u8 Z379 8) u16 16) u24 24),(R Z2043 u111 111),(R (R Z4412 u87 87) u124 124),(R (R Z7573 u24 24) u88 88)⟩,⟨(R Z748 u16 16),(R u43 Z2252 43),(R (R Z5303 u112 112) u120 120),(R Z748 u16 16)⟩,⟨(R u90 Z1347 90),(R u113 Z2719 113),Z5718,(R u90 Z1347 90)⟩⟩,⟨⟨Z139,Z1858,Z3654,(R (R Z6889 u24 24) u88 88)⟩,⟨Z512,(R u8 Z2067 8),(R (R Z4580 u96 96) u124 124),(R (R Z7674 u24 24) u88 88)⟩,⟨(R Z907 u26 26),(R u45 (R u43 Z2383 43) 45),(R (R Z5528 u87 87) u120 120),(R Z907 u26 26)⟩,⟨Z1420,(R (R Z2865 u24 24) u64 64),(R (R Z5771 u96 96) u124 124),Z1420⟩⟩,⟨⟨(R u65 Z225 65),(R u109 Z1924 109),Z3764,(R (R Z7112 u24 24) u88 88)⟩,⟨(R Z587 u16 16),Z2177,Z5022,(R Z587 u16 16)⟩,⟨(R u22 Z1044 22),(R u113 Z2521 113),(R Z5560 u87 87),(R u22 Z1044 22)⟩,⟨(R (R Z1516 u94 94) u125 125),(R u127 (R u107 Z3044 107) 127),(R (R Z5811 u120 120) u124 124),(R (R Z1516 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1648 u16 16) u64 64),Z3418,Z6326⟩,⟨(R Z348 u72 72),(R Z1991 u110 110),(R Z4106 u120 120),(R (R Z7364 u16 16) u94 94)⟩,⟨(R u109 Z664 109),(R u107 Z2234 107),Z5249,(R u109 Z664 109)⟩,⟨Z1266,Z2645,Z5681,Z1266⟩⟩,⟨⟨(R u65 Z69 65),Z1781,Z3613,Z6630⟩,⟨Z455,Z2049,(R Z4498 u120 120),(R (R (R Z7634 u24 24) u88 88) u94 94)⟩,⟨(R Z773 u111 111),(R (R Z2294 u112 112) u124 124),Z5352,(R Z773 u111 111)⟩,⟨(R (R u90 Z1354 90) u94 94),(R u22 Z2750 22),Z5726,(R (R u90 Z1354 90) u94 94)⟩⟩,⟨⟨(R u8 Z159 8),Z1875,Z3684,(R (R Z6959 u24 24) u88 88)⟩,⟨(R u43 Z531 43),(R (R Z2098 u72 72) u120 120),(R Z4933 u120 120),(R Z7777 u94 94)⟩,⟨Z954,(R Z2457 u16 16),(R Z5535 u87 87),Z954⟩,⟨Z1431,Z2946,(R (R (R Z5783 u96 96) u120 120) u124 124),Z1431⟩⟩,⟨⟨(R u65 Z232 65),(R u109 Z1936 109),Z3823,(R (R (R Z7229 u24 24) u88 88) u94 94)⟩,⟨Z597,(R Z2203 u110 110),(R Z5026 u124 124),Z597⟩,⟨(R Z1093 u86 86),(R u113 Z2549 113),(R Z5653 u96 96),(R Z1093 u86 86)⟩,⟨Z1573,(R Z3075 u64 64),(R Z5824 u120 120),Z1573⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u49 (R u1 Z1688 1) 49),Z3460,(R (R Z6450 u24 24) u88 88)⟩,⟨(R u8 Z354 8),Z2018,Z4232,(R (R Z7429 u24 24) u88 88)⟩,⟨(R u78 Z708 78),(R u43 Z2243 43),(R Z5268 u96 96),(R u78 Z708 78)⟩,⟨(R u90 Z1283 90),Z2652,(R (R Z5698 u112 112) u120 120),(R u90 Z1283 90)⟩⟩,⟨⟨(R u1 Z92 1),(R u107 Z1815 107),Z3618,(R (R Z6781 u24 24) u88 88)⟩,⟨(R (R Z485 u14 14) u26 26),(R u8 Z2059 8),(R Z4536 u112 112),(R (R (R Z7654 u24 24) u88 88) u94 94)⟩,⟨(R u49 (R u1 Z840 1) 49),(R u45 Z2310 45),(R (R Z5378 u96 96) u120 120),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1362,Z2787,(R Z5753 u96 96),Z1362⟩⟩,⟨⟨Z176,Z1886,Z3716,(R (R Z6976 u24 24) u88 88)⟩,⟨(R u107 Z548 107),(R u45 (R u43 Z2103 43) 45),Z4993,(R u107 Z548 107)⟩,⟨Z997,(R u49 Z2505 49),(R (R Z5543 u87 87) u96 96),Z997⟩,⟨(R u90 Z1442 90),(R u126 (R u90 Z2979 90) 126),Z5796,(R u90 Z1442 90)⟩⟩,⟨⟨Z247,Z1965,Z3847,(R Z7301 u16 16)⟩,⟨Z614,(R u43 Z2213 43),(R Z5042 u112 112),Z614⟩,⟨(R u22 Z1102 22),(R u113 Z2555 113),(R Z5659 u120 120),(R u22 Z1102 22)⟩,⟨Z1578,(R u126 (R (R (R Z3209 u94 94) u110 110) u125 125) 126),(R (R Z5847 u120 120) u124 124),Z1578⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z1589,Z3339,(R (R Z6054 u24 24) u88 88)⟩,⟨Z300,Z1976,Z3863,(R (R (R Z7335 u16 16) u24 24) u88 88)⟩,⟨(R u109 (R u78 Z648 78) 109),(R u43 Z2225 43),(R (R Z5051 u120 120) u124 124),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u22 Z1113 22),(R u49 Z2578 49),(R (R Z5668 u96 96) u120 120),(R u22 Z1113 22)⟩⟩,⟨⟨(R u65 Z62 65),Z1742,Z3498,(R (R Z6470 u24 24) u88 88)⟩,⟨(R (R u8 Z375 8) u16 16),Z2032,(R Z4388 u87 87),(R (R Z7570 u24 24) u88 88)⟩,⟨Z724,(R u43 Z2249 43),(R Z5281 u120 120),Z724⟩,⟨(R u90 Z1335 90),(R u113 Z2708 113),(R Z5711 u96 96),(R u90 Z1335 90)⟩⟩,⟨⟨(R u65 Z125 65),Z1850,Z3637,(R Z6849 u94 94)⟩,⟨(R u90 Z499 90),(R u8 Z2064 8),(R (R Z4574 u96 96) u120 120),(R (R Z7667 u24 24) u88 88)⟩,⟨(R u113 (R u65 Z872 65) 113),(R u45 Z2330 45),(R Z5523 u87 87),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1411,Z2841,(R (R Z5758 u96 96) u124 124),Z1411⟩⟩,⟨⟨(R Z189 u72 72),(R u45 Z1892 45),Z3761,(R Z7062 u16 16)⟩,⟨(R u107 Z558 107),Z2155,(R Z5009 u124 124),(R u107 Z558 107)⟩,⟨Z1029,(R u113 Z2515 113),(R (R Z5554 u87 87) u112 112),Z1029⟩,⟨Z1471,(R u127 (R u107 Z3037 107) 127),(R Z5804 u124 124),Z1471⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u127 Z1617 127),Z3399,(R (R (R Z6246 u16 16) u24 24) u88 88)⟩,⟨Z341,Z1985,Z3875,(R (R (R Z7341 u16 16) u24 24) u88 88)⟩,⟨(R u109 Z657 109),(R u107 Z2230 107),(R Z5226 u87 87),(R u109 Z657 109)⟩,⟨Z1161,Z2626,(R Z5675 u112 112),Z1161⟩⟩,⟨⟨(R u65 Z66 65),Z1768,Z3561,(R (R Z6486 u24 24) u88 88)⟩,⟨(R u1 Z414 1),(R Z2044 u111 111),Z4470,(R (R Z7574 u24 24) u88 88)⟩,⟨(R Z749 u16 16),(R u107 Z2270 107),(R Z5328 u87 87),(R Z749 u16 16)⟩,⟨(R u90 Z1348 90),(R u113 Z2720 113),(R Z5720 u112 112),(R u90 Z1348 90)⟩⟩,⟨⟨Z141,Z1859,Z3656,(R (R Z6905 u24 24) u88 88)⟩,⟨(R u43 Z519 43),(R u8 Z2068 8),(R Z4606 u120 120),(R (R Z7676 u24 24) u88 88)⟩,⟨(R u90 Z924 90),(R u45 (R u43 Z2393 43) 45),(R (R Z5532 u87 87) u96 96),(R u90 Z924 90)⟩,⟨Z1421,(R (R Z2866 u24 24) u64 64),(R (R Z5775 u96 96) u120 120),Z1421⟩⟩,⟨⟨(R u65 Z226 65),(R u109 Z1925 109),Z3773,(R (R Z7114 u24 24) u88 88)⟩,⟨(R Z588 u16 16),Z2178,Z5023,(R Z588 u16 16)⟩,⟨(R (R Z1089 u86 86) u87 87),(R u49 Z2524 49),(R (R Z5569 u87 87) u124 124),(R (R Z1089 u86 86) u87 87)⟩,⟨(R (R Z1517 u94 94) u125 125),Z3067,(R Z5818 u112 112),(R (R Z1517 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z1649 u16 16) u24 24) u64 64),Z3434,(R (R Z6354 u24 24) u88 88)⟩,⟨(R (R Z349 u72 72) u87 87),(R Z1993 u110 110),(R Z4200 u87 87),(R (R Z7411 u24 24) u88 88)⟩,⟨(R u78 Z698 78),(R u107 Z2239 107),(R Z5254 u120 120),(R u78 Z698 78)⟩,⟨Z1267,Z2646,(R Z5683 u120 120),Z1267⟩⟩,⟨⟨(R u65 Z70 65),Z1782,Z3614,(R (R Z6719 u24 24) u88 88)⟩,⟨Z459,Z2051,(R Z4500 u120 120),(R (R (R Z7643 u24 24) u88 88) u94 94)⟩,⟨(R Z776 u111 111),(R u45 Z2299 45),Z5355,(R Z776 u111 111)⟩,⟨(R (R u90 Z1356 90) u94 94),(R u126 Z2768 126),(R Z5728 u120 120),(R (R u90 Z1356 90) u94 94)⟩⟩,⟨⟨Z161,Z1882,Z3688,(R (R (R Z6973 u24 24) u88 88) u94 94)⟩,⟨(R u107 Z542 107),(R (R (R Z2099 u72 72) u112 112) u120 120),(R Z4970 u87 87),(R Z7782 u94 94)⟩,⟨Z959,(R (R Z2458 u16 16) u64 64),(R Z5536 u87 87),Z959⟩,⟨Z1432,Z2949,Z5790,Z1432⟩⟩,⟨⟨(R u65 Z233 65),Z1939,Z3829,(R (R Z7232 u24 24) u88 88)⟩,⟨Z603,(R Z2204 u110 110),Z5030,Z603⟩,⟨(R Z1094 u87 87),(R u113 Z2552 113),Z5654,(R Z1094 u87 87)⟩,⟨Z1574,(R Z3077 u64 64),(R Z5825 u124 124),Z1574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u113 (R u65 Z1714 65) 113),Z3464,(R (R Z6454 u24 24) u88 88)⟩,⟨(R u8 Z357 8),Z2020,(R Z4236 u112 112),(R (R Z7430 u24 24) u88 88)⟩,⟨(R (R (R u78 Z720 78) u94 94) u110 110),(R u43 Z2245 43),(R (R Z5273 u96 96) u120 120),(R (R (R u78 Z720 78) u94 94) u110 110)⟩,⟨(R u90 Z1284 90),Z2664,(R (R Z5702 u120 120) u124 124),(R u90 Z1284 90)⟩⟩,⟨⟨(R u1 Z100 1),(R u107 Z1819 107),Z3619,(R (R Z6806 u24 24) u88 88)⟩,⟨(R u90 Z488 90),Z2060,(R Z4540 u120 120),(R (R (R Z7655 u24 24) u88 88) u94 94)⟩,⟨(R u49 (R u1 Z846 1) 49),(R u109 Z2322 109),(R Z5385 u112 112),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1383,Z2797,(R Z5754 u96 96),Z1383⟩⟩,⟨⟨Z177,Z1887,Z3756,(R (R Z6977 u24 24) u88 88)⟩,⟨(R u107 Z551 107),(R u109 (R u107 Z2129 107) 109),(R Z4998 u120 120),(R u107 Z551 107)⟩,⟨Z999,(R u113 Z2506 113),(R (R Z5545 u87 87) u96 96),Z999⟩,⟨Z1447,(R u126 (R u90 Z2990 90) 126),(R Z5797 u112 112),Z1447⟩⟩,⟨⟨(R u22 (R u8 Z263 8) 22),Z1967,Z3848,(R (R (R Z7320 u16 16) u24 24) u88 88)⟩,⟨Z615,(R u43 Z2214 43),(R Z5043 u120 120),Z615⟩,⟨(R u22 Z1103 22),(R u113 Z2556 113),(R Z5663 u96 96),(R u22 Z1103 22)⟩,⟨Z1580,(R u128 (R u127 Z3244 127) 128),(R (R Z5854 u112 112) u124 124),Z1580⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z1610,Z3352,(R Z6106 u16 16)⟩,⟨(R u8 Z308 8),Z1979,Z3864,(R (R (R Z7336 u16 16) u24 24) u88 88)⟩,⟨(R u109 (R u78 Z651 78) 109),(R u107 Z2226 107),(R Z5223 u87 87),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u22 Z1114 22),(R u49 Z2579 49),(R (R Z5669 u96 96) u124 124),(R u22 Z1114 22)⟩⟩,⟨⟨(R u65 Z63 65),Z1754,Z3500,(R (R Z6474 u24 24) u88 88)⟩,⟨(R (R (R u8 Z377 8) u16 16) u24 24),Z2035,(R (R Z4404 u87 87) u112 112),(R (R Z7571 u24 24) u88 88)⟩,⟨(R Z746 u16 16),(R u43 Z2250 43),(R Z5282 u124 124),(R Z746 u16 16)⟩,⟨(R u90 Z1341 90),(R u113 Z2713 113),(R (R Z5713 u96 96) u120 120),(R u90 Z1341 90)⟩⟩,⟨⟨(R u65 Z126 65),Z1853,Z3641,(R Z6850 u94 94)⟩,⟨(R u90 (R u78 Z502 78) 90),(R u8 Z2065 8),(R (R Z4575 u96 96) u120 120),(R (R Z7669 u24 24) u88 88)⟩,⟨(R u113 (R u65 Z875 65) 113),(R u45 Z2331 45),(R Z5524 u87 87),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1413,Z2843,(R Z5762 u96 96),Z1413⟩⟩,⟨⟨(R Z190 u72 72),(R u45 Z1898 45),Z3762,(R (R Z7095 u24 24) u88 88)⟩,⟨Z565,Z2175,(R Z5012 u96 96),Z565⟩,⟨Z1030,(R u113 Z2516 113),(R (R Z5555 u87 87) u120 120),Z1030⟩,⟨Z1503,(R u107 Z3041 107),(R (R Z5807 u112 112) u120 120),Z1503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z1619 u87 87) u96 96),Z3413,(R Z6270 u16 16)⟩,⟨Z344,Z1988,Z3881,(R (R Z7353 u16 16) u94 94)⟩,⟨(R u109 Z660 109),(R u107 Z2232 107),Z5247,(R u109 Z660 109)⟩,⟨(R Z1173 u24 24),Z2628,(R Z5676 u120 120),(R Z1173 u24 24)⟩⟩,⟨⟨(R u65 Z67 65),Z1770,Z3572,(R Z6578 u94 94)⟩,⟨(R u65 Z437 65),(R Z2046 u111 111),Z4472,(R (R Z7576 u24 24) u88 88)⟩,⟨Z752,(R u107 Z2272 107),(R Z5329 u87 87),Z752⟩,⟨(R u90 Z1349 90),(R u113 Z2726 113),(R Z5721 u120 120),(R u90 Z1349 90)⟩⟩,⟨⟨(R u8 Z152 8),Z1862,Z3672,(R (R (R Z6920 u16 16) u24 24) u88 88)⟩,⟨(R u43 Z522 43),(R u8 Z2069 8),(R Z4684 u124 124),Z7748⟩,⟨(R Z932 u86 86),(R u45 (R u43 Z2395 43) 45),(R Z5533 u87 87),(R Z932 u86 86)⟩,⟨Z1422,(R u49 Z2902 49),(R (R Z5776 u96 96) u124 124),Z1422⟩⟩,⟨⟨(R u65 Z227 65),(R u109 Z1930 109),Z3794,(R (R (R Z7176 u16 16) u24 24) u88 88)⟩,⟨(R Z590 u16 16),Z2201,(R Z5024 u112 112),(R Z590 u16 16)⟩,⟨(R (R Z1090 u86 86) u87 87),(R u49 Z2530 49),(R (R Z5573 u87 87) u120 120),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u22 Z1521 22),(R Z3073 u64 64),(R Z5819 u120 120),(R u22 Z1521 22)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z1650 u16 16) u24 24) u64 64),Z3437,(R (R Z6402 u24 24) u88 88)⟩,⟨(R (R Z350 u72 72) u87 87),(R Z1994 u110 110),Z4212,(R (R (R Z7425 u24 24) u88 88) u94 94)⟩,⟨(R u78 Z699 78),(R u107 Z2240 107),(R Z5258 u96 96),(R u78 Z699 78)⟩,⟨(R Z1279 u26 26),Z2648,(R Z5689 u120 120),(R Z1279 u26 26)⟩⟩,⟨⟨(R u65 Z71 65),Z1784,Z3616,(R (R Z6736 u24 24) u88 88)⟩,⟨(R (R Z480 u14 14) u26 26),(R u8 Z2053 8),(R Z4514 u96 96),(R (R (R Z7652 u24 24) u88 88) u94 94)⟩,⟨(R u78 Z804 78),(R u45 Z2301 45),(R Z5359 u120 120),(R u78 Z804 78)⟩,⟨(R (R u90 Z1358 90) u94 94),(R u126 Z2777 126),(R Z5739 u120 120),(R (R u90 Z1358 90) u94 94)⟩⟩,⟨⟨Z165,Z1884,Z3708,(R (R Z6974 u24 24) u88 88)⟩,⟨(R u107 Z545 107),(R (R (R Z2100 u72 72) u112 112) u120 120),(R (R Z4975 u87 87) u120 120),(R u107 Z545 107)⟩,⟨Z970,(R (R Z2459 u16 16) u64 64),(R (R Z5538 u87 87) u120 120),Z970⟩,⟨Z1433,(R (R Z2968 u26 26) u62 62),(R Z5791 u112 112),Z1433⟩⟩,⟨⟨(R u65 Z237 65),Z1943,Z3830,(R (R Z7234 u24 24) u88 88)⟩,⟨Z610,(R Z2206 u110 110),(R Z5032 u120 120),Z610⟩,⟨(R u22 Z1100 22),(R u113 Z2553 113),Z5655,(R u22 Z1100 22)⟩,⟨Z1575,(R Z3078 u64 64),(R (R Z5828 u112 112) u120 120),Z1575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u113 (R u65 Z1720 65) 113),Z3465,(R (R (R Z6458 u24 24) u88 88) u94 94)⟩,⟨(R u8 Z360 8),Z2021,(R Z4376 u87 87),(R (R (R Z7503 u24 24) u88 88) u94 94)⟩,⟨(R (R (R u78 Z721 78) u94 94) u110 110),(R u43 Z2246 43),Z5278,(R (R (R u78 Z721 78) u94 94) u110 110)⟩,⟨(R u90 Z1286 90),Z2670,(R Z5708 u96 96),(R u90 Z1286 90)⟩⟩,⟨⟨(R u65 Z115 65),(R u107 Z1828 107),Z3620,(R (R (R Z6820 u24 24) u88 88) u94 94)⟩,⟨(R u90 (R u78 Z491 78) 90),Z2061,(R Z4544 u124 124),(R (R (R Z7656 u24 24) u88 88) u94 94)⟩,⟨(R u49 (R u1 Z849 1) 49),(R u109 Z2324 109),(R Z5386 u120 120),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1385,(R u127 Z2827 127),(R Z5755 u96 96),Z1385⟩⟩,⟨⟨Z181,Z1888,Z3758,(R (R Z6978 u24 24) u88 88)⟩,⟨(R u107 Z554 107),(R u109 (R u107 Z2139 107) 109),(R Z5002 u96 96),(R u107 Z554 107)⟩,⟨Z1005,(R u113 Z2507 113),(R (R (R Z5547 u87 87) u96 96) u120 120),Z1005⟩,⟨(R u90 Z1453 90),(R u126 (R u90 Z2991 90) 126),(R Z5798 u120 120),(R u90 Z1453 90)⟩⟩,⟨⟨(R u78 Z282 78),Z1972,Z3859,(R Z7326 u16 16)⟩,⟨Z617,(R u43 Z2222 43),(R Z5044 u124 124),Z617⟩,⟨(R u22 Z1104 22),(R u113 Z2557 113),(R Z5664 u96 96),(R u22 Z1104 22)⟩,⟨Z1583,(R u128 (R u127 Z3246 127) 128),(R (R Z5857 u120 120) u124 124),Z1583⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 Z1611 127),Z3392,(R (R Z6122 u24 24) u88 88)⟩,⟨(R u8 Z309 8),Z1981,Z3866,(R (R (R Z7337 u16 16) u24 24) u88 88)⟩,⟨(R u109 (R u78 Z653 78) 109),(R u107 Z2228 107),(R Z5224 u87 87),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u22 Z1115 22),(R u113 Z2602 113),Z5673,(R u22 Z1115 22)⟩⟩,⟨⟨(R u65 Z64 65),Z1755,Z3536,(R (R Z6478 u24 24) u88 88)⟩,⟨(R (R (R u8 Z378 8) u16 16) u24 24),Z2038,(R (R Z4408 u87 87) u120 120),(R (R Z7572 u24 24) u88 88)⟩,⟨(R Z747 u16 16),(R u43 Z2251 43),Z5286,(R Z747 u16 16)⟩,⟨(R u90 Z1342 90),(R u113 Z2714 113),Z5717,(R u90 Z1342 90)⟩⟩,⟨⟨(R u65 Z127 65),Z1856,Z3649,(R Z6851 u94 94)⟩,⟨(R u90 (R u78 Z504 78) 90),Z2066,(R (R Z4576 u96 96) u120 120),(R (R Z7673 u24 24) u88 88)⟩,⟨(R u113 (R u65 Z876 65) 113),(R u45 Z2334 45),(R Z5526 u87 87),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1419,(R (R Z2864 u24 24) u64 64),(R (R Z5764 u96 96) u120 120),Z1419⟩⟩,⟨⟨(R u65 Z221 65),(R u109 Z1918 109),Z3763,(R (R (R Z7109 u24 24) u88 88) u94 94)⟩,⟨Z579,Z2176,(R (R Z5017 u96 96) u120 120),Z579⟩,⟨Z1031,(R u113 Z2517 113),(R (R Z5556 u87 87) u124 124),Z1031⟩,⟨(R (R Z1515 u94 94) u125 125),(R u127 (R u107 Z3042 107) 127),(R (R Z5808 u112 112) u124 124),(R (R Z1515 u94 94) u125 125)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1626,Z3417,(R (R Z6302 u24 24) u88 88)⟩,⟨(R (R Z347 u72 72) u87 87),(R Z1990 u110 110),(R Z4068 u87 87),(R (R Z7362 u16 16) u94 94)⟩,⟨(R u109 Z663 109),(R u107 Z2233 107),(R Z5248 u96 96),(R u109 Z663 109)⟩,⟨Z1254,Z2639,(R Z5677 u124 124),Z1254⟩⟩,⟨⟨(R u65 Z68 65),Z1780,Z3575,Z6606⟩,⟨(R u65 Z449 65),(R Z2048 u111 111),(R Z4476 u96 96),Z7612⟩,⟨Z758,(R u107 Z2277 107),(R Z5331 u87 87),Z758⟩,⟨(R u90 Z1353 90),Z2734,(R Z5722 u124 124),(R u90 Z1353 90)⟩⟩,⟨⟨(R u8 Z158 8),Z1863,Z3680,(R (R Z6934 u24 24) u88 88)⟩,⟨(R u43 Z525 43),Z2076,Z4928,(R Z7776 u94 94)⟩,⟨Z936,(R Z2456 u64 64),(R Z5534 u87 87),Z936⟩,⟨Z1423,(R Z2942 u125 125),(R (R (R Z5779 u96 96) u112 112) u120 120),Z1423⟩⟩,⟨⟨(R u65 Z231 65),(R u109 Z1931 109),Z3800,(R (R Z7215 u24 24) u88 88)⟩,⟨Z592,(R Z2202 u110 110),(R Z5025 u120 120),Z592⟩,⟨(R (R Z1091 u86 86) u87 87),(R u49 Z2531 49),(R (R (R Z5577 u87 87) u112 112) u120 120),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1572,(R Z3074 u64 64),(R Z5823 u112 112),Z1572⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z1651 u16 16) u24 24) u64 64),Z3439,Z6426⟩,⟨(R (R Z351 u72 72) u87 87),(R Z1995 u110 110),(R Z4216 u96 96),(R (R Z7428 u24 24) u88 88)⟩,⟨(R u78 Z702 78),(R (R u107 Z2241 107) u111 111),Z5259,(R u78 Z702 78)⟩,⟨(R u90 Z1281 90),Z2651,(R Z5694 u120 120),(R u90 Z1281 90)⟩⟩,⟨⟨(R u1 Z91 1),Z1807,Z3617,(R (R (R Z6767 u16 16) u24 24) u88 88)⟩,⟨(R (R Z484 u14 14) u26 26),(R u8 Z2058 8),(R Z4516 u96 96),(R (R (R Z7653 u24 24) u88 88) u94 94)⟩,⟨(R (R (R Z828 u72 72) u96 96) u112 112),(R u45 Z2306 45),(R Z5363 u96 96),(R (R (R Z828 u72 72) u96 96) u112 112)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z2783 u86 86) u120 120),(R (R Z5743 u112 112) u120 120),(R (R u90 Z1359 90) u94 94)⟩⟩,⟨⟨Z175,Z1885,Z3712,(R (R Z6975 u24 24) u88 88)⟩,⟨(R u107 Z547 107),(R (R (R Z2101 u72 72) u112 112) u120 120),Z4991,(R u107 Z547 107)⟩,⟨Z989,(R (R Z2460 u16 16) u64 64),(R (R Z5542 u87 87) u96 96),Z989⟩,⟨(R u90 Z1441 90),(R (R Z2971 u26 26) u62 62),(R Z5792 u120 120),(R u90 Z1441 90)⟩⟩,⟨⟨(R u65 Z239 65),Z1964,Z3843,(R (R (R Z7295 u16 16) u24 24) u88 88)⟩,⟨Z612,(R u43 Z2212 43),(R Z5038 u120 120),Z612⟩,⟨(R u22 Z1101 22),(R u113 Z2554 113),Z5657,(R u22 Z1101 22)⟩,⟨Z1577,(R u128 (R u126 Z3195 126) 128),(R (R Z5843 u112 112) u120 120),Z1577⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R u113 (R u65 Z1723 65) 113),Z3467,(R (R Z6462 u24 24) u88 88)⟩,⟨(R u8 Z366 8),Z2025,(R Z4380 u87 87),(R (R Z7506 u24 24) u88 88)⟩,⟨(R (R (R u78 Z722 78) u94 94) u110 110),(R u43 Z2247 43),Z5279,(R (R (R u78 Z722 78) u94 94) u110 110)⟩,⟨Z1293,(R (R Z2675 u120 120) u124 124),(R Z5709 u96 96),Z1293⟩⟩,⟨⟨(R u65 Z116 65),Z1837,Z3632,(R (R Z6823 u24 24) u88 88)⟩,⟨(R u90 (R u78 Z497 78) 90),(R u8 Z2062 8),(R (R Z4572 u96 96) u112 112),(R (R (R Z7658 u24 24) u88 88) u94 94)⟩,⟨(R u49 (R u1 Z850 1) 49),(R u109 Z2326 109),(R Z5521 u87 87),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1409,(R u127 Z2830 127),(R (R Z5756 u96 96) u112 112),Z1409⟩⟩,⟨⟨Z182,Z1889,Z3759,(R (R Z6980 u24 24) u88 88)⟩,⟨(R u107 Z556 107),(R u109 (R u107 Z2140 107) 109),Z5003,(R u107 Z556 107)⟩,⟨Z1018,(R u113 Z2508 113),(R (R (R Z5548 u87 87) u96 96) u124 124),Z1018⟩,⟨Z1466,Z2999,(R Z5799 u124 124),Z1466⟩⟩,⟨⟨(R u78 Z291 78),Z1973,Z3860,(R (R (R Z7333 u16 16) u24 24) u88 88)⟩,⟨Z618,(R u43 Z2223 43),(R (R Z5047 u112 112) u120 120),Z618⟩,⟨(R u22 Z1105 22),(R u113 Z2558 113),(R Z5665 u96 96),(R u22 Z1105 22)⟩,⟨Z1584,(R u127 (R (R Z3263 u111 111) u125 125) 127),(R (R (R Z5863 u112 112) u120 120) u124 124),Z1584⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13019 ok13019)
