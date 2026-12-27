import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s19972 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 105565599039546) (lf 57349) (lf 57349)) (node (lf 34638441930803) (lf 1098994318696153126) (lf 34638441930803) (lf 34638441930803)) (node (lf 1728667) (lf 8707691958588081111082) (lf 1728667) (lf 1728667)) (lf 3293461)) (node (node (lf 1253525) (lf 9298059816646293913624) (lf 1253525) (lf 1253525)) (node (lf 35738356211759) (lf 1071986467847127148) (lf 35738356211759) (lf 35738356211759)) (lf 15638257831) (lf 3318163)) (node (node (lf 30239724216359) (lf 864791188308672558) (lf 30239724216359) (lf 30239724216359)) (node (lf 40136939708425) (lf 9002803819577788989454) (lf 40136939708425) (lf 40136939708425)) (lf 131957436268750) (lf 15033983072)) (node (node (lf 59926672416805) (lf 1004403881100640264) (lf 59926672416805) (lf 59926672416805)) (node (lf 64327135043605) (lf 16375513148) (lf 64327135043605) (lf 64327135043605)) (lf 16577781943) (lf 10200907800))) (node (node (node (lf 2617368583) (lf 123158724870216) (lf 2617368583) (lf 2617368583)) (node (lf 66524816023607) (lf 950367285326413872) (lf 66524816023607) (lf 66524816023607)) (node (lf 141302345441489) (lf 828759092486406192) (lf 141302345441489) (lf 141302345441489)) (lf 3326247)) (node (node (lf 12282224791) (lf 864777994169073694) (lf 12282224791) (lf 12282224791)) (node (lf 106115691405495) (lf 129751499767816) (lf 106115691405495) (lf 106115691405495)) (lf 108807456308923179341512744) (lf 3285391)) (node (node (lf 1384489) (lf 954876376337989678) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 127554355527716) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 141303419363565) (lf 1134990677303123992)) (node (node (lf 61026049777679) (lf 950356288330924052) (lf 61026049777679) (lf 61026049777679)) (node (lf 12618104419557378146326) (lf 17181868148) (lf 12618104419557378146326) (lf 12618104419557378146326)) (lf 16980599019) (lf 102265185058846))) (node (node (node (lf 92919001325703) (lf 138554572243056) (lf 92919001325703) (lf 92919001325703)) (node (lf 12953526425) (lf 1044951124375568440) (lf 12953526425) (lf 12953526425)) (node (lf 1892547) (lf 1071957873766400056) (lf 1892547) (lf 1892547)) (lf 3277113)) (node (node (lf 2080595979) (lf 837761893560336424) (lf 2080595979) (lf 2080595979)) (node (lf 106115691389105) (lf 1153014972222357512) (lf 106115691389105) (lf 106115691389105)) (lf 7315742763) (lf 3219847)) (node (node (lf 57728185999369) (lf 9298086854736732602422) (lf 57728185999369) (lf 57728185999369)) (node (lf 12322920481182758551566) (lf 107763548586026) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 9445818464107209818288) (lf 116559171977262)) (node (node (lf 132504104607913) (lf 14161674320) (lf 132504104607913) (lf 132504104607913)) (node (lf 6510288981) (lf 7010555471708161441828) (lf 6510288981) (lf 6510288981)) (lf 139105000128748) (lf 123156577386536))) (node (node (node (lf 10604372102) (lf 864774695634190360) (lf 10604372102) (lf 10604372102)) (node (lf 855786745484361882) (lf 17181696060) (lf 855786745484361882) (lf 855786745484361882)) (lf 15906709733) (lf 3260741)) (node (node (lf 999903581552459918) (lf 9298113868637915480104) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 11953940559313576148996) (lf 93468018163726) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 16980484331) (lf 1335340)) (node (node (lf 1400875) (lf 9298239982621621616704) (lf 1400875) (lf 1400875)) (node (lf 14027448521) (lf 17181311024) (lf 14027448521) (lf 14027448521)) (lf 13724936101522781798484) (lf 1008913531800387648)) (node (node (lf 12416606373) (lf 1004407181514620964) (lf 12416606373) (lf 12416606373)) (node (lf 1008925627771322520) (lf 6494019617145101828134) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 1157563658807279808) (lf 12482723886)))) (node (node (node (node (lf 1204359) (lf 131953878499386) (lf 1204359) (lf 1204359)) (node (lf 93696104703966975552176150) (lf 122606955495466) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1126021966727823514) (lf 1044928579018129450) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 3522841)) (node (node (lf 1237015) (lf 9298167903037351002136) (lf 1237015) (lf 1237015)) (node (lf 4362592303) (lf 140753327874156) (lf 4362592303) (lf 4362592303)) (lf 16577781927) (lf 3490145)) (node (node (lf 88859811084653856798556166) (lf 864793387331960878) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535120437257) (lf 1044913185855340558) (lf 44535120437257) (lf 44535120437257)) (lf 62129856946281) (lf 1597560)) (node (node (lf 26941189349415) (lf 1062965519663857672) (lf 26941189349415) (lf 26941189349415)) (node (lf 102762974708232082422267924) (lf 129755123646526) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 13872496543863466164280) (lf 105563317338136))) (node (node (node (lf 11208302727) (lf 116562057658446) (lf 11208302727) (lf 11208302727)) (node (lf 35737953443865) (lf 1062972119417978928) (lf 35737953443865) (lf 35737953443865)) (node (lf 140752589668560) (lf 1044931877553012784) (lf 140752589668560) (lf 140752589668560)) (lf 3359023)) (node (node (lf 31337759285257) (lf 7084369466302363254814) (lf 31337759285257) (lf 31337759285257)) (node (lf 105565935583414) (lf 6272631650169745866760) (lf 105565935583414) (lf 105565935583414)) (lf 132506789404873) (lf 3178869)) (node (node (lf 57727112241189) (lf 1080980466318344238) (lf 57727112241189) (lf 57727112241189)) (node (lf 1712331) (lf 17181212708) (lf 1712331) (lf 1712331)) (lf 141303419363537) (lf 954870333990141982)) (node (node (lf 91277957943849737030778894) (lf 14966620196) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 2023641) (lf 8560036937906308562980) (lf 2023641) (lf 2023641)) (lf 1135045111048913082) (lf 123155906297886))) (node (node (node (lf 92369178402950) (lf 6715371531134182948888) (lf 92369178402950) (lf 92369178402950)) (node (lf 1531963) (lf 140752455139384) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 936856480001851452) (lf 1925283) (lf 1925283)) (lf 3195197)) (node (node (lf 1532059) (lf 7084369471799921393704) (lf 1532059) (lf 1532059)) (node (lf 106115624272048) (lf 8707691939896383438856) (lf 106115624272048) (lf 106115624272048)) (lf 16846266603) (lf 3506557)) (node (node (lf 101716705222823) (lf 864793391090106426) (lf 101716705222823) (lf 101716705222823)) (node (lf 113813078204559) (lf 130853293113386) (lf 113813078204559) (lf 113813078204559)) (lf 16846332147) (lf 878304194132918326)) (node (node (lf 16107700401) (lf 15839518828) (lf 16107700401) (lf 16107700401)) (node (lf 6510288969) (lf 1153018272636338212) (lf 6510288969) (lf 6510288969)) (lf 210014909087806) (lf 376876))) (node (node (node (lf 3422740499) (lf 7084369463003828371480) (lf 3422740499) (lf 3422740499)) (node (lf 1126002723126591642) (lf 1044951125180874820) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 15906676933) (lf 3359055)) (node (node (lf 319523) (lf 1134999473396580392) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 7674584203072756809742) (lf 125908377215173) (lf 125908377215173)) (lf 16980484325) (lf 13087719478)) (node (node (lf 90068884532267569981440010) (lf 9298239987019668127816) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 132506252353743) (lf 114361155321906) (lf 132506252353743) (lf 132506252353743)) (lf 16443662549) (lf 109964249989192)) (node (node (lf 16443138213) (lf 1071979317867429924) (lf 16443138213) (lf 16443138213)) (node (lf 761883) (lf 828753594928267302) (lf 761883) (lf 761883)) (lf 3285391) (lf 15033172014)))) (node (node (node (node (lf 106663500726406) (lf 113262583201856) (lf 106663500726406) (lf 106663500726406)) (node (lf 7010591510958326464662) (lf 1062972119015325738) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1843423) (lf 140748897353770) (lf 1843423) (lf 1843423)) (lf 3473695)) (node (node (lf 3691241495) (lf 6715371534432717832222) (lf 3691241495) (lf 3691241495)) (node (lf 4228341815) (lf 81372987424776) (lf 4228341815) (lf 4228341815)) (lf 66527500755017) (lf 3260771)) (node (node (lf 127005875314855) (lf 1008908577555300398) (lf 127005875314855) (lf 127005875314855)) (node (lf 128107132035269) (lf 9932603412) (lf 128107132035269) (lf 128107132035269)) (lf 62129856716849) (lf 107212584615960)) (node (node (lf 61026184060967) (lf 950349690858405902) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098997070630109332) (lf 127557308317776) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 13872496542763149099064) (lf 123155503644696))) (node (node (node (lf 13356032135) (lf 123159530176596) (lf 13356032135) (lf 13356032135)) (node (lf 11511056563710617518104) (lf 140752455073840) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 106994141370981130044981282) (lf 140749300006960) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3195187)) (node (node (lf 828746454143238280) (lf 8855274911780210950174) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015844192414) (lf 8560027915313891016712) (lf 105015844192414) (lf 105015844192414)) (lf 132506789159081) (lf 3252619)) (node (node (lf 57728185999399) (lf 131949449314350) (lf 57728185999399) (lf 57728185999399)) (node (lf 1712325) (lf 104464745218086) (lf 1712325) (lf 1712325)) (lf 132507057856689) (lf 1134999473395925027)) (node (node (lf 62125695688749) (lf 14966718512) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728663) (lf 765702100633337892) (lf 1728663) (lf 1728663)) (lf 14020088513050675216444) (lf 11274649640))) (node (node (node (lf 109962438312073) (lf 819738698689380376) (lf 109962438312073) (lf 109962438312073)) (node (lf 34638576115755) (lf 127557509644348) (lf 34638576115755) (lf 34638576115755)) (node (lf 7315726437) (lf 1099009158747635772) (lf 7315726437) (lf 7315726437)) (lf 3375425)) (node (node (lf 1261716) (lf 837761897721184296) (lf 1261716) (lf 1261716)) (node (lf 140750441873584) (lf 140746615652360) (lf 140750441873584) (lf 140750441873584)) (lf 16846250155) (lf 3441023)) (node (node (lf 128104984289445) (lf 8265042167208377647162) (lf 128104984289445) (lf 128104984289445)) (node (lf 8781650092566125265038) (lf 101166881374256) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 2007157) (lf 878307492936286266)) (node (node (lf 11289668611578869858322) (lf 2097375) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5973286937) (lf 936838887815741476) (lf 5973286937) (lf 5973286937)) (lf 141304224686273) (lf 13422362668))) (node (node (node (lf 7748434236364146507923) (lf 7084387477402337886232) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723839311917) (lf 1062972121565462608) (lf 68723839311917) (lf 68723839311917)) (lf 15369543845) (lf 3375445)) (node (node (lf 1368227) (lf 900819985864507436) (lf 1368227) (lf 1368227)) (node (lf 13893181639) (lf 7231889366900686536718) (lf 13893181639) (lf 13893181639)) (lf 7584210991) (lf 12886237248)) (node (node (lf 128655344099490) (lf 1004380791356112904) (lf 128655344099490) (lf 128655344099490)) (node (lf 132506252353737) (lf 129754720993336) (lf 132506252353737) (lf 132506252353737)) (lf 1135041812513980628) (lf 116561319755860)) (node (node (lf 16443187349) (lf 1004403883113906214) (lf 16443187349) (lf 16443187349)) (node (lf 1007691) (lf 6789194546121779052586) (lf 1007691) (lf 1007691)) (lf 3547567) (lf 102266795671606)))) (node (node (node (node (lf 4630814725) (lf 12885884992) (lf 4630814725) (lf 4630814725)) (node (lf 9076653869361651826838) (lf 950360688256548912) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1585320401323098192) (lf 1153035865225297962) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3162407)) (node (node (lf 12282175639) (lf 837756396002181150) (lf 12282175639) (lf 12282175639)) (node (lf 34638307647519) (lf 9127297032) (lf 34638307647519) (lf 34638307647519)) (lf 66528037642281) (lf 3309929)) (node (node (lf 1035927981128999074) (lf 1080969471201902638) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 8560262142083443769540) (lf 96768029491236) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 13577312605488510992464) (lf 1008913529116033048)) (node (node (lf 61026049810471) (lf 116008006680590) (lf 61026049810471) (lf 61026049810471)) (node (lf 679959) (lf 134156257230956) (lf 679959) (lf 679959)) (lf 1007731) (lf 92369580261406))) (node (node (node (lf 40133852209157) (lf 131956428636256) (lf 40133852209157) (lf 40133852209157)) (node (lf 12416639129) (lf 1062965522482430002) (lf 12416639129) (lf 12416639129)) (node (lf 1876163) (lf 1153049059767681072) (lf 1876163) (lf 1876163)) (lf 3326259)) (node (node (lf 972878684850667656) (lf 8265042151815214858270) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 11806208975238779568176) (lf 8560036922513145774088) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 1080992018976014504) (lf 3449251)) (node (node (lf 31338833158153) (lf 7822320307239519846454) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695823) (lf 97867943788586) (lf 1695823) (lf 1695823)) (lf 141303419314353) (lf 8053612588)) (node (node (lf 62125695672361) (lf 14161526846) (lf 62125695672361) (lf 62125695672361)) (node (lf 1630359) (lf 8707628904894762926116) (lf 1630359) (lf 1630359)) (lf 141304224719085) (lf 105564391079976))) (node (node (node (lf 25840603750407) (lf 83570937135128) (lf 25840603750407) (lf 25840603750407)) (node (lf 138001528610995) (lf 130856044576828) (lf 138001528610995) (lf 138001528610995)) (node (lf 7852630117) (lf 1153051262549065832) (lf 7852630117) (lf 7852630117)) (lf 3522881)) (node (node (lf 1288063580368977934) (lf 900812292504485928) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1630403) (lf 6272559595874242691086) (lf 1630403) (lf 1630403)) (lf 68726792478765) (lf 10939990040)) (node (node (lf 6789194545579406164104) (lf 8855364999165921312826) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 62127843434569) (lf 127555160834096) (lf 62127843434569) (lf 62127843434569)) (lf 66528306045013) (lf 1008913531397734458)) (node (node (lf 12550856883) (lf 1004399484933111844) (lf 12550856883) (lf 12550856883)) (node (lf 14564368537) (lf 140748494700580) (lf 14564368537) (lf 14564368537)) (lf 141304157569216) (lf 16107044908))) (node (node (node (lf 1243039678052057092) (lf 9297996766251510611992) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 35738356244535) (lf 1062977070374420584) (lf 35738356244535) (lf 35738356244535)) (lf 7449927719) (lf 3359063)) (node (node (lf 10773348921001831055364) (lf 900822184887795756) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893165191) (lf 9002776797980024717326) (lf 13893165191) (lf 13893165191)) (lf 132507192090831) (lf 14227767331)) (node (node (lf 33538124898341) (lf 1004396184519131144) (lf 33538124898341) (lf 33538124898341)) (node (lf 1728707) (lf 13959299132) (lf 1728707) (lf 1728707)) (lf 974963) (lf 1135039060579942512)) (node (node (lf 134152768077972) (lf 1044951123167608870) (lf 134152768077972) (lf 134152768077972)) (node (lf 2056415) (lf 8560081977201117233194) (lf 2056415) (lf 2056415)) (lf 3326217) (lf 123157516910646))))) (node (node (node (node (node (lf 155653) (lf 109963645616186) (lf 155653) (lf 155653)) (node (lf 31339772796967) (lf 140752454991910) (lf 31339772796967) (lf 31339772796967)) (node (lf 2056395) (lf 1153022671085568042) (lf 2056395) (lf 2056395)) (lf 3375385)) (node (node (lf 14295441557) (lf 9298086838244058185752) (lf 14295441557) (lf 14295441557)) (node (lf 35738356211743) (lf 1071986468652433516) (lf 35738356211743) (lf 35738356211743)) (lf 16577847527) (lf 3375457)) (node (node (lf 56628540203047) (lf 954863182198259758) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729796874311) (lf 828740400788733966) (lf 57729796874311) (lf 57729796874311)) (lf 131957436235982) (lf 16107462768)) (node (node (lf 59927477755949) (lf 116007604027400) (lf 59927477755949) (lf 59927477755949)) (node (lf 102762974726248130400632900) (lf 2097212) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 135805928259766) (lf 10200924184))) (node (node (node (lf 4764852231) (lf 131954818023496) (lf 4764852231) (lf 4764852231)) (node (lf 31339772715033) (lf 950373882396278832) (lf 31339772715033) (lf 31339772715033)) (node (lf 1153045214564909264) (lf 1153022671488221232) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3244331)) (node (node (lf 12282159239) (lf 900806791724908574) (lf 12282159239) (lf 12282159239)) (node (lf 106115691405471) (lf 130851011411976) (lf 106115691405471) (lf 106115691405471)) (lf 108807751456828358694338600) (lf 3375473)) (node (node (lf 26940786663461) (lf 113257751363630) (lf 26940786663461) (lf 26940786663461)) (node (lf 8560262142083443753096) (lf 129753378816036) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 132507192107185) (lf 1135014318682636312)) (node (node (lf 61027123585039) (lf 116008409333780) (lf 61027123585039) (lf 61027123585039)) (node (lf 1777875) (lf 6272640672762163413028) (lf 1777875) (lf 1777875)) (lf 16980598971) (lf 105563719991326))) (node (node (node (lf 110511187370119) (lf 16912449656) (lf 110511187370119) (lf 110511187370119)) (node (lf 12416524441) (lf 1044957721445335096) (lf 12416524441) (lf 12416524441)) (node (lf 1892515) (lf 140749836877880) (lf 1892515) (lf 1892515)) (lf 3359035)) (node (node (lf 3959676955) (lf 900812289283047464) (lf 3959676955) (lf 3959676955)) (node (lf 141300197744825) (lf 792708305234821128) (lf 141300197744825) (lf 141300197744825)) (lf 7449960491) (lf 3375485)) (node (node (lf 97318121824421) (lf 1135007169977974838) (lf 97318121824421) (lf 97318121824421)) (node (lf 12322920481182758518798) (lf 114360618450986) (lf 12322920481182758518798) (lf 12322920481182758518798)) (lf 9445818463007429755056) (lf 116561319460910)) (node (node (lf 12886352040) (lf 14966980688) (lf 12886352040) (lf 12886352040)) (node (lf 5973385289) (lf 7674638258362913259556) (lf 5973385289) (lf 5973385289)) (lf 140754468897004) (lf 131952670539816))) (node (node (node (lf 13825597574) (lf 900803493190025240) (lf 13825597574) (lf 13825597574)) (node (lf 1126004372998078634) (lf 1071972722542493758) (lf 1126004372998078634) (lf 1126004372998078634)) (lf 15638241477) (lf 3293509)) (node (node (lf 999903581552427150) (lf 9298167911833444024360) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 97926681115941660810297348) (lf 96766553096206) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 139104396091621) (lf 1597484)) (node (node (lf 32438747504683) (lf 8265096218100487585864) (lf 32438747504683) (lf 32438747504683)) (node (lf 15101206735) (lf 101167015591986) (lf 15101206735) (lf 15101206735)) (lf 13724936103172250566740) (lf 107215269593152)) (node (node (lf 12416606357) (lf 1044957720103157796) (lf 12416606357) (lf 12416606357)) (node (lf 761939) (lf 765703200144965670) (lf 761939) (lf 761939)) (lf 3162371) (lf 12885426222)))) (node (node (node (node (lf 1335431) (lf 12483231802) (lf 1335431) (lf 1335431)) (node (lf 93696104730989123407757334) (lf 1004407181917274154) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6510321749) (lf 1062942977796046890) (lf 6510321749) (lf 6510321749)) (lf 3359007)) (node (node (lf 2080579607) (lf 9298239960631389061144) (lf 2080579607) (lf 2080579607)) (node (lf 4362592287) (lf 1099009165123027054) (lf 4362592287) (lf 4362592287)) (lf 15503777959) (lf 3514795)) (node (node (lf 88859811120682653817520134) (lf 900822184887795758) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 57729259970569) (lf 1071934784022216718) (lf 57729259970569) (lf 57729259970569)) (lf 62129856946257) (lf 16912769148)) (node (node (lf 26941189349391) (lf 1098994316682887176) (lf 26941189349391) (lf 26941189349391)) (node (lf 134704470204565) (lf 17181425726) (lf 134704470204565) (lf 134704470204565)) (lf 13872496543863466033208) (lf 109961363914776))) (node (node (node (lf 13355786375) (lf 131955220676686) (lf 13355786375) (lf 13355786375)) (node (lf 66524816023593) (lf 1071972721602969648) (lf 66524816023593) (lf 66524816023593)) (node (lf 1153045214564909264) (lf 1062946276330930224) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3457327)) (node (node (lf 10330573028832560988180) (lf 7379517371482252951582) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 864796144299327646) (lf 6493992579054663139336) (lf 864796144299327646) (lf 864796144299327646)) (lf 132506789404841) (lf 3195253)) (node (node (lf 26940786663433) (lf 116556286296110) (lf 26940786663433) (lf 26940786663433)) (node (lf 1663173) (lf 93469628776486) (lf 1663173) (lf 1663173)) (lf 141303419363505) (lf 1135014319085289502)) (node (node (lf 1450033) (lf 14161362986) (lf 1450033) (lf 1450033)) (node (lf 1777815) (lf 8707610890496253411364) (lf 1777815) (lf 1777815)) (lf 2072701) (lf 131951999451166))) (node (node (node (lf 109961364447366) (lf 7084306412609045069848) (lf 109961364447366) (lf 109961364447366)) (node (lf 34638710399027) (lf 116011630624828) (lf 34638710399027) (lf 34638710399027)) (node (lf 1990851) (lf 1044942872669356092) (lf 1990851) (lf 1990851)) (lf 3244349)) (node (node (lf 12550660251) (lf 819747499211669544) (lf 12550660251) (lf 12550660251)) (node (lf 1153027620231119024) (lf 882780298319200264) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 15906726091) (lf 3359103)) (node (node (lf 97318121824393) (lf 9298023806540972556346) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297862) (lf 134151828045866) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 16443662515) (lf 954870335600754742)) (node (node (lf 131954281685160) (lf 15973638254) (lf 131954281685160) (lf 131954281685160)) (node (lf 8120967257) (lf 828752495416639524) (lf 8120967257) (lf 8120967257)) (lf 210014640652350) (lf 12214255660))) (node (node (node (lf 10134659219) (lf 7379517368183718068248) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026797) (lf 1062965523690389572) (lf 35738222026797) (lf 35738222026797)) (lf 15906676901) (lf 3440975)) (node (node (lf 352291) (lf 100059182383148) (lf 352291) (lf 352291)) (node (lf 15369674949) (lf 8560027918612425900046) (lf 15369674949) (lf 15369674949)) (lf 1135039063399416036) (lf 12482723875)) (node (node (lf 12483649698) (lf 1135017065582624840) (lf 12483649698) (lf 12483649698)) (node (lf 15101206729) (lf 17181327410) (lf 15101206729) (lf 15101206729)) (lf 139104664461525) (lf 1135017070347386952)) (node (node (lf 16443138197) (lf 140752454975524) (lf 16443138197) (lf 16443138197)) (node (lf 680011) (lf 8707691956389057855526) (lf 680011) (lf 680011)) (lf 3293443) (lf 16107044910)))) (node (node (node (node (lf 1409359877) (lf 116561118134336) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925158) (lf 1071979318270083114) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 8707718980185845383210) (lf 1827023) (lf 1827023)) (lf 3490079)) (node (node (lf 10268893331) (lf 6862945487022662680606) (lf 10268893331) (lf 10268893331)) (node (lf 34638576082975) (lf 90169080578056) (lf 34638576082975) (lf 34638576082975)) (lf 66528037642341) (lf 3342691)) (node (node (lf 127004935774343) (lf 1080966172666970158) (lf 127004935774343) (lf 127004935774343)) (node (lf 119310502109321) (lf 129752305074196) (lf 119310502109321) (lf 119310502109321)) (lf 62129722695761) (lf 107212584632344)) (node (node (lf 61026184060943) (lf 1004392886386851854) (lf 61026184060943) (lf 61026184060943)) (node (lf 1098995421161226388) (lf 129757942218856) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 2056315) (lf 131951596797976))) (node (node (node (lf 7305658333200028598407) (lf 131955623329876) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 11511308769138242404392) (lf 116010422599730) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 1892581) (lf 8707718983484380266544) (lf 1892581) (lf 1892581)) (lf 3227955)) (node (node (lf 972861642219094152) (lf 7379562407478526738462) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1581121) (lf 8707601867903835865096) (lf 1581121) (lf 1581121)) (lf 1080992019110461640) (lf 3375481)) (node (node (lf 57727112241161) (lf 138546787581998) (lf 57727112241161) (lf 57727112241161)) (node (lf 1941713) (lf 129753513033766) (lf 1941713) (lf 1941713)) (lf 141303419347153) (lf 1134999476013858856)) (node (node (lf 35737416622121) (lf 14966784056) (lf 35737416622121) (lf 35737416622121)) (node (lf 2023647) (lf 7010528450110397169700) (lf 2023647) (lf 2023647)) (lf 14020088513050138345532) (lf 11274666024))) (node (node (node (lf 2885804043) (lf 837753097467297816) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124558541550665754) (lf 127558314950716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 140753461166140) (lf 7852597349) (lf 7852597349)) (lf 3408193)) (node (node (lf 1302559) (lf 9297996775047603634216) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 8707908112678497615880) (lf 565315) (lf 565315)) (lf 15772246187) (lf 3473791)) (node (node (lf 101716168319113) (lf 8855337977568157040698) (lf 101716168319113) (lf 101716168319113)) (node (lf 8781650092016033906830) (lf 11811651632) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727597867123) (lf 900827140340645946)) (node (node (lf 11289920815357227327522) (lf 1004393987374891044) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 8120901657) (lf 1044925280483246116) (lf 8120901657) (lf 8120901657)) (lf 141304224555201) (lf 13825065004))) (node (node (node (lf 1220629) (lf 7379535382582227583000) (lf 1220629) (lf 1220629)) (node (lf 1423172670715281452) (lf 1071972723750453328) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 7449944167) (lf 3391829)) (node (node (lf 1400995) (lf 927841584031383596) (lf 1400995) (lf 1400995)) (node (lf 15503794375) (lf 7674611224670521081870) (lf 15503794375) (lf 15503794375)) (lf 7449960495) (lf 13087801408)) (node (node (lf 26941055131685) (lf 14161084424) (lf 26941055131685) (lf 26941055131685)) (node (lf 696403) (lf 17181376568) (lf 696403) (lf 696403)) (lf 2023543) (lf 1135023667417153620)) (node (node (lf 16443023509) (lf 116009617293350) (lf 16443023509) (lf 16443023509)) (node (lf 614427) (lf 792726996932493354) (lf 614427) (lf 614427)) (lf 3178761) (lf 105565330604086)))) (node (node (node (node (lf 1105927) (lf 138551351017536) (lf 1105927) (lf 1105927)) (node (lf 1515577) (lf 116010288382000) (lf 1515577) (lf 1515577)) (node (lf 1585320401323098192) (lf 8781695107665167712298) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 3211559)) (node (node (lf 10671546515) (lf 86869472018462) (lf 10671546515) (lf 10671546515)) (node (lf 4228309039) (lf 104462731952136) (lf 4228309039) (lf 4228309039)) (lf 62129453998121) (lf 3342697)) (node (node (lf 1035920284480454790) (lf 954873077803057198) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 7969930299079227113608) (lf 11006345252) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 13577312605488510992432) (lf 1080971123154092056)) (node (node (lf 34637770743823) (lf 1044957718626762766) (lf 34637770743823) (lf 34637770743823)) (node (lf 974919) (lf 17181802604) (lf 974919) (lf 974919)) (lf 1007723) (lf 10603560990))) (node (node (node (lf 40134926082057) (lf 15033368672) (lf 40134926082057) (lf 40134926082057)) (node (lf 106115288719513) (lf 116010825252920) (lf 106115288719513) (lf 106115288719513)) (node (lf 1876131) (lf 1153051258790969392) (lf 1876131) (lf 1876131)) (lf 3359031)) (node (node (lf 972878684850651272) (lf 8855337962174994251806) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 1441187619047702584) (lf 8707610875103090622472) (lf 1441187619047702584) (lf 1441187619047702584)) (lf 1925227) (lf 3506553)) (node (node (lf 57728185999397) (lf 8265042165009354391606) (lf 57728185999397) (lf 57728185999397)) (node (lf 61028331806735) (lf 101166478721066) (lf 61028331806735) (lf 61028331806735)) (lf 141303419117745) (lf 13087211564)) (node (node (lf 62126769446957) (lf 14966833214) (lf 62126769446957) (lf 62126769446957)) (node (lf 2023575) (lf 1153014974101405732) (lf 2023575) (lf 2023575)) (lf 1153060609606975724) (lf 109962437656616))) (node (node (node (lf 43433863667727) (lf 1134990677302935576) (lf 43433863667727) (lf 43433863667727)) (node (lf 105015911211163) (lf 130856849883196) (lf 105015911211163) (lf 105015911211163)) (node (lf 7315693637) (lf 1153055660864077932) (lf 7315693637) (lf 7315693637)) (lf 3547567)) (node (node (lf 105014032031887) (lf 9298059825442386935848) (lf 105014032031887) (lf 105014032031887)) (node (lf 1663171) (lf 6493920524759159963662) (lf 1663171) (lf 1663171)) (lf 68727060930605) (lf 13087473688)) (node (node (lf 8560081976655523119240) (lf 8855446063959214129210) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192783) (lf 129754184122416) (lf 62128917192783) (lf 62128917192783)) (lf 68727329300565) (lf 1080971125435793466)) (node (node (lf 12282388627) (lf 1004403882979688484) (lf 12282388627) (lf 12282388627)) (node (lf 15101272265) (lf 8707718976887310499876) (lf 15101272265) (lf 15101272265)) (lf 141304157438144) (lf 983084))) (node (node (node (lf 1243039678253408260) (lf 864774699392434200) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 35738356244527) (lf 1071984268823871592) (lf 35738356244527) (lf 35738356244527)) (lf 16040927463) (lf 3424599)) (node (node (lf 15369314469) (lf 102262634922028) (lf 15369314469) (lf 15369314469)) (node (lf 15503777927) (lf 792711603769704462) (lf 15503777927) (lf 15503777927)) (lf 132507192058063) (lf 14228414548)) (node (node (lf 59926403964965) (lf 950356287525617672) (lf 59926403964965) (lf 59926403964965)) (node (lf 1990867) (lf 15570108476) (lf 1990867) (lf 1990867)) (lf 974951) (lf 138551552344184)) (node (node (lf 134152365310100) (lf 1044957720237375526) (lf 134152365310100) (lf 134152365310100)) (node (lf 1826971) (lf 8707655929791062081578) (lf 1826971) (lf 1826971)) (lf 3293455) (lf 131953610063926))))) (node (node (node (node (node (lf 155655) (lf 116560715481146) (lf 155655) (lf 155655)) (node (lf 34638441930791) (lf 1004399485335765034) (lf 34638441930791) (lf 34638441930791)) (node (lf 1663131) (lf 855777391849996330) (lf 1663131) (lf 1663131)) (lf 3424537)) (node (node (lf 14295441557) (lf 8265096191712208519192) (lf 14295441557) (lf 14295441557)) (node (lf 4362592311) (lf 1099008065611399276) (lf 4362592311) (lf 4362592311)) (lf 16040911047) (lf 3408225)) (node (node (lf 88858040197222780681601030) (lf 100063611633710) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 57729259986953) (lf 882783596854083598) (lf 57729259986953) (lf 57729259986953)) (lf 131407344877774) (lf 16107724912)) (node (node (lf 59927477723173) (lf 122604673794056) (lf 59927477723173) (lf 59927477723173)) (node (lf 102762089264516544363790356) (lf 107764890763326) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 66528306077753) (lf 100065759117336))) (node (node (node (lf 9597689991) (lf 13422755912) (lf 9597689991) (lf 9597689991)) (node (lf 66524279136297) (lf 1044957720908464176) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709958062288) (lf 855780690384879664) (lf 123709958062288) (lf 123709958062288)) (lf 3309867)) (node (node (lf 6715326495144419672198) (lf 927828389891784734) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 106115691372703) (lf 17180983304) (lf 106115691372703) (lf 106115691372703)) (lf 108807751488355205487591464) (lf 3457393)) (node (node (lf 31338833174565) (lf 1135020364117164078) (lf 31338833174565) (lf 31338833174565)) (node (lf 1695947) (lf 130852890460196) (lf 1695947) (lf 1695947)) (lf 141303419363561) (lf 756694358199435294)) (node (node (lf 91277957943850287122169870) (lf 1062965520469164052) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 1827033) (lf 6494001601647080685604) (lf 1827033) (lf 1827033)) (lf 16846315707) (lf 109961766567966))) (node (node (node (lf 110512261111943) (lf 711652306961285144) (lf 110512261111943) (lf 110512261111943)) (node (lf 106115288604825) (lf 1062965522885083192) (lf 106115288604825) (lf 106115288604825)) (node (lf 1990891) (lf 1153051259327840312) (lf 1990891) (lf 1990891)) (lf 3391803)) (node (node (lf 1302683) (lf 1134999473395974184) (lf 1302683) (lf 1302683)) (node (lf 141300197744817) (lf 8560081958509419560968) (lf 141300197744817) (lf 141300197744817)) (lf 109412288176133265261412394) (lf 3391869)) (node (node (lf 92919941079177) (lf 7822284280641524072506) (lf 92919941079177) (lf 92919941079177)) (node (lf 12322920480632667160590) (lf 127554758180906) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 7852679219) (lf 123158389325870)) (node (node (lf 131954281685160) (lf 15570985064) (lf 131954281685160) (lf 131954281685160)) (node (lf 8120901717) (lf 8560081973902582349860) (lf 8120901717) (lf 8120901717)) (lf 210014909153390) (lf 11275272232))) (node (node (node (lf 13825720463) (lf 954846689523777560) (lf 13825720463) (lf 13825720463)) (node (lf 1126004372998078618) (lf 1071979319612260414) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 15638241445) (lf 3342661)) (node (node (lf 8191210140077751713934) (lf 1080956277599633448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11953940565910645915652) (lf 127552879132686) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 16175177957) (lf 1335342)) (node (node (lf 58826892337163) (lf 8855392028460266979400) (lf 58826892337163) (lf 58826892337163)) (node (lf 16174948559) (lf 11945869362) (lf 16174948559) (lf 16174948559)) (lf 139104664576213) (lf 1135014321366990912)) (node (node (lf 16443187379) (lf 1062965521542905892) (lf 16443187379) (lf 16443187379)) (node (lf 761931) (lf 792724797909237798) (lf 761931) (lf 761931)) (lf 3252619) (lf 13422362670)))) (node (node (node (node (lf 1597575) (lf 138550948364346) (lf 1597575) (lf 1597575)) (node (lf 105015777091751) (lf 1004417077522071594) (lf 105015777091751) (lf 105015777091751)) (node (lf 8389402717) (lf 1071950177185005610) (lf 8389402717) (lf 8389402717)) (lf 3408159)) (node (node (lf 3691192343) (lf 1134990677303558168) (lf 3691192343) (lf 3691192343)) (node (lf 34638576148527) (lf 140753461166163) (lf 34638576148527) (lf 34638576148527)) (lf 9076870068535266164902) (lf 3539297)) (node (node (lf 88859811120685952352403462) (lf 927843783054671918) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 57729796874249) (lf 1098956382189092878) (lf 57729796874249) (lf 57729796874249)) (lf 62129856946225) (lf 16913031292)) (node (node (lf 61026184060971) (lf 140752454746120) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098997070630109380) (lf 114362363281476) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 113643491687329514818043960) (lf 113259898847256))) (node (node (node (lf 11208351879) (lf 13825409102) (lf 11208351879) (lf 11208351879)) (node (lf 66524816023577) (lf 1098994319367241776) (lf 66524816023577) (lf 66524816023577)) (node (lf 843877) (lf 1071953475719888944) (lf 843877) (lf 843877)) (lf 3178801)) (node (node (lf 84628054252196339615170568) (lf 7084387480700872769566) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565935583390) (lf 738665109706276872) (lf 105565935583390) (lf 105565935583390)) (lf 128108608430249) (lf 3277173)) (node (node (lf 57727649128487) (lf 1135023662652096558) (lf 57727649128487) (lf 57727649128487)) (node (lf 1941707) (lf 96768163708966) (lf 1941707) (lf 1941707)) (lf 132507191877809) (lf 864783498371137576)) (node (node (lf 26941189365801) (lf 14966669354) (lf 26941189365801) (lf 26941189365801)) (node (lf 1728711) (lf 6494019616045590200356) (lf 1728711) (lf 1728711)) (lf 68727329366077) (lf 10604183582))) (node (node (node (lf 109962438189190) (lf 756688308335345688) (lf 109962438189190) (lf 109962438189190)) (node (lf 34638710399019) (lf 116012436029500) (lf 34638710399019) (lf 34638710399019)) (node (lf 1990819) (lf 1071984262045827132) (lf 1990819) (lf 1990819)) (lf 3326269)) (node (node (lf 12550627475) (lf 9297978760649094119464) (lf 12550627475) (lf 12550627475)) (node (lf 140750441922744) (lf 936823494652952584) (lf 140750441922744) (lf 140750441922744)) (lf 15906726059) (lf 3383707)) (node (node (lf 101716705222821) (lf 7600959380553625829434) (lf 101716705222821) (lf 101716705222821)) (node (lf 8191291231262545068174) (lf 17181261866) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16846315699) (lf 1008913531129298998)) (node (node (lf 131954281685160) (lf 15973736558) (lf 131954281685160) (lf 131954281685160)) (node (lf 6510288921) (lf 8707691955289546227748) (lf 6510288921) (lf 6510288921)) (lf 1720442135784570942) (lf 12482723884))) (node (node (node (lf 12013707411) (lf 819738703118647320) (lf 12013707411) (lf 12013707411)) (node (lf 68723839311931) (lf 1098994320709419076) (lf 68723839311931) (lf 68723839311931)) (lf 16443547845) (lf 3457359)) (node (node (lf 417827) (lf 102258474074156) (lf 417827) (lf 417827)) (node (lf 1026937276696404162) (lf 8781388847497343172622) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 1957999) (lf 12483584058)) (node (node (lf 128655344099490) (lf 8855392031758801862734) (lf 128655344099490) (lf 128655344099490)) (node (lf 16174948553) (lf 12348522552) (lf 16174948553) (lf 16174948553)) (lf 16980549861) (lf 1008922877850550356)) (node (node (lf 12416491669) (lf 950356289538883622) (lf 12416491669) (lf 12416491669)) (node (lf 1007699) (lf 1153025969352065062) (lf 1007699) (lf 1007699)) (lf 3318163) (lf 983086)))) (node (node (node (node (lf 4630585349) (lf 123158187999296) (lf 4630585349) (lf 4630585349)) (node (lf 9076653869361651925142) (lf 140752455024682) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1826975) (lf 1153025969620500522) (lf 1826975) (lf 1826975)) (lf 3522847)) (node (node (lf 10671562903) (lf 86864505962526) (lf 10671562903) (lf 10671562903)) (node (lf 4228341807) (lf 93467615510536) (lf 4228341807) (lf 4228341807)) (lf 66527500738633) (lf 3178857)) (node (node (lf 127005875298439) (lf 900825483422728238) (lf 127005875298439) (lf 127005875298439)) (node (lf 128106595131529) (lf 1153051256911921172) (lf 128106595131529) (lf 128106595131529)) (lf 62129722499121) (lf 878304192119652376)) (node (node (lf 34637770743847) (lf 1004396184921784334) (lf 34637770743847) (lf 34637770743847)) (node (lf 974937) (lf 130857453863016) (lf 974937) (lf 974937)) (lf 1024123) (lf 10201530392))) (node (node (node (lf 1122313) (lf 14228062292) (lf 1122313) (lf 1122313)) (node (lf 12953526455) (lf 950367285460631602) (lf 12953526455) (lf 12953526455)) (node (lf 1925349) (lf 1153029268558086192) (lf 1925349) (lf 1925349)) (lf 3277107)) (node (node (lf 972878684850667668) (lf 8855301933377975222302) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 35738356260921) (lf 6494001586253917896712) (lf 35738356260921) (lf 35738356260921)) (lf 1080992019110461608) (lf 3408249)) (node (node (lf 26940786647049) (lf 7084387493895012302902) (lf 26940786647049) (lf 26940786647049)) (node (lf 1941701) (lf 130853024677926) (lf 1941701) (lf 1941701)) (lf 141303419347121) (lf 1134999473396146216)) (node (node (lf 62126769446959) (lf 1728572) (lf 62126769446959) (lf 62126769446959)) (node (lf 1826967) (lf 7674611236765148987428) (lf 1826967) (lf 1826967)) (lf 141304224768245) (lf 100066832859176))) (node (node (node (lf 1171471) (lf 900803493190008856) (lf 1171471) (lf 1171471)) (node (lf 94905178124558541550600218) (lf 129756532932668) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 1153051260133146692) (lf 7047258181) (lf 7047258181)) (lf 3440961)) (node (node (lf 1288063580369010710) (lf 7379562412976084877352) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 581699) (lf 1153051256106614792) (lf 581699) (lf 581699)) (lf 9224444023324234301610) (lf 3506559)) (node (node (lf 128105521160357) (lf 900822188109135930) (lf 128105521160357) (lf 128105521160357)) (node (lf 1712209) (lf 107763951239216) (lf 1712209) (lf 1712209)) (lf 66528306159701) (lf 954870335869190202)) (node (node (lf 11289920813158002606098) (lf 1004396186398179364) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 15101272277) (lf 1062939679261163556) (lf 15101272277) (lf 15101272277)) (lf 141303419248833) (lf 14227767340))) (node (node (node (lf 1243006692703223812) (lf 7822257240352062128152) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1423205656064114732) (lf 140751650029648) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 7047274567) (lf 3490133)) (node (node (lf 1466531) (lf 100063611633708) (lf 1466531) (lf 1466531)) (node (lf 13490512007) (lf 8560054940210190172174) (lf 13490512007) (lf 13490512007)) (lf 7449927727) (lf 13423370312)) (node (node (lf 33538393350187) (lf 1004392885984198664) (lf 33538393350187) (lf 33538393350187)) (node (lf 679955) (lf 12751192124) (lf 679955) (lf 679955)) (lf 991351) (lf 1135030264486920288)) (node (node (lf 101167016476820) (lf 1004407181648838694) (lf 101167016476820) (lf 101167016476820)) (node (lf 1007643) (lf 7010555475006696325162) (lf 1007643) (lf 1007643)) (lf 3211529) (lf 109963377180726)))) (node (node (node (node (lf 1006706695) (lf 113263120072776) (lf 1006706695) (lf 1006706695)) (node (lf 35737953558569) (lf 122607358148656) (lf 35737953558569) (lf 35737953558569)) (node (lf 193520556802136) (lf 1153049059365027882) (lf 193520556802136) (lf 193520556802136)) (lf 3227943)) (node (node (lf 12282159251) (lf 819741997224280094) (lf 12282159251) (lf 12282159251)) (node (lf 4228309023) (lf 114358336749576) (lf 4228309023) (lf 4228309023)) (lf 66527500509225) (lf 3391851)) (node (node (lf 8486322021408760414342) (lf 1080973869248479278) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8560226109437932765320) (lf 104464611000356) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 13577312605488242360368) (lf 107212585238552)) (node (node (lf 61027123585067) (lf 1062965520066510862) (lf 61027123585067) (lf 61027123585067)) (node (lf 581655) (lf 134156391448686) (lf 581655) (lf 581655)) (lf 1007675) (lf 10603577374))) (node (node (node (lf 9740205152082650513412) (lf 138553498501216) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 101717107875993) (lf 122607895019576) (lf 101717107875993) (lf 101717107875993)) (node (lf 1925351) (lf 1153055656837546032) (lf 1925351) (lf 1925351)) (lf 3424567)) (node (node (lf 1269787) (lf 900806794946347038) (lf 1269787) (lf 1269787)) (node (lf 1441187619047702576) (lf 7231889363602151653384) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 7449976939) (lf 3539321)) (node (node (lf 57727112224777) (lf 900819989085880374) (lf 57727112224777) (lf 57727112224777)) (node (lf 12322920481182758551622) (lf 11408998442) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 9445818464107210014928) (lf 107214866432046)) (node (node (lf 62126769446953) (lf 13154017348) (lf 62126769446953) (lf 62126769446953)) (node (lf 9076798002143725928598) (lf 6789194542823244169252) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 140754468946164) (lf 113260972589096))) (node (node (node (lf 9961593105863866925062) (lf 819738698689396760) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 138001528610987) (lf 134154579509308) (lf 138001528610987) (lf 138001528610987)) (node (lf 7852564549) (lf 1153055660998295662) (lf 7852564549) (lf 7852564549)) (lf 3178821)) (node (node (lf 999886538786652302) (lf 8855392010868080934952) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1613893) (lf 666610814203101198) (lf 1613893) (lf 1613893)) (lf 13429734148749317144620) (lf 13087522846)) (node (node (lf 8560118005452542083208) (lf 1135009369001230394) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 62128917192777) (lf 130853695766576) (lf 62128917192777) (lf 62128917192777)) (lf 13724936103172250681444) (lf 1135014320964337722)) (node (node (lf 16308953267) (lf 116009483075620) (lf 16308953267) (lf 16308953267)) (node (lf 15101272217) (lf 8781695104366632828964) (lf 15101272217) (lf 15101272217)) (lf 1157563658807279808) (lf 16912449580))) (node (node (node (lf 10268876947) (lf 7822320290746845429784) (lf 10268876947) (lf 10268876947)) (node (lf 35738356244511) (lf 1099005866588143720) (lf 35738356244511) (lf 35738356244511)) (lf 16577798375) (lf 3490135)) (node (node (lf 125355601207458) (lf 1135039055815114796) (lf 125355601207458) (lf 125355601207458)) (node (lf 1646665) (lf 7231916388498450808846) (lf 1646665) (lf 1646665)) (lf 1080995317913796814) (lf 14227767363)) (node (node (lf 59927477723179) (lf 950357387037261832) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728659) (lf 15838576700) (lf 1728659) (lf 1728659)) (lf 974903) (lf 86871619387416)) (node (node (lf 134152767963284) (lf 1062965521677123622) (lf 134152767963284) (lf 134152767963284)) (node (lf 1728715) (lf 1153018273038991402) (lf 1728715) (lf 1728715)) (lf 3178773) (lf 12214796342))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 123157785346106) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 93696104730989123407855638) (lf 1004403883382341674) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 2056347) (lf 936842186350624810) (lf 2056347) (lf 2056347)) (lf 3490073)) (node (node (lf 1745045) (lf 9298113859841822457880) (lf 1745045) (lf 1745045)) (node (lf 35738356146207) (lf 140753327775852) (lf 35738356146207) (lf 35738356146207)) (lf 16040911015) (lf 3440993)) (node (node (lf 88859811120685952419553314) (lf 1135007169977434158) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 57729796874309) (lf 936826793187835918) (lf 57729796874309) (lf 57729796874309)) (lf 1974385) (lf 1335416)) (node (node (lf 11068532859376786292772) (lf 1044957718224109576) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 102762974726248130400632852) (lf 127556100358206) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 13872496543863466164312) (lf 102264782405656))) (node (node (node (lf 10134560903) (lf 138551887888456) (lf 10134560903) (lf 10134560903)) (node (lf 66524279136281) (lf 1062965522348212272) (lf 66524279136281) (lf 66524279136281)) (node (lf 140752589668568) (lf 936845484885508144) (lf 140752589668568) (lf 140752589668568)) (lf 3375405)) (node (node (lf 1253401) (lf 6863008537417445982238) (lf 1253401) (lf 1253401)) (node (lf 105015911309471) (lf 6125057697579801018376) (lf 105015911309471) (lf 105015911309471)) (lf 108807751488355205353373736) (lf 3482023)) (node (node (lf 22542605918217) (lf 1008922871206674478) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925323) (lf 134151425392676) (lf 1925323) (lf 1925323)) (lf 132507192074417) (lf 107212987269150)) (node (node (lf 91277957943850287122137102) (lf 14161313828) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1777863) (lf 747687702123823140) (lf 1777863) (lf 1777863)) (lf 16846250171) (lf 116558836432926))) (node (node (node (lf 110512261243017) (lf 7379409281792660979736) (lf 110512261243017) (lf 110512261243017)) (node (lf 864792845495894168) (lf 1071972722139840568) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1925315) (lf 1062953972912341052) (lf 1925315) (lf 1925315)) (lf 3178813)) (node (node (lf 1269907) (lf 6863008542915004121128) (lf 1269907) (lf 1269907)) (node (lf 141300197695665) (lf 828737102253850632) (lf 141300197695665) (lf 141300197695665)) (lf 16040960235) (lf 3416479)) (node (node (lf 128104447402149) (lf 8855301948771138011194) (lf 128104447402149) (lf 128104447402149)) (node (lf 131405666967695) (lf 129753781469226) (lf 131405666967695) (lf 131405666967695)) (lf 8255332403) (lf 131954482479150)) (node (node (lf 16107577512) (lf 15839420524) (lf 16107577512) (lf 16107577512)) (node (lf 5973385241) (lf 8707655926492527198244) (lf 5973385241) (lf 5973385241)) (lf 210014909153342) (lf 138549740404776))) (node (node (node (lf 3422724115) (lf 1134990677302951960) (lf 3422724115) (lf 3422724115)) (node (lf 1126004372998013082) (lf 140751649882174) (lf 1126004372998013082) (lf 1126004372998013082)) (lf 16443613413) (lf 3424585)) (node (node (lf 303139) (lf 9298239969427482083368) (lf 303139) (lf 303139)) (node (lf 14295834821) (lf 130851414065166) (lf 14295834821) (lf 14295834821)) (lf 16980517101) (lf 1597486)) (node (node (lf 90068884478223274941366282) (lf 1080973869785677896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 123709085573321) (lf 104465550524466) (lf 123709085573321) (lf 123709085573321)) (lf 16980549875) (lf 954873085252239432)) (node (node (lf 12013838485) (lf 1062972118612672548) (lf 12013838485) (lf 12013838485)) (node (lf 1007709) (lf 8560081975002093977638) (lf 1007709) (lf 1007709)) (lf 3260675) (lf 14227767342)))) (node (node (node (node (lf 1597587) (lf 109964048269376) (lf 1597587) (lf 1597587)) (node (lf 135802505322675) (lf 1044957720505810986) (lf 135802505322675) (lf 135802505322675)) (node (lf 8389369941) (lf 1098971775351881770) (lf 8389369941) (lf 8389369941)) (lf 3440927)) (node (node (lf 2080563219) (lf 756691601904173086) (lf 2080563219) (lf 2080563219)) (node (lf 34638576148511) (lf 140753462091886) (lf 34638576148511) (lf 34638576148511)) (lf 1908841) (lf 3162467)) (node (node (lf 100616656707719) (lf 954865381221548078) (lf 100616656707719) (lf 100616656707719)) (node (lf 99135754527527676485877768) (lf 93468420816916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 62129856913489) (lf 878288798956634136)) (node (node (lf 26941189316623) (lf 14966439950) (lf 26941189316623) (lf 26941189316623)) (node (lf 972894631594852500) (lf 17181474884) (lf 972894631594852500) (lf 972894631594852500)) (lf 13872496543862660726840) (lf 116558433779736))) (node (node (node (lf 11208417415) (lf 138552290541646) (lf 11208417415) (lf 11208417415)) (node (lf 66524279021593) (lf 140751649767472) (lf 66524279021593) (lf 66524279021593)) (node (lf 942183) (lf 1098975073886765104) (lf 942183) (lf 942183)) (lf 3162419)) (node (node (lf 10330573028832560988168) (lf 7379535385880762466334) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105565935550622) (lf 7231862342004387381256) (lf 105565935550622) (lf 105565935550622)) (lf 128108474212521) (lf 3309941)) (node (node (lf 31338833174537) (lf 1080987063388209198) (lf 31338833174537) (lf 31338833174537)) (node (lf 15906513093) (lf 11140562982) (lf 15906513093) (lf 15906513093)) (lf 141303419347177) (lf 92369916461096)) (node (node (lf 35737416622125) (lf 14161412144) (lf 35737416622125) (lf 35737416622125)) (node (lf 2023635) (lf 6789167521225479897124) (lf 2023635) (lf 2023635)) (lf 14020088513050675347548) (lf 138549069316126))) (node (node (node (lf 900812294652502150) (lf 9297915701458217795608) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 33539064487979) (lf 122609505796156) (lf 33539064487979) (lf 33539064487979)) (node (lf 8929278100447367282850) (lf 140753326932028) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935)) (node (node (lf 1269909) (lf 7379535391378320605224) (lf 1269909) (lf 1269909)) (node (lf 140750441922736) (lf 1044909887320457224) (lf 140750441922736) (lf 140750441922736)) (lf 16040943787) (lf 3408255)) (node (node (lf 97318121808009) (lf 7822320309438543102010) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125297806) (lf 97868346441776) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 9224480056519836713138) (lf 1135014320695902262)) (node (node (lf 1466419) (lf 2097363) (lf 1466419) (lf 1466419)) (node (lf 8120901705) (lf 855774093315112996) (lf 8120901705) (lf 8120901705)) (lf 141304224686305) (lf 12885426220))) (node (node (node (lf 12013756563) (lf 9297978751853001097240) (lf 12013756563) (lf 12013756563)) (node (lf 68723570860077) (lf 1062965524495695952) (lf 68723570860077) (lf 68723570860077)) (lf 16443547813) (lf 3211601)) (node (node (lf 1351843) (lf 837769590141796396) (lf 1351843) (lf 1351843)) (node (lf 5302198343) (lf 765690006005432334) (lf 5302198343) (lf 5302198343)) (lf 7584211023) (lf 13087752250)) (node (node (lf 15704875170) (lf 1135039055815180400) (lf 15704875170) (lf 15704875170)) (node (lf 16175079633) (lf 104465953177656) (lf 16175079633) (lf 16175079633)) (lf 16980549845) (lf 1080980471888609364)) (node (node (lf 16443187365) (lf 1004399485067329574) (lf 16443187365) (lf 16443187365)) (node (lf 679963) (lf 1153035864956862502) (lf 679963) (lf 679963)) (lf 3350935) (lf 16912449582)))) (node (node (node (node (lf 4630683653) (lf 131954281152576) (lf 4630683653) (lf 4630683653)) (node (lf 9076626847213796245654) (lf 950357389721616432) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1843297) (lf 1153029268155433002) (lf 1843297) (lf 1843297)) (lf 3326245)) (node (node (lf 10268893319) (lf 819741997224263710) (lf 10268893319) (lf 10268893319)) (node (lf 4228341791) (lf 96766150443016) (lf 4228341791) (lf 4228341791)) (lf 66528037642313) (lf 3211625)) (node (node (lf 819747502366670982) (lf 927847081589604398) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 128107668971721) (lf 93469494558756) (lf 128107668971721) (lf 128107668971721)) (lf 62129454063665) (lf 954870333587488792)) (node (node (lf 25841409253391) (lf 1004403881503293454) (lf 25841409253391) (lf 25841409253391)) (node (lf 729111) (lf 17181769832) (lf 729111) (lf 729111)) (lf 8389615675) (lf 138548666662936))) (node (node (node (lf 40133852209159) (lf 138552693194836) (lf 40133852209159) (lf 40133852209159)) (node (lf 12416639145) (lf 1044951123972915250) (lf 12416639145) (lf 12416639145)) (node (lf 1990885) (lf 1153035865627951152) (lf 1990885) (lf 1990885)) (lf 3309875)) (node (node (lf 7969822186296669536392) (lf 7822320294045380313118) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 35738222010417) (lf 747672308961034248) (lf 35738222010417) (lf 35738222010417)) (lf 1080992019110232232) (lf 3424633)) (node (node (lf 57727649128485) (lf 864791192066850870) (lf 57727649128485) (lf 57727649128485)) (node (lf 129756332376260) (lf 96768432144426) (lf 129756332376260) (lf 129756332376260)) (lf 132507057660081) (lf 8053424163)) (node (node (lf 35737416605737) (lf 1826876) (lf 35737416605737) (lf 35737416605737)) (node (lf 2023623) (lf 8560054952304818077732) (lf 2023623) (lf 2023623)) (lf 141304224768237) (lf 102265856147496))) (node (node (node (lf 25840603750411) (lf 1008889885857513496) (lf 25840603750411) (lf 25840603750411)) (node (lf 105015911276715) (lf 129757338239036) (lf 105015911276715) (lf 105015911276715)) (node (lf 7047258149) (lf 1153052360450097232) (lf 7047258149) (lf 7047258149)) (lf 3506497)) (node (node (lf 1288063580369010702) (lf 864783495485456424) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1614019) (lf 1153055654153191432) (lf 1614019) (lf 1614019)) (lf 1941613) (lf 3539327)) (node (node (lf 128104447385737) (lf 8265069188806141919290) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412361) (lf 114361021104176) (lf 53331750412361) (lf 53331750412361)) (lf 68727597867093) (lf 1008908577555300387)) (node (node (lf 11289920815357025861650) (lf 950356289404665892) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 14564368585) (lf 1098968476816998436) (lf 14564368585) (lf 14564368585)) (lf 141304157569248) (lf 15033172012))) (node (node (node (lf 10182981044251920580612) (lf 8264979098121896673304) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 1062977069569114216) (lf 1564735) (lf 1564735)) (lf 7047274535) (lf 3539285)) (node (node (lf 1351717) (lf 1135007169977434156) (lf 1351717) (lf 1351717)) (node (lf 15503843527) (lf 8781415869095107444750) (lf 15503843527) (lf 15503843527)) (lf 7449731119) (lf 13826023502)) (node (node (lf 59926672416811) (lf 950350789967396872) (lf 59926672416811) (lf 59926672416811)) (node (lf 1745107) (lf 13153894460) (lf 1745107) (lf 1745107)) (lf 8121147447) (lf 131954482544752)) (node (node (lf 134152768077988) (lf 950367284655325222) (lf 134152768077988) (lf 134152768077988)) (node (lf 12765696388744587329562) (lf 7674638261661448142890) (lf 12765696388744587329562) (lf 12765696388744587329562)) (lf 3293449) (lf 116560447045686)))) (node (node (node (node (lf 2617319431) (lf 116561655005256) (lf 2617319431) (lf 2617319431)) (node (lf 35737953558553) (lf 950363986791481392) (lf 35737953558553) (lf 35737953558553)) (node (lf 193520556769360) (lf 1153051258388316202) (lf 193520556769360) (lf 193520556769360)) (lf 3260711)) (node (node (lf 10671546503) (lf 837756396002197534) (lf 10671546503) (lf 10671546503)) (node (lf 4228243487) (lf 127552476479496) (lf 4228243487) (lf 4228243487)) (lf 108807751488355205487820872) (lf 3342701)) (node (node (lf 1035927981061849222) (lf 109959216431150) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8560262138234951729288) (lf 114360215797796) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507192107241) (lf 1134990677302861848)) (node (node (lf 61026049810447) (lf 1071979316391034894) (lf 61026049810447) (lf 61026049810447)) (node (lf 974871) (lf 17181818990) (lf 974871) (lf 974871)) (lf 16980599027) (lf 100066161770526))) (node (node (node (lf 79791760605869319544422404) (lf 16107110512) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12953526441) (lf 950367285863284792) (lf 12953526441) (lf 12953526441)) (node (lf 1990887) (lf 1062950674377441336) (lf 1990887) (lf 1990887)) (lf 3506487)) (node (node (lf 2080595987) (lf 819747494782418984) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047669808) (lf 8560054936911655288840) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 7315742795) (lf 3187075)) (node (node (lf 57727649128457) (lf 9298059833138968330294) (lf 57727649128457) (lf 57727649128457)) (node (lf 12322785372643846045710) (lf 104465013653546) (lf 12322785372643846045710) (lf 12322785372643846045710)) (lf 8892402629997261095088) (lf 107215269134382)) (node (node (lf 11216124826914795126824) (lf 14161576004) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1777753) (lf 792723698397610020) (lf 1777753) (lf 1777753)) (lf 140754468946156) (lf 116559507521576))) (node (node (node (lf 113810124955783) (lf 837753097467314200) (lf 113810124955783) (lf 113810124955783)) (node (lf 102816351084699) (lf 17181597756) (lf 102816351084699) (lf 102816351084699)) (lf 6778560549) (lf 3195205)) (node (node (lf 999903581552459926) (lf 954855488033030184) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 55531042021381) (lf 91268994875406) (lf 55531042021381) (lf 55531042021381)) (lf 16175177963) (lf 11275624488)) (node (node (lf 8560118009301034123400) (lf 8855365002464456196160) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1513271052884099144) (lf 134152230699056) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 13724918087124272316500) (lf 954870336271843392)) (node (node (lf 8929061901273685835922) (lf 122606552842276) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14564270233) (lf 1153051257985663012) (lf 14564270233) (lf 14564270233)) (lf 141303352131776) (lf 12214255662))) (node (node (node (lf 1220755) (lf 900803496411463704) (lf 1220755) (lf 1220755)) (node (lf 4362592315) (lf 140753059438696) (lf 4362592315) (lf 4362592315)) (lf 15638257863) (lf 3359067)) (node (node (lf 1368103) (lf 837769590141796398) (lf 1368103) (lf 1368103)) (node (lf 57729259987013) (lf 8781442890692871716878) (lf 57729259987013) (lf 57729259987013)) (lf 131957436268774) (lf 14228676692)) (node (node (lf 33538393350181) (lf 950360685572194312) (lf 33538393350181) (lf 33538393350181)) (node (lf 1744981) (lf 15972810812) (lf 1744981) (lf 1744981)) (lf 16577880247) (lf 92369177608216)) (node (node (lf 1499191) (lf 1071979318001647654) (lf 1499191) (lf 1499191)) (node (lf 2056403) (lf 828755793951522858) (lf 2056403) (lf 2056403)) (lf 3277077) (lf 138550679928886))))))
set_option maxRecDepth 524288 in
private def p19972 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x22c1e98dad1b3517ae00386810bd534be2b78d2e993703cc64d4dbf811602aa6dec29d18bd36ee1b98073070d19d634586748cd31b343344db9837a1f626dac5751b6918c607986308847173c2114db7853636aa6dac4f11a7714742e58d0d0d4533261cb839504151a9e1bb8d3a8d4b0ddc664438d8d4e1a92174c2e9071936ce2b685c09b6306cc14482be9b5f194415f4dad8d9a19443598603057e163c09f80ae9b5704041054da98da618ae353862a9b4f139c2e046c58b2e15d46d1421384261b12668c27d01160aec6688ce89b4b33ac3294da3852e31b2303c3d30c0d35ee6bd858a9b4301fc00840e5882a028406580e49b3f0c942044d9d8b46348a6adc40d0b2a356a6cdc60b0d9603546ccc3f50b8d19ce20786728c0f02ac303858a84271b1c35a421184220eec10946738b2a15d41b983c50aae19ca636cc6d01a9365e04180991b2b0f6405a4d9386e6155c1c343918ade0e426c8c2f9009933ee20a8cfa9b1f09b415d4d8d87ba34aa6c5c0730cb534ae04c82391a55362604380d09b0f035466882be9b0b333c15e4d838aea16742e34d818aea162a6bfc1d9047207e2339c3870ce619d4363868b0d6a1b3c3648d7d8b0e171428485ae9af7129c35a4d798aea33926bbc3cb19bf103466f4ca186ee32826bac6c70c8918ee366863a9a3f031420a809507ba318464484270586347c0684d6f815635bc3014d738192350c0f880d09ae334343594d3785de19e63668679074133ce1418cf31a6d35be366860b0d96317c6b6c3f519f935ae1bb808307b20e426b3c6b91acd108e208837107b6108a6b4c0c90555359e343841c99e7182c1368cf28cb7032406846598cb619626b2c0c51a01358e369866d8d4e19b26b0c2410161357e12082d09abb15dc2ce82911ab7171c6accd0f0839355e2e984269aab0f3c6a9c4970b1d354614f8d209a9f0a841644d4d818a346a20cc3c906ba10626a5c37b081134be1bb8d2e9a57020405a4c6b882a0a8c63546898ca2195c366868b0c161a2469580d49a9333e4045868d01aa185632d86148c7b1ae431e4d478d0e181635c860499a7334c06a4d458d8e1b142d94d438b4616f26a0c6510cae1b34345860b0d120354688c3e9083933d61428cf51a0d333e66786ca8c27184c68882bc9a7f067c6164d3d86ee0e4269dc2e7071934e65ae8b3703322cb269bc09119d134d623084ea9a670ddc1c64d318d161a22697c083072134b60458ce89a570e5c20e4d29836a0afa693c1d904c134962cb826d0b61348e0ec82649a4313c42e44d1f817200946774d1d80e6345a68dc415054a028406f4d19883a1a0c366860b0d96338268bc0c501a134560648d009a0b180c68280aa9a27318c15d86891a231a2c32b4d0f8d06343636686ca9a17168c684c4e70b7d341e2be82850b8d341603980d09a071a0c6314d018102034267fc08301a133f62be829d0b8d33ee15380a118d533e61e6841c99ef171c67ac6cb19e71b3432882ba99e31a1420e4cef80fa0042676c411084d33ae36386c499d309f406180d499cf31ec6314c7d86e60f041c38c7d18c533962ca8ccb0b8e1b14671c6c70d9d338663c80d499bf16c420e8c7b98f61b1266ec0990169336e0ec821499b31a2c3094cd78b163356344868b0d75334e15d8cd18c16333e3668650999b0a0c1108b6e999716542d84c9988223262664c2e7071d331e11683d3015d186601e86190d7e17ca245c48b09120ef2662c4cf09fd330e224843d0052046a303c6bb0d16181a660c461096932fe24384fe82db13340b64cbd88f613fa0e5c52b058a072a331c6810cc532ee196840899730bcc1904cb78656102265ac477094532ce169838105c532c626384ea819b03340084caf888a13fa2f1c5e3000d1ac623584ea8c671344204462f8d561b0434b42e585a611741c082e48c131afc31745f18be218222f6c56100f217b435746238c661ac43114cad8cc21ab635086ac8d3f00b408d45ef8bde1a7a30ec6bf0c3117962f2861c8d2710c42f786929957132426584089953131c27f462d8c321afc3164ca7889e004408a844f002216040518218994b050c31ac0ef01fa10d40b74631899a05ba2f4c5e90c69180616b847105d917b62f686008647186c3608630800b03b40988203064600140ea4ca387560862650c3d70721327e077847101f9327626981709937133c0b74c9987aa109264bc0eb0042065c0844c958d9a182a424c22b044208b44244869844a08bc43448e5803e11dc08448dd91ce23942ab88dc992708fc1684c91890e131c2824c8f8aea163c25cc2bf0d6e1ae432a44b7897210cc25b4c8d8a76072a558c12d02462ac2645c41106c60c941a64c89818a0372643c4d102dd32162d385a5089d0c8e23b810a863b0c8c1d3831c99070f7c05b4c81818e004263fc3df017131f634284a78d8e19ca252c4a7085a129263dc6c70d0931e61cf85c698ef104c178832506c20d3263ac41106ce0bc41a84c7388220dac2114c718b461702281c325066d1406281843d0a0131be061859d01ae31b62e3866f8c261a2c36a40bb82d605bc06484d109a61022058c0bb075602c2131c65f0d8219ba130c263080e0982274c4e109d2113a635c0cb01bd31a61e982270b15319e1418c5e98cb090c05b4c638782102c20e4c61818a037a62fc09101a9) (ReplayFast.packedGroup 6 0x3a662ce8e729d2f100c19b4e9581960382743c5751d0d3a4e2e88d089d2315f46ad4cf1881633c230bc61705c13a3e15180e08137026c6304cd799ae10726fdc09f1bf53a361e283cf10f93916722858e9af7155c6bd80f89b6b15dc73d4c1582c63052605c173030205fc605467782f205ec615458d8b1a19dc14f8295114d19de44e829711fd163614d8291053a227a23fc4971b690e1e1e5847e85ff0dcc17f86710cee129c33c85f10d6a02b4182858c860315f443642ff86e60e1c18080ad0c0617c433c86bd05fd0c06180830b0cf21acc2c6488587ce107223fc3c507a6221223ec47f08fa0ef2745c40b07053a260bc817f17f9396e72d80ac9ce739cc20d4e87881638b26f1c5751cf5332e6f18cca8ad716542b585c69d0b335420d4e8384ca321c1304e818b4616fc73fc63104d10da61b484289cfb0fa41f38c6c9cf70f142ab840f1c5939e61b784289cef31a4709cd7119c517be14180911a820aea26ec5ef09b9108e211836f09ce384c6844e7589ce140a733c29d1ccd39ce36586829ce3139c19b4e6f8aae162a736c29f09e239546ee4e6b89e2172a734c4cd0d61399e14f88ea9ccb167414a85c69cc700d407f815e9cc335b43414e5f8052012272ec2db0811396e01a831c9cb311bc2b842ff85fe1632472c8e519aa318a72bc40b0835395633785ca9ca70a546904e518812099c269c4d302dd336e1d583a90542336a6bec5571af9393e0658d9c9c9b214c725c0c3052e167468c4e4981923672257c4ad095e113a723c0c90542367271dc21103ee32941304d7d8b2a15d46be4e2b818638aa30bc6650c2d31f602a80dc8ccf024463e430f8cfa199c1d0858f061e022410d8e3a9c8b179c35d4e4387421b42720cd31083938fe12180b09c7b19f42c54e3b806a02e271cc2f1069516ee27485a10b7538de020809701650eee1dd80b499e333c41c14e358b0a2dc2719cdcf01a138c624e8dc88a070d942814dcb8afa372a717cc8101a1317e14780c318bd38b66bd83829c570a5c6ee4e29811a15f42f386d50b89389e19e8d630b89389602f8c889c470dc41ed84249c4308dc5b94e1f822216042464e1d806a0c7a63ec0c318f938562ca85751c29386e368808d074138662d084089b7715446dd4e178b2a171270ac4ef0b8937ae2738d091bd6384e2018e1185da0cda2bfc6691a1a38422a7c57f03ba153a708c33d1b7b0fc42e24d6d992a34346b68dbc9c1f0f541c84e0d87aa10aa67ec5750b89027667e8d7118d101c604e80709c1715d42e34dc7844e371a704c3d70721381e0468227015d38162ba8d5a9c07119c27546b981461ae2700ccd901b133c62538cf09bff0d0c6b185c89bfb021c2b84dfb813600426fcc5751b9716542e34db9879a107a6dbc3ab191101c60ed80709abb0c941a54c7d8b3a0a3c6364c6f860a19e2558c4b106391a961eb86a48bc7178c2fe48e58aae31a2434c5a304c91b360f38147042d1b1e0ec82108d8b13c414d85ca8d8316546a846bf80560ef235cc09d002102ee07980ba8d6f030c36246ab8186372a350c57d1b6d1a762058c7c8d370f2c6ae4691852e31ba347c1b71b711a2e11588688d0304ac558438982662392082c0e90209075607681d483a703b40e941d781da075a0e8c0ed03a104260748108821b03a4086410781d2041a0b3c0eb02cd05a6075816885c30b4c17042e385a60b8a1c3c37307110e0e1b9838681f30dcc1c140e781ce03e22f3c68b0bcd19fe36086aa8cbf1b0432f46498d8219221d0c6b9074119f635c86b6898b1b1c26243f78d9a0fda321c6cd0c8518a636686288c9f193c34d46658c9e19922fdc6810bf517de34085f68c831a8432045ff8d4217fa33dc6bf0cf5178e35f85e2898b1a7426244318d2210c233dc68f08610fde33f83f6874319ec1d045e78cfa0e82003c5e7000d37de2ba8da38b3a030c6d14df588ee042e074810a8d4f0f5c3534df3818a025406f4c698aee31a26abc4111aad0b9600b82e48d3f03c434f4c89882a3222643c0f3190d0bb616b82ec8a9f0dec2a7407186fa01c207ec0ef01f90476078811c823f03c408f4df181e605aa214c411085110962088424823703c408d411981e2046208bc0f1022d0e4e1bb8392871f0ddc1c7434d88260d32215c411085505c6079817082df03cc0b7434f88260d3a1a5c41306950d46209835086a7104c1a941df81ea077a071c41501c5037620a80dc81bf105406f40e1882a03826f2c3db1bc9039615380e482db03cc0b64c9d81e63272639c3db18e537be13b8c61882a31826f6c2f3077915ae6b8858a896b10fc25a42e986ee15ac174439186ee021c1c84deb89c615b42e1460d9aea18326f4c2a7014208526f3c38114593796208836b0849378e33a86c88b63084c2d846c581161b126f0c363066d377e11c8d969bbb022c06a4ddb86ba14726eccccf057d375e03980b49bab333c15c4dd38ca20af22d0c5a10b3e113a6e8c4990aea163a6e7c4070b81199e35c8666884f10442e784269b9b163c35986cb8d9a1b2c2e34ce38b3a0a442be85c68c8b338c3224d199a320e5c1ca8c6c9b970f2c2ce82971a3137261128dc78aee163a697c3d91a5d0e161b983849acf359c35b4dc5882a0f742134dc384560afa305c60b0d9a1acc2c74dc181de07da6d6c0fd03ed366e14585750456)) (q (ReplayFast.packedGroup 6 0x4a40a48ec313a5151e5098a5b032e05e40be89ff13d22a0c0a18eb0838b05242a38a0b038a104c29585008a8f0524162854689c704a40a4820d139a2744271833b09de1fac29a853b14e228340be8a4e89c7048c2098917058a26ea106c4130a023b0c29589d28253052409187cf041a0b0416287c902522a3c0cf8a148253104c28081c10a4e1ec409484e3032e281c0988a0e825304a4766897489c7280c209848709c508360a48413141608344f087c9033e065c53289f5090e050c271cef10a09083607b87c902461f3c209819f032e29944fa8501090e070429385050f62330c4cb823512e907160cf8a64829318c40a483fb01a20fe46f8826503ce26ec4d4816b882a05ac44a8e67052e261c476416b882a0a7c0b589870c5905ae20a88950536225a0a4c12302d632943188149058a26a43e7414982d632940a4812313d607143e787b1058229244cf8139054226346618170838b05ac65289a882d727440a48123082a0b143e782ad1dba071476b853509c607bc4d44149829205347718ee8829310540a48ee3055e08dc4cd41498292083416280f307f205ac318816f04ae16fc21a844503ea37f40fb420d82461f3c4d98631041926ce09187cf1d8e14d44d44123882a0acc4fd8123142228c44ed89b3055e151c0ec899b021e05bc0fa84471b4126ce4d989b693b7048c4e88ed90566290c4ed8ec4948728c40918ed9028627ec15981e91dad28c6159812303863b624d4c9b7139206144d44a1187f60fe44cac0f501e609a2449c893141205ec52b489382f20614508438981d20e222f6c067002615142f6412393f6048c11b82b307f60fe420a82af04ca078c06844e387f2104429a8eec8247048c15981c2841b27ac544818514c1048e09189fb056608340f18eb8841b0fec1fc8415041a09920f2c2bf199e172a091ca430246138c0f28a3114c206bc13888c483cb290c27189fb07f60fe42de81e51d01138e15984110bbe176c271889309ce278c0c1817f13cd224e50e84e71329048e52182b3082206dc09185df0bb6287427189950a5e224a521c7b113f60acc1fc84111486177c2ed84e3112614bc2e081f10cb5138e0f081ed03de138a521c7b10247280c5188123025604b44f5898d1da229fa4fdc2b3082a0ab477744e387f217040fd84e301f927c60b989de93c7295c50e818113bd276e20885350bbd274e5308a1502fa2a22094c12913a6278c09289fa93a704c409d89d2825327c4521812913b53bce23780fc9ddf3bbc4dd4ef1886a03f2777c2b3113926561fc8a290b8206144ca49b3936626ea776c5c10bb53bae23280fc9dd31054652899b055d083610682ae9dcf12042308ed49dcb030c6ee4ed188ca055c07e498183b20aba4bac97513b6260409e8a429d8b0fe42e08ed0823b00a408e4a2588161aaa4cdc3b3076a086410b8edd0a8d24962778924913b289476282951139265e2438118932b07bc4ec4993833e26b24b8c121132e264c09d8139133626544b84ee3858a2742770c1e70cb53afe1d983b51d7d3b7e01681169da310442ed4ec59d8a28961448a249d8b105444e829f1159227620a8ed1130e2272691c4ef1149227669188a1050a2272691c28b053a2402512c41504fe0a2c44f498787f60fe4691497592ea050409c89e292eb261c09d897493df00a408d499f93d62924090813b024a04e45018119022e12040148986932b00a4240811a9127224c4ca89d3026e27ea4cac12d0246278a449c9d9144a04a44f74891853e0a6c44841a39d8a0a7c20a8295112506760ce89950346284a0cec19d0336267a333c57d0ccd3b7620a8257055926ce15a89b29db715142ae48a785160a1413f88a69db326dc4d882b713653b5e1fd83f907660ed420a8265042e0aba76ac11b001a113a769c40b1c953b4620a8909052e2282767c01f08f13b36014848702353b2e209841500c90806128820103a53b2600f810a9d8f10442ef41078c3a041a75ec4730941151e20a8ebd055d01a62a38069017e31b2762c41511820a5c4474ec38826148c28045e58bca042223cc47902113af675e82ac9d8310542c64ebf846a086275ec3fb07f23af272bc3c11cad3af60ec82689d77193c3104eb987f6034275bc3dd19d918b614a829f113100c6018802d069906fe0108477031e06fc31681089ca700f433285f889f713dc2e4433f85de0d5c19f446389f60bdc1a542eb864a0d9427282eb066d0c5618a846305d930261e4835708352fe61e4841e8aff0f24177835709ee107c2bf8682956b16747294aab87920d7473945c58aea1712553c083071d11a6234846d0b8504ce0998137025a04fc5534133826604f40948ab4826704cc5554bb7976e30245e9817318512ede5fc817502fe2eda5fccbc502f22fe275ac1fd00da077a5e0cbf5178205e46124eb39d663ad45ed8183179d3ad60bf8181188d3ace5e08c33030a3092758c46b01f93a16742858e9d5f133c0b84ead80820042099c13317493aae1ea8cec860315d41804e7d8796107202fc05f0021398607880ef02b5178e048857707960a7473e82d59cc2107203cc0131bba03641f780c1017e00741d0807905aa178a104c0e901da0822754c3eb06793a9e206841a9d4b17fc03c4ea387a602aa750c3f106793a7e2ca85c58b1635c42e24e9d887a12ca74dc2a3059d) (q (ReplayFast.packedGroup 6 0x31b2782c3cb1ddd3c0e2078d929e030b9c4494efd9d6e3bf42124eff99323aac77ec36f0bb13bee1d684089df30f3c24b82ef06e63912668c22d19a133ce1108cf2941b0d8c5068d5c9baf02246eb4ef586c6109231fc5770122081c31f8d3119b23bd277bce9f0d661aec64a8d311deb34446334eef881a1072311c2870506241a0b3c62302cd06fe2bb822105060244105858f057e06fc06c4eed8b2a33da774c221045a21ba2f7c3cb044217ba773c28b0aea1b2c1cb84b89aff02046bf4ded8b0237b211ec099047a02da772c9d9141f333c5074ee38aa212e26d4cda9034938f602d8782818315d46868a490182172a6d1c57513b2368c36883971c793b7624c8588897312e42c54da584da09f46928da505753b661458df8936f155c4db4ed7892e27d276ac3d51a793b3652e8a2d03062a12765c7bf0aae1f1a762c2871d8706bc15f4ec1860a0e8273fc5a30192076473f4ebf853e1f8a75cc6b31aa93ad66a28655057d398e11683d30aea0a2c73140c180aa13b463a4075811637dc400402382e62f62003c023017e030400385ff00e93a7e2bb82210b15118623084b29a8b08b433e86050c7a27d46348265198e081c105854500ce075c191838893ab07f423389d48ca7194c1fa8d44930318c42e3c2691302099a03cc22d01160f4c2ba828b0b2a171c52986d10daa1acc3018cd90b16331c055855700f13a6617d848c94a732546868a52820b04142f949ad8896111c16d89ac9c5b10e422084b288fb11f4259499788820b6422382db132d14a61e28e2c86a70d4c294834c9d1b053c7794e87804a0182738c5d305a1399e2ba859d052e3732731c58b0d6632546868d991bb9296e52d8073039d122e75a81f6822f10d421b85a8805f045c08c802f0915396e06784089c9f34343624e3b9a1a382a709c3a90756085a703cd711aa937862eb82d09b270f146c941058c3a04126e3c2a11a9e076471d4dad8a9216a217ac2f5008a0c7a024c025009126de2ca89b696272c4c5b84da1886a11142b84b13962602a455049b7936e37e26c3c3a5081135be17a83209ac3123c73141cf844e15dc33e863d18d2081c2a881cf03f1354e6088bfd02fe2eea691c2f906a534660458df699cb0b741c08e5a99b70a4c7724ca38752328a038c0c700e1335e14b8d8299a734346fc4cc3810e345a035c06b18c12fee1ef8d2a97cf02046b04bc587be0b2410c814b005201325d4c57519ad2b1607781f49573058c12a4aa7841a171a547c46f0b812a2614b8e98950736fc6a38cf894ff022c6d141e5836a15d4278828903c929c614586cb072e323a532c1bd03761ec252bcc951a1a295a530c28b19a60fd467b4a5b811a35ba365c57505160afc6c3865107ea1b2a52bc28b14a7382c1fa8ddc949f09fc6ec89d89493325468680d707ea382a2d7c3d3045a163a109c2130b5d290e5e3867717f528f616c8379077928c61d183b101690eee1d483ba94530bd40194a1d818e03d40ef844b190116462ac855503ae17a421845898b120e542c840b383fa07d42a581de8087025c02180b2942b36840684a138aea0a2c6724a1181923622507c26b03760ae21b3c3db06ce1092506c3a70849282e1ea8a09810e34f2503c27f050a1fc2035c09f00d60042502c0f11da906fe09681be940715d474f49ff87963a1a211c5cf084527ee1e48d528d8b15f4362467782e619da4fac3d31b8d27c61e98e06871711b41c549eb8b2a341a4f4c14b1cbd279e1e98e8c93c708d466d49e1854e393a4efc3d5071d276e1ee8d5685d30f5c17449d98b3a09fc70543f78b2a0a2c68c435186a20be400840cd83b203ec066433d86ae0bbc19e4399992a165c67480c307320fda4eac1fd03ea152c2b849d3819603724e4c2d7010e0e3a4ddc5d31d5526de3678ceb0b5d26ce16b82db1bc126b62d48408933f021c2b78e329337104c4b8499789fe0d4a4c9c14f01f9263e2de8747880e0342340c4070b7d14c627784f70e8d04ce09985310d022ea409a8ab8931b0a5c6704987873e03524c2c23f12f30704168425b84b610224bac5a30b7d25c616d8379121b0324452c5a3081122761b282d705b639c2449c3d9154d151e06284088a6304cc5628bc5024e2f9a271c1511b5912060a88eea84cb08b475140cd8422043c08880cd190a09921c5c38b05d90ed63e9805b0f910ece6878ce2841b0f9c1fa8d4883470f4c7098dc6833b06740d18a0902fe27520d1c17513e1067650e89d902f228120cdc9e3033605fc0c28a28833727640c189e682d70ed41d280b88247048c3e78129136226dc0ba8183135a18c44e44149936e060c4e4412988260fec1fc8149025209dc133889d1d9605ac0e08501033a066c2098501082a1fac3f0824d052e348c52d419b882614040ce841514261fac3f084ef052e22920b5c12907f60fe40a4827704ce227476082351d7e3b2c07883b3076a08540ee816b0346138c4b8819b140e275409c8893027625e45078cc31dcd066e1fd83f904ee099c0d1819b041a14c4014811b0902151c12687e08a8f28f4529813b13bd14c64ba853102f2261409c8a3c8a63104c4ef89e902fa09344f3890d0a6213bc48944e382520fec1fc814904ee099c44e8ec1046a0ecc1da8215038b079c068412982523b2c4c741298252052427181c51326151a0e2c4e3038a) (ReplayFast.packedGroup 6 0x3d456240bf864a0d3a010c0bf04420f2c04882831a820afc2f781670aee188c0de81bb0042107420f83e90a2e182c63340218aee02443418687192a18ec33e8c5f01b2082c2c78275004211dc2f2864a817f0f2c77b8221050618fc2a280911a820afc0b38577017e1074631841f07d20f8c633860f0cfa18f41d0858f04160c0c2298475025a18ba05fc22105060afc2bb80910d061a1c64a863b0cfa317c63380d9037e082c2c780bf0042063c0db8477064517b663185ec84cb022c13245b38b2e10347778c7b0b650a1e14387de8bff17fc330495986fa0dec0ef4953839230f207cc59709b603e24a6c27109b6313a4a0c047190524fe71e878c9233104c6cf48f7988631140be8c02918b104c192836508c6140c27284df11890e462d1856f07220e9447b491586660cb41a5490789420b8447ec65f0d2d1926324861a91ef03241bb8087196e0e4a038c07f00e1238e2ab858691c30c941b08e3891a73584105446989ce0c941b2850308c6342423485a0919b104c23188c5889e32146a5425584aa1b3a445c0970021222627b8918910712646e441d18aa2074212acd7504a92206064899490f305ec59e487787b238dc0084875821e00ca42dc26b0d9b06ec15e46c986ba107a35dc6c916c1023e359808f0d7505660af86cd02b1215e24b8dda909f390432b47578aea1cd42c783e71acd1cd62ba8dcc8e6308b404583cf0aea295c1458c6d0d66180c6ee83ed0b1e331c760860e8e3f153c361c4e90b811aae35983e71c7519e61e586510cae023e6868d31011d19d61458b8a825704ac7674655821e28a2323c0f501e60982321c56f0b81188e1438d288b37024414c8daa8b33176c5b9459187a6089c2bb8e4489eb0a7c48a4397887a13aa1b8c37106ba0d5c4ac4371929a0d6c4a942df8da2074633e858681f309bc2d940ed9e06334c33840d5881a3522060c40d150501e61e28e6e80b30f3c718405789da2832003c0591a2a001c02b8ee90c46016602c82b300d2015c00386750cce3464437405980b2015e03c8d8d00ad01a61ee8efc80af015c03c8069046e0acc2ed80c10d922d840ec80811afe07d474680b081830a2c15985db01da2e2a03cc00700d208b43cb4069800e01e403486cb01161e5a03cc2b300ae08dc5b985d90bb60f741044069800e01a40458867035e216a034c057046e15d414581ff00f209240ec8b6300d2182432380070d2215d413a8a6080f30acc02b8237051603b45b74057800e015c3618057000e01e4466866711a634540038057119a0acc0698247055e333203cc07900ae0a2c2ba800701aa0afc3658a710ca2024424e8d0d127e172c060894109ee241a06ac00703661fba047c8851c1501e602b80598566034c14585db0c85015e0038079045608b44278d8d000e01e4115822d109e377c47083c50e6a1cc40ff828b0aea0acc2ed88e318c6102c34186850d5632546868a49094e234c70585cb03b20fd42cd859916d6231406a806900ae016427a808f0c6e18e42f585910d260b7c07c407980f20a2c2ba800705660afc52786cb1dce29c43288657072e022c04784531a1a29246988e0b0b960f9c2cd8599083a074411c8b731b1a176a0e8c47309da01540ff8889109e21e438f8721093212740ec8431111622042f4837118ea07445b4833b110501e600380790caa08ac1168d8d109d195603c8d8d00f2001c33c8df7072e022c32a8e67109e388c24e88808cf3001c33c83d31b36295c46986031b1636fa03cc2b30bb601e4364c2b7170501e615985db000e2dcc11c807911c63c1c42740799b3601e2034c1d100d2074a361c22b04422332348c1af0fdd19e603c884e8cab299447381b711f9188e31180070cb601cc3cb80c9000e022c1e98dbf1a0a18142f88c950c76195435e82bf0fde3b140da81bf11ed19d6003880c8c870abc5c5462f8ac218bc2504623800e188a2a9c2ad171501e60d98866800f0acc06980070516176c5c582af00f234541458b8b056603b606982ac80f33b6436a8d311e0a154c0ec8b6b01da01e45c1827110ad154e76c86d51a623c1425f875700f221da0b3c16707963bbc34686590d0e19f4341863b192a15dc1108283012218fc77b8c670416163c15f80d90aa602fc0108477025a063c191c1d7064604220b3ccf302cd09f62ab8b8082cf0f2c777868d0cb21a1467586830c86325420680c304fa09b40b344bf84da2e0a003c6790d220f7405384bf000e36343f88557081e34946d286c30d92086c64a867519d2375c6c944bf8d22363443a8cf3097e1fda43ac679100a12fe348839987ba109404282538662277a0b3c5971a4a0e64674825501ae0af412985b30aa612fc0478053031607540bb81668cf33454348420986de1092003c557081e0f141b9857704420a0c0488e9f1af639ec35982d3002e325431d867918ce036410480068d1f1a3c53287c28dd708e466e46919e1e1a4435b86eb00f11a467878ed90d9e33ac348840f0aae284c692827110a51a467878ed90dae19643678d750b2a0a2c2ba82b31dfe21d4061826d0d22095415e818b10c93c3e76c86d10c0a3c3c116808b1b163a8a787c2b31e1e3bfc3c74f0f9db21b3c253840f1b16364a786c0731cf53c2e01680608c27184c06a4f098f0606d43c94f0787960a2c2ba808b14ae0834688c6831a22)))) (q (q (ReplayFast.packedGroup 6 0x20d413cc3cb1c09075e42782bc82d7052c41b4037806e1e9c25c868882cb173c73c40398b2a16d201bcde5103e20d401b883317b21fdc2bb82211aaa1acc686857702d500de41a8bd90fee15dc11082b30df21bf4711881f079e052c41b827900d20a142ca8dcb100a1e3c39a86cf0da21b540468495092219f4302863d040e196c2c5854500e602b401b8039060a179c3f383eb06ea075c31b86390bd61a4c3ea84d909e605942624bd9906a02846308cfb0fce09dc40289d90dae19646c6878f045a2f6415c826b0fa92f660d787d4884706d423f42798fee108c13c822110692a0e1d9841c945306d413d82bc941f0f7421249fb86821a0a344c00710690e561e58d5913b108f63288a830d1234341ca8d98841b0a9c6f9416b8b361f9a0a5c7d5029620cc11e8813037620d42ba816b0f1e0f4c1168a4f100a27ec10685df0fee350c1428ee293f708f440984b99a0a12e2325c0a118c112e641a823d102605ac3c7822d07a61f540a588330376323c23ac497037f379440f416b906a15d43ea814b106608f440981bb037e05ac1ee8de5084a207c1aa8363092e20a42778d3a837f09dc145864a82d708f40a585df0faa20cc4098835106227ec4028d430aa20f2c2ba81bb011e12e435584751d3e086c40f87bf0fee011c0b589e1037d27ee13f867910b523de2d180c9199d08363c7814b106608f4409883111ee1e9c145820d12821b546a887e691ef08f40a588330faa23dc4f0880491ef204c13f885b1a2219421aeca0f19c508f641a8cd517b220140a5883311ee276c41886ff0df615d40408d1701a21e9c20380c719ae170400886d10da6135c021867d071a207c4fd835d043608f405884ed09de0094514882899ab15445ec880511ee276c418814b10661bfc37d8cd5018a033c64087a700860a5c40f86ab1069335668088f697b3345447b46ab879615d424b8cd50d56161a47bc78f17b233d44028291052e23da691cd4d0f4d33d637f86fb18f61e9c14e8e470fed2f6637f86fb106a2f6440285a3019231ec3d3860f106210442e989cf199f32ec4ba4c7b9a2e0a8c0354bd987a616745ec8e0b0c061b5466c8e2b0f4e353468b87f700e602ae046822701552f6668684f919c623de3d38d4d0fed16d610f8cf48847333c671414b89ce1f540a585c118e2170c2c98407100a1744409883504fe09ac0f88d010f1d07c62ba822d19ed052e27387d50aa2052c06881f30846168c2da84d1100a20d4303826b102602040f8878f05a223dc0e0822f0f7d181e6278bd902f63042211c55102960344039842310623a4c41a88130aea34043c7822d1cc631ec30387a7011e02246f7414b8dfe1bec20380c9018a3a4c40287a7106a204c7318da30f1e086c115814b0f7d34466868ab50fcd342627c86828c9737cc3d3442386de139c2e785bf0b86108c201864a9a0b0a243f34c6587620e8c6324cad89ca113a2afc3350725117622e855e8c4b1e3c3df803b103d157e1c08cb3195a158a128c381196632b42af424b88ae2dd41258251167917ee04c83df1bd9115e125824f167d01de0338076862f0c5c25b41d58a8a075202ec05d0bf61892073c45701cd33761018cdc8d3f00940314489846a0764363821509121a7a1b4c5cf06d133ce004806299d30f2c7424cdd8c3a1824764842f03a933561e58497083233542c3461b9872161461e43439ac60d0a289c45108ee0c3428984a0871311541c482e10cbe186a669c5d51cf1270e4e089c30811333620a80c50b1d331e6428d0f13b132161e5841e868319a4686834098f70f4c116858a98f308ec6cb4c6d818e222a0d3c101034d319e1a5834f05f2018262fc0c501c1082e2be820a89a313440b8459b851239aa1f9c2811a510e7e2bb82250b350d061a18341073636f21cec6831a1a276434686590c761a1c1168575011a0a1410585cb057e06446a240d981b2035c1ce839f07e60fd41a28d630b99311618582e084f309e46c743e38b4639420a5cd01010202c40208c8082370f8c0fc40b981720b24014814b0235310e2ab8d7698073a7c5b7cd7113d52da66c5867296c703247414ac585162b12234c89d08d12b166868c95158928760058060932b103407c498d819228721e8c3c11d15010e1ef8042861f0f3c18742ff87a20bfa066c0ef01990fde20683f689f3030c6868c950b3a2632236c3250b462654273836509f223142e0846d11992d8602d87ec958b035c06c83f518f10bce1798318930f325468685c90b960fd44c34a838516194432b8d411a1a34c44428c7894e3168c74946cd84e21b32532c93109de248a524ca4909f5295e1e4887c94931b5402d8e008d43088c3504a29864a348a509c29f09e208342e486d5128334c466c8cf907d2377249ac3cd01160a742be82d5041a0fa4636464b88da0cda311c29f09f513e62d384f90c4518fe00682d900c20d32317c3cd1ddd188e209832506ca3bec6ae408f8796023a307c20d01160f2c2ba8a531a21182e12189408bdf0a4c49a45e5853e37e228cc26b0a31163e1bc8e5c86470c8c4174519835e0af217dc2fb1c3d06fe11c808100e203242d18d7f03b225c44ca856d0b8e07d400880bb01fa0e8c0df447584563b721f1ce5903e90c8e02d87ee837b06f4407423d892e14620dfc041047906f61ae8816831f139c1b6833682cf) (ReplayFast.packedGroup 6 0x327c090807705fa01ec5a581f303d22c3c59e8b39002602a40c18067166e050c595801f0cfd0e2e3ea8b17193e0534172407b8faa2c5c64f807b1656050c172407b88b21f5458b8c9f024201dc17e801f00f62c3c00980a9007e17e43278b3d03062cdc0a88b450b0a32d203dc4590faa2c5c64f812100ee0bf40f38b3d1672060c1018b3702a22d142c284770f4e37d203bc7d5162e01ec54a82e50fee04840a88143029a2d145958b3b08a211dc4098b4108e20bb41bf8077169616141c581e7167a2ce42d682030ac63b2430e86a8871711c403b8b4b0b0a0bb46b58b0f015221fc1868331168501de23882ed06fe0e2c0f48b0f1672004c054806700ee33742fe481385ca1f5458b87f702a22d140a18b2b08ee01ec54a801f029a2cec090801506162cf40668b4b100b07cc0f48b0f167202a4033867f807e33742f940cd861611442c285ad019a128c587869703ce19fc76d8b388fef1f5458b87f71dd62d123fbc07b152a1f5458b8c9f16820c2c3fb81f3169607b459d81410b0a23623fbc07b152a1f5458b8c9f16820c2c00a8b0f0ac3327c5a0845b1de62d2c1c08cb30cc21ab459e85ad0ac615842c285451676078459c407b80f60b9659b8183167901ee3ea8b171326053c237847116962d0402880a701022c3c1728017070201ea3f3cb17164605f458d47bf8f7e1f560c288788f7f2d1c0bc8b7c8f4f3aec251478f973238d45c9473b97422e5c2c28b728bff23f4252407b8bfe01ea393c7270e762d1c0ba8b7c8e77060c0bb8b3c8e4f2cdc5ad817d16a51bfe02082148dfb16ac00346fb84d62ae237cc28b130d1b2e177841a8d8308b452746bd9bf60ef2244c28b0911106e27b8dfe87cb27ec72b433f87960d5c1f2833f0cd219b434186d308360f9c70543e5879615d41f883e51ce51a8631e8cc88d27020c68b468f99120034031456b878a155c2ba856a8d13286450b820313d9167e2cf854e8cef15bc0438393066a170a19ecc0909ee1a0c3348d0d1b7a0cf2322c08b074118e62ab8cf08c6f174c21440d7853e035a306c08b045a1b2a2f8c67d00f117ae2ec8eb68923183424845cd852a13dc2ce85cc868f0d1c28045e781ea03c4108458788aa311228cc5750b9513661738336898b09b451444b9881e155c6bc44898b2a09c46c28e0a808f090c0238c7e88eb025c71243ef84f614621cfcca505910e5e0058062868702546444305836a1fb2171c73b000e1c9a167c83f000e1eaa147c68f0f9e1ee40dc8816845f077c08d4215810238fa0e7c433072d06a66d08e0282d72424450828f1201024e049888a82c30584605867717e505865df8bd502ee2ec20a5c099048234ac5f383a9178903962ba82df19ad037e09c812f174d0336009845306160e0417188fd094502e627783431c2900de1e68d5a805f05ac06a8037102600bc41a83050f1e0a843fb8227011a0a8c3d387e704ee0f4c2f286d10c7a1a843df823f14b500be41a8037102602e406a82cd047e1efc3f382350fee0b3c094802f0f4e0e7c31e86d10bca35cc41b402f8f7e1fdc3f381010172035406580df07560a6c01740b981aa34543c7814b106e039441a8037102602e441885d508ea20ca05cc0d5006e204c0a58837019a20d405c87f70f1e089c1e986ff0df6030463d87a681cb165441a80b90fee089c1e981cf0e6903366c580d4817300dc40980d5054208d44f181d90d8e033404c82150b0202e2066c0d5006e204c15081d9046a1bfc3c781611c9207e40fb883700e603343df81a90f4e03940508488835320d411783d3006e204c0608dbf106217c42ea86bd1ba220ca0b0c78f01aa00dc409823503b220d40b08433087e16042b88de90fce174c3d38831053e183a0b0c78f01aa00dc40982a1035215cc0b089e11b3a17443d380bd098a20ca0b0c551006e204c41b8d23106a0f4c06a803710260a8411a86c701fe076413087e7053e179436a84b9106217540b041a98aa220d43c783d301aa00dc40982a1046a1b1c07f81d904c237a43d383ef0ba6175441b8161906a15d441981610fce331414f86c109e21b44369867d0c56161c0d4849700aa016c40f8c7510510fbe06a81d9006e204c11a8de90f4e1e3c150883507de36742e880bd106615d4262ce6d0fcd0fbe06a81d9006e204c11a8de90f4e20c441a88371e0a1a0c68688350bca1f9a182cd1501a9073e14d87e6837f089c6aa40d5906a035441881cf079e06fa0e7c16b0faa20140e787a7018615d43f382950922191473241cf806e204c06a88310aea20142cb87d51a9a03146b287f70f1e03441488ce3044e023403986cf0da21b5439a8d750c0a02b43f384911bca0fbc40f83050bcd03560e78833100a03543fb8ce30d9e33ac402814b106e26543ea41cf900a03543fb8ce30da218f401b8813039e08fc12087bf0f1e023435087e6839f073c3f34495808238ba0e7c80501aa1fdc67186d10c7a181433e857d052200dc40984950f1e02341e686a10f7e070441a81cf044e27d403988d3015903564028037102613143c78d2301860a5c06a816a898b00dc40988051a9a1e9c14b84950fcd12e601b88131a9a25043d344958102125468b87a6892b20140618835029620dc3ea84911aea1b3c66b402f94ce00bc5f644918b2e09bc55c43758b2a348201bc14b0fce0a2441b80371062)) (q (ReplayFast.packedGroup 6 0xb5c16d818e8d370b8c71187008b230f5c69943ef811a1642171c2e30e0a1c2422382e3088213f471686f50dee125c2778b9485c71bcc1f78e790b9e112c12484470b523334304836f141e0b8c34d871d000e1c3a34dc26b0e123344395872904fe12e21f7c3ef0de9107e16b86650e95038e05080e287df1c0437b835707921bcc371841f0d1a19641f786e68d1f14ec29a858e8cff30446188177189d0cfe02a833e8ccb021c1c9466184f61bea32ec3d7139118261ea89c88bfb35343fd445796ea115c5b345f98dd2353436e45f797062d341278b6a8b3f015420d458f85ae0b6c19b4563882203242c745618b4615122aec22d0aea01e204ac0950d1d138e2718df28a8b1054065858e89830f2c31c43bd80c63222181c7bf0fcd03e61ff83f90779011e66180f906060a8c1528047125e1fec48989291262102c34d40478fda03e426080470fd200bc2ba82a504ee102c2a2859d1b0639cc55586cf0da20d543f284a70cfa18143ef8c6913ea02341138d17091e01cc6728384808f03e426082a3008e24442a2890e89830f2c1e28926808f00bc13b8d830da219f42ce857501f20a943f487df0f06102c5558883012a1f9402387b281f303e46f287e4837f0bbc72140f9854a1f7c18187eb0aba338c368867d0afa158c0df84c10d9e33ac2ae8561081e03e43e444c18aba167418189330ba613042c3c3630851158e2b1878313b61fba2b1c55d19c61b4433e857d0ac21fb41e1c3c3092e238a2b0ccc30aba0c0c152892912061d0c3a085611a3e21922b0c57d19c61b4433e81bf12550c0e66983030abb0a8c3f0454588160a8c15288ff1a2e01cc040885f011a089c7518d471cf90c0e6b28302810b02146ca45138b3a382c6878e7c89c709dc13c43038fd2167468b8073054a09dc661830310ba241448183cd1c16102c6ac43038f0615f42ce83cd011a00bc3f683730816089c70589ff1ce61cd436786d106aa123c253860507420e141818ce50fc9130628082a5120a24cc4918a651aae174c54683bf07b638a4177891e894b090406643f3843e0fca251c35b09de0f920e6c1b503990e2e24b8734868f1f741c58347094635942e982010b9e1e043e787db0fb20a1422e84f10f91128e1c583471b8a1e043ed808d04023aac214802f06e639e43ec849706c61f4c1778590868f0d1c3e5447f844e02342bb828508b2293c75a438b8fba0d1c23f83dd084e276c3e782010fb61e6c3e585750fb208841c5447f8fba0d1c10087db0f361e043e583cf044e128c21485d30b9e1f3c3ec87310516125c23f44a38fb6089c2bb820106de0e2c3ec449f85de0d642778ea119f911fe1fa873486530ca420443698ace167a1a3c3471b1a1e021a3c7dd06d21f6c11683470f9211643cd87d91b36173c71087b086d31f743e487cf0ba608d416882cd040210a40d5827706aa1f6c23f8e790fb10d1e1a38d4d0f9d0d1e1a380a119f632243e482890fb2015410087c90b9e0da421483550f9a1f4c2ce86ca868f0d1c0508c88868f1f242788507068e1f3c22c87da88bb15d41168e070a31108e1448422868f174c2148347173d116611681e4885f01cc132438b9ada3ae21c4c08d0aee27d463789f086770a840a542e58df2340a169c2851ada087c6d7425189f2374a100cde50fa1075614487c8839b36142e441cb846a371a0cfc4ef0b89024604883a082d3138c0fb40eb802a161a052c00d001e029451e40db81be2ada066c08102cd01ee32d8d170561017606d805398ce0192001c7d50006135c3f3400580a6067c19d805d02d1000e03d8005000605dc0be8b7716a62db42388c9f132604840a8814315322dec5978477003e0cc45bc830d0a261a5434c861d0bee042c1018b6503ce2c440548013007d01ee002800302ee05f43ea84d70fce2ddc5a9814d193d01de23b84a11d76325a002c45b000605dc0be87d509ae1f9c5a98005024205340a7815102862db454c8b7b165e0054185801f08ee161c32e86630cca187434c85f91d92128c113803e80cf0c2c00a8388800b135c3ea87e7000605f40bb8b531dd63bcc5bd8b81000a2c4403b8b6d03c22d940338b6d002e0e0422d8b83058e01ec1728ea50cc101ee1838c8d16f101de5c083810b0a01ec17e830b00ee2a6203dc01708b60b9422e82510cc6136c2178699093d01de5c08585009a01440148d6b165e04c446f400582fa3bcc5c080fd08663bac5bd81ed03ce2db45b2800505fa0c2c54c808100a100162a2858502fa05dc5a9845b000a2a6403b807b0a0e136c0e6855d17060b143548b750c12080203dc4a5026227bc59740778a8a116c16984c101d61a54304867b040211cc5ba8b7f03962e0a002c58508b600540a082e10cc2198c35686990aba136c25240038faa2c5c03b82fd00f62d040018b3b167a060c59b814d071607b458740038faa2c5c03b82fd00f62d0422d80cd1de62d2c59e8eeb0b5a03f45a284330b0a0e2c58781e7167215142ae86a90d5e18743048663000a2cac1708003002a075454a81ff02390e2e7758b45002e1582066c07b168201dc17e87d5162e048459e8183166e053c0a18a951656005400f88050faa2c5c59e8183166e05445a28143165611dc03d8b41029e2a5409080cd16950b9600b8cb280f71f5458b847100f62a544c982e480f70e2c59d87d5162e) (q (ReplayFast.packedGroup 6 0x22a210ec52d109208a410e886c8b9f03146fd8e25142914b6296884b10922132296c52d1192089c46b452d843e212446545278a4e14b419045c585120a2c451432f88d6264c1978601193e0544190421984962d92088c111043116461b183251c211446288850d0a2a29ca288ca810a2229ba2c5c29d111d160e0fe85b913a9158e53b8a850b0a29122b0c2030ff514c62d68a7c86f303cc1bd8379099a11ac22745298c82187a285c4c708ce16e427544fd8b5a260a18fc3ad07460c7c198832083231004068412b832204aa25ac9a30152260a248c9a1015225ea1afc3a31b0d098e170826306bd0d261a5805d069111b6219843509fd108600680608693104c1d6834908110976004806084b7097412d441f9336003a11ec28b047905ae453816a87930f2c3ab433f881e0cfa055c3d301550a4e16d82928197028c0654393932e003a1c4c9b3001d0e1e2f38ca682b308dc0ac4375913a11b219fc3c51af50b8e33b8dea852718fc00741cb87921b22065c0450ca90306149849081730aa402382b0815b142c3fd40a5814a2cd40c68b2a814b06440c48b48812b10dc25a408985120dd2027c29f1491003e04a80890bee003c384804f014a1c041e5865b00e61c3431c80ad14221c5a056cf050d0e181432d8073079618e422584391bfa0304055821b083e353c15082cd0d1e175a052cd150bed013e2fb8d15001e1c242fb808901a6112c22084390c1215c40e585830822029416b82db088e334c27583370842013c5d040958de6003c38480890dfa1c32044c095011217dc53886f2812b0acc1c385f68113111c22084fd0bee1bdc4b885311399003e38485f1001e02e438a80cb0ea208b436e80950eb233342c980c507a6105437b82d706f20b644d682e30756022405084270e921d1c3ad82851a0e01cc27787350da211742478605015a1d4a171c00f0172032c3a887090aea0de436e8415018a02543ac89ad0be21c541168ccd0b26318413b8e0b0da219f417185cf0eb635546f2875285c71b74062800f012a02e43ac8379082a26b438485f10e2a032c3a8822d199a164c63082771c161b4433e83d30aea162c2a8873518e6170c3a984e7092e1c12065c6dd001e025405c8759018a10541bc800d05c502e62f880950dba105438480b90e3225c43ba80cb1a9a31ac3a683ab0aee089c4e4876d1e1a196a065c0b9012a1b7420a89710eea1c242f8871907a61d8411680cb0e9a15dc19f83890eda2dbc03c4389882a25c43ba82d707261544601433f8e321d342bb8761045a1dd40398e7b010e1db2065ccfb0db902e636e8cfb0dba032c35785f10e121bdc19f83ab071233b42b189c9084a164c1aa85d91d1e196c02a807301721c8c3a787790ee60f4c27783731c520bbc6f2876a817314a42b080b90ce61c5a2b0c6730e9502e61e9822709de02e42e282ef1bca1aa2294c5750ff61ab43b7871b044e103c29445458aae280a1c4c33f0756082219fc6dd001a018c4e9419f8cd61b4424f40958dba067c04a8709001e1bdc19f83890ea635343a485770afe1cf21c4c2a3001a018c74a433f8712154416b8591067e0e243848415005e155c30a43898cba00bc1c48708867f1c240078715067e15143ae865d0eaa353447287488a8b0e24704875487130f2c68e8cf0867f0cfc68e800f0eaa318c34386050e121c541e580ab1a9a1d2219fc55105ae16420cfc6dd0be2151400787510e2a1bdc384833f079608b40cf841d0d0634342b0419f87960b5c16d83e7081610343aa875d0d4e063c2a8819f0eb50cfe38a875306ae2fe434386050cfa1a0c1e582d707121d240508c61191209dc19f438993e227d41c4830b137917c604a86dc8ac315d4365873c8a8b28442b086e90e1a00bc2a285930be11ba6384844b087215842b884170bb61d7c3b285570dd21cfa2f8c7090aae10342ba83cb083a09e46bb8687056a17c2374c6f7088e110427b850518b91b2e27b82890b951aa635487668d5f104416d83791149199e5fc86f90d0518564b8870c8bef003c37740d780b6035a2e6c68519f10e1e0918970801f003c38440d595be2b840cc8ae6801f199c2fb838701aa334c38c800f0cce1bdc2ba8e2b0c2a1b5c2e687448ccf17dc1c3800f01aa199c68c85d10492111c0b88711169a058c3894667801e0e1c27c86831e0a1c8c14b860e8bef17dc1c3800f0dee199c3578d190e311abe1ad8d091909199e68c871a8bef003c3048387089610e42fb85710cce15d453f87170aae1c8a356c76f0aae1de2027c609089610e42b882d7001a2e3c6398e2d0e762e5c11f804f154a189418586a98aae1daa2fbc0d50ba6003c1c386f7088e110427e85f7173d199e1c3800f0dee111c22084fd173a17de2ba84ef14fe1c6a1c3c2d71126003c3338d8d0e022894017400f8dba0e1c00786a88b2f301c5fb817f1769003e06a85d11a9a111c1248171001e112c0ef85f6870f03541248379001a0e1c20886dd018a0b8e4d682e31aad0e1e36e8095198600340318ccd0b260e1c37b8c5f04ee1c042cb85751ce6102c01746a9882a092406283bd86f226b2171c3ab077902b670e80ac81ab03541718de50e01199e33386e88d37088415f40d58e121bcc37b80d5198e165e1ad870481ab1bcc17187090d36092416b86a90e1a165c1368d770aa2155c2c880d48d53) (ReplayFast.packedGroup 6 0x15d42ab82df1bf10d4e1928352827b020c09e4383893212746f28822827f155c73b413d8086320209ac13d026a2a4c09f8b20867f0f142a24273942200ba109c3c7070504de3ef829f0f3d01e62ba83cd0b2a1034621855700f20cfc1398a03097a116c26e864c80f315d42ca8557042601e209ac13d026e04d454f46ab8aa21aaa432c42107251dd60f38d3c8ecf18c419b46c785aa23d221bc62d11d90e7e0ec82a1046a1b1c693839f0e810f7e2788e16845f09dc03980ec816703d46e0408580e6046a004c08501620f7c00480b301fa10dc11740a5814a34e21efc0b507be01323aac4d10045069e0d681a68cc31d545a943a5874a2192114c7670ec9088e114822288a311443ba40a3814621d232ac7b103821f3a22bc65b08ad0d261a4834e8987130c32a44f3853613ca1f3c28b07cd18f60018b8884f7058c2ce827b035e13c455a86cf0da635d43158661034a02f463e45ed82e62c7211ec28b0479081e302863d1a62081c75185ed13e1222627b8da909f5146e26d81b10a350f9e15e823d8ca208f464a8d0d07d20f9c67046098aea0a5430483e90a25220e631802e90f3339c4ca40c18186030466d486d80062e6a432c3a3017521760e48c38805700ac64546cd810e00ba005c00b001a012a005c04b001600943e845fb828a17ea345cb5f0b0a2d62339c0730ce5088e053868b044624da329c4351d3904f654b8b59027a2c6212ac59d04a90f3e1e7838a8c27136c0dd86cd0c260fa4329485b91321bf447d476785161d9a427c43d087e16a2426c4f716b9212e13f8ee487130dbc1c485210b7d212639e802e906f15f470d89ea8e7b0f142ab840f0e7920d60d7878290671a2c296483198c20eac21248299b6e109201dc00315410076412803b0f29001600e8004846314a4118481f898e32fa409c30b189120160628d688e9b0b6416d874c816f0ec405b472999de38ba2fdc5fb13dd062e0c587288f7f1efc5df8ac3027a30a22fdc0291cbe17ec02646bf8fd613dc41545ff861617fc0754027804e1afa3fbc203146512d625a8a3a82f73b7c6a68f0a81bf2ffc61f817b1795036e06f80db17d1037e3fb812701be2f2a3fbcaad024a2b1a018c32500611f9e3f38c4b061a2b2a3f3c30706122b3a3eacc05179e05ec6234119823210cc07e4505886610d428185048d7b105435e47d19bf632223dec6b9042d064e3de878d007620720c6ca5d14960e044d1418b832606340c58b0a8f7f1efc556813f17a51efe09b8135159d1ece58d818116f91e9e07580151ca51de600082e08eeb142475e477388d6264a3b7c2051be913d627a88b28edb200c01d87b68ed71e943d684970f551d9e13f87a08ecb1e8c14b88008ec31d8445a827f11611d861458297128d18ce64e86328ebf25144a4855712951d760018b7c8eb70a6c6e54759853e035c27b8e548837106c3f547578eae13c427789168eaf22244af4755858e2e0a1f5cd0d0d8a1f8a187c57509de0c3c17783ea861f15d424b819f05de0c3a2f4cde5101d04462c0811089e715d47358d71110510c62f484f3086106ce3f481b30f810d0627783408d4711b42c8466985de20aa24fc359092e127a2cdc28904fe1f8228ec1b50b360a246ea449f89de147435186691a1a127a182c30510310d462df8350843b0acc10e450b8a42142a3a9c64700d50f8e06483e280bb101402e47238e461e723a8c0a3021e085a3a7c2890f391c3e142870e8e9b0d34007474b995613aa3a4c2890fd91d1e2808b5c8e831d040fb4251851609423a2c2291b611d0e13f885a87db087c1f647419b7607d239fc3631ab90ece1d98c628e7b332c1c141cd89e20a242ca81cc860b0c1441f47318fda06bc3ed472b901609ec3f6472995f634fc5f9437186e2256c1b8895106e20d644ab47238aea0a24776471d874624622bbc08b14c10fbe2bb8227092e0d646aa82ef0d660fbc3348ea88e371c6c4b684f112411c6e27b84ef12511c6614a85128e2f137c65647158c62008a1a0c35b06810fb614283cd05760fb42da4713853e13c44c343ed87ce213a1f5c3ed07d51c3e683821f1bb117be2f788e887d70fac713441b853e016c20d470189e2249236fc0ef01e2398409986de8df715dc67446dd82e6303a364cb4b164e05cc5af45978b2e1b740bc86c88dbb1b745e846f9847e3ac237bc3a7075212320c9cc0d03262bba374c5a304d11b762cb817517851b266038173184d1a3e34786af8d5e05e40bf8b368d5f2c640ba8b168d1f2c6c335cb3d02e62d4a011cd530cd6008c618466b9d1205d45e445bf85b20b6c1a5800e82c305842df866b02ea060c5dc466b978e05f45d645bf82c2302c0c28a4289a305b426885be8cbb19745e58bff02e6308232ec65d17e205fc5d7465d82f205d45de45418a8211ec2a1465597462e940ba8ba68987130c5f1817317c9130e0bf817917c1001626180048c7f023c6c0463980062dc230ac003168d18262ce8163052a095473245f7898e147c65e45f18192099a260c4c1005d17be473849711b5115e0fa80b301a200244c6424b887e32ba10cc457049608641268b388bcf179c45f82911181179e14a829b118d162e448858b117d16c6120823f00a10a662ec8428848b091475680b0851b103c2ca822d0aea155c2d8807882d7229c0b585e7051a0a6445645e78bde))))) (q (q (q (ReplayFast.packedGroup 6 0x36006800f071239e2007c00d001e111c16c844109fe1cfa0a9c3cb00fb3bbc3418d0d051237e2006c7090dce0034004807d035e1bca03ec00f03a600241b285bf0b1e147c29182d705b61d9c006807d0bb6112c21c857103aa30dc61c8c350c360c1c61186a900460c740a980fc83a7111c21c807d09d6003403e85e1001e110421c82010526163c00483610966074c16a877b129a1d8a0e9c00903a62172100c00d00fa178422584390ae200240e9895283ab01f4006844b087215c42ed820b1879003603e81d504a600242eb8447087201f4275844b0ae2003c16b8441001a163c1b084b30402316c62a8c5905260b543b8876907020c2c58a8ad50102012a16ac07d092e1aa2149c07d0d5a1dda100c4db0e09075603e800f08260d943a685bf0b1e1084100852103a9094e386807d84a601f213ac23503bd094e0178709083e1bbc06982931b061b4433e83c5199a164c00782d71cea1c1412986f50716359436d822d1dae09d2149c27f052209d62fc86f284cb181c0f985c284a7003c223844109fe2382105c5370a4616fa100c00f05ae0b642818523122907560628e9b0779074e38281bb0de502be3d9867f17fa05f461d4097801e0e4c1b2874c80fb003c4328365052501e6199842a80af03242d18c710666025a026c0c90b4632da004c0790f9e0134004802f010e015c6c480bd07ee1f742b7807c80f3002401780af0f0200240178087009a015c3ed865b00f102be04383d91126090425282d7016a31b46c4404d809a1e6a03ec55f1c6501e60268d19086e183a026c4bd0013013403e8cfb00121f3c02b80af00f21f2a057c0af0f0101f600487cf00ae02bc03e884518c6074c3ee86870cfa157444d41d380fa015c00487cf015e211403c8897009a196c039869d0aa221d2057cd15009b01343e640ab8bba2e0a03ec0570782102c20e8685094e01f42a883d100e6196c02b840b1c961f3203ec0570782102c00487cf083a1a0c6868e4b0516034c20b807d11f6216c70587dd0b2616f42e084e70bbd01f602b840b078200243e782d500fa02ac4288f070d8d02ae00487cf01561bf443a87dc815721d400487cf00ae0f04205841d00fa21640ec86831a1a0a2c55385790af61ce439b82d51c960b9420b87dd0bb62e845b5855b03a610c43e4407d80ae00243e7840b1c960f0403e87dd0dfa02ac363407d80121f3c02b83c1081610743418ac500aa0b9427684170cb6168c6388d4300fa22042ef853306a200243e780570782102c20e8683076a2b12055cd7f11f501e61e0840b083a1a3432c86870c0a1a0c686863b050a15f405785ca809b00243e780570782102c20e86831a1a27643ed400980ae0f04205800900f202ac02681d511f20e7c19d84a70b9a2152026c07917f602ac02b840b0402393402680ab00f2015c1e0840b1c8e0e7c3e487dd0ce234342f24201809a02ac02b860f053e1f22026c04d015701e46a6879a80f31f2c02b83c108160b5410582010d0e18143e580790192196c44d80731a0202ac422420b80f2082c3ee822f883e09d2105c7cb04021a0c686875b0f910806631805681331a1c33e868519d61a0c6868d7c80f31f3403c83b300ad01e602b88ef18c6167400488f10d063434475829509f6172447984ed11c1002603c80570816002420c86831a1a1f2436287ca812f0cb44e1407980f2015c1e0840b00121064105868480f3353402b840b001210643418079112a002402b840b08321a0c6a680791c9623b203ccd0d156a13c431689871131002602b83c1081601e4004879b19f224d472586850f96082c3e6400980121e0203cc0090f021f6c0628d1b0fb20acc3e5822700f212743d88655047e0b4416485d104ee099203cc057044e102c37d81a306ae1f3403c87d306ea1f72026c0570782102c42c8cf91c961a14363820b11f500263ec820100121f4c02b840b18121a0c6868d150f9a0a5c6c187da8013080406980570782102c04082410fb600242ba809906761f345448355045d002617e8be70482020437186e10402034c24a8081009a025c1a98d1508d20022117c325016a02c41d38e87069908066b2879a83ab392c02bc7d703aa1f3c100834719a61f6c3ec85750b2a094c1e186b30cfa34340cf8cfd00ae1f4a0eac7db045e08b43eb834704a607542b5422f8fae0d1c3018d150dfa1c440648253068e2114068822f0ea5180e3eb86030cde19246b288988c9319241a3466f8fae0d1c429864984fe09b433746038fae1bf41a3427585461d4c68b42658ad61f7212aca530c060992105c4a7073d04ae14b82551b0502be1e68e91011a087c1f6820b19c60afc05782750c9204aa337c3470972094a311c6230cde0362129c253005d10be76c8e630da21544302842f1da9094e64c808704a521d673f8c708f6719fc0ba8183183d181e30387b317be05f45dd47b382f2061460f4775836213c40b18ab5052a36a2326c2c70c9a1b7636e817f030a2d6a36ecb1903062c8a350cc2f17ae37c436e464d8f661982319c1e90ee915166f8816089e7165466f449b893625aa26ec50115fd13060398087098112f6661802e827b04f467f445b8c6605c21e3c0451add04de1e3879d053604da112c77f0f8a1e6468c87b68203089408086c5053613cc35086d0878f0a7409b43539d0e31dc6c8835285bf) (ReplayFast.packedGroup 6 0x1f9c4094031805600c20c0c00906de283c0b28cd303020dbc3cb879504e2062c68b8c9900e621220c5c7970f2a1df441a848883030dbc507878882b70cac1a382ec826726ac099817502fa289a099ca1b02ee2952018c325083a10bc21084710c0d00ae1b7818100560c94231818b19160d3c17c852b0a421494281806302b63984099803083170dbc0c0802b064a014c50e825d0a561484292802d0a06056e031815f02b618040f78a0a83030dbc1ed8c7705e213b47438320820f041c34a413380e20042060c0c10fd90456019801080c708241ed8051074e334c1b78165085200240e184f5030208041968521122a07fc2978063019233ec1af80d103421694099818b01e2045427541ff848e087432e418b89be139466981c306de059421c8a05072e04cc414872d0e661c9437e872e8303327c07e8eb10a0a08ea031c1650012334c0e1836f04120f6c27a842900a20e9c1d18507082208045db859709be0cd429089150302345c4148831028233cc0318397005a0aa46d6801b098604cc0ff847702161884327818b08a60c1c1868abd02f22aba229c8cf11b609b446a418b8fce1a8422984a08303070c02880650302062c3df87e71185088e0ec822281bf037c28f8baf030a300228fc17902fa2f32111c3fd082202ec13441818302206c135880c830309c4137880082ff05fc4eb89e5030627720bfc18102fe0614513418194aa060450d421d8a5a0874419822289f727f450085ad13e504f61ff83fd027a14c452844f5882202ec1d1820889e72b4456b85ad15a9088e111887a89db23842928c7289d701fc008442f864a139420e41a18f8e1ee43bf87990f8a10bc7658e62805b00b40084197802a074a09eca7914ee102205bc3a3016d012e23d813c8057012c012802a81ab03540cb81a1169112be59c8203167512962a685a8823f200414a87e2806300c408f442b8bda2cfa20dc3cb09e50e962d185f087430e841d28c3302ea304a1d2c183095d0e866238c0502ee30921ccc46b19610e0e21e832707b10bfe64f80fd1d2e2a3a11dceb101fa119429f41d388aa0c1c239890682c31c7477a409b813601c4154414b8bbe19da09fced31011003e0e9800f027e074c252800918f208ec040814b1a5601c416283a5048a04ac2c18160827f074c252813e83a7074c167c4170121074e2ef8d151aca1d842a9413f8102003c6af8071048a071a05ac39d18c502460498839102e20fc2ba80b510122764368813f07ba0e64275802f06e60f146f28ef51b1a208c41587fb05de024209fc81710122764368867d0aea1e4c2d78809102e276436a8cd90f2634b43d58d170e060314247822d1bca0e0c00580090882103c21b87c304d6072401686bf0a02056c0f68c40816b02d40498817107e15d43818839082203242d1865b00e604fc3d58cfb0ff608843f584eb0f260234707802f1bca208c00481c9086e0bfc0d786bf0a02154451581d2827f196c03980c91a020a2c12a8792816b024c41c88410bb2205c41f85eb0aea1e4c116883f059e3aac68b8f0d005d024e41c83a1016a024c3c940b5908220e441f8703016a3264212802f08361eac2fe842b027e202220dc5570b2a02743fd89e30d6e202205ac8391082379441185950e060d541b1882b05de02d420d87aa816b345c0358277008e167c220409381020f742528241012602d21d0c83f1072174c6ab8411074623dc404883909da174c4dd86371aae10441d188f704ca0efc4ed8793005e1eac1b983a084cb002468b84d1066609921d0c5751072022c66b86d106c619a41d044ed8ba631cc41144eb9aca1eaa140c2810d35099e064865b0b46099c434863103d631c2128c26b04a113a6125805282e726ac274817502e62772274ca1b02f2275a267ceb302da2f02259c46916a62c640b684b284eb03240638274896705e459b4141819e32ea095c14103e604aa0a0ceb10281007600e87c48283126c2e180fd1dd610cc21a84b3058a31c408ec00902e218e430a875d000618f45c9878f049a23440a0813100762ccc08e814b13d112ce07e8435001231c40b88726895f05f45fa449b83da04aa24ac2cd059217440e3412b81a23ac407e846f1b9d030e061812a88d31b745be8b1b03022d4a09ec4cf07250036006813c88bf0034361405f801a017a227c00d0e51112e00687bc888f003435e4441801a1f4221cc00d0e2d10de00685ce848b00341224431801a16ea215c00d18f5024e006809288430034462441f801a21da20ec00d11991066006871e80d70034035440f801a28521fbc00d0d710f660068e1887a3003425743c3801a38ba1dec00d0b410ed60068cee870f00341c343b3801a32021cfc00d09d10e4e006844e80230034008438b8c8a067a1c4c7e715990dd61ba896f093a25a21bac49909350d8620789b686a7079c13043519d621c9a09ccaa9174604bc5d74127830a049c56481251575049e09c812717d50d1e08b835e8677151400441bd8606002209dc1bd1029039e5108de71341006622f801902760c1c30b80e685b700346fd8c6085b3171427a42d7828603f216ac00905272e0c59481791699094e436800884170d7c212420182c200220eac5a31101074e65d8c70812f17444bc400f801a09046808081094a101c0638457048a03f47588db2801b003404b8cc30841)) (q (ReplayFast.packedGroup 6 0x1ae00c800900760ccc2cb832d066a1b2411f82c3009205cc0ce8127096601ac06781e3028232ac10c85b71a6a1bb45db84eb0a2e018409c406b803200242598235047e090402480d103f609d44c6809500c20892024c5d1003200240b9819d0076012416481fd03ee033c0a08cab04b21292024c2c3007614bc00c8009048208fc11a80490cb607ec06884b301ea0ecc030858b085501865db8135025a00a4261404983c6098410c84b3044a06b43f0403b8402006603580d50076001416380090032012405980611d0e3c2c17c815d1aba17dc18140b386060c9405f84c70221012606a8005001202cc0e340198032035400282c5058e002462f8df31a9a04340e3804902f614d406f80db0bcd04361628c61077201ac01d81c105b63574221844909fd01ae00480d5000a0ccc181401981aa00ec00c82c50c8e0e942f8865b080601ac0864111869a0d3c17b852b09fd04362eb852b0a76319a06ac0090076104c318800501a902ce29a830280770b1c162803b021a17442808495000a00240598405080e033c06381fd08ae16e42b6856709aa0e1a059c12901a20c0c2db85b904b60504059854f076204441cf410d84ce37c201dc03b000a002418180f19352035605d8067938e269c0c289b48077006429a85d6803317542e9801900760d9c1b18a0d19321a8a01dc1cf1952283200cc5d50412174c00282c5058e00242808de501aa317c033863100760ccc19a821d07aa06a400c801b00ea03c4086871b0aae0972086c2b9183605e45ee40f18a0203c46208c510b0a3132078c27d0e35006628080f1021a05e45828b0916060064583410d95da2bac2878ae881e32bdc57a850f15e50356032839705b5019e16280050822002462f8303048e02ec03a899d132206144cc403b8666109200dc3230f5d001616282c7000a070429a8539003603f477982e9086610d408e401b838218d2002c009025e071c0a7800500760b1c162812f038e00140338143029e0544090800901aa03c40be86391666002431e801f00120acc086801a81e30014004812f0eb9035609780050c2a0022033c15100121854004875d001205f45c9403395a62b3c0be8abe8037081411880f0800b071c0a1814f02a2048409782c500ce001200bc2090bad001635884c909960e6423580ef06660cd406a831d025217c40ca874b02820ecc0298c67003600cc21281db002e2dec54f8b87168a2e5457280051721005e0cb8a91153a2a8c00b81be83b72d045bb8b85171a09341b8419786161e9a0cac9c112e627144df89cb026f143c0cb406788d6071c0a1814f02a204bc16282c70b6e16e4270812906660cd419680d5026e0e9403341378422076c0ee838681ab03bc16d4067832a2564204806f03be092c274813716622e1c54d8b8501aa019a0cac1f9028216344dc410d826207cc00482b300062dc431e803b166618545c9878f040a007c23b8195046614a4086413180062c4a097c2c51be23b845b1412596e22ccc098812f024a3b4459142ed8ba6073c66042e986a6196a104c417012504c60988b70825f2dc4599812f154104c65998131172504e633288dc822b0ec41d6837d022900ce1d383ab0065049e48685d681bf08243ea40db81be036c09382e9027204bc0be8baa85d32aa40be8ab285730ae40bc8b250a1e2c7a15ccb490a1e2d0a12ecb4b02f22c9a12dc5b90b6e0e940fb8959028100161268004848f18c464d8a0d058e379400584170126174c0048411048e37c40b780bb0cb610d422286531bfa158c26d870114f616145454247858e379400584170126104464d816f0176194c5228a470a12290211dc4d304b637c210ec1cf08c10826104817d02f22f6a104cbb3030a304a0ffc303096614d414941d3850a0afc32886571a1a34c44428d0683872e0c5cd81851651063e17386a7031e0ba42b28327072503fe005809081ab03fc06a41bf8a1e074a0d0c4350705052e707814a83170dd42f741818cc22db20b4c171040103c6098876e805b03c4016404b81e6012a0b2c0f50a960e4a0adc2710c2503060598168810b016c27b862280ff0a2c3a74075905a2d843d6404f9a2e01cc018c0ed0e7a0ad46f1402b9b1200ba005c16506de002c669881b103200ac68b8831193201cc13b80ed005d00ae669800b02ca206c2ca8181014e0dbc3d1808b006200bc706802b1022013c3f1403199a6002c40c81810062018e03a87a280630604053806319a6002c40c8165103616543d18557013a1fcc11b837f0192076427a87e30b8e0a7c2d2808501d9002e0b2800903020dbc00588430e0e16540188d17105220c47118c990412015413b8825005e0efc1b9807f00be1fb4398882d11120bbc0b1883710160a9c3fe403182ca002c4218595001209c40c087ad0b6a1ff401880c1101500c60c087ad0116059442185950e0e029c1b780c903b213d43f68269009e169c018882c801706040b28009045a15d4005815b0aee1c8c3d7415b84e21ebc348860c801715d40c083d302ca00241b78d17105220c47118c99041201cc13b802f06e603b43858827001609ac40682a700fe1ffc3f7805f011a20bc0df86ca801709dc039802f01da209c3858373014e002c062857507a608b40ad82a70ffe1a4404682b90ca201fc69b805f105d056e413880d02b6167439a848f0712) (q (ReplayFast.packedGroup 6 0x11c08984e70221044e004810d0f121b6416d82491be2011c0de80d50256025c088c7930eea0154220410d8f2a002413586090f05037e14486790501030606f87851c9e030206cc78d01d613bc3be828b0f2a146436a8cd9127e0362081c79106c61044192800901d61df40058091037609443c3890d075a357406485a30566326c2e340eb8f22002c04880df0f0a1e5418082210f061b14368867d1aaa37943c540e99096002206fc0a119f61e0c3c3827b0011030634180530f2e141c1598c63029600ba05bc239016201fe012801080f308842b5405380f201fc02940ad804e0eca03fc07f04f210343d68e4b1a2a202a03cc079015a1e1414282790f2902b66f9869304ee00bc13c83c11d221ff203cc5ab0566105c2ed8079015a12fc40540ad881a01e413c839504ee37cc3c34079841a014e3ca827905121e0a025c82506ae20b2022c475076a345a002c00506ee00ba002c191015a10041ff8eb103e6079c0028269099a0112002c15102420014199804b0a460722025c77306ee005c3008194800b37c44d583a30096050c3b98009002e03bc1ff83fd075a00140e0833300f20b342de81150732014c48a804702c60dc453a40ad815a079c0c840ad880202b406880090902012c20083ff03e617041348045194a326c21a86351326048406f89c706ee005c30080b70182044a06fc3af0762085c1ff85c1080204f451b81110ffd030606080df061603ac331869908a22a2c2c28a4681bf25fc2c2898a81830ebc1d88217018225fc4be8977023a049a060c30b0bfe136c4b540b79476292c5288a5d14b2260c2c285090bfd02b60048df1135602b40f980b702fa26d205bc04b09020ffc2e08df1135600241bb8a390ac62954542824f12ba09c43af8005150d02b66f889ab0902012c1bb80170c02030405b80df14d629144d28a3914ee262418580a9015a093c43940df801205f405640c19d1a07e2056c48100960ddc00b8601075e0ec451d818d149628cc528846f1de63a3416b8c65130612d410b89f30616080c435404b880207b4068404588020ffc0b78268802f037c0608013193e037a009c3ad0746005c0098151029e0c841b681c8802703a4077837d025e002409a8017002616ac2588de5022d005e07480130b560ddc06f80ef06f60eb41d78009020604b401f8045002e39a421c848d02363abc29082570595011606f8009020604b401f81650762182c009847101de0dec1be83a3066200441e38045015a12c40258ecd021a16b451389a5131214440548792825b037c238899302a20c7a081c0df08e207cc0f3812d001203a4077837d020604be0af80450021040e06f8165075e0ec407481e7042e07cc00984b1002e3b3427d810309b616b43fb87fa820704bc51340e9828e051418f40138026057400480ad81be0ddc18a81ef08e20dec0f98c9f002e07a42588151007e012c08680e9015a289a074c183025d004e06f8013018305740aa8c9e8027057406f83350025005e1d683770746037c1978c9f007e12b41bc40138182004c0ec8df1090204cc0044013801203040f383b101be0ddc0ae831519060c441be837b03be11c417e80ef07fe327c090814709620f4425681510976117c0b28013007e0de412b804b021a144400b82b712c1005e00b82ca807f0cd4099401386ee268451689ed12f61244074801f002600fc446886f0e42221c2f985590aaa19ec081886682cb059450c415d81be03bc0ae8c9e82cb28ec0c18335148905761be83a3066204e61e380108183002406080df01de0df41d783a3193e04d40978183147628cc1988a4d002214543a883c70962051c3fd820313e504d619a80de825f037c64f81ab08e203bc1bd837d075e0e8c5228a3902660cc40088751078e12c40a3804b13fa14442b040c181be0ffc1bb83ad075e0ec41d1812f193e04d419780c1028617045228a390ac6085c09389fc826b037c0978335144d04be06f8471001202b4096c0c113260c7a093c203128502b606f8c9f09ae11c4077837b06fa0ebc1d181330662288c0088751078e12c40a3804b0d1202b4515411d89fa262a089c3af0762085c5368a3f146a27dc53485ad040616144a140c188ca0302088ca41040627e2086c0b714aa286c25a8a590a1a1e4a06fc19103da00240f980df06d60db407783ff074604342e084eb0222044c6f081178bc22a1c52f8183145d044e24082f50c69044600480df06da0e8c099848105ea071a086c33301bf0eb41d1831b1da20c6206dc26f0b65035611f812a817f0b2400c82cc816718c416a89851d6101ae2368cb0809301240e48b3680c3021c321856f0abd01260d781b1102d00ee01d80bf066a224c05f80b300d600ec00c80490b720024297850b14220cd4221843f087a05cc0ce85a902820e3c1e183a7075207fc24680610226089205fc03b00d614bc02484670b7200640048173033a15c422685490a9605044ea82c3048208fc1e18261044a01840ff40b3803200ec035852f0092021c23384df02ca1a942b481f5087216c436f406b8032002401d80490b720cd470184c902e606740a081a913be175a024c019001201ac01d804902e6067416481fd0282101c2db8095022e09640fb40958e9616dc65d406b847e086c024801900760024199859700d608241768bb70a2e2c6459b81790301) (ReplayFast.packedGroup 6 0x27e00c8009014a02b404f80db122502b6032801b00c624b204fceef0d061a1464a8ceb132a217c6ee889e804b0be41a4834d098e13fc23d802502bd026608780190131027620c83e108fa0bea04dc52f0a423a6421c40998a0202943f4408d80761be400c80850592031406482b0810b071401d4083935606340ba80e680c7018c04181750165020e5808afd07022b6a031caf115f20e0456c403b8032002401d863108d100ee031803b03d6345a031c0f5003200240318085033a00ec0b980c519760b6c2a682c301050216318806281070a8c152848a80d3097c0b640638012193400c820100c6095c164406380320cea030c36d07ae063c17384a905e501661568ca28087218414a88708057340406280c91b1a05ac4028009008600ac1ee8069084e090c147849b099d010e75b8a0f0086323202bc0250765010e121802b819a02041ee841101a228c41dd80ad01610036024802f00862054378881900560f2c3498cff010600346b587a30192031c40785511002107c072849d0f7101260248059005501260158043102a0f04205804901362002024c2390246010c40a8c630d0a129c1e0840b03b21d0404081d904721bac51880b10bf6384a021c00b0086012404c8818809317ac015402d853e0212015c02b005a00ba015c8190056010c06c80c50de2018420a800b0aea2054031836d101e012402b881080c300ac201806080c71bc420a80c50092204427384d9101e015e2bf87e280930ddc1b2832505d6118c1ec402b80920314016802a8093206c00988190f46036440b808d0bb231cc40784971d7e0f4c16f8eab005d00b640c8057008600b402440578026206440d85950aae015c3d180d900c6027404f87f280af206c40c80570016345c339881680af030468b40439032015c021805880af205c3788013011a015c3d180c50012110402a80dd10021dd43f140dd9bca203c40b8cfb0b461fcc0b0875707de204202bcde5101e125c1e9857514fe20042d180c902c220441ac819f03a2015a021c81710321bc406e88150bbe03ac22780810cb6010c4c787650d56203a06eca0f06aa0372016c0d9001633ec01640eb841a00b206ec3dd1dea3794408830f101d023604c8815102e004c2ef80dd1002023401687a30eca183a046c575013216ac40a88170fe602341138ce30522068c73b86d10daa124c10340dd8026350c2a880dd13c21fcc63483eb0d65037640a80130f46284c3f140d980261e8c00588151d7e183a04fc0130f46205c2ba809f16d2206a04fc65b1cfe01cc3f18c710e2639b42a8867107d2084a024c059002620643f986f101b21e8c06280eb013e037421b881100921f8c00584f7102e0fbc2f440eb81b21e8c06286f1081d036640c8013044e02341e2857d126a0a7440a800b1bca205c4078497079e3be4733859310222004064816080b31bc422788190fe634544008ce30da219f40408043101e016437f87b88137092440a8e4b15061e8c01687f28093015440887f3018a002468b869f0092340400940498fc60a6c27b857d0b961b4c31581a70f721b5469886cf094e01cc40a83cd0d9a102c25183e518120e1440b8355101e0b74558402d8136200406288150de2028408f87e301ba167402a805f1022002468b8df102c600b434f8049111206ac0d687b9010e08dc0ac802f02be15cc20584b1067a203a04cc8170132200440d881501b200bc43c800881b3030440b80991002205440d83cb0d4a04ec753868519d6265400440c19036130440a4099902a206c40b8a11005e10341e5809918c502ce5868b0507022b7204bc81904e2210a00eceb718e60072019c4f3031600ca036c76d0f0d01ae3368344802701b43c480130f2e014c3c8800b0f263c243c184f1001209c40e484db185a01ac615406d8f06004c3cb800900da1e443ca857500161e4c27883df0da60e3428d8de5092e1e2a036c06d0f2a1e0c00987970192362401780970efa0a7c6c580ec812f01b406480130f2e362401787950f0635341518785017e0a6c10d856a80db1e540098797081a1e0c38c8786802703643c480c10efa002400985d114e21e1c14b806d01aa1d54160878309a23052036c5d114e2025c09584d1016606f2009c79300261dfc06c878902061e1c3ca87830202391c3c2401381d603643c481030f0e1e542ba865b0192168c3c980c10efa002436c8783053e13c473581b10da60e3442b878b002600644ba8d431d02138419683330a9601b41e8835f0271004e086891911c208fc0098c9b02e50436032893f09b9040e3c980eb01821df400481030f2a0a5c6c186d3071a1e0c3ba84f100aa24fc42b8c770f15040e004879303621e0a075c0d90f1203043be87910822174c4dd863718e633b43ca878b13ce0e8c005836311ee1e4c3c68787092e127c73381ab043639c206cc0c10efa002406c878701d61e44005879303760942075c0d9021a1e1a06cc2b30b46036420b865b00e6037c07585511b4d03ae34e827281bf177c4e789d111ed03663c8800b020603643c940c18f0604443c380df074a08bc3c480eb082a002414481af01820f8c2698793075a299c50f852b0a760d2c53184f70f19037e0888787045e1e240758009054e1e143c181af01be1e52088c24902221e4407587890ba6099431b411180121b64086878905b6)))) (q (q (ReplayFast.packedGroup 6 0xccc22d81c9015d0056000807b0bb201f414c802706c6209c00a80270dfa02045c1407d804e003c03e8081804e25ac136895480fb0004055807b8002009c005800f0bb625ac25f895480eb000415440698056004a02cc027039a014613880088077139c0bb8b7c805300a445e82d3127900a6013860d08fe22aa013c001101d0046044891e801f000400785070bbe01d43d2828b1716014468a82ac801f01a403a8051104200ec00788af04fe144c2058d2f116d003e028800f007601d441080010516023c2f183cb024602046808401018e01ec0b380b10776139c0088dcf008215446c0822b004e00a402c87b480f708e43fa40759aca014603a805080ef21cc22c890a80eb1e2c2ce827f00df07c4036c26b00110146401803b9042014401d8d65002500ee3f28289007501a641083cb104e01f43f2405180a21e9202ec1f308d1014641288210dfa209c00080c90b4601442a8898118e1014632d80731e0e032434e8d01072221f2027c0010cb6168c2738da7001207cc0788068807708b433c82bf035e002201bc0710686020405b403385160952011c1bb1045006e00081c8802b22f400a801b117209e400082d8803700544108015003600946618022804b155c13c83cb081a106c15a8ba8804721f42ba80370512246a00dc6931be609dc00d820d04f2258c4a8826d0971006e6f982770d26138c49d807912c5005600a881d003208b400d88b700160cfc27788ba803708b468b8073003636d4017401b800216ac0278939001633ec2ec871b0a02253c1368c5280330004015887d009e211a00ac0010b563bfa002c21f03a5000e14c80018002002400181c3000618c416a4003800a03f421a816f0002005475b80051d623bac07e846f002a090400180be802b005400280fd08de3bac0008eb1004602fc00d800380320a8408c80010012000c39d87c480370004002800901fa11bc7758eb10256006a011c009000a03f42378eeb1d6204ac16081e104c2006400dc01b18e6002c0288032802b00241a880058002324c0118025002a0014208823b0002094a012c019000200946a18005004600ec094823a8077070400080090032032400289d110da11ac3a54025819207cc0684023847e02fa00cc02500ba008c01d80190ee62e0c5f38005025211ac004801300da01bc75881c10e9621043f780c514261eba037c02300ba00ec3b98be70026002400c8b83004a01b4002812908d609bc07e81c10e9620243f080c514261e82036c80704de20f2012c03b0032009201dc06d047e00ea036c05d1d62008e037806d00120004011406f82da0172036c05d02da002400c82928007000c092405d80ba37c400c825280bb00ec0008009015e08fc000800903863bc40b8402589a201b409581510286053c0e0801903560354090800901de03dc05f8277004a0ac405c807b03e6170c21b844109ae0ccc19a8055063a01740c386270c52069460e8ac1182e04dc60c405d8a02058c1b88bef0332315a012c0ef06d200944c780d100de0fdc0f486810666017410b8483073d00961b480fb01de07cc0f384eb004a10c2037c0ef131e0f0c0f480a3076e112a036c06900120004149406980ca00240e4868e80cb0024273830280c710542a3405781ea07ea023c3bd0bb500f600085d88077000416840359a5e00ba00fc01f03e61c5200fc1f30b7218c40b9819d08ce0cb472d85491bf90076067820a8037006c01a8be718e6105c0058093001233b42148eab07560efc00e83630c4a0dcc00f8c8918d6318402a806d0eea011a00fc57500261eec0c9879905de0e2a00dc009082e002c04981b918e6007425b8499038e30e200ac001066610a2000c019000200544d789b10175005600080090c6200540a480ba802b271c0c189b480030064004872700360cd4199800116a619ac58d8b3d16f22d945bb8eb10df204845b680151532055c0a28b7b165e1154183851708ee06241018107094100560908b79002a0c2401d8b2f003e06241018105007900ee18480150242051c5bd84550a2e04dc131806316fd000600c80090e4e0ccc19a801b0d5e3ac437c8121000205d45a18b4100762a5400a830900ae2cac0a38b4508aa145c09b82631692018e19c8c9080af005400f84af007a17cc2fa861d0cbe042c21682e0807704840ab8145168a2cac22a83070a2e11dc25784a10d2a1a5c30e865f0ef2042a000c01900121c9c758812106660cd45aa8b570076141c297852116b22d7422a830708e606fc09b84a100022a5c34a81450c3a2cb40528108807700644d780090e4e1be45a889b11d62048423580ef012a00ec0ab8145165a018c02b8ae280c70064004872700362d3c1018b5908ee0ccc5ab833516aa0c1c22a8b37056601dc64b850f0c3e2d74320850b0d1608ca01dc00900321c9c1998b570df20cd45aa8eb102422a5c00a83090076051c596801f0bee2d74052861908f100ee54b812116b2057c09b881f16b900962c08750803700ec00c800909ae07a40f386f9066a157c0428069018a0b2413b80250baa174c1cc8a0d00ca00bc031801b06c201d2012c03b0df2006404282c904ee079c03780f51d62091406280c9002201a420383fb080202f40f4855f06660cd4196846b09ae02340ee83f7021e083c04d80250a02019404c80cb013a027c1e683c114ad) (q (ReplayFast.packedGroup 6 0xb6021801d006608dc3e3802d005e318c3468659006100b601982370f8e00741e9821b010e00b41e4863f093a1544650800e805b00b4021401d8066010c0098001002200d400e82390ffd00d66f98277000220f4349802f0816144c68a880c8067004402187ef006a21040058033045a019a019c0330022010c009869300ce00ac11087fe806b00cc008870b0086079422c8221002600dc3ff40338022010c3f78033082e002c000809108b2004a019c0430f5e0a2c008883d00ae3c1c0098b8b1a2a00ca018c7450fdd00b614487ee8057192c13b8cfb000600bc205802b0aae144c406402b805e000c63186870cfa105c02b8071014232241e5869d00e600b403f8037154a004c0548d80804b00943d7400380560004009822d001600f4001809118e633b45b9800f046e125c18b8b96805720f437e87a919f6201c02b84be804701b44034021801a01ac010822b0576344c32887a909f2201a010c7c10f6e3b4c3cc401d8f5e008441e40198b56004401785570032345c0398f03094e1ad400080130016105c0088049012200f4116858918e6125c0074019805e00040098011008e01441464011806a0004009800b059e016c00481bb00fa00643fe821f0afa0b4c3d680c506ba202c3f6851d0062168c0b080111059006600480350016016c00c8cfb0036202c6f8802b0fd9006601a800b059e01f400c882d09de008c3d640198032021c1bb803500160b3c02d80090376000400984111a2e277c3d6808b04a2056c405804d1085006601a800b059e016c00481bb0032345c3d682510cb6202a00cc03506ce00d400584110e0e0c941b1801d019e0ffc00c85870342168c00d85b702d2164407d82fe8047008c3f64035801200d40188057170500d602d873100b60104395883b00b6013c00983cd008a00d441f870703ae0af42058657005e34c403080171cea012c6dc4041809e004c022883b00b60f9c1f680410f59013e022883b00b60f9c6b287ac808b016c135880b006a013c41f404193c21ff201ac5071076016c020801300a6210c01a883b00b601040098707107e015441680450f5a0b9427887ec80ab017c3d683430d260154251802e80bf13bc1ad805b05ca199c0178f01001d010602080a700ee20fc41d805500f620b405380630e0e01c43f68a1300be1eb203ec74900b501ee1ad834100f5018e009805b0ffa087c41d83cd00c6074a03bc83f1076004c03e868d0cb2016c03b87fd07e61fb203bc013107e20ec03e868d0cb201dc02d808101c619d43d6408180b609dc03182be80fb072c6dc800f06b631dc416407b8d0636e203bc05b00361aea015c26b02c606bc5f94001800200aa035c001045101260008048801b000400640698002052a033c0010b3101960008ec680c70004182405b8002206202cc0010fe5011e00087a28087000440d40418002177a019c0010559005e19a801700660fec20080bb0e4d00ce0008041002e101c20283fb08020cd40198471193e05344c98063017603240678015055a04c43ae863d00860ad431c4033802e0cd41fd84010065010619a800101de03cc032800b0bb6181a018c001012d005e00b8335001601040778471190e00c41de80010bb621b2018c00b06620cd400b8041190e011c1958059090a120c02d8541000203e407783f907fe111c1fb8031121a176a02dc0010906121407c833108e203bc1ff89930a56149c300863305c6111c1fb884f055e2d8a02cc041193e12ac0058331066a11c4023853f0a7a264c65c8601141215bc02bc0010bb5011e00b83f907fe02ec0008041193e11c40778017066a0cc4005805700b6150c29f8059090e011a02dc0010956011c05740598002015c0208c9f002e0cd4198800b0a86176c2d18059046e0aa41d08a070019016664f815f0626267c30040578082327c23880ef002e0cd4198800b0902050c02b852b10d9015e00086f7008e14f2020c335002e0ffc1fc803381760c0a00bc03300820ddc00b860080830cd4033403380020cac0918408806300040b582ab074100b621d80ef089a15c402b4023805a0fd401140279bca003a011c05b005a035c3ac83f10c220e6c03540198002002c14c4015842a340402083b2801f20940008019002a20840078027005601dc0008023004e0054410802b003200c4004884b044221ac050827b10c500c600c8027005308b40744023804e276436a8cd90da219f42ba80190a0e008c2d78d2d0ed5008e000801500d2208200cc01501fe208200ac027082e01ea007cd150026009c00480190376005400780230052000432d80c90246168c73f822318e224340f980668047000403e80df001d006600a807d0cb601cc01388bb0066259a00ac001001201f400781d5004e10dc40e801100460724280884d123900460008507037613bc0e48746801f0004007807d104e1764755801500220004015802710fe1bf400c40158002003c03e85d91d56005406480d100e6209c013896700622592008c01100b20004007807d0bb23aac00a80c901a201cc4138027123e00c448d4059904e16540138459036a1c3c49e4011802a209c67d8059004e247c37e88a2801f01f44138015004e208400789671a2a21fc31786831a1a004203ec027001601ee0078824802b000403d807d08220a642ec8ced0746005400080c50012) (ReplayFast.packedGroup 4 0x1d143ce40079a5e000a002c001107204fc3d54001800a000400984170016024400680110c1a06ec00440058002004c20b800b012200340088459000a1e743258277000d001600080130022002c00287a10f3e068c6f2876a800f00440008013000e1f84278845d004d001e00880010052004a002c0c50022105c0058091001a01d416d883101c21b941cb835508460d9c0074003800a03240018025003200743cf400580060064012879f000e003400287f11a5a325432886830c5e1fe40058091098a1f7a012c007001a087c14280050b2a15f40288cf6803b001c6c4801c800f003400280530026004400c80010f52001c006401d801a0014028802f001a009400e822d0021007600e8003001a344c15d80910ca2002c6b687f8804b00740458005001a056c004401d8006003414182868007003400880030022003400286fd003200940178279142201aa00cc00d0032001400e80130d2637cc017827700f2004200ec01d00a2001200ec0190072001200cc005003a03140698d890031007600e8059000a1f7c00881530ff10076008800d018a36240154005802200cc10d8043000a20f4005884103ca1fba002c01d07a600cc10d8043082e015c01687ff050a00141e4863f035602d41ce848f0aa200bc6dc808706aa145c2af85431081))) (q (ReplayFast.packedGroup 3 0x2c0178c630d1a1964002822d0b363b0c3f0400b800601a42b780170cc90016000800d0006167413f8d830daa34c4004826b03e2004c697888280030004403800d04fe1674002806f002500160048001100e00340018d2f005e35943d4827f1b061b5c32c826b0e860944061803b0009001e00384bd0022001c000800d1aca004c005827f1b061b0436a8d3118c606ca005c00d000e35940098001100e1edc631868d0cb21d143f0400780220004006806b000e1e8440387b7047a370c0db8008800f01ac0088001001a360c36a8d31000e00bc0108c630045001e03580111b061b5c32c8575001a001c009822514fe) (q (ReplayFast.packedGroup 2 0x342698336801b000c00280070b72000406480d103e6168c29d819b02fe0ca2005c003000a000406480d103d61ba2003c0011a16000a002c001000631c42738003000231c46a180c901a2168c032814106ee00bc318801b0dd205cc01f81e7010500060088009000a1bb40038001002a004a000c00d0002) (ReplayFast.packedGroup 0 0x24001801b0002032400280d1003e0172001c003000a001c2dc800b002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19972 : (runProg 6 (evenMask 217) (s19972,get4 s19972 0) p19972).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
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
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z883 := (m.sepC 17 (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1118 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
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
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1751 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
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
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4025 := (m.poolC true [7, 41] [16] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4027 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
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
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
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
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u69 := (R u102 (R u78 (R u70 Z282 70) 78) 102)
  have u72 := (R u102 (R u78 (R u70 Z288 70) 78) 102)
  have u66 := (R u102 (R u78 (R u70 Z291 70) 78) 102)
  have u86 := (R u102 (R u78 (R u70 Z293 70) 78) 102)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u109 (R u102 (R u78 Z2364 78) 102) 109)
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s19972 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4849 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1361,Z6394,Z1361,Z1361⟩,⟨(R u109 Z2324 109),Z7593,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3418⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z5027,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1577,Z6690,Z1577,Z1577⟩,(R u113 Z2605 113),Z3756⟩,⟨⟨Z941,(R Z5522 u87 87),Z941,Z941⟩,⟨Z1841,Z7116,Z1841,Z1841⟩,(R (R Z2837 u87 87) u127 127),(R (R Z4032 u8 8) u72 72)⟩,⟨⟨Z1108,Z5992,Z1108,Z1108⟩,⟨Z2175,(R (R (R Z7368 u16 16) u80 80) u94 94),Z2175,Z2175⟩,(R u107 Z3045 107),(R (R (R Z4736 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4871 u8 8) u72 72),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1420,Z6466,Z1420,Z1420⟩,⟨Z2478,(R Z7643 u94 94),Z2478,Z2478⟩,Z3506⟩,⟨⟨(R u107 Z557 107),(R Z5225 u87 87),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1599,(R (R Z6775 u16 16) u80 80),Z1599,Z1599⟩,Z2651,Z3823⟩,⟨⟨Z989,(R Z5566 u87 87),Z989,Z989⟩,⟨Z1888,(R (R Z7302 u16 16) u80 80),Z1888,Z1888⟩,Z2868,Z4115⟩,⟨⟨Z1167,Z6186,Z1167,Z1167⟩,⟨(R (R u43 Z2225 43) u47 47),(R (R (R Z7397 u16 16) u64 64) u80 80),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,(R u109 Z3139 109),(R (R Z4773 u8 8) u72 72)⟩⟩,⟨⟨⟨Z175,(R (R Z4899 u8 8) u72 72),Z175,Z175⟩,⟨(R u90 Z1451 90),Z6550,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u113 Z2513 113),(R Z7738 u94 94),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3585⟩,⟨⟨(R u45 Z633 45),(R Z5329 u87 87),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1656,(R Z6817 u64 64),Z1656,Z1656⟩,(R u49 Z2688 49),Z3868⟩,⟨⟨Z1009,Z5691,Z1009,Z1009⟩,⟨(R Z2020 u47 47),(R (R Z7325 u16 16) u80 80),(R Z2020 u47 47),(R Z2020 u47 47)⟩,Z2890,(R Z4398 u87 87)⟩,⟨⟨Z1245,(R (R Z6270 u16 16) u80 80),Z1245,Z1245⟩,⟨(R u43 Z2243 43),Z7426,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R Z3209 u94 94) u110 110),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z347 u69 69) u72 72) u87 87),(R Z4969 u87 87),(R (R (R Z347 u69 69) u72 72) u87 87),(R (R (R Z347 u69 69) u72 72) u87 87)⟩,⟨(R Z1513 u94 94),(R (R Z6600 u64 64) u94 94),(R Z1513 u94 94),(R Z1513 u94 94)⟩,(R u113 Z2549 113),Z3637⟩,⟨⟨(R Z774 u80 80),Z5406,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R Z1754 u38 38),(R (R Z7055 u16 16) u80 80),(R Z1754 u38 38),(R Z1754 u38 38)⟩,(R u102 Z2768 102),(R (R (R Z3990 u8 8) u72 72) u86 86)⟩,⟨⟨Z1042,Z5784,Z1042,Z1042⟩,⟨(R u102 Z2076 102),(R (R (R Z7342 u16 16) u64 64) u80 80),(R u102 Z2076 102),(R u102 Z2076 102)⟩,(R Z2971 u26 26),Z4572⟩,⟨⟨(R u90 Z1335 90),Z6320,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2294 u124 124),Z7489,(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3316 u124 124),(R (R (R Z4815 u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4855 u8 8) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1384,(R Z6416 u94 94),Z1384,Z1384⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7600 u94 94),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3439⟩,⟨⟨Z512,Z5049,Z512,Z512⟩,⟨(R u63 Z1581 63),(R Z6700 u64 64),(R u63 Z1581 63),(R u63 Z1581 63)⟩,(R u113 Z2616 113),Z3762⟩,⟨⟨Z959,(R Z5532 u87 87),Z959,Z959⟩,⟨Z1850,(R Z7140 u94 94),Z1850,Z1850⟩,Z2841,(R (R (R Z4040 u8 8) u72 72) u124 124)⟩,⟨⟨Z1149,Z6014,Z1149,Z1149⟩,⟨Z2179,(R (R Z7373 u16 16) u80 80),Z2179,Z2179⟩,(R Z3074 u64 64),(R (R Z4741 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4883 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1430,Z6480,Z1430,Z1430⟩,⟨(R (R Z2485 u80 80) u110 110),(R Z7655 u94 94),(R (R Z2485 u80 80) u110 110),(R (R Z2485 u80 80) u110 110)⟩,Z3536⟩,⟨⟨Z579,Z5248,Z579,Z579⟩,⟨(R (R Z1620 u87 87) u127 127),Z6780,(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,Z2660,Z3842⟩,⟨⟨Z993,(R Z5573 u87 87),Z993,Z993⟩,⟨(R u102 (R u70 Z1973 70) 102),(R (R (R Z7306 u16 16) u64 64) u80 80),(R u102 (R u70 Z1973 70) 102),(R u102 (R u70 Z1973 70) 102)⟩,Z2874,Z4232⟩,⟨⟨Z1174,(R (R Z6236 u16 16) u80 80),Z1174,Z1174⟩,⟨(R u107 Z2229 107),Z7406,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R Z3153 u127 127),(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u72 72),Z4940,(R (R Z188 u66 66) u72 72),(R (R Z188 u66 66) u72 72)⟩,⟨Z1466,(R Z6568 u64 64),Z1466,Z1466⟩,⟨(R u113 Z2517 113),(R Z7776 u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3599⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5353,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R (R Z1672 u80 80) u94 94),Z6844,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,(R u113 Z2712 113),Z3878⟩,⟨⟨Z1020,(R Z5714 u124 124),Z1020,Z1020⟩,⟨Z2035,(R (R Z7329 u16 16) u80 80),Z2035,Z2035⟩,(R u113 Z2924 113),Z4472⟩,⟨⟨(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R Z6280 u16 16) u80 80),(R (R (R Z1251 u72 72) u86 86) u87 87),(R (R (R Z1251 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2247 43),(R Z7433 u64 64),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R u63 (R Z3235 u47 47) 63) u64 64),(R (R (R (R Z4799 u8 8) u72 72) u86 86) u87 87)⟩⟩,⟨⟨⟨(R u1 Z420 1),Z4992,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1517 u94 94),Z6634,(R Z1517 u94 94),(R Z1517 u94 94)⟩,(R u113 Z2554 113),Z3680⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5415 u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,Z7076,Z1771,Z1771⟩,(R u102 Z2777 102),(R (R Z4004 u8 8) u72 72)⟩,⟨⟨Z1068,Z5812,Z1068,Z1068⟩,⟨Z2083,(R (R Z7347 u16 16) u80 80),Z2083,Z2083⟩,(R u90 Z2982 90),(R Z4612 u124 124)⟩,⟨⟨(R u90 Z1342 90),Z6340,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u45 Z2301 45),(R Z7522 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3324,(R (R (R Z4821 u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u69 69),(R (R Z4861 u8 8) u72 72),(R (R (R u65 Z34 65) u66 66) u69 69),(R (R (R u65 Z34 65) u66 66) u69 69)⟩,⟨Z1407,Z6436,Z1407,Z1407⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7604 u64 64) u94 94),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3464⟩,⟨⟨(R u43 Z531 43),Z5196,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u63 Z1585 63),(R (R Z6748 u16 16) u80 80),(R u63 Z1585 63),(R u63 Z1585 63)⟩,Z2636,Z3771⟩,⟨⟨Z971,(R Z5537 u87 87),Z971,Z971⟩,⟨Z1875,(R (R (R Z7179 u16 16) u80 80) u94 94),Z1875,Z1875⟩,Z2850,(R Z4064 u86 86)⟩,⟨⟨Z1155,Z6110,Z1155,Z1155⟩,⟨(R Z2204 u110 110),(R (R Z7383 u16 16) u80 80),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z3078 u64 64),(R (R Z4746 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4889 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1434 u26 26),(R Z6492 u64 64),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u49 Z2505 49),(R (R Z7659 u64 64) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3555⟩,⟨⟨(R Z612 u80 80),Z5264,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6788,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,Z2673,Z3854⟩,⟨⟨Z998,(R (R Z5581 u87 87) u124 124),Z998,Z998⟩,⟨(R u102 (R u70 Z1982 70) 102),(R (R Z7312 u16 16) u80 80),(R u102 (R u70 Z1982 70) 102),(R u102 (R u70 Z1982 70) 102)⟩,Z2879,Z4305⟩,⟨⟨Z1205,(R (R Z6248 u16 16) u80 80),Z1205,Z1205⟩,⟨(R u107 Z2234 107),(R Z7414 u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3181 u64 64),(R (R (R Z4784 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R Z193 u66 66) u72 72),(R Z4954 u86 86),(R (R Z193 u66 66) u72 72),(R (R Z193 u66 66) u72 72)⟩,⟨Z1477,(R Z6582 u94 94),Z1477,Z1477⟩,⟨(R u49 Z2523 49),(R Z7794 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3614⟩,⟨⟨(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R Z5370 u124 124),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110),(R (R (R (R u78 Z720 78) u80 80) u94 94) u110 110)⟩,⟨(R (R Z1677 u80 80) u94 94),(R (R Z6855 u64 64) u94 94),(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,(R u113 Z2725 113),Z3883⟩,⟨⟨Z1028,Z5720,Z1028,Z1028⟩,⟨Z2047,(R (R Z7333 u16 16) u80 80),Z2047,Z2047⟩,Z2946,Z4516⟩,⟨⟨(R Z1275 u26 26),(R (R (R Z6292 u16 16) u64 64) u80 80),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2251 43),(R Z7455 u94 94),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3305,(R (R (R Z4804 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨Z455,Z5002,Z455,Z455⟩,⟨Z1534,Z6660,Z1534,Z1534⟩,(R u113 Z2558 113),Z3707⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5445 u86 86),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1815 107),Z7100,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u63 Z2796 63),(R (R Z4010 u8 8) u72 72)⟩,⟨⟨(R (R Z1093 u69 69) u86 86),Z5960,(R (R Z1093 u69 69) u86 86),(R (R Z1093 u69 69) u86 86)⟩,⟨Z2092,(R (R Z7358 u16 16) u80 80),Z2092,Z2092⟩,(R Z2993 u124 124),(R Z4684 u124 124)⟩,⟨⟨(R u90 Z1349 90),Z6364,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2309 45),Z7568,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3339,(R (R Z4838 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R (R Z4865 u8 8) u72 72) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1411,Z6454,Z1411,Z1411⟩,⟨(R (R Z2456 u47 47) u64 64),(R Z7622 u64 64),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3498⟩,⟨⟨(R u107 Z548 107),(R Z5211 u86 86),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1589,(R (R (R Z6770 u16 16) u80 80) u94 94),Z1589,Z1589⟩,Z2646,Z3799⟩,⟨⟨(R Z984 u87 87),(R Z5547 u87 87),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1884,(R (R Z7295 u16 16) u80 80),Z1884,Z1884⟩,(R Z2861 u64 64),Z4104⟩,⟨⟨Z1161,(R Z6134 u94 94),Z1161,Z1161⟩,⟨(R u43 Z2218 43),(R (R Z7393 u16 16) u80 80),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u63 (R u45 Z3117 45) 63),(R (R Z4768 u8 8) u72 72)⟩⟩,⟨⟨⟨Z156,(R (R Z4894 u8 8) u72 72),Z156,Z156⟩,⟨(R u90 Z1442 90),Z6518,(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u113 Z2509 113),(R Z7681 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3561⟩,⟨⟨(R Z616 u80 80),Z5280,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R Z1647 u64 64),Z6801,(R Z1647 u64 64),(R Z1647 u64 64)⟩,(R Z2680 u124 124),Z3861⟩,⟨⟨Z1003,Z5674,Z1003,Z1003⟩,⟨Z1996,(R (R Z7321 u16 16) u80 80),Z1996,Z1996⟩,Z2884,(R (R Z4359 u86 86) u124 124)⟩,⟨⟨Z1214,(R (R Z6262 u16 16) u80 80),Z1214,Z1214⟩,⟨(R u107 Z2239 107),Z7419,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3195,(R (R Z4789 u8 8) u72 72)⟩⟩,⟨⟨⟨Z317,(R (R Z4963 u86 86) u124 124),Z317,Z317⟩,⟨Z1505,(R Z6590 u94 94),Z1505,Z1505⟩,⟨(R u49 Z2527 49),(R Z7845 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3619⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z5387 u124 124),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z7040,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,Z2743,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z1036,Z5734,Z1036,Z1036⟩,⟨Z2055,(R (R Z7338 u16 16) u80 80),Z2055,Z2055⟩,Z2960,Z4536⟩,⟨⟨(R u90 Z1281 90),Z6304,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2272 107),(R (R Z7460 u64 64) u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R (R Z3312 u124 124) u127 127),(R (R (R Z4809 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R Z484 u14 14) u26 26),Z5010,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1573,Z6676,Z1573,Z1573⟩,(R u49 Z2588 49),Z3716⟩,⟨⟨(R Z907 u26 26),(R Z5455 u86 86),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1828 107),Z7105,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2816,(R (R Z4025 u8 8) u72 72)⟩,⟨⟨Z1100,Z5980,Z1100,Z1100⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R (R Z7364 u16 16) u80 80) u94 94),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u63 (R u43 Z3011 43) 63),Z4716⟩,⟨⟨(R (R u90 Z1356 90) u94 94),Z6382,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u109 Z2320 109),Z7573,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3359,(R (R Z4844 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4850 u8 8) u72 72),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1362,(R Z6400 u64 64),Z1362,Z1362⟩,⟨(R u109 Z2325 109),(R Z7596 u64 64),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3432⟩,⟨⟨(R u78 Z498 78),Z5040,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1578,Z6692,Z1578,Z1578⟩,(R u113 Z2612 113),Z3758⟩,⟨⟨Z954,(R Z5526 u87 87),Z954,Z954⟩,⟨Z1843,(R Z7128 u94 94),Z1843,Z1843⟩,(R (R Z2838 u87 87) u127 127),(R (R Z4034 u8 8) u72 72)⟩,⟨⟨Z1110,(R Z5994 u94 94),Z1110,Z1110⟩,⟨Z2176,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z2176,Z2176⟩,(R (R Z3047 u124 124) u127 127),(R (R (R Z4737 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4872 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1421,Z6470,Z1421,Z1421⟩,⟨(R Z2482 u110 110),(R Z7651 u64 64),(R Z2482 u110 110),(R Z2482 u110 110)⟩,Z3521⟩,⟨⟨(R u107 Z558 107),(R Z5226 u87 87),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1601,(R (R Z6776 u16 16) u80 80),Z1601,Z1601⟩,Z2652,Z3826⟩,⟨⟨Z990,(R (R Z5569 u87 87) u124 124),Z990,Z990⟩,⟨Z1889,(R (R Z7303 u16 16) u80 80),Z1889,Z1889⟩,Z2870,Z4116⟩,⟨⟨Z1168,(R Z6198 u94 94),Z1168,Z1168⟩,⟨(R u107 Z2226 107),Z7398,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3141 109),(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨Z176,(R (R (R Z4901 u8 8) u72 72) u124 124),Z176,Z176⟩,⟨(R u90 Z1453 90),Z6552,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨(R u113 Z2514 113),(R (R Z7740 u64 64) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3589⟩,⟨⟨(R u45 Z634 45),(R Z5331 u87 87),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1658,(R Z6820 u94 94),Z1658,Z1658⟩,(R u49 Z2694 49),Z3873⟩,⟨⟨Z1016,(R Z5705 u124 124),Z1016,Z1016⟩,⟨(R Z2021 u47 47),(R (R Z7326 u16 16) u80 80),(R Z2021 u47 47),(R Z2021 u47 47)⟩,Z2892,(R Z4400 u87 87)⟩,⟨⟨(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R Z6272 u16 16) u80 80),(R (R (R Z1248 u72 72) u86 86) u87 87),(R (R (R Z1248 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2244 43),Z7428,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R Z3210 u94 94) u110 110),(R (R Z4795 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u87 87),(R Z4970 u87 87),(R (R (R Z349 u69 69) u72 72) u87 87),(R (R (R Z349 u69 69) u72 72) u87 87)⟩,⟨(R Z1514 u94 94),Z6618,(R Z1514 u94 94),(R Z1514 u94 94)⟩,(R u113 Z2551 113),Z3639⟩,⟨⟨(R Z775 u80 80),Z5410,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1755,(R (R Z7056 u16 16) u80 80),Z1755,Z1755⟩,Z2771,(R (R (R Z3992 u8 8) u72 72) u86 86)⟩,⟨⟨Z1044,Z5802,Z1044,Z1044⟩,⟨(R u102 Z2077 102),(R (R Z7343 u16 16) u80 80),(R u102 Z2077 102),(R u102 Z2077 102)⟩,(R Z2972 u26 26),(R Z4580 u124 124)⟩,⟨⟨(R u90 Z1336 90),Z6332,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 Z2298 45),(R Z7492 u94 94),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3317,(R (R (R Z4816 u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4856 u8 8) u72 72) u124 124),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1385,Z6420,Z1385,Z1385⟩,⟨(R u45 Z2330 45),(R Z7601 u94 94),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3460⟩,⟨⟨(R u43 Z519 43),Z5052,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u63 Z1582 63),Z6702,(R u63 Z1582 63),(R u63 Z1582 63)⟩,(R u113 Z2617 113),Z3763⟩,⟨⟨Z960,(R Z5533 u87 87),Z960,Z960⟩,⟨Z1853,(R Z7142 u94 94),Z1853,Z1853⟩,Z2843,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z1151,Z6022,Z1151,Z1151⟩,⟨Z2201,(R (R (R Z7376 u16 16) u64 64) u80 80),Z2201,Z2201⟩,(R Z3075 u64 64),(R (R Z4742 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4885 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1431,Z6482,Z1431,Z1431⟩,⟨(R Z2486 u80 80),(R Z7656 u94 94),(R Z2486 u80 80),(R Z2486 u80 80)⟩,Z3540⟩,⟨⟨(R Z588 u16 16),Z5249,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1621 u127 127),Z6781,(R Z1621 u127 127),(R Z1621 u127 127)⟩,Z2661,Z3843⟩,⟨⟨Z995,(R (R Z5574 u87 87) u124 124),Z995,Z995⟩,⟨(R u102 (R u70 Z1976 70) 102),(R (R Z7307 u16 16) u80 80),(R u102 (R u70 Z1976 70) 102),(R u102 (R u70 Z1976 70) 102)⟩,Z2875,Z4248⟩,⟨⟨Z1201,(R (R Z6242 u16 16) u80 80),Z1201,Z1201⟩,⟨(R u107 Z2230 107),Z7407,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3158,(R (R Z4780 u8 8) u72 72)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u72 72),Z4942,(R (R Z189 u66 66) u72 72),(R (R Z189 u66 66) u72 72)⟩,⟨Z1467,(R Z6574 u94 94),Z1467,Z1467⟩,⟨(R u113 Z2518 113),(R Z7777 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3601⟩,⟨⟨(R u109 Z660 109),(R Z5360 u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1673 u94 94),(R Z6849 u94 94),(R Z1673 u94 94),(R Z1673 u94 94)⟩,(R u113 Z2713 113),Z3880⟩,⟨⟨Z1021,Z5715,Z1021,Z1021⟩,⟨Z2043,(R (R Z7330 u16 16) u80 80),Z2043,Z2043⟩,(R u113 Z2928 113),Z4492⟩,⟨⟨(R (R Z1252 u72 72) u87 87),(R (R Z6282 u16 16) u80 80),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u43 Z2248 43),(R Z7444 u94 94),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R (R Z4801 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4993,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1521,Z6638,Z1521,Z1521⟩,(R u113 Z2555 113),Z3683⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5419 u86 86) u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u102 Z1774 102),Z7077,(R u102 Z1774 102),(R u102 Z1774 102)⟩,(R Z2782 u86 86),(R (R Z4005 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1089 u69 69) u86 86) u87 87),(R Z5814 u124 124),(R (R (R Z1089 u69 69) u86 86) u87 87),(R (R (R Z1089 u69 69) u86 86) u87 87)⟩,⟨(R u102 Z2086 102),(R (R (R Z7352 u16 16) u64 64) u80 80),(R u102 Z2086 102),(R u102 Z2086 102)⟩,Z2989,Z4616⟩,⟨⟨(R u90 Z1343 90),(R Z6348 u64 64),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u45 Z2306 45),Z7527,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3325,(R (R (R Z4822 u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4862 u8 8) u72 72),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1408,Z6440,Z1408,Z1408⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7608,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3465⟩,⟨⟨(R u107 Z542 107),Z5197,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1586,(R (R Z6764 u16 16) u80 80),Z1586,Z1586⟩,Z2639,Z3774⟩,⟨⟨Z972,(R Z5538 u87 87),Z972,Z972⟩,⟨Z1878,(R (R Z7184 u16 16) u80 80),Z1878,Z1878⟩,Z2852,(R Z4068 u87 87)⟩,⟨⟨Z1158,Z6112,Z1158,Z1158⟩,⟨(R Z2206 u110 110),(R (R Z7388 u16 16) u80 80),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z3105,(R (R Z4747 u8 8) u72 72)⟩⟩,⟨⟨⟨Z139,(R (R Z4890 u8 8) u72 72),Z139,Z139⟩,⟨(R Z1435 u26 26),(R Z6498 u94 94),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u113 Z2506 113),Z7663,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3557⟩,⟨⟨(R Z613 u80 80),Z5268,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1625,Z6789,Z1625,Z1625⟩,(R Z2675 u124 124),Z3858⟩,⟨⟨Z999,(R (R Z5584 u87 87) u124 124),Z999,Z999⟩,⟨(R u102 (R u70 Z1985 70) 102),(R (R Z7316 u16 16) u80 80),(R u102 (R u70 Z1985 70) 102),(R u102 (R u70 Z1985 70) 102)⟩,Z2880,Z4306⟩,⟨⟨Z1206,(R (R Z6256 u16 16) u80 80),Z1206,Z1206⟩,⟨(R u107 Z2236 107),Z7415,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R Z3182 u64 64),(R (R (R Z4785 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4955 u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1489,(R Z6584 u94 94),Z1489,Z1489⟩,⟨(R u49 Z2524 49),(R (R Z7795 u64 64) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3615⟩,⟨⟨Z724,Z5371,Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6874,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2726 113),Z3884⟩,⟨⟨Z1029,Z5721,Z1029,Z1029⟩,⟨Z2048,(R (R (R Z7334 u16 16) u80 80) u94 94),Z2048,Z2048⟩,Z2947,Z4520⟩,⟨⟨(R Z1276 u26 26),Z6296,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2252 43),(R Z7456 u94 94),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3306,(R (R (R Z4806 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨Z459,Z5003,Z459,Z459⟩,⟨(R (R Z1540 u14 14) u26 26),Z6662,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,(R u49 Z2576 49),Z3708⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5447 u86 86),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1818 107),Z7101,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u63 Z2802 63),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z1096,(R (R Z5966 u16 16) u80 80),Z1096,Z1096⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7361 u16 16) u64 64) u80 80),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2999,Z4688⟩,⟨⟨(R u90 Z1353 90),(R Z6366 u94 94),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u45 Z2310 45),(R Z7569 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3351,(R (R Z4839 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨Z88,(R (R Z4866 u8 8) u72 72),Z88,Z88⟩,⟨Z1413,(R Z6458 u94 94),Z1413,Z1413⟩,⟨(R (R Z2457 u16 16) u47 47),Z7624,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3500⟩,⟨⟨(R u107 Z551 107),(R (R Z5219 u86 86) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u63 Z1590 63),(R (R Z6771 u16 16) u80 80),(R u63 Z1590 63),(R u63 Z1590 63)⟩,Z2647,Z3800⟩,⟨⟨(R Z985 u87 87),(R Z5553 u87 87),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1885,(R (R (R Z7298 u16 16) u80 80) u94 94),Z1885,Z1885⟩,(R Z2862 u64 64),Z4108⟩,⟨⟨Z1162,Z6152,Z1162,Z1162⟩,⟨(R u43 Z2222 43),(R (R (R Z7394 u16 16) u64 64) u80 80),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u63 (R u45 Z3119 45) 63),(R (R (R Z4769 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨Z161,(R (R (R Z4895 u8 8) u72 72) u124 124),Z161,Z161⟩,⟨Z1445,(R Z6534 u94 94),Z1445,Z1445⟩,⟨(R u113 Z2510 113),(R Z7684 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3572⟩,⟨⟨(R Z617 u80 80),Z5281,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6802,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,Z2681,Z3863⟩,⟨⟨Z1004,Z5675,Z1004,Z1004⟩,⟨Z2006,(R (R Z7322 u16 16) u80 80),Z2006,Z2006⟩,Z2886,(R (R Z4360 u86 86) u124 124)⟩,⟨⟨Z1216,(R (R Z6264 u16 16) u80 80),Z1216,Z1216⟩,⟨(R u107 Z2240 107),(R Z7422 u64 64),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3205 u110 110),(R (R Z4790 u8 8) u72 72)⟩⟩,⟨⟨⟨Z320,(R Z4964 u86 86),Z320,Z320⟩,⟨Z1506,(R Z6592 u94 94),Z1506,Z1506⟩,⟨(R u49 Z2528 49),(R Z7851 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3620⟩,⟨⟨Z764,Z5388,Z764,Z764⟩,⟨(R u113 (R u65 Z1723 65) 113),Z7041,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2749,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z1038,Z5743,Z1038,Z1038⟩,⟨Z2057,(R (R Z7339 u16 16) u80 80),Z2057,Z2057⟩,Z2963,Z4540⟩,⟨⟨(R u90 Z1283 90),Z6312,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2273 107),Z7464,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R (R Z3313 u124 124) u127 127),(R (R (R (R Z4810 u8 8) u72 72) u86 86) u124 124)⟩⟩,⟨⟨⟨(R (R Z485 u14 14) u26 26),(R Z5018 u124 124),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨Z1574,Z6678,Z1574,Z1574⟩,(R u113 Z2602 113),Z3719⟩,⟨⟨(R u90 Z924 90),(R (R Z5461 u86 86) u124 124),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u107 Z1830 107),(R Z7109 u94 94),(R u107 Z1830 107),(R u107 Z1830 107)⟩,Z2819,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z1102,Z5982,Z1102,Z1102⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R (R Z7365 u16 16) u80 80) u94 94),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u63 (R u43 Z3016 43) 63),(R Z4724 u124 124)⟩,⟨⟨(R (R u90 Z1358 90) u94 94),Z6384,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u109 Z2321 109),Z7574,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3388,(R (R Z4845 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4853 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1365,Z6404,Z1365,Z1365⟩,⟨(R u109 Z2326 109),(R Z7597 u94 94),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3434⟩,⟨⟨(R u90 Z501 90),Z5042,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u63 Z1579 63),Z6694,(R u63 Z1579 63),(R u63 Z1579 63)⟩,(R u113 Z2613 113),Z3759⟩,⟨⟨Z957,(R (R Z5529 u87 87) u124 124),Z957,Z957⟩,⟨Z1847,(R Z7138 u94 94),Z1847,Z1847⟩,(R (R Z2839 u87 87) u127 127),(R (R Z4036 u8 8) u72 72)⟩,⟨⟨Z1113,(R Z5996 u94 94),Z1113,Z1113⟩,⟨Z2177,(R (R Z7370 u16 16) u80 80),Z2177,Z2177⟩,Z3067,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z4873 u8 8) u72 72) u124 124),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1422,Z6476,Z1422,Z1422⟩,⟨(R (R Z2483 u80 80) u110 110),(R Z7652 u94 94),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩,Z3524⟩,⟨⟨Z559,(R Z5228 u87 87),Z559,Z559⟩,⟨Z1604,(R (R (R Z6778 u16 16) u64 64) u80 80),Z1604,Z1604⟩,Z2653,Z3829⟩,⟨⟨Z991,(R Z5570 u87 87),Z991,Z991⟩,⟨(R u109 (R u102 Z1918 102) 109),(R (R Z7304 u16 16) u80 80),(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,Z2871,Z4190⟩,⟨⟨Z1172,Z6218,Z1172,Z1172⟩,⟨(R u107 Z2227 107),Z7399,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u109 Z3150 109),(R (R Z4775 u8 8) u72 72)⟩⟩,⟨⟨⟨Z177,(R Z4922 u86 86),Z177,Z177⟩,⟨Z1456,Z6554,Z1456,Z1456⟩,⟨(R u113 Z2515 113),(R Z7765 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3591⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R Z5338 u87 87),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1660,Z6824,Z1660,Z1660⟩,Z2705,Z3874⟩,⟨⟨Z1018,Z5711,Z1018,Z1018⟩,⟨(R Z2022 u47 47),(R (R Z7327 u16 16) u80 80),(R Z2022 u47 47),(R Z2022 u47 47)⟩,(R u49 Z2902 49),(R Z4404 u87 87)⟩,⟨⟨(R (R Z1249 u86 86) u87 87),(R (R Z6274 u16 16) u80 80),(R (R Z1249 u86 86) u87 87),(R (R Z1249 u86 86) u87 87)⟩,⟨(R u43 Z2245 43),Z7429,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R u63 (R Z3232 u47 47) 63) u64 64),(R (R (R Z4796 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u87 87),(R Z4973 u87 87),(R (R (R Z350 u69 69) u72 72) u87 87),(R (R (R Z350 u69 69) u72 72) u87 87)⟩,⟨(R Z1515 u94 94),Z6620,(R Z1515 u94 94),(R Z1515 u94 94)⟩,(R u113 Z2552 113),Z3641⟩,⟨⟨Z776,(R Z5412 u124 124),Z776,Z776⟩,⟨(R Z1756 u38 38),(R (R Z7063 u16 16) u80 80),(R Z1756 u38 38),(R Z1756 u38 38)⟩,(R u102 Z2772 102),(R (R (R Z3994 u8 8) u72 72) u87 87)⟩,⟨⟨Z1052,Z5803,Z1052,Z1052⟩,⟨(R u102 Z2078 102),(R (R (R Z7344 u16 16) u80 80) u94 94),(R u102 Z2078 102),(R u102 Z2078 102)⟩,Z2978,Z4584⟩,⟨⟨(R u90 Z1337 90),Z6334,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z2299 45),(R Z7503 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3322,(R (R (R Z4817 u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4857 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1391,Z6428,Z1391,Z1391⟩,⟨(R u45 Z2332 45),(R Z7602 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3462⟩,⟨⟨(R u43 Z522 43),(R Z5054 u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1583,(R Z6705 u64 64),Z1583,Z1583⟩,Z2626,Z3764⟩,⟨⟨Z962,(R Z5535 u87 87),Z962,Z962⟩,⟨Z1856,(R Z7143 u94 94),Z1856,Z1856⟩,Z2844,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z1152,(R Z6028 u64 64),Z1152,Z1152⟩,⟨(R Z2202 u110 110),(R (R Z7377 u16 16) u80 80),(R Z2202 u110 110),(R Z2202 u110 110)⟩,Z3076,(R (R Z4744 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z4886 u8 8) u72 72) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1432,Z6486,Z1432,Z1432⟩,⟨(R u49 Z2490 49),(R Z7657 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3545⟩,⟨⟨Z589,Z5258,Z589,Z589⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z6784 u94 94),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,Z2664,Z3847⟩,⟨⟨Z996,(R Z5575 u87 87),Z996,Z996⟩,⟨(R u102 (R u70 Z1979 70) 102),(R (R Z7308 u16 16) u80 80),(R u102 (R u70 Z1979 70) 102),(R u102 (R u70 Z1979 70) 102)⟩,Z2876,Z4274⟩,⟨⟨Z1202,(R (R Z6244 u16 16) u80 80),Z1202,Z1202⟩,⟨(R u107 Z2232 107),Z7411,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3176,(R (R (R Z4781 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u72 72),(R Z4949 u124 124),(R (R Z190 u66 66) u72 72),(R (R Z190 u66 66) u72 72)⟩,⟨Z1468,(R Z6578 u94 94),Z1468,Z1468⟩,⟨(R u113 Z2519 113),(R Z7788 u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3604⟩,⟨⟨(R u109 Z663 109),Z5361,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z6850 u94 94),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,(R u113 Z2714 113),Z3881⟩,⟨⟨Z1026,Z5718,Z1026,Z1026⟩,⟨Z2044,(R (R (R Z7331 u16 16) u64 64) u80 80),Z2044,Z2044⟩,(R u113 Z2937 113),Z4496⟩,⟨⟨(R (R Z1253 u72 72) u86 86),(R (R Z6284 u16 16) u80 80),(R (R Z1253 u72 72) u86 86),(R (R Z1253 u72 72) u86 86)⟩,⟨(R u43 Z2249 43),Z7449,(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u63 (R Z3237 u47 47) 63),(R (R (R Z4802 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z440 65),(R Z4999 u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1523,Z6646,Z1523,Z1523⟩,(R u113 Z2556 113),Z3684⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5420 u86 86) u87 87),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1781 u66 66),Z7079,(R Z1781 u66 66),(R Z1781 u66 66)⟩,Z2787,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R (R Z1090 u86 86) u87 87),Z5839,(R (R Z1090 u86 86) u87 87),(R (R Z1090 u86 86) u87 87)⟩,⟨(R u102 Z2087 102),(R (R (R Z7353 u16 16) u80 80) u94 94),(R u102 Z2087 102),(R u102 Z2087 102)⟩,(R u90 Z2990 90),Z4676⟩,⟨⟨(R u90 Z1347 90),Z6354,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2307 45),(R Z7545 u64 64),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3326,(R (R (R (R Z4823 u8 8) u72 72) u87 87) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z4863 u8 8) u72 72),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1409,(R Z6448 u64 64),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7611 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3467⟩,⟨⟨(R u107 Z545 107),(R (R Z5208 u86 86) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u63 Z1587 63),(R (R Z6766 u16 16) u80 80),(R u63 Z1587 63),(R u63 Z1587 63)⟩,Z2642,Z3793⟩,⟨⟨Z982,(R Z5542 u87 87),Z982,Z982⟩,⟨Z1879,(R Z7289 u64 64),Z1879,Z1879⟩,Z2856,Z4080⟩,⟨⟨Z1159,Z6120,Z1159,Z1159⟩,⟨(R u43 Z2213 43),(R (R Z7389 u16 16) u80 80),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u63 (R u45 Z3108 45) 63),(R (R (R Z4748 u8 8) u72 72) u124 124)⟩⟩,⟨⟨⟨Z141,(R (R (R Z4891 u8 8) u72 72) u124 124),Z141,Z141⟩,⟨(R u90 Z1440 90),Z6506,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u113 Z2507 113),(R Z7672 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3559⟩,⟨⟨(R Z614 u80 80),Z5273,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨Z1626,Z6794,Z1626,Z1626⟩,(R Z2676 u124 124),Z3859⟩,⟨⟨Z1001,Z5653,Z1001,Z1001⟩,⟨(R u102 (R u70 Z1988 70) 102),(R (R Z7317 u16 16) u80 80),(R u102 (R u70 Z1988 70) 102),(R u102 (R u70 Z1988 70) 102)⟩,Z2881,Z4307⟩,⟨⟨Z1210,(R (R (R Z6258 u16 16) u80 80) u94 94),Z1210,Z1210⟩,⟨(R u107 Z2237 107),Z7417,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3185,(R (R Z4787 u8 8) u72 72)⟩⟩,⟨⟨⟨Z300,(R Z4957 u86 86),Z300,Z300⟩,⟨Z1490,(R Z6586 u94 94),Z1490,Z1490⟩,⟨(R u49 Z2525 49),(R Z7829 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3616⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z5373,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6880 u64 64),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2731,Z3885⟩,⟨⟨Z1030,(R Z5722 u124 124),Z1030,Z1030⟩,⟨Z2049,(R (R Z7336 u16 16) u80 80),Z2049,Z2049⟩,Z2949,Z4532⟩,⟨⟨(R Z1278 u26 26),Z6300,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u107 Z2269 107),(R Z7457 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3310,(R (R (R Z4807 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R (R Z480 u14 14) u26 26),Z5006,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z6670 u64 64),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,(R u49 Z2578 49),Z3713⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z5451 u86 86) u124 124),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1819 107),Z7102,(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u63 Z2805 63),(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z1097,Z5972,Z1097,Z1097⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z7362 u16 16) u80 80) u94 94),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u63 (R u43 Z3005 43) 63),Z4704⟩,⟨⟨(R (R u90 Z1354 90) u94 94),Z6372,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u45 Z2311 45),Z7570,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3352,(R (R Z4840 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z4869 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1418,(R Z6460 u94 94),Z1418,Z1418⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z7626 u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,Z3501⟩,⟨⟨(R u107 Z554 107),(R Z5223 u87 87),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u63 Z1591 63),(R (R Z6773 u16 16) u80 80),(R u63 Z1591 63),(R u63 Z1591 63)⟩,Z2648,Z3803⟩,⟨⟨Z986,(R Z5555 u87 87),Z986,Z986⟩,⟨Z1886,(R (R Z7299 u16 16) u80 80),Z1886,Z1886⟩,(R Z2865 u64 64),(R Z4112 u124 124)⟩,⟨⟨Z1163,Z6154,Z1163,Z1163⟩,⟨(R u43 Z2223 43),(R (R Z7395 u16 16) u80 80),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u63 (R u45 Z3121 45) 63),(R (R (R Z4770 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4896 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1447,(R Z6536 u94 94),Z1447,Z1447⟩,⟨(R u113 Z2511 113),(R Z7687 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩,⟨⟨Z618,(R Z5282 u124 124),Z618,Z618⟩,⟨(R (R Z1649 u16 16) u64 64),Z6811,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,(R u49 Z2682 49),Z3864⟩,⟨⟨Z1005,(R Z5677 u124 124),Z1005,Z1005⟩,⟨(R Z2017 u47 47),(R (R (R Z7323 u16 16) u80 80) u94 94),(R Z2017 u47 47),(R Z2017 u47 47)⟩,Z2887,(R Z4380 u87 87)⟩,⟨⟨Z1219,(R (R Z6265 u16 16) u80 80),Z1219,Z1219⟩,⟨(R u107 Z2241 107),Z7424,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3207 u94 94) u110 110),(R (R Z4792 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z323 u8 8),(R Z4967 u87 87),(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1507,(R Z6594 u94 94),Z1507,Z1507⟩,⟨(R u49 Z2530 49),(R Z7852 u64 64),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3632⟩,⟨⟨(R Z772 u80 80),Z5404,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1731,(R Z7044 u94 94),Z1731,Z1731⟩,(R Z2757 u38 38),(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z1039,(R Z5750 u124 124),Z1039,Z1039⟩,⟨Z2066,(R (R Z7340 u16 16) u80 80),Z2066,Z2066⟩,(R Z2968 u26 26),Z4548⟩,⟨⟨(R u90 Z1284 90),(R Z6314 u94 94),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2275 107),Z7480,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3314 u127 127),(R (R (R Z4811 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u78 Z486 78),Z5023,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1575,Z6682,Z1575,Z1575⟩,(R u113 Z2603 113),Z3722⟩,⟨⟨(R (R Z932 u66 66) u86 86),(R Z5504 u86 86),(R (R Z932 u66 66) u86 86),(R (R Z932 u66 66) u86 86)⟩,⟨Z1837,Z7111,Z1837,Z1837⟩,(R Z2834 u127 127),(R (R Z4027 u8 8) u72 72)⟩,⟨⟨Z1104,Z5986,Z1104,Z1104⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R (R Z7366 u16 16) u80 80) u94 94),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u63 (R u43 Z3018 43) 63),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R (R u90 Z1359 90) u94 94),Z6386,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u109 Z2322 109),(R Z7577 u64 64),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3412,(R (R (R Z4846 u8 8) u72 72) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4854 u8 8) u72 72),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1383,Z6412,Z1383,Z1383⟩,⟨(R u109 Z2327 109),(R Z7599 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3437⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z5045,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1580,(R Z6698 u64 64),Z1580,Z1580⟩,(R u113 Z2614 113),Z3760⟩,⟨⟨Z958,(R Z5530 u87 87),Z958,Z958⟩,⟨Z1849,(R Z7139 u94 94),Z1849,Z1849⟩,Z2840,(R (R (R Z4038 u8 8) u72 72) u124 124)⟩,⟨⟨(R Z1118 u6 6),Z6012,(R Z1118 u6 6),(R Z1118 u6 6)⟩,⟨Z2178,(R (R Z7372 u16 16) u80 80),Z2178,Z2178⟩,(R Z3073 u64 64),(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4874 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1423,Z6478,Z1423,Z1423⟩,⟨(R (R Z2484 u80 80) u110 110),(R Z7654 u94 94),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩,Z3527⟩,⟨⟨Z565,Z5247,Z565,Z565⟩,⟨Z1610,Z6779,Z1610,Z1610⟩,Z2654,Z3830⟩,⟨⟨Z992,(R Z5572 u87 87),Z992,Z992⟩,⟨(R u109 (R u102 Z1924 102) 109),(R (R Z7305 u16 16) u80 80),(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,Z2873,(R Z4196 u86 86)⟩,⟨⟨Z1173,(R (R Z6234 u16 16) u80 80),Z1173,Z1173⟩,⟨(R u107 Z2228 107),(R Z7402 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3151 109),(R (R Z4778 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z4928,Z187,Z187⟩,⟨(R Z1464 u124 124),Z6558,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R u113 Z2516 113),(R Z7772 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3598⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5352,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1669,(R Z6839 u94 94),Z1669,Z1669⟩,(R u113 Z2708 113),Z3875⟩,⟨⟨Z1019,Z5713,Z1019,Z1019⟩,⟨Z2032,(R (R Z7328 u16 16) u80 80),Z2032,Z2032⟩,(R u49 Z2911 49),(R Z4408 u87 87)⟩,⟨⟨(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R Z6278 u16 16) u80 80),(R (R (R Z1250 u72 72) u86 86) u87 87),(R (R (R Z1250 u72 72) u86 86) u87 87)⟩,⟨(R u43 Z2246 43),Z7430,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R (R u63 (R Z3234 u47 47) 63) u64 64),(R (R Z4797 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z414 1),(R Z4977 u87 87),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1516 u94 94),(R Z6626 u64 64),(R Z1516 u94 94),(R Z1516 u94 94)⟩,(R u113 Z2553 113),Z3654⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5413,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u102 Z1768 102),(R (R Z7065 u16 16) u80 80),(R u102 Z1768 102),(R u102 Z1768 102)⟩,(R u102 Z2774 102),(R (R (R Z3996 u8 8) u72 72) u87 87)⟩,⟨⟨Z1065,(R Z5811 u124 124),Z1065,Z1065⟩,⟨Z2080,(R (R Z7345 u16 16) u80 80),Z2080,Z2080⟩,(R u90 Z2979 90),Z4600⟩,⟨⟨(R u90 Z1341 90),Z6336,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u45 Z2300 45),Z7507,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3323,(R (R (R Z4820 u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4859 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1399,Z6432,Z1399,Z1399⟩,⟨(R u45 Z2335 45),(R Z7603 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3463⟩,⟨⟨(R u43 Z525 43),(R Z5194 u87 87),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1584,(R Z6708 u64 64),Z1584,Z1584⟩,Z2628,Z3765⟩,⟨⟨Z970,(R Z5536 u87 87),Z970,Z970⟩,⟨Z1862,(R (R Z7175 u16 16) u80 80),Z1862,Z1862⟩,Z2846,Z4056⟩,⟨⟨Z1154,(R (R Z6108 u16 16) u80 80),Z1154,Z1154⟩,⟨(R Z2203 u110 110),(R (R (R Z7382 u16 16) u64 64) u80 80),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z3077 u64 64),(R (R Z4745 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4887 u8 8) u72 72),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1433,(R Z6490 u64 64),Z1433,Z1433⟩,⟨(R u49 Z2496 49),(R Z7658 u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3553⟩,⟨⟨(R Z590 u16 16),Z5259,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6786,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,Z2670,Z3848⟩,⟨⟨Z997,(R Z5577 u87 87),Z997,Z997⟩,⟨(R u102 Z1981 102),(R (R (R Z7311 u16 16) u80 80) u94 94),(R u102 Z1981 102),(R u102 Z1981 102)⟩,Z2877,(R Z4302 u124 124)⟩,⟨⟨Z1203,(R (R Z6246 u16 16) u80 80),Z1203,Z1203⟩,⟨(R u107 Z2233 107),Z7413,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3179 u64 64),(R (R Z4782 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4950,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨Z1471,(R Z6580 u94 94),Z1471,Z1471⟩,⟨(R u113 Z2521 113),(R (R Z7793 u64 64) u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z5364,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨(R (R Z1675 u80 80) u94 94),(R Z6851 u94 94),(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,(R u113 Z2720 113),Z3882⟩,⟨⟨Z1027,Z5719,Z1027,Z1027⟩,⟨Z2046,(R (R Z7332 u16 16) u80 80),Z2046,Z2046⟩,Z2942,Z4508⟩,⟨⟨Z1254,(R (R (R Z6290 u16 16) u64 64) u80 80),Z1254,Z1254⟩,⟨(R u43 Z2250 43),(R Z7453 u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3304,(R (R (R Z4803 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R u65 Z449 65),Z5000,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1528,Z6658,Z1528,Z1528⟩,(R u113 Z2557 113),Z3690⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5443 u86 86),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u43 Z1789 43),(R Z7098 u94 94),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u63 Z2795 63),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨(R (R (R Z1091 u69 69) u86 86) u87 87),(R Z5869 u124 124),(R (R (R Z1091 u69 69) u86 86) u87 87),(R (R (R Z1091 u69 69) u86 86) u87 87)⟩,⟨(R u102 Z2089 102),(R (R Z7354 u16 16) u80 80),(R u102 Z2089 102),(R u102 Z2089 102)⟩,(R u90 Z2991 90),Z4680⟩,⟨⟨(R u90 Z1348 90),Z6356,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2308 45),(R Z7556 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3328,(R (R (R Z4824 u8 8) u72 72) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R (R Z4864 u8 8) u72 72),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1410,Z6450,Z1410,Z1410⟩,⟨Z2435,(R Z7617 u64 64),Z2435,Z2435⟩,Z3496⟩,⟨⟨(R u107 Z547 107),(R Z5210 u86 86),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u63 Z1588 63),(R (R Z6767 u16 16) u80 80),(R u63 Z1588 63),(R u63 Z1588 63)⟩,Z2645,Z3794⟩,⟨⟨(R Z983 u87 87),(R Z5544 u87 87),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1880,(R (R Z7294 u16 16) u80 80),Z1880,Z1880⟩,Z2859,Z4100⟩,⟨⟨Z1160,Z6132,Z1160,Z1160⟩,⟨(R u43 Z2214 43),(R (R (R Z7391 u16 16) u64 64) u80 80),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u45 Z3115 45),(R (R Z4749 u8 8) u72 72)⟩⟩,⟨⟨⟨Z150,(R (R Z4892 u8 8) u72 72),Z150,Z150⟩,⟨(R u90 Z1441 90),Z6514,(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u113 Z2508 113),(R Z7677 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3560⟩,⟨⟨Z615,Z5279,Z615,Z615⟩,⟨Z1636,(R Z6797 u94 94),Z1636,Z1636⟩,(R Z2679 u124 124),Z3860⟩,⟨⟨Z1002,(R Z5669 u124 124),Z1002,Z1002⟩,⟨(R (R u102 Z1990 102) u110 110),(R (R Z7320 u16 16) u80 80),(R (R u102 Z1990 102) u110 110),(R (R u102 Z1990 102) u110 110)⟩,Z2882,(R (R Z4357 u86 86) u124 124)⟩,⟨⟨Z1212,(R (R (R Z6260 u16 16) u80 80) u94 94),Z1212,Z1212⟩,⟨(R u107 Z2238 107),Z7418,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3186,(R (R Z4788 u8 8) u72 72)⟩⟩,⟨⟨⟨Z314,(R Z4961 u86 86),Z314,Z314⟩,⟨Z1503,(R Z6588 u94 94),Z1503,Z1503⟩,⟨(R u49 Z2526 49),(R Z7841 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z5379 u124 124),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6883 u64 64),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2734,Z3886⟩,⟨⟨Z1031,Z5733,Z1031,Z1031⟩,⟨Z2054,(R (R Z7337 u16 16) u80 80),Z2054,Z2054⟩,Z2958,Z4533⟩,⟨⟨(R Z1279 u26 26),Z6302,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u107 Z2270 107),(R Z7459 u94 94),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R (R Z3311 u124 124) u127 127),(R (R (R Z4808 u8 8) u72 72) u86 86)⟩⟩,⟨⟨⟨(R Z483 u26 26),Z5007,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1572,Z6674,Z1572,Z1572⟩,(R u49 Z2579 49),Z3715⟩,⟨⟨Z883,(R Z5452 u86 86),Z883,Z883⟩,⟨(R u107 Z1827 107),Z7104,(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u63 Z2807 63),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z1099,Z5974,Z1099,Z1099⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R (R Z7363 u16 16) u80 80) u94 94),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u43 Z3009 43),(R Z4712 u124 124)⟩,⟨⟨(R (R u90 Z1355 90) u94 94),Z6374,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R (R u45 Z2312 45) u47 47),Z7572,(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,Z3357,(R (R Z4843 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R (R Z4870 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1419,Z6462,Z1419,Z1419⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z7629 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,Z3503⟩,⟨⟨(R u107 Z556 107),(R Z5224 u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u63 Z1592 63),(R (R Z6774 u16 16) u80 80),(R u63 Z1592 63),(R u63 Z1592 63)⟩,Z2649,Z3817⟩,⟨⟨(R Z988 u87 87),(R (R Z5556 u87 87) u124 124),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1887,(R (R Z7301 u16 16) u80 80),Z1887,Z1887⟩,Z2867,Z4113⟩,⟨⟨Z1164,Z6160,Z1164,Z1164⟩,⟨(R u43 Z2224 43),(R (R (R Z7396 u16 16) u64 64) u80 80),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3137 109),(R (R Z4772 u8 8) u72 72)⟩⟩,⟨⟨⟨Z165,(R (R (R Z4898 u8 8) u72 72) u124 124),Z165,Z165⟩,⟨(R u90 Z1450 90),Z6542,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u113 Z2512 113),(R Z7737 u94 94),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3578⟩,⟨⟨(R u45 Z631 45),(R Z5328 u87 87),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6813,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,(R u49 Z2687 49),Z3866⟩,⟨⟨Z1008,Z5678,Z1008,Z1008⟩,⟨(R Z2018 u47 47),(R (R Z7324 u16 16) u80 80),(R Z2018 u47 47),(R Z2018 u47 47)⟩,Z2889,(R Z4384 u87 87)⟩,⟨⟨(R Z1224 u8 8),(R (R Z6266 u16 16) u80 80),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2242,(R Z7425 u94 94),Z2242,Z2242⟩,(R (R Z3208 u94 94) u110 110),(R (R Z4793 u8 8) u72 72)⟩⟩,⟨⟨⟨Z344,(R Z4968 u87 87),Z344,Z344⟩,⟨Z1509,(R (R Z6598 u64 64) u94 94),Z1509,Z1509⟩,(R u49 Z2532 49),Z3633⟩,⟨⟨(R Z773 u80 80),(R Z5405 u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1751,(R (R Z7054 u16 16) u80 80),Z1751,Z1751⟩,(R u102 Z2763 102),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z1040,Z5770,Z1040,Z1040⟩,⟨(R (R Z2072 u8 8) u38 38),(R (R Z7341 u16 16) u80 80),(R (R Z2072 u8 8) u38 38),(R (R Z2072 u8 8) u38 38)⟩,(R Z2970 u26 26),Z4568⟩,⟨⟨Z1306,(R Z6316 u94 94),Z1306,Z1306⟩,⟨(R u107 Z2277 107),(R Z7485 u64 64),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3315 u124 124) u127 127),(R (R (R Z4814 u8 8) u72 72) u87 87)⟩⟩,⟨⟨⟨(R u90 (R u78 Z491 78) 90),(R Z5026 u124 124),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u63 Z1576 63),(R Z6688 u64 64),(R u63 Z1576 63),(R u63 Z1576 63)⟩,(R u113 Z2604 113),Z3733⟩,⟨⟨Z936,(R Z5521 u87 87),Z936,Z936⟩,⟨Z1840,Z7115,Z1840,Z1840⟩,(R (R Z2835 u87 87) u127 127),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z1106,Z5990,Z1106,Z1106⟩,⟨Z2155,(R (R (R Z7367 u16 16) u80 80) u94 94),Z2155,Z2155⟩,(R u107 Z3041 107),(R (R Z4735 u8 8) u72 72)⟩,⟨⟨Z1360,Z6392,Z1360,Z1360⟩,⟨(R u109 Z2323 109),(R Z7588 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3417,(R (R Z4847 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19972 ok19972)
