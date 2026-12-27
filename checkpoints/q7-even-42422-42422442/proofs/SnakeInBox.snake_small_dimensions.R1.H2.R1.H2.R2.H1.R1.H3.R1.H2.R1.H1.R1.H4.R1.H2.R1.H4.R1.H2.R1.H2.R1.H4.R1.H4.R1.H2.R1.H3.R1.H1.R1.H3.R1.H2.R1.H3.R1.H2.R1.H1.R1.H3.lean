import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s30860 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 954870333990141982) (lf 57349) (lf 57349)) (node (lf 1400875) (lf 1080977167783411740) (lf 1400875) (lf 1400875)) (node (lf 123709085573265) (lf 7822347338732888768584) (lf 123709085573265) (lf 123709085573265)) (lf 16846332147)) (node (node (lf 13490266249) (lf 1144021520621748288) (lf 13490266249) (lf 13490266249)) (node (lf 16443154597) (lf 9371846796239801221150) (lf 16443154597) (lf 16443154597)) (node (lf 1728715) (lf 14966636582) (lf 1728715) (lf 1728715)) (lf 17114816703)) (node (node (lf 44531361898505) (lf 9371702673355143708688) (lf 44531361898505) (lf 44531361898505)) (node (lf 125908377247941) (lf 864785690750566444) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047258181) (lf 936852085981970444) (lf 7047258181) (lf 7047258181)) (lf 3424565)) (node (node (lf 123705863954577) (lf 774711497837576220) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912724082885) (lf 9372026952319524274228) (lf 114912724082885) (lf 114912724082885)) (node (lf 110016382146554406048989228) (lf 936852087995236394) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (lf 3187075))) (node (node (node (lf 1597587) (lf 94568939208748) (lf 1597587) (lf 1597587)) (node (lf 130304812884139) (lf 7084306415907579953182) (lf 130304812884139) (lf 130304812884139)) (node (lf 8855446076609906933904) (lf 9372026965513663807564) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 16443547861)) (node (node (lf 1155085) (lf 1135023665269669972) (lf 1155085) (lf 1155085)) (node (lf 139101174472885) (lf 8855446048566051340318) (lf 139101174472885) (lf 139101174472885)) (node (lf 8389369885) (lf 15973736558) (lf 8389369885) (lf 8389369885)) (lf 16980385985)) (node (node (lf 936836693155233932) (lf 918813493921529872) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1646665) (lf 9371810775139363586092) (lf 1646665) (lf 1646665)) (node (lf 9003074085041038983332) (lf 91270202982438) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3342661)) (node (node (lf 88255274378863047984037892) (lf 918828887084204060) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8707854109071898132676) (lf 1135019264605519930) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 9298240007368016167116) (lf 127557308317776) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 89619861569552))) (node (node (node (lf 1351813) (lf 105564055535674) (lf 1351813) (lf 1351813)) (node (lf 12819161231) (lf 8855211861385427648542) (lf 12819161231) (lf 12819161231)) (node (lf 729171) (lf 9372081028500401651824) (lf 729171) (lf 729171)) (lf 17114833147)) (node (node (lf 112711552868493) (lf 1144052856904466556) (lf 112711552868493) (lf 112711552868493)) (node (lf 17114341567) (lf 810740295796162600) (lf 17114341567) (lf 17114341567)) (node (lf 1843297) (lf 76974940848136) (lf 1843297) (lf 1843297)) (lf 3162383)) (node (node (lf 1310856) (lf 7822320286348798918672) (lf 1310856) (lf 1310856)) (node (lf 128107132035269) (lf 8855392013067104190508) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257865) (lf 114361827065936) (lf 15638257865) (lf 15638257865)) (lf 3375445)) (node (node (lf 1324080283297005574) (lf 1144013269854748700) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 8191291231262545068174) (lf 7527172407557188288576) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 936853188714823742) (lf 16175194319) (lf 16175194319)) (lf 1144021517400522768))) (node (node (node (lf 9740061023700435124228) (lf 900827140743299136) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1089970077883973778) (lf 1008893184392511518) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 6510288969) (lf 14161510560) (lf 6510288969) (lf 6510288969)) (lf 139105067245757)) (node (node (lf 9731956871) (lf 6346391609265000529936) (lf 9731956871) (lf 9731956871)) (node (lf 565315) (lf 9371810772940340330536) (lf 565315) (lf 565315)) (node (lf 1876163) (lf 1044909887320424456) (lf 1876163) (lf 1876163)) (lf 3178789)) (node (node (lf 10551960982613777399830) (lf 9371954874934276915216) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 13758980235) (lf 1144013269854797876) (lf 13758980235) (lf 13758980235)) (node (lf 16846266603) (lf 127554355527716) (lf 16846266603) (lf 16846266603)) (lf 3228003)) (node (node (lf 57728185999399) (lf 1135012667535654940) (lf 57728185999399) (lf 57728185999399)) (node (lf 62127843418185) (lf 9298086860234290741312) (lf 62127843418185) (lf 62127843418185)) (lf 13577312605488510992464) (lf 131952334995484)))) (node (node (node (node (lf 1106053) (lf 1080971123556745246) (lf 1106053) (lf 1106053)) (node (lf 15772000427) (lf 1080980466318344220) (lf 15772000427) (lf 15772000427)) (node (lf 114912724066449) (lf 9371900862525073948744) (lf 114912724066449) (lf 114912724066449)) (lf 2007157)) (node (node (lf 5033271307) (lf 927853686511222860) (lf 5033271307) (lf 5033271307)) (node (lf 1556658) (lf 8855355976573503766558) (lf 1556658) (lf 1556658)) (node (lf 1663131) (lf 1826872) (lf 1663131) (lf 1663131)) (lf 17114833089)) (node (node (lf 1225023080250834952) (lf 7822194185559232315408) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 8412634141899923931268) (lf 954857684640153644) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564517) (lf 10738581518) (lf 7852564517) (lf 7852564517)) (lf 3440955)) (node (node (lf 303139) (lf 900812289282998300) (lf 303139) (lf 303139)) (node (lf 112713566560397) (lf 927847081589604410) (lf 112713566560397) (lf 112713566560397)) (node (lf 139104127639725) (lf 1540152) (lf 139104127639725) (lf 139104127639725)) (lf 3416479))) (node (node (node (lf 2483101701) (lf 900814494413422636) (lf 2483101701) (lf 2483101701)) (node (lf 130304812884109) (lf 8264898036627138740254) (lf 130304812884109) (lf 130304812884109)) (node (lf 1728707) (lf 9298113889528636407886) (lf 1728707) (lf 1728707)) (lf 139104664461493)) (node (node (lf 42333143965709) (lf 1080987068958376032) (lf 42333143965709) (lf 42333143965709)) (node (lf 138551351550124) (lf 9372026940224896368670) (lf 138551351550124) (lf 138551351550124)) (node (lf 14832804045) (lf 1098994319501459506) (lf 14832804045) (lf 14832804045)) (lf 1144052859925168320)) (node (node (lf 1466515) (lf 1080943082922786832) (lf 1466515) (lf 1466515)) (node (lf 57729796874249) (lf 9298059827641410191404) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040927463) (lf 103365502828586) (lf 16040927463) (lf 16040927463)) (lf 3457353)) (node (node (lf 95119098552453) (lf 1080958476085461020) (lf 95119098552453) (lf 95119098552453)) (node (lf 8707854107422429315212) (lf 1135020364117164090) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 9298226494919463764140) (lf 130857453863016) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 89619861815312))) (node (node (node (lf 2617319431) (lf 113262784528442) (lf 2617319431) (lf 2617319431)) (node (lf 104465014505614) (lf 7084360459103108497438) (lf 104465014505614) (lf 104465014505614)) (node (lf 680007) (lf 14966423564) (lf 680007) (lf 680007)) (lf 17114816747)) (node (node (lf 918828891648401546) (lf 810727101253779472) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 17114325151) (lf 954855485616898088) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348688) (lf 90169080578056) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3522833)) (node (node (lf 3959676955) (lf 7822338300747308433424) (lf 3959676955) (lf 3959676955)) (node (lf 1044949476249747652) (lf 9298167914032467279916) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638241449) (lf 936856485370658884) (lf 15638241449) (lf 15638241449)) (lf 3490133)) (node (node (lf 1384615) (lf 113254932627484) (lf 1384615) (lf 1384615)) (node (lf 1712209) (lf 8855337980866691924032) (lf 1712209) (lf 1712209)) (node (lf 140203773452495) (lf 1062963873886077008) (lf 140203773452495) (lf 140203773452495)) (lf 107213926793244))) (node (node (node (lf 9740205152083120300036) (lf 927848738507571264) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 64324987412517) (lf 7379562407478526738462) (lf 64324987412517) (lf 64324987412517)) (node (lf 1007691) (lf 134155385176180) (lf 1007691) (lf 1007691)) (lf 16980484285)) (node (node (lf 13892722831) (lf 7379409277394614468624) (lf 13892722831) (lf 13892722831)) (node (lf 1663171) (lf 8265069178910537269288) (lf 1663171) (lf 1663171)) (node (lf 1892547) (lf 78074720927756) (lf 1892547) (lf 1892547)) (lf 3162407)) (node (node (lf 88521357615247) (lf 774706000279355420) (lf 88521357615247) (lf 88521357615247)) (node (lf 44535388921869) (lf 9298023803242437673012) (lf 44535388921869) (lf 44535388921869)) (node (lf 16040943819) (lf 1044925280483213348) (lf 16040943819) (lf 16040943819)) (lf 3309929)) (node (node (lf 57727112224777) (lf 1008916274136809500) (lf 57727112224777) (lf 57727112224777)) (node (lf 62127843418129) (lf 9298113881832055013440) (lf 62127843418129) (lf 62127843418129)) (lf 132507192107241) (lf 139648916504604)))) (node (node (node (node (lf 1597573) (lf 1144021518340046878) (lf 1597573) (lf 1597573)) (node (lf 59926403964965) (lf 1135030259721961500) (lf 59926403964965) (lf 59926403964965)) (node (lf 132506252353737) (lf 9372081006510169096264) (lf 132506252353737) (lf 132506252353737)) (lf 16980549875)) (node (node (lf 10403029131) (lf 954876383787122766) (lf 10403029131) (lf 10403029131)) (node (lf 35737953542185) (lf 8265069173412979130398) (lf 35737953542185) (lf 35737953542185)) (node (lf 6510321741) (lf 14161576004) (lf 6510321741) (lf 6510321741)) (lf 17114734817)) (node (node (lf 114908697059465) (lf 810727101656629264) (lf 114908697059465) (lf 114908697059465)) (node (lf 5302198343) (lf 1144008871808286764) (lf 5302198343) (lf 5302198343)) (node (lf 15638241477) (lf 8781587005880947834894) (lf 15638241477) (lf 15638241477)) (lf 3408193)) (node (node (lf 1351843) (lf 1008898681950502940) (lf 1351843) (lf 1351843)) (node (lf 114912724033677) (lf 1135012667535654970) (lf 114912724033677) (lf 114912724033677)) (node (lf 132507057823917) (lf 16375513144) (lf 132507057823917) (lf 132507057823917)) (lf 3539325))) (node (node (node (lf 4630814725) (lf 1135001675037114412) (lf 4630814725) (lf 4630814725)) (node (lf 1062952877763674252) (lf 6641602572536254922782) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 102762974726248130400632900) (lf 9298167936022699835476) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 2007273)) (node (node (lf 81000833945388945089052676) (lf 1144037463741677664) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35738356244511) (lf 7084324435803647606824) (lf 35738356244511) (lf 35738356244511)) (node (lf 794719) (lf 134154579509304) (lf 794719) (lf 794719)) (lf 3293443)) (node (node (lf 14295670931) (lf 7527136352371890192400) (lf 14295670931) (lf 14295670931)) (node (lf 99135754527527676485877768) (lf 8855355984270085161004) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 15503777959) (lf 13959954512) (lf 15503777959) (lf 15503777959)) (lf 3391821)) (node (node (lf 125906229502117) (lf 864790088797028380) (lf 125906229502117) (lf 125906229502117)) (node (lf 100949364644900102929465414) (lf 1135023662652096570) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856929871) (lf 1071960077353467954) (lf 62129856929871) (lf 62129856929871)) (lf 878307490117713936))) (node (node (node (lf 13355786375) (lf 131952334995514) (lf 13355786375) (lf 13355786375)) (node (lf 130854635749518) (lf 8855247890182446678046) (lf 130854635749518) (lf 130854635749518)) (node (lf 974919) (lf 1004392886386851854) (lf 974919) (lf 974919)) (lf 1711436586065756268)) (node (node (lf 17043571204107) (lf 918813493921284112) (lf 17043571204107) (lf 17043571204107)) (node (lf 175926223028280) (lf 1144006672785031208) (lf 175926223028280) (lf 175926223028280)) (node (lf 1013431976714698912) (lf 846767998537875464) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3473693)) (node (node (lf 156132597514252) (lf 9371864802941729341456) (lf 156132597514252) (lf 156132597514252)) (node (lf 1044949476249731208) (lf 9372080991117006307372) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 132506789159081) (lf 1062977066146562152) (lf 132506789159081) (lf 132506789159081)) (lf 3318163)) (node (node (lf 1368199) (lf 138546787074076) (lf 1368199) (lf 1368199)) (node (lf 44535523155985) (lf 7822338327135587500096) (lf 44535523155985) (lf 44535523155985)) (lf 9372026984762366017742) (lf 107215269134364))) (node (node (node (lf 11342520455) (lf 1008913531800387648) (lf 11342520455) (lf 11342520455)) (node (lf 1387172460461703204) (lf 8265006123018195828766) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 1827037) (lf 1004400584444756004) (lf 1827037) (lf 1827037)) (lf 9335178535360133824700)) (node (node (lf 10671480967) (lf 8855148803294062952464) (lf 10671480967) (lf 10671480967)) (node (lf 46734412128261) (lf 9298167911833444024360) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925283) (lf 1062937482385784844) (lf 1925283) (lf 1925283)) (lf 3195179)) (node (node (lf 999887088878043278) (lf 900806791724777500) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 59928820162573) (lf 9371864822732938641460) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 1098981674178215972) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3375473)) (node (node (lf 128104447402121) (lf 927853678659469340) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192721) (lf 9371954901322555981888) (lf 62128917192721) (lf 62128917192721)) (lf 132507192074449) (lf 878300893987373086)))) (node (node (node (node (lf 1204363) (lf 107213658472488) (lf 1204363) (lf 1204363)) (node (lf 103915460059301) (lf 1144052852273938460) (lf 103915460059301) (lf 103915460059301)) (node (lf 8855446076609906966728) (lf 9371900864724097204300) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 139104664576181)) (node (node (lf 11476787339) (lf 1008922875703066708) (lf 11476787339) (lf 11476787339)) (node (lf 11585104751532957843482) (lf 8265096195010743402526) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369941) (lf 14966980688) (lf 8389369941) (lf 8389369941)) (lf 2072801)) (node (node (lf 114909770817677) (lf 9297969740255699828752) (lf 114909770817677) (lf 114909770817677)) (node (lf 15503843527) (lf 7822284272944942678060) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 103365100175396) (lf 15906676901) (lf 15906676901)) (lf 3547567)) (node (node (lf 1351717) (lf 810742494416699420) (lf 1351717) (lf 1351717)) (node (lf 130306960629957) (lf 1144024264971190330) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 15570796648) (lf 139104127590605) (lf 139104127590605)) (lf 3441023))) (node (node (node (lf 13221568645) (lf 107214463778868) (lf 13221568645) (lf 13221568645)) (node (lf 16040419495) (lf 7527046288075924013086) (lf 16040419495) (lf 16040419495)) (node (lf 134705007206597) (lf 9372081013107238862932) (lf 134705007206597) (lf 134705007206597)) (lf 8389615723)) (node (node (lf 112709673787531) (lf 1144046257687216240) (lf 112709673787531) (lf 112709673787531)) (node (lf 1581247) (lf 8264916056523206393896) (lf 1581247) (lf 1581247)) (node (lf 1843423) (lf 116012436914256) (lf 1843423) (lf 1843423)) (lf 3326217)) (node (node (lf 116560313335940) (lf 8855301925681393827856) (lf 116560313335940) (lf 116560313335940)) (node (lf 110514274869385) (lf 8855364991469339918380) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807456308923179341512744) (lf 12617777208) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3408207)) (node (node (lf 8412526040113757855906) (lf 954862082686615580) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 100949364644899552838074382) (lf 1144037459110920250) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16175194347) (lf 127555966140472) (lf 16175194347) (lf 16175194347)) (lf 1008913528579162128))) (node (node (node (lf 1122313) (lf 139646432919587) (lf 1122313) (lf 1122313)) (node (lf 12148170899) (lf 900806791725006878) (lf 12148170899) (lf 12148170899)) (node (lf 1827015) (lf 1728672) (lf 1827015) (lf 1827015)) (lf 1711436585663037532)) (node (node (lf 9961593089371192508422) (lf 1080943082922541072) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12953575613) (lf 7822284270745919422504) (lf 12953575613) (lf 12953575613)) (node (lf 106994141370981130044981282) (lf 107761266884616) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3408159)) (node (node (lf 1279072873654468620) (lf 9298113855443775946768) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 5302214667) (lf 954862082686664756) (lf 5302214667) (lf 5302214667)) (node (lf 7315742763) (lf 97867541135396) (lf 7315742763) (lf 7315742763)) (lf 3473761)) (node (node (lf 31338833174565) (lf 927847081589604380) (lf 31338833174565) (lf 31338833174565)) (node (lf 62128917192783) (lf 9371864829330008408128) (lf 62128917192783) (lf 62128917192783)) (lf 62129856913489) (lf 116559171977244))) (node (node (node (lf 13490004101) (lf 1135014321366990912) (lf 13490004101) (lf 13490004101)) (node (lf 12148170917) (lf 7600959365160463040542) (lf 12148170917) (lf 12148170917)) (node (lf 1810587) (lf 1071979317867429924) (lf 1810587) (lf 1810587)) (lf 14093884496544365527102)) (node (node (lf 7600770206283894702214) (lf 756683906128085008) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 125907840344261) (lf 7084360466799689891884) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 114358605185036) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3457325)) (node (node (lf 10805829777) (lf 1008893184392282140) (lf 10805829777) (lf 10805829777)) (node (lf 100344827885064449117683724) (lf 9371900851529957670964) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 68727060930637) (lf 127554489745446) (lf 68727060930637) (lf 68727060930637)) (lf 3482023)) (node (node (lf 1044928033423917192) (lf 1135019264605519900) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 114912858316945) (lf 7822338331533634011208) (lf 114912858316945) (lf 114912858316945)) (lf 16175177937) (lf 878307491057238046))))) (node (node (node (node (node (lf 155653) (lf 1008895937332641822) (lf 155653) (lf 155653)) (node (lf 10994736881380184383522) (lf 1135020364117164060) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 132505178595473) (lf 8265069196502723313736) (lf 132505178595473) (lf 132505178595473)) (lf 16443662515)) (node (node (lf 7379454313395251101828) (lf 918844288233209928) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1098981675319574692) (lf 7600977379558972555294) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056403) (lf 14966669354) (lf 2056403) (lf 2056403)) (lf 1148555359906676926)) (node (node (lf 44531361882121) (lf 774698304637599760) (lf 44531361882121) (lf 44531361882121)) (node (lf 117111747289221) (lf 900814488306401324) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 1062952875548573708) (lf 7852630117) (lf 7852630117)) (lf 3178809)) (node (node (lf 12953329809) (lf 810740295393411100) (lf 12953329809) (lf 12953329809)) (node (lf 130306155323595) (lf 9372080995515052818484) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873101) (lf 11945836594) (lf 132507057873101) (lf 132507057873101)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 107213926907948) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 7527028273677414498334) (lf 130303739125901) (lf 130303739125901)) (node (lf 8855446076609772716176) (lf 9372081008709192351820) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 16443547829)) (node (node (lf 15944059559947) (lf 1135023667417153620) (lf 15944059559947) (lf 15944059559947)) (node (lf 139100905971885) (lf 9298167906335885885470) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305045) (lf 16376389748) (lf 15101305045) (lf 15101305045)) (lf 1974497)) (node (node (lf 936836693155233928) (lf 927820693310488592) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 57729796874309) (lf 7527172396562072010796) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449944167) (lf 936839992696242214) (lf 7449944167) (lf 7449944167)) (lf 3375433)) (node (node (lf 88255274414891845003001860) (lf 927836086473162780) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8117504253868195217548) (lf 1144026463994478650) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9298240007368016167084) (lf 129756331606096) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 774708755769425936))) (node (node (node (lf 1613957) (lf 107215269134394) (lf 1613957) (lf 1613957)) (node (lf 16040583335) (lf 9297933719155262193694) (lf 16040583335) (lf 16040583335)) (node (lf 729159) (lf 14966587475) (lf 729159) (lf 729159)) (lf 16980599027)) (node (node (lf 112711552835717) (lf 711647907975233552) (lf 112711552835717) (lf 112711552835717)) (node (lf 1564831) (lf 7084360464600666636328) (lf 1564831) (lf 1564831)) (node (lf 12986944728738600517712) (lf 78074452492296) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3375377)) (node (node (lf 1269787) (lf 8265042144118633463824) (lf 1269787) (lf 1269787)) (node (lf 114912455598217) (lf 9298113870836938735660) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638257833) (lf 127555966599272) (lf 15638257833) (lf 15638257833)) (lf 3391829)) (node (node (lf 1324114368224616482) (lf 105557411708956) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 8781650092566125297806) (lf 7600959383852160712768) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 936856487249707076) (lf 140203773485263) (lf 140203773485263)) (lf 92369915805724))) (node (node (node (lf 79791760605864921497911300) (lf 918839888039215168) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1482805) (lf 1080950779504181278) (lf 1482805) (lf 1482805)) (node (lf 761931) (lf 14966816928) (lf 761931) (lf 761931)) (lf 16980549869)) (node (node (lf 113809185431687) (lf 6641539514444890226704) (lf 113809185431687) (lf 113809185431687)) (node (lf 614467) (lf 9371846801737359360040) (lf 614467) (lf 614467)) (node (lf 1876131) (lf 882808890184990728) (lf 1876131) (lf 1876131)) (lf 3227941)) (node (node (lf 10551960982613777399822) (lf 9372026932528314974224) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13893197963) (lf 7527136372163099492404) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 134151425392676) (lf 15906726091) (lf 15906726091)) (lf 3309923)) (node (node (lf 57727112241161) (lf 1144019866924613660) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388905489) (lf 9371873836529263165504) (lf 44535388905489) (lf 44535388905489)) (lf 1657386792662171728) (lf 138549404860444)))) (node (node (node (node (lf 1138821) (lf 1134996726899245086) (lf 1138821) (lf 1138821)) (node (lf 1053936882281627786) (lf 1135023662652096540) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 132506252353741) (lf 8855446071655795523656) (lf 132506252353741) (lf 132506252353741)) (lf 68727329415253)) (node (node (lf 2885804043) (lf 954875282128011340) (lf 2885804043) (lf 2885804043)) (node (lf 1458342) (lf 9298077834343338311710) (lf 1458342) (lf 1458342)) (node (lf 2056347) (lf 1728700) (lf 2056347) (lf 2056347)) (lf 2089201)) (node (node (lf 79724190736521) (lf 8855211853688846254096) (lf 79724190736521) (lf 79724190736521)) (node (lf 8412670170696942895236) (lf 1008900880973905964) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 6778560549) (lf 12617629710) (lf 6778560549) (lf 6778560549)) (lf 3506491)) (node (node (lf 319523) (lf 918826688060915740) (lf 319523) (lf 319523)) (node (lf 130305886871693) (lf 954868679756480570) (lf 130305886871693) (lf 130305886871693)) (node (lf 130307900154029) (lf 12751192120) (lf 130307900154029) (lf 130307900154029)) (lf 3441021))) (node (node (node (lf 4630585349) (lf 900827139401121836) (lf 4630585349) (lf 4630585349)) (node (lf 846771849111306380) (lf 8855193846986918133790) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1990867) (lf 9371900865823608832078) (lf 1990867) (lf 1990867)) (lf 9298262528114529304756)) (node (node (lf 42334217707533) (lf 1135030262339436640) (lf 42334217707533) (lf 42334217707533)) (node (lf 138551150149804) (lf 9372080983420424912926) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980353237) (lf 1099000916571226162) (lf 16980353237) (lf 16980353237)) (lf 3162371)) (node (node (lf 12013756563) (lf 1134986279256539152) (lf 12013756563) (lf 12013756563)) (node (lf 99135754527527676485877828) (lf 9371846803936382615596) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257863) (lf 1310776) (lf 15638257863) (lf 15638257863)) (lf 3244363)) (node (node (lf 125905692598437) (lf 1135001672419213340) (lf 125905692598437) (lf 125905692598437)) (node (lf 8707854109071898083468) (lf 1144027563506122810) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9298240007367613317292) (lf 130857722298476) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 79169333968912))) (node (node (node (lf 2617368583) (lf 116559171977274) (lf 2617368583) (lf 2617368583)) (node (lf 130854635782310) (lf 7527082316872943042590) (lf 130854635782310) (lf 130854635782310)) (node (lf 974931) (lf 116011094343692) (lf 974931) (lf 974931)) (lf 1144052860663513322)) (node (node (lf 918828891447050372) (lf 79168729743376) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1581121) (lf 1008898681950650408) (lf 1581121) (lf 1581121)) (node (lf 1585320401457315920) (lf 846766899026231304) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375389)) (node (node (lf 10671579283) (lf 8265060158517142978576) (lf 10671579283) (lf 10671579283)) (node (lf 936859236700815496) (lf 9371954890327439704108) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 128108474212521) (lf 1062957274937262148) (lf 128108474212521) (lf 128108474212521)) (lf 3359067)) (node (node (lf 11342766215) (lf 116553870163996) (lf 11342766215) (lf 11342766215)) (node (lf 44535523156041) (lf 9298059838636526469184) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718439) (lf 1099008064067895404) (lf 17114718439) (lf 17114718439)) (lf 10939219996))) (node (node (node (lf 9731907719) (lf 954868685058244672) (lf 9731907719) (lf 9731907719)) (node (lf 64325255864357) (lf 7527136360068471586846) (lf 64325255864357) (lf 64325255864357)) (node (lf 614427) (lf 14161313828) (lf 614427) (lf 614427)) (lf 16980353213)) (node (node (lf 10671480971) (lf 7526983229984559317008) (lf 10671480971) (lf 10671480971)) (node (lf 1613893) (lf 9371873823335123632168) (lf 1613893) (lf 1613893)) (node (lf 1892515) (lf 8781289767206029213708) (lf 1892515) (lf 1892515)) (lf 3211559)) (node (node (lf 105014166282395) (lf 810734797835190300) (lf 105014166282395) (lf 105014166282395)) (node (lf 59928551710733) (lf 9371810779537410097204) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 1044938478649671716) (lf 16040943787) (lf 16040943787)) (lf 3342697)) (node (node (lf 57728185999369) (lf 1080973869248479260) (lf 57728185999369) (lf 57728185999369)) (node (lf 62128917192777) (lf 9371900858127027437632) (lf 62128917192777) (lf 62128917192777)) (lf 16175194349) (lf 139646432993308)))) (node (node (node (node (lf 1138823) (lf 774711505823563816) (lf 1138823) (lf 1138823)) (node (lf 59926403964941) (lf 1144037459110920220) (lf 59926403964941) (lf 59926403964941)) (node (lf 123709085524113) (lf 8265096220299510841420) (lf 123709085524113) (lf 123709085524113)) (lf 16443662549)) (node (node (lf 11476770955) (lf 1008919579315667022) (lf 11476770955) (lf 11476770955)) (node (lf 171527639564328) (lf 8855364983772758523934) (lf 171527639564328) (lf 171527639564328)) (node (lf 8389402717) (lf 14966882372) (lf 8389402717) (lf 8389402717)) (lf 17114734785)) (node (node (lf 114909770817679) (lf 7084360451406527102992) (lf 114909770817679) (lf 114909770817679)) (node (lf 13893181639) (lf 7379562415175108132908) (lf 13893181639) (lf 13893181639)) (node (lf 15638241445) (lf 747687708834709540) (lf 15638241445) (lf 15638241445)) (lf 3473729)) (node (node (lf 1368227) (lf 1080956277062172700) (lf 1368227) (lf 1368227)) (node (lf 130306960662733) (lf 1144019866924613690) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091597) (lf 12752224318) (lf 139104396091597) (lf 139104396091597)) (lf 3359103))) (node (node (node (lf 9463472261) (lf 1144008874291871788) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877763625100) (lf 774706001218994206) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12544200349672429731908) (lf 9371954912317672259668) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1999080)) (node (node (lf 81000834017446539126980612) (lf 1135039058432458864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823350956091) (lf 7379472340983537303592) (lf 69823350956091) (lf 69823350956091)) (node (lf 778319) (lf 134155384815672) (lf 778319) (lf 778319)) (lf 3350935)) (node (node (lf 1482885) (lf 7600923328666862616592) (lf 1482885) (lf 1482885)) (node (lf 99135754527527676485861384) (lf 9298077842039919706156) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1071984270166769830) (lf 15570567272) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3457357)) (node (node (lf 125905692565637) (lf 900818886352863260) (lf 125905692565637) (lf 125905692565637)) (node (lf 100948774286038799349235726) (lf 1144030862041055290) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 69826572574823) (lf 1098981675117740082) (lf 69826572574823) (lf 69826572574823)) (lf 954852740864573456))) (node (node (node (lf 13355835527) (lf 131954482479162) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 9297969747952281223198) (lf 1466419) (lf 1466419)) (node (lf 581655) (lf 14966439950) (lf 581655) (lf 581655)) (lf 1711436586065756252)) (node (node (lf 17043571204103) (lf 927820693310242832) (lf 17043571204103) (lf 17043571204103)) (node (lf 21475369022) (lf 7379562412976084877352) (lf 21475369022) (lf 21475369022)) (node (lf 843877) (lf 8560036922513145774088) (lf 843877) (lf 843877)) (lf 3490077)) (node (node (lf 1279072873654468620) (lf 7822347307946563190800) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1663051) (lf 864790088797077556) (lf 1663051) (lf 1663051)) (node (lf 15638012073) (lf 91270471270436) (lf 15638012073) (lf 15638012073)) (lf 3375457)) (node (node (lf 1892519) (lf 139646432919580) (lf 1892519) (lf 1892519)) (node (lf 53331750412361) (lf 8265060184905422045248) (lf 53331750412361) (lf 53331750412361)) (lf 1974385) (lf 109962102112284))) (node (node (node (lf 13490004103) (lf 1080969474624847936) (lf 13490004103) (lf 13490004103)) (node (lf 103915996995749) (lf 8855301933377975222302) (lf 103915996995749) (lf 103915996995749)) (node (lf 1810643) (lf 116009483042852) (lf 1810643) (lf 1810643)) (lf 2089087)) (node (node (lf 113810124955783) (lf 9297870661063897497616) (lf 113810124955783) (lf 113810124955783)) (node (lf 97926681079912863791333380) (lf 9371954888128416448552) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1990851) (lf 846766899294666764) (lf 1990851) (lf 1990851)) (lf 3244331)) (node (node (lf 999903581619609754) (lf 918821190502694940) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 59928551661581) (lf 9298086853637220974644) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 11140530214) (lf 1941613) (lf 1941613)) (lf 3408241)) (node (node (lf 128104447385737) (lf 954875276826345500) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858317001) (lf 9298239982621621616704) (lf 114912858317001) (lf 114912858317001)) (lf 16175194321) (lf 89620801339422)))) (node (node (node (node (lf 1335435) (lf 864783498371137576) (lf 1335435) (lf 1335435)) (node (lf 95119232770189) (lf 6346436652957855711262) (lf 95119232770189) (lf 95119232770189)) (node (lf 8265082710607389065360) (lf 8855446073854818779212) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16980549861)) (node (node (lf 11476885643) (lf 1008922877850550356) (lf 11476885643) (lf 11476885643)) (node (lf 11585104749883086422042) (lf 8855392005370522796062) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820701) (lf 15570985064) (lf 6241820701) (lf 6241820701)) (lf 2072769)) (node (node (lf 114909770817673) (lf 9371756716550672252944) (lf 114909770817673) (lf 114909770817673)) (node (lf 13893165191) (lf 8265006130714777223212) (lf 13893165191) (lf 13893165191)) (node (lf 16443547845) (lf 936838893184614436) (lf 16443547845) (lf 16443547845)) (lf 3178821)) (node (node (lf 29140078370853) (lf 94561892663324) (lf 29140078370853) (lf 29140078370853)) (node (lf 121509793800333) (lf 954875276826345530) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104127590573) (lf 15839232108) (lf 139104127590573) (lf 139104127590573)) (lf 3473791))) (node (node (node (lf 1155205) (lf 1008905283517022260) (lf 1155205) (lf 1155205)) (node (lf 12819193999) (lf 7600833264370896437278) (lf 12819193999) (lf 12819193999)) (node (lf 16443482325) (lf 9298240000213807661152) (lf 16443482325) (lf 16443482325)) (lf 8389615675)) (node (node (lf 112711552835723) (lf 1144046255204073539) (lf 112711552835723) (lf 112711552835723)) (node (lf 12953575583) (lf 8855211866882985787432) (lf 12953575583) (lf 12953575583)) (node (lf 1827023) (lf 1099000917779185732) (lf 1827023) (lf 1827023)) (lf 3178765)) (node (node (lf 2080563219) (lf 9298023783451228373008) (lf 2080563219) (lf 2080563219)) (node (lf 128107132035271) (lf 9298086849239174463532) (lf 128107132035271) (lf 128107132035271)) (node (lf 13282128667113555558440) (lf 127554087092280) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 3457359)) (node (node (lf 8412490009117514285188) (lf 1008905279020367900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 131405532717255) (lf 1135039055815114810) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 129754989428792) (lf 16175194343) (lf 16175194343)) (lf 1134996725959720976))) (node (node (node (lf 40134925950983) (lf 139648916504634) (lf 40134925950983) (lf 40134925950983)) (node (lf 16308936883) (lf 918821190502924318) (lf 16308936883) (lf 16308936883)) (node (lf 14899888326) (lf 1826976) (lf 14899888326) (lf 14899888326)) (lf 16980599029)) (node (node (lf 87420906365067) (lf 1134986279256293392) (lf 87420906365067) (lf 87420906365067)) (node (lf 12953575585) (lf 8265006128515753967656) (lf 12953575585) (lf 12953575585)) (node (lf 1892581) (lf 114358336749576) (lf 1892581) (lf 1892581)) (lf 3473695)) (node (node (lf 156136825397260) (lf 9371900831738748370960) (lf 156136825397260) (lf 156136825397260)) (node (lf 99740291179273090748661770) (lf 1008905279020417076) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449960523) (lf 11006312484) (lf 7449960523) (lf 7449960523)) (lf 3490145)) (node (node (lf 22542605918217) (lf 954868679756480540) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750412305) (lf 7822347334334842257472) (lf 53331750412305) (lf 53331750412305)) (lf 62129722695761) (lf 116561319460892))) (node (node (node (lf 11342585993) (lf 1144019866924613667) (lf 11342585993) (lf 11342585993)) (node (lf 16443154611) (lf 7822320294045380313118) (lf 16443154611) (lf 16443154611)) (node (lf 1827019) (lf 1098994318561935396) (lf 1827019) (lf 1827019)) (lf 14093884494345342271550)) (node (node (lf 1187857) (lf 7084306408210998558736) (lf 1187857) (lf 1187857)) (node (lf 112713432342661) (lf 8264952087519248678956) (lf 112713432342661) (lf 112713432342661)) (node (lf 1876069) (lf 129751768203276) (lf 1876069) (lf 1876069)) (lf 3162419)) (node (node (lf 12953329823) (lf 1080950779503951900) (lf 12953329823) (lf 12953329823)) (node (lf 100344827939109294114947084) (lf 8855446060660679245876) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68727060930605) (lf 103365233541158) (lf 68727060930605) (lf 68727060930605)) (lf 3506545)) (node (node (lf 1044928033423917192) (lf 1144026463994478620) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085573321) (lf 8265060189303468556360) (lf 123709085573321) (lf 123709085573321)) (lf 16175145169) (lf 900809546275553310))))) (node (node (node (node (node (lf 90119) (lf 1008913529518686238) (lf 90119) (lf 90119)) (node (lf 10994736873683535806474) (lf 1144027563506122780) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 123709085556937) (lf 8265096218100487585864) (lf 123709085556937) (lf 123709085556937)) (lf 16846315699)) (node (node (lf 1006739467) (lf 927851487487967304) (lf 1006739467) (lf 1006739467)) (node (lf 12819259559) (lf 7822338308443889827870) (lf 12819259559) (lf 12819259559)) (node (lf 1728667) (lf 14966734898) (lf 1728667) (lf 1728667)) (lf 2089213)) (node (node (lf 1225023080250851340) (lf 7084324422609508073488) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 8412670172896167502018) (lf 918828887084318764) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 1098981672567603212) (lf 7315693637) (lf 7315693637)) (lf 3359035)) (node (node (lf 15100813457) (lf 92362869375004) (lf 15100813457) (lf 15100813457)) (node (lf 114912724082829) (lf 900825483422728250) (lf 114912724082829) (lf 114912724082829)) (node (lf 132507057873069) (lf 12617924658) (lf 132507057873069) (lf 132507057873069)) (lf 3375485))) (node (node (node (lf 1089541) (lf 864785697394393132) (lf 1089541) (lf 1089541)) (node (lf 103915460010125) (lf 7600815249972386922526) (lf 103915460010125) (lf 103915460010125)) (node (lf 696403) (lf 8265096221399022469198) (lf 696403) (lf 696403)) (lf 16443416757)) (node (node (lf 15944059559941) (lf 1144030864524427348) (lf 15944059559941) (lf 15944059559941)) (node (lf 105565801316524) (lf 9371954882630858309662) (lf 105565801316524) (lf 105565801316524)) (node (lf 15101305037) (lf 116010422566962) (lf 15101305037) (lf 15101305037)) (lf 1974465)) (node (node (lf 936836693155217544) (lf 954842291477364752) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 44535120437257) (lf 7600959372857044434988) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047274535) (lf 1044926383753330726) (lf 7047274535) (lf 7047274535)) (lf 3408201)) (node (node (lf 88255274414894044026257412) (lf 954857684640038940) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8707800064226900869260) (lf 954876376337989690) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855504637150434525356) (lf 130855843250256) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 878296495001272336))) (node (node (node (lf 13221798021) (lf 109964249595962) (lf 13221798021) (lf 13221798021)) (node (lf 16040386703) (lf 9371720695450234617886) (lf 16040386703) (lf 16040386703)) (node (lf 974937) (lf 14161084424) (lf 974937) (lf 974937)) (lf 16980599019)) (node (node (lf 774698310208405636) (lf 756683904920027152) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 2089151) (lf 864783491727310888) (lf 2089151) (lf 2089151)) (node (lf 12986944728738600517712) (lf 10738532360) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408145)) (node (node (lf 2080612379) (lf 8855337954478412857360) (lf 2080612379) (lf 2080612379)) (node (lf 128106595131529) (lf 9371900847131911159852) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175145189) (lf 129754989854828) (lf 16175145189) (lf 16175145189)) (lf 3424597)) (node (node (lf 10847144904496058220550) (lf 109955995090972) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092566125265038) (lf 7822320312737077985344) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 1044942878306795588) (lf 17114718443) (lf 17114718443)) (lf 107213658325020))) (node (node (node (lf 9740205152082650513412) (lf 918841539252813888) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 31339638579237) (lf 1134993975837933598) (lf 31339638579237) (lf 31339638579237)) (node (lf 1007709) (lf 114359947386960) (lf 1007709) (lf 1007709)) (lf 16980549821)) (node (node (lf 10671497359) (lf 711647909854298128) (lf 10671497359) (lf 10671497359)) (node (lf 1614019) (lf 7822338313941447966760) (lf 1614019) (lf 1614019)) (node (lf 1925351) (lf 936852085713534984) (lf 1925351) (lf 1925351)) (lf 3309861)) (node (node (lf 10551960982613777367054) (lf 9372080975723843518480) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8634004080183119200394) (lf 8265006135112823734324) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 846774597486788644) (lf 15906726059) (lf 15906726059)) (lf 3342691)) (node (node (lf 31338833158153) (lf 927851479636181020) (lf 31338833158153) (lf 31338833158153)) (node (lf 62128917192781) (lf 8265096213702441074752) (lf 62128917192781) (lf 62128917192781)) (lf 1657386792662138960) (lf 138551552344092)))) (node (node (node (node (lf 1204357) (lf 1135014319085289502) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 1144030862041055260) (lf 1417261) (lf 1417261)) (node (lf 123709085556881) (lf 9371954905720602493000) (lf 123709085556881) (lf 123709085556881)) (lf 68727329300565)) (node (node (lf 5033517067) (lf 954875284275494988) (lf 5033517067) (lf 5033517067)) (node (lf 1556646) (lf 9371864810638310735902) (lf 1556646) (lf 1556646)) (node (lf 9224371956932425629850) (lf 1827004) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 2089185)) (node (node (lf 88520417992845) (lf 9297933711458680799248) (lf 88520417992845) (lf 88520417992845)) (node (lf 8412670172895966150788) (lf 1080958476085575724) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906709733) (lf 107761669537806) (lf 15906709733) (lf 15906709733)) (lf 3350935)) (node (node (lf 352291) (lf 927833887449874460) (lf 352291) (lf 352291)) (node (lf 121510062301381) (lf 1008911876090232890) (lf 121510062301381) (lf 121510062301381)) (node (lf 139104396091621) (lf 13959299128) (lf 139104396091621) (lf 139104396091621)) (lf 3473789))) (node (node (node (lf 2483134469) (lf 954857689941966892) (lf 2483134469) (lf 2483134469)) (node (lf 1062952877763674276) (lf 9297915704756752678942) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1728659) (lf 9372081009808703979598) (lf 1728659) (lf 1728659)) (lf 8523800691)) (node (node (lf 42334217805837) (lf 1135030264486920288) (lf 42334217805837) (lf 42334217805837)) (node (lf 1135012671898681516) (lf 6641602578033813061672) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16980353229) (lf 12617146424) (lf 16980353229) (lf 16980353229)) (lf 3227907)) (node (node (lf 1482899) (lf 1143993478645497872) (lf 1482899) (lf 1482899)) (node (lf 99135164195684672269221896) (lf 7822338316140471222316) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638257831) (lf 1540256) (lf 15638257831) (lf 15638257831)) (lf 3293515)) (node (node (lf 125906229469349) (lf 1144008871808172060) (lf 125906229469349) (lf 125906229469349)) (node (lf 1695823) (lf 1008922871206674490) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 103366038847538) (lf 1957999) (lf 1957999)) (lf 107212047859728))) (node (node (node (lf 9597689991) (lf 116561319460922) (lf 9597689991) (lf 9597689991)) (node (lf 130853293572238) (lf 7822230222052832739358) (lf 130853293572238) (lf 130853293572238)) (node (lf 679959) (lf 122608164110348) (lf 679959) (lf 679959)) (lf 2072701)) (node (node (lf 918828891648401540) (lf 864770297587531792) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 175926223028280) (lf 1080956277062320168) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101304993) (lf 8560027915313891016712) (lf 15101304993) (lf 15101304993)) (lf 3391773)) (node (node (lf 10671579275) (lf 8855355968876922372112) (lf 10671579275) (lf 10671579275)) (node (lf 1044945627757707400) (lf 9298239971626505338924) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145161) (lf 1044949473497514064) (lf 16175145161) (lf 16175145161)) (lf 3391835)) (node (node (lf 15503532199) (lf 123151745237020) (lf 15503532199) (lf 15503532199)) (node (lf 53331750412365) (lf 9371846814931498893376) (lf 53331750412365) (lf 53331750412365)) (lf 16040911055) (lf 13086703644))) (node (node (node (lf 92918464454791) (lf 954870336271843392) (lf 92918464454791) (lf 92918464454791)) (node (lf 1387139475112869924) (lf 7600923336363444011038) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 1007643) (lf 14966620196) (lf 1007643) (lf 1007643)) (lf 139104664527037)) (node (node (lf 113810124955787) (lf 7822131135164449013776) (lf 113810124955787) (lf 113810124955787)) (node (lf 46734412161093) (lf 8855392010868080934952) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990891) (lf 10738565132) (lf 1990891) (lf 1990891)) (lf 3326247)) (node (node (lf 105014166282383) (lf 86865311154204) (lf 105014166282383) (lf 105014166282383)) (node (lf 59928820162629) (lf 9371846808334429126708) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 1062952877159186468) (lf 16846250155) (lf 16846250155)) (lf 3244397)) (node (node (lf 92919941079177) (lf 1135017065582231580) (lf 92919941079177) (lf 92919941079177)) (node (lf 53331750363153) (lf 8855446067257749012544) (lf 53331750363153) (lf 53331750363153)) (lf 132507192107217) (lf 139651063988252)))) (node (node (node (node (lf 1204359) (lf 878296496611885096) (lf 1204359) (lf 1204359)) (node (lf 59926403915789) (lf 1135039055815114780) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178546321) (lf 8855392030659290234956) (lf 132505178546321) (lf 132505178546321)) (lf 16443662517)) (node (node (lf 13624254603) (lf 1135020368882270286) (lf 13624254603) (lf 13624254603)) (node (lf 34638576115755) (lf 9298086841542593069086) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 13959323728) (lf 6510321693) (lf 6510321693)) (lf 17114603713)) (node (node (lf 88520417976457) (lf 7822230214356251344912) (lf 88520417976457) (lf 88520417976457)) (node (lf 15503794375) (lf 7527136367765052981292) (lf 15503794375) (lf 15503794375)) (node (lf 16443613413) (lf 11007164452) (lf 16443613413) (lf 16443613413)) (lf 3506497)) (node (node (lf 1400995) (lf 1134999473395925020) (lf 1400995) (lf 1400995)) (node (lf 121510062301325) (lf 954873077803057210) (lf 121510062301325) (lf 121510062301325)) (node (lf 139104396091565) (lf 13154877508) (lf 139104396091565) (lf 139104396091565)) (lf 3383707))) (node (node (node (lf 1122437) (lf 1144021519279570988) (lf 1122437) (lf 1122437)) (node (lf 12819194023) (lf 7084324430306089467934) (lf 12819194023) (lf 12819194023)) (node (lf 12544308438262711230546) (lf 9298239993616737894484) (lf 12544308438262711230546) (lf 12544308438262711230546)) (lf 2056315)) (node (node (lf 81000834017453136196747268) (lf 1135039060579942512) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 69823350956063) (lf 7600833269868454576168) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 122608298721342) (lf 1040479) (lf 1040479)) (lf 3514795)) (node (node (lf 1745029) (lf 7822284257551779889168) (lf 1745029) (lf 1745029)) (node (lf 114912455614661) (lf 9371864818334892130348) (lf 114912455614661) (lf 114912455614661)) (node (lf 1908841) (lf 15839002732) (lf 1908841) (lf 1908841)) (lf 3490125)) (node (node (lf 125906229436549) (lf 918833285130780700) (lf 125906229436549) (lf 125906229436549)) (node (lf 100949364644900102929465358) (lf 1080987063388209210) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129856897103) (lf 104466221613112) (lf 62129856897103) (lf 62129856897103)) (lf 954870333050617872))) (node (node (node (lf 13356032135) (lf 138549404860474) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357093109794) (lf 9371756724247253647390) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 974871) (lf 122608164126734) (lf 974871) (lf 974871)) (lf 1711436586065690716)) (node (node (lf 43432789811215) (lf 954842291477118992) (lf 43432789811215) (lf 43432789811215)) (node (lf 175926223028280) (lf 7527136365566029725736) (lf 175926223028280) (lf 175926223028280)) (node (lf 876645) (lf 9127264264) (lf 876645) (lf 876645)) (lf 3522845)) (node (node (lf 156136825397274) (lf 8265096187314162008080) (lf 156136825397274) (lf 156136825397274)) (node (lf 5302231115) (lf 900818886352912436) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 846768000416923684) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408225)) (node (node (lf 15503515783) (lf 900825483422728220) (lf 15503515783) (lf 15503515783)) (node (lf 62127843434569) (lf 8855355995265201438784) (lf 62127843434569) (lf 62127843434569)) (lf 62129856946281) (lf 112161125400604))) (node (node (node (lf 9731907717) (lf 1080971125838446656) (lf 9731907717) (lf 9731907717)) (node (lf 12685058227) (lf 9298023791147809767454) (lf 12685058227) (lf 12685058227)) (node (lf 1810635) (lf 122606552809508) (lf 1810635) (lf 1810635)) (lf 14093884496544902529118)) (node (node (lf 13892706439) (lf 9371657637358869921808) (lf 13892706439) (lf 13892706439)) (node (lf 97926681115941660810297348) (lf 9372080988917983051816) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990819) (lf 12617613324) (lf 1990819) (lf 1990819)) (lf 3309867)) (node (node (lf 999903581619609742) (lf 927828389891653660) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 100344827939109294114947140) (lf 9371873829932193398836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68727060930661) (lf 12617826342) (lf 68727060930661) (lf 68727060930661)) (lf 3441009)) (node (node (lf 92919873962120) (lf 1008918473160097820) (lf 92919873962120) (lf 92919873962120)) (node (lf 123709085573325) (lf 9372026958916594040896) (lf 123709085573325) (lf 123709085573325)) (lf 16175177961) (lf 86865915363358)))) (node (node (node (node (lf 1597579) (lf 1008913530189774888) (lf 1597579) (lf 1597579)) (node (lf 130303739125925) (lf 6641584558137745408030) (lf 130303739125925) (lf 130303739125925)) (node (lf 8855378520966094717072) (lf 9298167931624653324364) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 16980549845)) (node (node (lf 13624500363) (lf 1080980469741125716) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124557991190806554) (lf 9298113863140357341214) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8389369933) (lf 15571083368) (lf 8389369933) (lf 8389369933)) (lf 16980517089)) (node (node (lf 720655664502898824) (lf 864770297587777552) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 15503777927) (lf 8855301941074556616748) (lf 15503777927) (lf 15503777927)) (node (lf 16443547813) (lf 1044925284241702948) (lf 16443547813) (lf 16443547813)) (lf 3195205)) (node (node (lf 88253503491431971867082756) (lf 864785690750451740) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 130305886822541) (lf 1008918473160097850) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307497500845) (lf 15973449838) (lf 130307497500845) (lf 130307497500845)) (lf 3506559))) (node (node (node (lf 11074117765) (lf 1008913530995081268) (lf 11074117765) (lf 11074117765)) (node (lf 16040583339) (lf 7822194193255813709854) (lf 16040583339) (lf 16040583339)) (node (lf 16443416773) (lf 9372026976508780085344) (lf 16443416773) (lf 16443416773)) (lf 8523833403)) (node (node (lf 95117487743109) (lf 1144046259834699888) (lf 95117487743109) (lf 95117487743109)) (node (lf 17114341567) (lf 9297933724652820332584) (lf 17114341567) (lf 17114341567)) (node (lf 2089183) (lf 1062963868517163088) (lf 2089183) (lf 2089183)) (lf 3244301)) (node (node (lf 2080563207) (lf 9371810759746200797200) (lf 2080563207) (lf 2080563207)) (node (lf 114912455614601) (lf 9371873825534146887724) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145191) (lf 104466222415934) (lf 16175145191) (lf 16175145191)) (lf 3490127)) (node (node (lf 8412526037914533249156) (lf 1080962874132037660) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 131405532684431) (lf 1144046255204073530) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 130854501072952) (lf 140203907735759) (lf 140203907735759)) (lf 1135014318145765392))) (node (node (node (lf 22541129293829) (lf 139646432993338) (lf 22541129293829) (lf 22541129293829)) (node (lf 133602810945683) (lf 927828389891883038) (lf 133602810945683) (lf 133602810945683)) (node (lf 6510288981) (lf 122607493185586) (lf 6510288981) (lf 6510288981)) (lf 16980599021)) (node (node (lf 9731956875) (lf 1143993478645252112) (lf 9731956875) (lf 9731956875)) (node (lf 12953559201) (lf 8855301938875533361192) (lf 12953559201) (lf 12953559201)) (node (lf 1925349) (lf 127552476479496) (lf 1925349) (lf 1925349)) (lf 3490079)) (node (node (lf 1302559) (lf 8855446040869469945872) (lf 1302559) (lf 1302559)) (node (lf 13893214411) (lf 1080962874132086836) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 12617809956) (lf 7449960491) (lf 7449960491)) (lf 3514795)) (node (node (lf 57727112241189) (lf 1008911876090232860) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843434513) (lf 8265069192104676802624) (lf 62127843434513) (lf 62127843434513)) (lf 13577312605488510992464) (lf 123156241842204))) (node (node (node (lf 13490069641) (lf 1144019869408149568) (lf 13490069641) (lf 13490069641)) (node (lf 12685058213) (lf 8855337962174994251806) (lf 12685058213) (lf 12685058213)) (node (lf 2056415) (lf 1099000915631702052) (lf 2056415) (lf 2056415)) (lf 115457101795695841518534718)) (node (node (lf 9346855575561) (lf 7822176171160722800656) (lf 9346855575561) (lf 9346855575561)) (node (lf 125908377215173) (lf 9297969755648862617644) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315726437) (lf 846774595876175884) (lf 7315726437) (lf 7315726437)) (lf 3227955)) (node (node (lf 15100813471) (lf 1134993975837704220) (lf 15100813471) (lf 15100813471)) (node (lf 100344827939107644646129676) (lf 9298167918430513791028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 62129722466349) (lf 1044926379994841126) (lf 62129722466349) (lf 62129722466349)) (lf 3252619)) (node (node (lf 127554691580040) (lf 954876376337989660) (lf 127554691580040) (lf 127554691580040)) (node (lf 132505178595529) (lf 8855355999663247949896) (lf 132505178595529) (lf 132505178595529)) (lf 1085498367919587536) (lf 900827138461597726))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1080953531370700830) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11611234443) (lf 1008922871206674460) (lf 11611234443) (lf 11611234443)) (node (lf 132505178579145) (lf 8855392028460266979400) (lf 132505178579145) (lf 132505178579145)) (lf 1126034063570387122)) (node (node (lf 2885787659) (lf 1135017070347386952) (lf 2885787659) (lf 2885787659)) (node (lf 12752142502) (lf 8265060166213724373022) (lf 12752142502) (lf 12752142502)) (node (lf 2056395) (lf 1728568) (lf 2056395) (lf 2056395)) (lf 17114833121)) (node (node (lf 1225023080250851336) (lf 7379472327789397770256) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 7822338331541218279556) (lf 927836086473277484) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 8781587004781436207116) (lf 7315693605) (lf 7315693605)) (lf 3391803)) (node (node (lf 1008911880453079184) (lf 864783491727163420) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 130305886871749) (lf 918839882200645690) (lf 130305886871749) (lf 130305886871749)) (node (lf 139104127639757) (lf 134152364916786) (lf 139104127639757) (lf 139104127639757)) (lf 3391869))) (node (node (node (lf 872488965) (lf 878307491996762156) (lf 872488965) (lf 872488965)) (node (lf 130303739076749) (lf 7822176178857304195102) (lf 130303739076749) (lf 130303739076749)) (node (lf 1745107) (lf 8855392031758801862734) (lf 1745107) (lf 1745107)) (lf 139104664461525)) (node (node (lf 24740957921293) (lf 1144030866671910996) (lf 24740957921293) (lf 24740957921293)) (node (lf 138551351550132) (lf 9298239963929923944478) (lf 138551351550132) (lf 138551351550132)) (node (lf 16980386013) (lf 122607492333618) (lf 16980386013) (lf 16980386013)) (lf 1843393)) (node (node (lf 1269907) (lf 1008885487811117072) (lf 1269907) (lf 1269907)) (node (lf 57729259970569) (lf 8855337969871575646252) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449927719) (lf 11409817642) (lf 7449927719) (lf 7449927719)) (lf 3424585)) (node (node (lf 99517413531813) (lf 1008900880973791260) (lf 99517413531813) (lf 99517413531813)) (node (lf 8707854109071898132620) (lf 1008919572671742010) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9298240007368015970476) (lf 129757942218856) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 79168729800720))) (node (node (node (lf 1006706695) (lf 112163272884282) (lf 1006706695) (lf 1006706695)) (node (lf 16040583311) (lf 810734798238023710) (lf 16040583311) (lf 16040583311)) (node (lf 729111) (lf 14966390792) (lf 729111) (lf 729111)) (lf 17114816755)) (node (node (lf 918813498284261508) (lf 774698303697944592) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 17114325151) (lf 927833887450021928) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457348696) (lf 103364831543304) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3457297)) (node (node (lf 3959660571) (lf 9371846788543219826704) (lf 3959660571) (lf 3959660571)) (node (lf 128107132035209) (lf 8855446056262632734764) (lf 128107132035209) (lf 128107132035209)) (node (lf 15638241481) (lf 134153036365940) (lf 15638241481) (lf 15638241481)) (lf 3473749)) (node (node (lf 10847144904496058220550) (lf 112155286781980) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8781650092016033906830) (lf 8265042170506912530496) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040943823) (lf 1044949475376562256) (lf 16040943823) (lf 16040943823)) (lf 94568939094044))) (node (node (node (lf 9740205152083120300038) (lf 927847087293972544) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 64325255864371) (lf 1144001175226892318) (lf 64325255864371) (lf 64325255864371)) (node (lf 761883) (lf 116012436684880) (lf 761883) (lf 761883)) (lf 16980484317)) (node (node (lf 113810124972175) (lf 7084261372214724771856) (lf 113810124972175) (lf 113810124972175)) (node (lf 1630403) (lf 9371864816135868874792) (lf 1630403) (lf 1630403)) (node (lf 1990887) (lf 1044938476770623496) (lf 1990887) (lf 1990887)) (lf 3326245)) (node (node (lf 86441664369572064459407374) (lf 756691601501437980) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1679437) (lf 8855301945472603127860) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 103365099323428) (lf 16846282987) (lf 16846282987)) (lf 3211625)) (node (node (lf 57728185999397) (lf 954873077803057180) (lf 57728185999397) (lf 57728185999397)) (node (lf 53331750395921) (lf 8855392024062220468288) (lf 53331750395921) (lf 53331750395921)) (lf 1657386792527921232) (lf 139646432731164)))) (node (node (node (node (lf 1335429) (lf 1144003926154002462) (lf 1335429) (lf 1335429)) (node (lf 24741897609229) (lf 1080987063388209180) (lf 24741897609229) (lf 24741897609229)) (node (lf 132505178579089) (lf 9372026963314640552008) (lf 132505178579089) (lf 132505178579089)) (lf 68727329169461)) (node (node (lf 9597722763) (lf 1008918479804039244) (lf 9597722763) (lf 9597722763)) (node (lf 12752142502) (lf 7822347315643144585246) (lf 12752142502) (lf 12752142502)) (node (lf 6510321749) (lf 14966833214) (lf 6510321749) (lf 6510321749)) (lf 2089153)) (node (node (lf 88520417992841) (lf 9371720687753653223440) (lf 88520417992841) (lf 88520417992841)) (node (lf 1630279) (lf 1135001672419328044) (lf 1630279) (lf 1630279)) (node (lf 16443580645) (lf 114358739402766) (lf 16443580645) (lf 16443580645)) (lf 3375425)) (node (node (lf 417827) (lf 954855485616750620) (lf 417827) (lf 417827)) (node (lf 130306155323589) (lf 1080969471201902650) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 15570108472) (lf 132507057823949) (lf 132507057823949)) (lf 3506557))) (node (node (node (lf 4630618117) (lf 954870334929666092) (lf 4630618117) (lf 4630618117)) (node (lf 1062944631225090188) (lf 9371702681051725103134) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1744981) (lf 8855446078252865290324) (lf 1744981) (lf 1744981)) (lf 8523800679)) (node (node (lf 80999653353768227677749252) (lf 1144037461594194016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1564735) (lf 774711498777133096) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 14966816824) (lf 1135030266232471756) (lf 1135030266232471756)) (lf 3252619)) (node (node (lf 1745043) (lf 7379562399781945344016) (lf 1745043) (lf 1745043)) (node (lf 99135754491495030974873608) (lf 8265060173910305767468) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 16040911047) (lf 13154648132) (lf 16040911047) (lf 16040911047)) (lf 3342667)) (node (node (lf 99517413499013) (lf 98959939239964) (lf 99517413499013) (lf 99517413499013)) (node (lf 61028331806735) (lf 1080980466318344250) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574827) (lf 1062952878098710578) (lf 69826572574827) (lf 69826572574827)) (lf 864780748316999696))) (node (node (node (lf 11208302727) (lf 123158389325882) (lf 11208302727) (lf 11208302727)) (node (lf 130854635782286) (lf 8264952079822667284510) (lf 130854635782286) (lf 130854635782286)) (node (lf 778263) (lf 122606285078542) (lf 778263) (lf 778263)) (lf 14020088513050675347548)) (node (node (lf 1171471) (lf 900799095143366672) (lf 1171471) (lf 1171471)) (node (lf 175926223028280) (lf 1134999473396072488) (lf 175926223028280) (lf 175926223028280)) (node (lf 15101206689) (lf 91268592222216) (lf 15101206689) (lf 15101206689)) (lf 3440925)) (node (node (lf 86871821664394) (lf 9298077826646756917264) (lf 86871821664394) (lf 86871821664394)) (node (lf 1044949476249747592) (lf 9372026947921477763116) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 16175145129) (lf 1062963872007028816) (lf 16175145129) (lf 16175145129)) (lf 3490139)) (node (node (lf 15503532199) (lf 131948912001052) (lf 15503532199) (lf 15503532199)) (node (lf 62127843434573) (lf 7600977398250670227520) (lf 62127843434573) (lf 62127843434573)) (lf 17114718415) (lf 105564055535644))) (node (node (node (lf 110510650499207) (lf 1008911880586788928) (lf 110510650499207) (lf 110510650499207)) (node (lf 1387172460663054386) (lf 7822284265248361283614) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 104576584825608356753915930) (lf 950357388916310052) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 139104664395965)) (node (node (lf 13892706443) (lf 8264852992934283558928) (lf 13892706443) (lf 13892706443)) (node (lf 55531042086981) (lf 9371900844932887904296) (lf 55531042086981) (lf 55531042086981)) (node (lf 1925315) (lf 103364831576076) (lf 1925315) (lf 1925315)) (lf 3162411)) (node (node (lf 105014032031887) (lf 864777994168942620) (lf 105014032031887) (lf 105014032031887)) (node (lf 44535388872717) (lf 7822338320538517733428) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 1071960076413943844) (lf 15772246187) (lf 15772246187)) (lf 3342701)) (node (node (lf 128104447402149) (lf 1144024264971190300) (lf 128104447402149) (lf 128104447402149)) (node (lf 62127843385361) (lf 9298167925027583557696) (lf 62127843385361) (lf 62127843385361)) (lf 16175194345) (lf 878294296917508126)))) (node (node (node (node (lf 1597575) (lf 92369915953192) (lf 1597575) (lf 1597575)) (node (lf 1351139264859242508) (lf 1144046255204073500) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 132506252353681) (lf 9298113888429124780108) (lf 132506252353681) (lf 132506252353681)) (lf 139104664576213)) (node (node (lf 10403045515) (lf 1144027568137027662) (lf 10403045515) (lf 10403045515)) (node (lf 11585104751532957909018) (lf 9371873817837565493278) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 14161674320) (lf 6241820749) (lf 6241820749)) (lf 2072817)) (node (node (lf 114908697043081) (lf 8264952072126085890064) (lf 114908697043081) (lf 114908697043081)) (node (lf 13490512007) (lf 7600923344060025405484) (lf 13490512007) (lf 13490512007)) (node (lf 15906676933) (lf 90170691354660) (lf 15906676933) (lf 15906676933)) (lf 3522881)) (node (node (lf 1466531) (lf 1144006672784883740) (lf 1466531) (lf 1466531)) (node (lf 130306155323533) (lf 1135017065582231610) (lf 130306155323533) (lf 130306155323533)) (node (lf 132507057627309) (lf 13960183888) (lf 132507057627309) (lf 132507057627309)) (lf 3408255))) (node (node (node (lf 11074084997) (lf 98966985719860) (lf 11074084997) (lf 11074084997)) (node (lf 11476983951) (lf 7379472335485979164702) (lf 11476983951) (lf 11476983951)) (node (lf 12544308438262509879364) (lf 9372026969911710318676) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 8523849851)) (node (node (lf 95117487743115) (lf 1144046255204073507) (lf 95117487743115) (lf 95117487743115)) (node (lf 69823216705567) (lf 7822194198753371848744) (lf 69823216705567) (lf 69823216705567)) (node (lf 778271) (lf 114361826435152) (lf 778271) (lf 778271)) (lf 3293449)) (node (node (lf 1745077) (lf 8265006115321614434320) (lf 1745077) (lf 1745077)) (node (lf 128106595147973) (lf 7822347323339725979692) (lf 128106595147973) (lf 128106595147973)) (node (lf 62129453998121) (lf 103366039699506) (lf 62129453998121) (lf 62129453998121)) (lf 3359055)) (node (node (lf 6641602578041397330052) (lf 927840484519739420) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 100949364644900102929432590) (lf 1135030259721961530) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 69826572574799) (lf 114361826410552) (lf 69826572574799) (lf 69826572574799)) (lf 1008895936393117712))) (node (node (node (lf 891803995215036551) (lf 138551552344122) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 11289920812058490978322) (lf 864777994169171998) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 1728711) (lf 122606553661476) (lf 1728711) (lf 1728711)) (lf 14020088513050675347548)) (node (node (lf 43432789794827) (lf 1008885487810871312) (lf 43432789794827) (lf 43432789794827)) (node (lf 21475369016) (lf 7600923341861002149928) (lf 21475369016) (lf 21475369016)) (node (lf 876647) (lf 12617580552) (lf 876647) (lf 876647)) (lf 3359007)) (node (node (lf 1279072873654468620) (lf 8855391997673941401616) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 7181295691) (lf 927840484519788596) (lf 7181295691) (lf 7181295691)) (node (lf 7315742795) (lf 8560036937906308562980) (lf 7315742795) (lf 7315742795)) (lf 3440993)) (node (node (lf 1384489) (lf 918839882200645660) (lf 1384489) (lf 1384489)) (node (lf 44535523123217) (lf 9298077853035035983936) (lf 44535523123217) (lf 44535523123217)) (lf 62129856946257) (lf 113262784528412))) (node (node (node (lf 92918464454789) (lf 1135012670153392192) (lf 92918464454789) (lf 92918464454789)) (node (lf 134702859460787) (lf 9371810767442782191646) (lf 134702859460787) (lf 134702859460787)) (node (lf 2056413) (lf 1004417077119418404) (lf 2056413) (lf 2056413)) (lf 14093884496544902398014)) (node (node (lf 13892837519) (lf 6346436645261274316816) (lf 13892837519) (lf 13892837519)) (node (lf 117111747322053) (lf 810742494819418156) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 107761535320076) (lf 1597603) (lf 1597603)) (lf 3326251)) (node (node (lf 999903581552459918) (lf 954849988058529820) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 100344237589254090412032012) (lf 8855392017465150701620) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129722662957) (lf 114360350015526) (lf 62129722662957) (lf 62129722662957)) (lf 3457393)) (node (node (lf 127554691580068) (lf 1080976068271767580) (lf 127554691580068) (lf 127554691580068)) (node (lf 132505178595533) (lf 9372081002112122585152) (lf 132505178595533) (lf 132505178595533)) (lf 132507057856721) (lf 107212987383838)))) (node (node (node (node (lf 1335443) (lf 1144021519011135528) (lf 1335443) (lf 1335443)) (node (lf 103915460059277) (lf 756691602709479454) (lf 103915460059277) (lf 103915460059277)) (node (lf 8855446076609906966672) (lf 9371954907919625748556) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 16980549813)) (node (node (lf 7453250302387237781643) (lf 1080980471888609364) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 106115557138605) (lf 9371900839435329765406) (lf 106115557138605) (lf 106115557138605)) (node (lf 6241755165) (lf 15839518828) (lf 6241755165) (lf 6241755165)) (lf 16980517057)) (node (node (lf 936828446616682632) (lf 900799095143612432) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 8486430125394151096454) (lf 9298023798844391161900) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15369543845) (lf 11141382182) (lf 15369543845) (lf 15369543845)) (lf 3227973)) (node (node (lf 88255274414894044227608610) (lf 900814488306286620) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 130306960629901) (lf 1080976068271767610) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127393965) (lf 16376103028) (lf 139104127393965) (lf 139104127393965)) (lf 3539327))) (node (node (node (lf 13221601413) (lf 1144021519816441908) (lf 13221601413) (lf 13221601413)) (node (lf 16040419471) (lf 8264916051025648255006) (lf 16040419471) (lf 16040419471)) (node (lf 1098999269653364932) (lf 9372081019704308629600) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 8255332411)) (node (node (lf 112709673787525) (lf 1144052854756982908) (lf 112709673787525) (lf 112709673787525)) (node (lf 12953575583) (lf 9371720700947792756776) (lf 12953575583) (lf 12953575583)) (node (lf 1826975) (lf 1099008066416705644) (lf 1826975) (lf 1826975)) (lf 3293453)) (node (node (lf 1319049) (lf 7527172381168909221904) (lf 1319049) (lf 1319049)) (node (lf 128106595147913) (lf 8265096202707324796972) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789404841) (lf 107764757299268) (lf 132506789404841) (lf 132506789404841)) (lf 3539279)) (node (node (lf 8412526040113556504708) (lf 1135006070465789980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 8781650092566125297862) (lf 1144052852273938490) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114734831) (lf 134153036005432) (lf 17114734831) (lf 17114734831)) (lf 1144003925214478352))) (node (node (node (lf 40134926016521) (lf 139651063988282) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308920467) (lf 954849988058759198) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 14966587448) (lf 5973385289) (lf 5973385289)) (lf 16980598973)) (node (node (lf 87420906365063) (lf 6198817656675055681552) (lf 87420906365063) (lf 87420906365063)) (node (lf 106115624304800) (lf 9298023796645367906344) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990885) (lf 103363220275208) (lf 1990885) (lf 1990885)) (lf 3522847)) (node (node (lf 10551960965571011592206) (lf 9298167898639304491024) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 15772262603) (lf 1135006070465839156) (lf 15772262603) (lf 15772262603)) (node (lf 16040960235) (lf 114360215797796) (lf 16040960235) (lf 16040960235)) (lf 3539297)) (node (node (lf 31338833174537) (lf 1080969471201902620) (lf 31338833174537) (lf 31338833174537)) (node (lf 53331750395977) (lf 8855365002464456196160) (lf 53331750395977) (lf 53331750395977)) (lf 1657386792662171752) (lf 123158389325852))) (node (node (node (lf 110512261177481) (lf 1144019866924638272) (lf 110512261177481) (lf 110512261177481)) (node (lf 16443220149) (lf 9298059819944828796958) (lf 16443220149) (lf 16443220149)) (node (lf 1826971) (lf 14161330214) (lf 1826971) (lf 1826971)) (lf 17114816751)) (node (node (lf 44531361898509) (lf 8264898028930557345808) (lf 44531361898509) (lf 44531361898509)) (node (lf 125907571875973) (lf 9371756731943835041836) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852597349) (lf 103363488710668) (lf 7852597349) (lf 7852597349)) (lf 3391797)) (node (node (lf 106113677910161) (lf 1144001175226662940) (lf 106113677910161) (lf 106113677910161)) (node (lf 100344827939109294114897932) (lf 9371954894725486215220) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68726792233005) (lf 12617859114) (lf 68726792233005) (lf 68726792233005)) (lf 3449251)) (node (node (lf 127554691563656) (lf 1008919572671741980) (lf 127554691563656) (lf 127554691563656)) (node (lf 114912858284177) (lf 9371864833728054919240) (lf 114912858284177) (lf 114912858284177)) (lf 7852679219) (lf 927848736225869854))))))
set_option maxRecDepth 524288 in
private def p30860 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2abc31e82b305312ab655889811cda2afc5568abd0c6e128469e8a1b056a051476bce5f0f2a3b5636581549a7b2ac45568e6d157e2abc15482b3058634f236fc7190dbd3b4e3a98ed18f2a1c14767c2971caf094c7414aad93022abc0a38ab71026050472b8035155a0a940db8ecd9a72351c1358d189d97129420684d09d930b4431e81490e1e1e5472f4ec78f121e1c32a4ec58e1e1c543ca875d0dae1d6c0b08467098d393e72781609c9b39343c94e6d9cda1a3c5584e9b9d361b5a75fc6490c8e13e273bc42b0c8e181a736c9811cee1a1455e8ebf02f2286c0a28aaf0c760ac47368e969d870c3c22d4ebf8d0a3afa760c2f7087d3afe1658ebd855234b275dc50d0b453ae605081569d6f109c21f4eb58eba1d6a374c55f0bd21ba2759c14702a939de47b84bd156e1a14345868d157a2aec55c849309620fc4264875b0eba1c543bd8ead1cee1a0c2d68eb18bca3abe29a86329cef39dc50d8685157a23dc3458abb0d1a2ae41f884b1092613243ad875d0e2a3ab425e8ab710262054241848b0c92191c146817703a203dc319873d0a5a13e42a3831e9d5b0abc1694eab862e116a751c6d70f2a3a5e38782d29cef39dc3428abc9cef23dc25b868b15761a3455c849307e213243ad875d0e2a0b4c1588aae9ce7111c2634ab79ce62afc55b8641157a2abc30489811cee051c7518e970f1d39b63ca8705052e094c1628288956f39b455b88130c42184c2138e73157e205416284bd0d060a3472185c509f139b67398abf0d0a2af43468ab9092618247364ea98c261884753c5c50b9613e2752c6150c4613e2751c6350ca539762128e5c9d4318ec3294e9f8ca61e1c3c48e9d8e220b4a749c4b51d253a6e3ca87529cbf12d472f4e99897e0aec0b94e93898e1d4c3ca8e5f8dae1e4c72f4e85896a3a1273bc49b09422adc30e8abc9ce7260455786091ce62ac41598e77156e109424d8e6915721a647498abc9cef2abc15981470c7a182430e8abd0942392c3c287950e0a376412982891cc20b0c50d4e6189423982739caaf1302051c31e86091cee2adc30e8abd094239ca74bc75d0da6055274ac14d01b605c273bcaaf130218f4304849b1cee1d743c78e950d362af274ac9810936194a73bc4250e9210d422e8e769d27392c731878f088a1d743a484349d2337441688e8f8eb61d7438a4e8d8f2a1e4a730c2b51cc139ce0aa8e730da53a2e15c82889d1319dc3c987951d0f1c3c1684e858926392c7318787088a1e243aa84c69d070b0c1444e8186260d3a73fc7890f0d39f625b82b10292058273dc78b0e8a10d273cc7551ba139de3538ab89ceb1d24739c75d0f1e194a738c3330e871d0c737c7890e4939b6557863b1cd7194c6f58dd08e8b1dfc3a2427784ee0a22734c49b1ccf109422e84351ccb37d46e84e63896a18dc72586770f0e1e243cb4e61896a18dc72587870f121b643cb8e5f82c2115433b4e5d886a1d143bf86cf02a9396e32984c71bd737ac3c34e5981aa041a30dc6090ca51846308861b09f11b763ae86dc9caf04dc55b849b0d322ae472acdd11ca737b40aa4e518f121b32727c2d10dae39363ca870e9c9718dc3294e498dae1e543654e1189723842723c14d02e5068601881a09c8b0d8c6f04e438a62116a720c4ed09e204ac13047038076032a378c20909f11ba628685a489af159404982230415033604d848c8193032400580cc85271ba43c08703052513560cb8e4289a7157472041c58096062426a81c509a6135c0cf8e3b1c8113560c486e90dd61e043c186e10de2067c26a8e409c8704a413d876c9c83022c1024e3f8aa618ca71ec48d1b9e0e240654e3b8dde1b8271cc38b073e123271bc315069d38d61cd848c9c670c5c0114e318ba61682717cdff0aa915a602185689c5b157c2d14e2b8b8e13e2355c6ab000d38a60e481fc84ab063c2ff8254861b0b941ce830c9c4f0644020827d037d38961cc838709191bee3c086fa9c47121c1d34e218dfa1df4379405380a6116a70fc2e50619387602a845a9c3714a42aa476f832200f411281b68d671acc3b74e198f021ba23b2c191008a147c0de42038406156437b84d90d661d92101c5590405158e2b085630919385e17280450a3e0c2270ac2e5008a147c18541c38316070a377c7810ddd0eae2b285a4874b0eac23a83a49c270d841d346bf8ea21afa38fc6bd0efa1c7a3b6c60304c11d860c880450a3e06ea371c76d0adf1df4371409d8ade027410546af8d5e1d8426c4e11894613422d5c2290b4f169c26e85aa9c1f063402581c49c1b1b0c705c7950dad37de0248df69c13027424647298ef21ca2703c4b908261342702c4b91c07109c22d4e0189720fd41ae83c09bff0cdc22d4c939926324422d4dfd8ace17426fdcdd502ee37e60a680229bef14940e3456985ca10f428d830c8acf15a42b3848c9beb1d546f9c7890e8537c624d843302a61d143bf86ce9bdf12540a984c51bdb1b346f5c7890ea937a61aa83768e7b12f422d46b58d6a1cf2227c455089e19da6f3c4bb06260d741f983c09bcb12e41fd8de386260f126f0c31309720fec1e04ddf86ba0e826eecccf19aa078466e4ddb8cee1b743ae879c9bb3051c14b4dd78136082a6eac14b02ed161e2c3859909f1374e2c4859b09f13746258845d091e131a6e7c091012a12326e6c03b018d) (ReplayFast.packedGroup 6 0x61448283ef00be3c643ca8aae9cbb183c72e4aaf82fa28d45578d518d1a2c82557caaf16011dd658c881316260b3c58f8f410d462c7429b84b908be209c7a3868d16421dd41b3857905da169c6a88f251a951dd658a84a51d96134448283f500be2c5c18885b7066217943ba87269e931e3c39ac75d0e693d1e25c83c907c213442528b148e87109425087429cdf1d243c74de9862237a41968e6f0e613cee58f84a11e763b627a2c14502a93cb60bc8f2d12093d0e28985549e832c6c2588b1308be0b3c58f84a1098e3cee3aa87890d9a3acc5804e7b8c6e12843294e5b8962396a3a1ce7b0ca5037e3a1832a81b7036c06f80229e033c041e78b1699f7241458e8b1f162a169c0648579015233ea792c511060939762508e5c9db312c42634b3f8972134420b840b120a2c5406480a919dd208e1ae84a507ea0e8239bc7890f0e194a2efc3d31e3506e60c881b8859f1a142ef87371026208c16782910d322d2c57d82b3026e2cfc24d8dd79e760b4a167c5df059e1a645a542cf8e6e177c4118699056618f40a382cf1d121c3c22a87951c9e1c147678a3e90471a6458545df892a1cdc34b88131e4a0a442ef8823026e1c5c5a28d5f1ba11c5e2588716904712c457f87178c7a0acc76c82d3088a1c5c33b87190f3d208622e8ed88bbf20845868b1110462bdc30f81370c662c2429a8dd10eb61d7438a877b1bae151c2a08ee50bbe0b4c79fc2af1e7b09d41444ee58c8a190c27c45df8bbe16b42db8b0709760c4c22d8473090219c41df85730792179a2efc5e50bbe0f942b98ee51609375e5868137161237443ad875d0ef61c5430f86330a6a208458183eb0bca16b42db8b0709760b4c15782b5051a28cc0e980f70aaa05dc26e8dd7049d3ce61fc83a09e4b125439b86971e4a3ce416b8f3b992a1c4279cc49509622c3416b87150eba1d6c6e884c916120f9430e84ab1d822c12792c4950e6e12c434b8f3b1e4a2d3c79c8b2a9e7712542588b0d16063ce677384c29e6f11e424586709e6b1dfc3934f25856618f476c84451d110b3678e82cc8dab1c6436a4de38b82378a3c9c795096a1e4c33b4ed9892a12c42638d5f8eaa32563c486cd1d651bf63be86fc8e6f1a1459087370d322c6a39bcb010c7a12d434b8b1d028e204c24a8f33146a12fc792890507e213243a9875b0eae1d7c3ca875d0efe1c6439b874b0f261dec39386c91e5a2c4c64a8d5f055e0a2414681d11db2116c19d8f2789aa18ca76cc4bf104a209c216842b090a09840bb80eb1db1357e25f84b50cee19e422585ad0b6e11bc58b835301ee0c4c1e34c95896a204c64a8d8d192e11bc22d835306262c5c2db83551e4e17942f18b1503ce15cc1d087611abd3cb61f8846100be14dc19881070bca0c3c18880cf0b5a116c58b8481078d3c967998a35092a18f40bc8f251e5a39b45894f33892a18f4798c147056e3a4e7498f2f888e11146ed4f2d896a11841f5853709861d4c3ab87950efe1e4c393867708a20cc402c81409e5705e4794c4bf01ca048c0b8806b00ea37e60a58df89e4f11cc256845b162a0c3c1aa83b09e4705e425f82c71e45378e25f80f71bc510ce21284329e4b05e425f82af1e4703940ba4f2180be042278fc45b0a56155278ece510e2138367068ef49e370c441984f198e461b0c198810702120c3c18880cf01522c5c7008b149e2f3bf43614ee1893e3b823bac77f0ee93c560c28e069e27126c72e4f11856a0b4a787c52b08b53c36176832a8d63001c3a886b09e170a441684f09887a0d42783c42508693c163aa87890d9a055a781c07d024a048c04787028d8b39443624f0181d237823a4c75d0e913bfe38c86c89dfb1e5439b4efb8a52174277cc03301893bde236846502a93b062138ec09deb02a41e881048eef1de43bb42fd85fa10fa779ca311de30a446c44eef82860552776c4270c3a12ac7604ee9897e05e40b8814101b63ba26eecd7903d63772775c23705193ba60968e5e9dcf1d6c3ae871505ad3b9625686709c9f12dc7274ee3856e376e25a8dda9d1312d47444ee18152054a76fc35d09193b7624483a89db70cf422d4ed98266008a76bc6d30eba1e3a6edcddb02c12abe31e8aae9ce739341694e6d80fa050272fc07500d6008a383c7890e0d33c621282ed08612afe38c8716957b1e6c39dc7790e752aee2358156957302a46784aaf856e052472f44c388c20fac2614aad81ce379a50dc52d0aa92606228833091ef0c3c1984813955a26047368abf096a1a9c352869b15722aec55e84950c6e204c0bd8183143623dc0a283f109921d4c3ca8e5f056e2aba0dcc5130371204e556869b157a1a9c55c89811026286c24a8e6d157e2abc40ac1450c6e0adc76b4813955a204c40a8e47828234f601a8ab7897e0aec55b804d02e92ade25f82bb1d32391c0a58022956b11841f684c4956703a46f34ab184a60a22556cab1130239b455f8aad14360ad40a28ab3157a18dc2508ed6956739b455f84b5056a051434c8ab9092a0b4c36bc70f0e2a1e543ae86d70eb639cc0b04aad956e18cc5568ab1130239b455f817d02f22ae447b8495156a1aa42fd854d15660fb455782a905660b0c6e04ab591ee12fc55b86330a6a2ac47368abf096a1a5c55d83f109921d4c3ad87950eba1c143bd85e50b5a16dc55a82c301ee093c0bb82010286)) (q (ReplayFast.packedGroup 6 0xb0c07b8eef02ed3dfe58d8b13163a0fac2108b1719b63dfc19385e49fb32c6458d848f1f7a2c4c58e83eb08ba13143aa899d1ca23d1c58f4fd796363ef45898b1d07d62c6422e848f098a1d4c77e8825104e2c5c1888f7f076e033c16187629fab152427c4fd38c2218ca691c51f1c3d346e6a68d2303ba346a7e8c73b0eb13f3e22983b29f9b0f347af4fbd96362c644ce8775091e117476c87551be63ef47834fcb8b6e0edc1da84531f9311ac0af4fc79d1a3bf431b85b70cea11441db4fc58abe16921bbc0a906ed3f0e1758eb69f83121c3384e7185da125c73884329f7f16b433a4e6f807e0c22327ce6f0c9d3c663bf8f189ccf101c7334fbd8c1238fa7ddcf3506613ee630e8eb69f6f0b1c1444fb5890e0ea20e7c1cf0a653ece16386829f63154c2a483089f5f1cec36d4fad9dca12327d5c6091e0d3ea631b86749f4f00e401983a49f4b0e8401f830a86ef127c728872f02a611ac1bb454b8a96387a7d1c03b01893e861af84f89f3f0b0c7b24f9d84b6181a7cdc4690ce93e6623686769f2f033c6314f9586260f027c9c36107453e4601c83069f1f14542d14f8d80fe1544092812306a200fc7c5c08f01953e2607483c29f0f03a40914f858b820f0a6facdf508613e0e2198df30eaa3b627c0c2ed08660dd43a3c7310e8d3dfe2db868516413df62198df30eaa131206fc49705da037c21946b58762177435a877a9ef718dc33b4f798a9e18ca7bbcef70ca53dd62bc85e29ee70d741df4f7186220eda7b7c46b07651ac6157817689b31ac426c4f6d856e2c027b5c51106113da62508ea09ecf07241284f6583920a327b1c5790bb93d86022851f037d3d7e1aa83b09ebb09e47adc1ef05153d6629a81fe9eaf18cc175853506553d4e75b8f4f80860c22796c61d0c653b163108eab837e07fa735c573074d399e17b8df6850f07241434383870612326fdc5b7076137de2a983509be314441824def86260d2255ac6090c9d2056028845a8f2b0c0475b47898ae619523c1c2af0ec51e0631883451d6d1dfe3268f2c84070634101477d892639aa3bcc4a110291dae2588ec48daf12c436b4763897e37ea3aec4251be11d462588dee8e9f123c733474d89622ad20d0c50b03411cce25f8eaa8997078c6fb4163896e058a0e0c18b03810bce25884ca84af063c12b4205831a0812170c2e105e50bd617082f4833f06240cf41a5831206921d9c4b3076510c62128430886f109421b44c98962132233bc4b50ced059e25b816682bf12dc0af4165896e059233cc4b50cf119d625a86748cfb12d433e43b989660ee21dbc4b3076d0ec625983b0876b12cc1da41a38312068a0cec189033911be3ae846e8da71d7436940078efa001a38ec7830e391cc63bc87328df31de437c46c78ef21b1a380c77f0e011cb63c4872c8e5f1e2439846ff8f121bfa386c7950e5d1c163ca87048d5b1c34356474b8e1a1daa390c70d0e410d6e3a8835a8d6f1d4435b46ab8f021aaa360c7810d8113663b184d888df1d3c237472f8e9611ba396c74d08dd0d6e396835a8e571cac1ad46ad8e5e0d6a003c6ad000d3b8e31e81491dc5071e0c581c6898712c42614161896e0582262c4b109893b062548ec08cf712d433d42fd89560bf2765c4b91d95378e1fe8de289a70634269476d832e1db20dfc191037d06f60c881bc860b0b94182430b85ca0c2a303c42b0c0d06ee0c881ba836f06440db44d1897213421b2c2e906c90c1e172830686130b9418443c189760f0218fc2e7063d082e0ca820a878712ec1e143bf89760efa1e2c4bb07890f1e25d83c68d0712f43414261832e09820bac4bf02e905c625f817082e712fc0b944d7832a135a04ec1950139375625f8dd499f715343194c63858605de25f81768f0f0c5422d475b86aa0dd2263c35d074d0bf6213862705f910fe3ba875b098e1dd421386cd087e2c5a366c4bb0626116a21fcb1b098e0b3c58f84b1094210fc51a814502aa1b3436987890eba1d543c784c91e5a0f647a78b20887f1dd42138b1b098e0b3c58f8263055a318c25884a102f224141ed84c90eaa1e243c38f2d16421a2c1638cfb051212a417b84d5087d3cb633986370d52194c2a68f2498c7318c0a0845b00fa0cf418989051a820f6c58b44c78eea131c3adc13715f11c9e02c86c98c6614d419944c7859e2c7c58d8b1308c2128425884c70eaa1e243668775084e204c7a986c91e8a28d238cc53706611b2623084b1098e1d7c38c86c90eae1dfc393875b0eba1dec3aa87890f0e12fc0bc8f2d08b6241458e830f07da017c3458331164214d47aac6371ce93d4e1678263055a2c7c3ba8427094220944138c630282116c097813500a205540118083028a3a5451a4f518c6e2c827a7c68b16393cee0a0812f1cbd3a5625f8e949e030cfc22d4e758c3618ca3bacf3b059e1dd458f8e07894205f451a868d1642205458047438c1e1d0a3bac2cf0eea3cec3518b1d163e3d3458a85a719f615e4703841308ea3c046a74cfb859e33ea21ac637096a1094250864f0f0e39d43c484350f2e111433a4f4d8972129420284d09ceb18dc2508e749e9712e42d685b7162e0c4c1fd83bf08ea134279dc2cf16322c6c22e8f3a9e8f2abc5804f4189423d12792c6090c653c663458b20955f1284759477596323d04589845f10261a8c58e85370eea) (ReplayFast.packedGroup 6 0x13127e7c519044e06fa7e4c0e702e13f1e17684329f873ad42624f97828e12840ab4f8d86260ff41a74f8187e213227a2c4951e893dfe0a381569bbf164c6ef4f6d8f261d4a7aac6d30e1539e67288e789ea312b42c983a08ea30f9c05487509e9703dc6f34e758a9a0d226f4ce51155d352e24d8ff11ba12cfe207811e9643117c7c04b1f807a031258ec09900452c66357872a962f03dc1e34b158dee0812589c6370e852be602f8106946b123c262499d83a2008a482c149056e18f47494827807a06fa412c1c903ed06b60d681f68eeb05dc3aec24505191aae35586bb01691cfe06a8fc90769186e06a815e8b931c8437345c38b92170c27c443f8a2e0c22196c2ed0eb90bf617e8699065910d6011840b829a03b40b8432d886a267409b843f05fa128c156832d167e2c72196c435026e2c7c156832d162a10fc2e985790b4e3512196c2fd0d322c7c21a899d09420bf421f8e1107ea2c5c2058b1d1d9624147a68b13026a04bc25183c9104a209c3468b210c6e1cfc51a81410eea1c8c3c2832d0c363f0a196c0590b6e0c44197832d0a6e1114409867500e21e6c011873b029a0edc06781708eeb16dc31b8e8d1f8e19e406782af02e91cfe250814501aa3f1c76a4691828a05822a5c31f08b510d617e86990e7e2c5458c843f163e10d451a899d0eea152c57c8f6d0d21152e3ba8b19092e39d40a08e95029a0164040890502e22c4c05483e301da117c1768de9162d10d658f873f162a2c6421f82fd133a152c57c860f0d22117c589868d0d462c8458e8f4b0af210d2348c60f092e0bf43a18f070c6e1d14590878b0d2219642bc8b1c8a972c6439f8b1f133a1dd417e81331ea22c5c2a58b13060e2c5458f843f05fa352c3518b1c9a970bb42e985790b4e352a2a5c3fb01020c4c1a5854b069d3d464ce8145162a10fc1aa8f551ea23db622f858d16253d5658a83c9079e0f2c1e88b1d16263e344824f51896e125c21282fd1eaa2c4c1768f81086615e43a08b1d0e1a1a447a84f55887e1632755c4310e8e0dfa6a8c63b0e191cfe17e8699087e0bf47a68b131632117c58f873f146a354473a8af90c1e26743a1846d1e2539d64128827025a04cc4ce80230eea381e03881409aa310fc0a680eb02e11cfe17e899d028a354417e843f094a13441fa8b171d96241406a8f4d16260c442058b1d079216dc1db8f6d0e7e1b7c0b14df98d96382c77e8b1b9f9e057a30bc31b01ea380221fc2fd0d322c7c17e8e0713390bf621f869705fa10fc6fc8b1b163e124c7bf8617162611844ce8eab00f624141f68ed90eaa394473f8137055a350477b85fb1ce93aae17e81409ccf3d14580cded1db1185e7bf82fd0b1b02040a043019d6a3b6217ec43f1bf22c6c41288271cce04dc255899d059e04d409f82fd16260c0430b8627087a06fc58083ed07be241458a85930b192c064ce8b1b092a0bf458984611db21d547288b011fda2c52580cdf91cce04dc09a83010c4e06fc21e86171636267424a82fd1626118476c87531dfa04fc16784ab087e209441385931bbe2c5c188858d030e3e5c1d480a10ea2051c580458d881e07fc1d0853f1f410c0658d899d092a0bf458984611db21d547288df9026a399c255843f1d6e163418083c907da0f4c1ef8905162e2c540bc835d146a0e9c0a28eb8860337e473384ab1d6e267417e813f026a0b3c18083091c2e14440ff4301887e399c6fc813505fa12ac75b82eb133a0b3c58d84951626118476c87571e6a04fc09b8301037e3aac7aa853506560c4458b85ef0bf63dca7aacdf91cce04dc09a84ab1d6e0c040df899d027e07fc1674eab96362c4c230830f1eb20caa2c6c5930b1a0c2217ec13f1bf204d4733899d059e04dc21f82fd0aa23aaa78cc08f0189399e58f8b1b0926399c58984611db21d5473f8f7f087e153c3458f551641399e7bf8081087e2c6c2498df91cce267458a8fed0da61e3c78c4fed9e8a056c51a80a902f224120fdc1c903f53fae18983be887f37e44ce843f059e04d4255861d1d6e3fac7d886329fd72c7458d8df9133a12547f58b1309861d5c79a83eb08c210fc255861d1d6e0bac2138ff5146a3fb47f74ff5963a2c6c4ce84951fd62c4c7f9c4c31fe31d547288f449fdf12fc0a080591d860cb27f6cdf9026a10fc09b84ab0c3a3adc18081bf163a2c6c4ce84951fd62c4c26187571e6a1d5472883eb08c20bac1678427027e3d1451a84bf03fe14d4761832a9fd737e421f861d133a38fc1674f7786ee1d527a3ce511cfe3dda762c46906f510fe58d8b1d163e124c6fc899d087e3b147a38b129d8b04d409b855301023b1471f4fe98f1e3ad42644fe786aa1c327f2c489074d3f8e28d830a9fc33b0c1984fdf891e11741ef82ed1ef93f761858517074d3f660bb8f8581d603c40114f2587ee0d747c24df99bf21a5c7924f9786a612247cb83b29faf3ed43384ddf87ee377a792cf25163d155e2ab870c9e4b2c6c6fc8b191efe153c3458b210c6e37443aa848f1e4a1cda7dec1cb00ad3dfe21f899c9bf33f647bf8b1b1f7a2c4c58e8b19091e209441384c30eaa39444ce87751e8a28d40a08071006a3f5c07b8df902e13d1e26187551ca23d1c4ce4fdb80f605027bfcb191f7a2c4c58d845d163a0fac24784c50eaa37cc219813f133a1d643bb8e511fb23d1451a81791efe))) (q (q (ReplayFast.packedGroup 6 0x323c13e80290ade04fc62d4029897e0b2c087827505160724121819d026e09fc13e82630972316c0c3811501f604640148c5118f2134c63b402984ee311c629802900c1134e1d7852684ef13ec28585090a0e32ec65f803f06190856289803d0375068e08a8186821f1b946298c49021e1b9416581a3191a09dc2698c9f042a09f463644d3897a12e433486a90bea18ca0d1cc850345043e62d84d319061b9462982cb097212fc6478187021e000c0ce828504e628940fa881289a7320c37282cb18aa32d42698c8584f20672269c4d3000615bc409824103e9320e00184bd097e320c52282b11621320e15a82b31465068e6248c6d041e314c11d8c8280c301840d14c81897a12e43e2c54f0d511b960678c5b0dca323409f87c49033144c64047ef8e0e3a723e2c47f08f612f425c84bf025a09f413a81330ade0a2c11a81c903a2064c04f8023103e20743f788191e661f12640c1f3006e06ea372cf3d191909de13b8c8c80c3011c37286b700c1300e27285a495d30d5431b879c933b02ec01146fda096093a2b7cc8918da079462344d3821e416a114c023040e08aa10fc2071339000e6468f3f000500b625e84bf1086220415b87f8800b03546274003991e0014106826304fa00b46368c490452087c64f8c830a0e2ba4512824104860a146298ca1190a17fc26986f30ade1bf40d2800304ad00b60168ae984fe328a016c27d000a098c1068a25048208d41218c6d1906314c650802d0a12134c71d81a4944b322463681d9190115662ac82048df7320462381db18d91bbe01a80828dcf011c03146e18a2a1afe28686328a4f12ec25e84b9097e2ba45128ac720ba2baa1b8c321083109560e481f4844b07340fb422189262412002c0051919071e2478904833f12f425f9069097a12fc0cf8a21038b0adc570419f897a12fc15882b3145d0676120828a800b09f4002408b855e0a22032c6d705a5012e250863b1e6100166368005041a019413190550dc21bec3778e19190608840ce4005800a098c106806520aa1b9435b86e11c3200b40258ca100923204045823718a5022e02380fd00c1012602481c6809708e40258c80800b019414f802d04c6083482a86e50d7e022c0e286e11c3212ec22c84b9188e320c002819f06ce0dc41b98c9919260d0c20d811b18b5067e25c84bf033e02ca002c005010a314c11f82370a4e32820e2c20d20aa1b84377855920a1022e64f80650116021c131820d20aa1b9435f802d053e116425c84bf188e0714059836718b6061c03a807d023632641b7843f19250886131827f04ea328c642829504a9071625c84bf033f03ec0c38c5a8117327c1108c8280cb08341128c8d00ca3124114821f0115067664181c5191d022e1318c47193e320c82b85070ab2314c0cf8e3b01160812032cc49044a083464682a3053e08a410f8c9f1906156428382630052067437386b30dca1adc37086ef097612e4102800520da16041b3806500c20c8407d8c0308363262836c4bd0972174c3545057897612fc0479056980712ec25c83e707a20f8c60150578216415a835c0fb018d07168358ca10486091c64081c518a541ae2ae84d3040a314c00282410a4f071c64041c3809e008a025c1c30382149c0258ca1047e314a834cac5143e419e15a8ad0838f149c0e34225844a31b2832c5d32095418e2c584f8989b051424a8152844b09f46268225191928d622e8a34a0c3114433b505f9e0a132282ecf331319416e25c84bf030d41663a586eca0af013407c5055805a0672829cc89193a079c63640b1805e0b8438f80b08e431c8435c5051810e0812827c1851d9541360c182dea05700cc085902aa097157c2d04fb989563ee27d6c4ad1f5940961a2851100720c2a755c45f1d553f46093809700453a6e23090249afb11841794d698886114c2628e9b02c11e761ec85b70f3a19d42228451098a3f441d8479d8f361e7439d8eb50762110c2624d5799ea357410a8d9a99c300e428883450611334e2b28519043a1692666ccd31ad2355c0ef8ccc99a733840ec81e519a5338667081db1af941263bb8758a04f409c3ac503b895612b470f4ccfa07607a40ee8ccea07740ec6645047801a031a822c903133602a458250438a3206ea820ceff0ebd40fe0548108a07b40f405680a7124140f646580ab138d40ee0f18d52a073006409c50379b9e3e8a81ac03b027140ce24f80ad02b1056e053892682a30544233815aa0630ed423184c4a05f124426240ed81e603b4011502d807e40ae04780c6a053024c06350278eee178a812c4930989408e23483b0a04310542a8834e86c70d8c011501f878612240bb501d87d202a467c40dba02a036a80dc50d03f1036e06d8174a03303740708022a01f01dc03680229f9f00f47e7417f82fe403a7b6c63d1ed9405e24383a081c70c6c07183c09fff01fc7ff5015829605ca809c60f0e9d17262e482e0a02300cc0634abb95760dea6fdc3e106aa0c446fd500f857e40360728174a0170afc0ba50098af218ec32a436586ca1232755c49705da3aaa803c46f0f1d4016105823f2007192434150018afe19527ffc551082a0d422cac59504653ff66ae8d7f041e33d27fdc2111b353fe6020851d037d3fde2328ed89feb0cec22d4fed9fda0f027f8c48f1e0d3fbe1f08e709fdb091c1df4f6d9eda) (ReplayFast.packedGroup 6 0x15341a851838a8e18ca7b7cefd1c1603540b2816308a63dba26cc60b0c1a1362747c3f11d1d4606162912d21e93a3e74782f2a2ff0f644a9517d86c2027a8bdc13f03f945e67928c2ca2ef0fc41795173a2e624bc1f88bc8a2eb0ea41d2835d084145ce1f683eb127145c62498e4aa2df2054041516d81d20fe48b5c35d078545a62cf86709f830e941d3843d1f81459e31d849321c245966f586548863123c21851638c7645862bd86549dbf12ec76f4b1b9dfa382c236846916353f2e06a8fcaa2bb1354760508381de420a715c249049e074c715473fa2ba0f6c39f515f81aa1cfc8aec453076d39ae0508e6aa2b7173c8ab515980be0cc28abc35d07e63faa8aacf310495454e1ed8491098a1d4c7058efd22a30d548a2c0d5163540c636d8e0b0e761d4c8184c4d87d64512580c495160231328a7c3d9178545360a080591d55399e24a8e66a0ef0f9483b514b8b6e27628a4c24503f9451e6e780caa28b0f4c5ef51438a2e387a8a0c4df04c144fe0fa913d825244ee02081388343010c0d0513987d60bca7aec1fd1eba07d289bc23f0bf9419e1589066a26b0c446be87531dfa3f32899c3010e2944c615882b513a544be25680c10b3e440a896c19703260a3a895d0490bc944a636b82d0a087033c6f3406f80de410a893d0dd174943b620490ec8e531ca43ac51258b2e08ca891c7551ca23d127cacf9517b9448628b85151d6d447e06783c0a23b033c090511b89ca168a88cd11907d60f4c6135119980e0f64600511789e2168a88ac78f22273ad42615111809a008a887c2d31e3a055a7eecfdd074544360aa8f1d05a5442e1298296a21301ac8288120a20f052436e51058e1e094c84c446f88de1c2a881c35d07f20e9a880cabf05a541ce83985e6a1ff029c0ab50fd85623a7a87dc57b0ca13a8e7518160a1f315e425080a907d243de0ab906f8da21b54398879120dd43d67538df0a1e70b1414640d781ae1362878c2f706a143be24c8ea0a1db03040924b738b9e2dca74fc63b1d3d43ae06a8db0a1d33a3c87050e787ea1342872c141051a438e0e886eea1c3124c76c50df8b7e37c286ec5cf1be13b162bf80ab1d8a434286dced702ad43663bb878c9bf303541aa8df902ad435e2bc8a0ea1ab08dc11750d38856116a868c49d200118a6314861909f1433e050822aa19b0f8478650cb84020a62861d0c306f9432618983fb069538ce1738e32a18f16b47af50c5890e37c616286829a9b17042fe4d499a9237c46a650c385d6182464f50c18802384285fc6370c762e4a034c35500d141fe24e907ea17b072482d431d863a14ca313c6270b3619c285dc31b00ad42e685c8b8d056a2ee285cc2b1056e2fc285bc03d211542d624083c6a167121422d4d23808a348a858c041037942be2be85e69f0f0ffc7c3429d80fe07f20c6c18d031e0a72847c041211d42b60948260a15703d402b50a98aca082a1bfc191032a08aa1bcc37908c60dfa853c1a704554296100825305353dae1a08f6aa14704a414450a18a3206f284fc5650b414276300864aa13703541d950998e0a0a5a84bc03f1c3d42560e48248a127137c27685a09aa312dc6a85091879a40ba847c519037d42362b98230a11714740de508986360f1a843c4030b823e22842c4bb0626380a841c0f5004542066f58ea0a0ff18ec80045858b0a13e283ec2b905bd087e128821f049d41ee0d38824a0f315fc055837aa0ef0f345ef5075809e020a6fac3df05da37d426250038a2a412c80185a0928b0f7c4a24f6d856e3db2839c7770e253a061fd8e80a0e334d42678da2a0df3b1432a4dc99b923512762c4651d8941b618c8e04a0d334b482ec4cf1b2d37262678dc8a0b7069c0fa50558922130a828c0b7017a008a821c0e103a2410a822c19703260a2a821c31700ad408e15a82b3148d40262888e1e80d3109424b872c80cf1f643ed80228003019c00080689aa305246a85005858a3d927f7c0e91f2b0ffc7ca4fd587f613427e3c2c302e93f0e20084d09efb125c7e34f75a07a41127a8c49d20113cc604c90049d57117c7f74e7188be39c206fc45f01bd39d6307877c9cc30ae47b2435b85c60d6a395c2e30e551ab617186ac8dcb051473041a18a361b920c4c189034138ee22e848f1ef937be1408ff89b97094c14d8201046209cc1174dbd8b6e408c33c4c898c6e0ad474946dd852e1c2c38386dd0f2e32226d8cea302c50d8e1e283c306360d8a6b7c3d306220ec2667ce0b096e18ec73e8149089a1c32666c05106720c7a3a1ce5d08da1d0a65fc17902823a5472f4cbb8c7a1e7265acdbb1b9609ac6b64ca380f61552650cfc30f1d327e2518eb699330ba4173840101d20f02636c40918d9324e20a8c6c991f333c6664c898292321615b8c838cee31e622a816091130f8c7554885897a314a441c3c918b631dc44183cd07be2212441c88907a6220a63bc2e505d23d42636c2e505ce01f41a54c5b85ca0b9c73a4c55891e3c1451a4c5388520b9c22d4c519b6236f41328d6e8c9f12643278f0698930fa47ba4c4787fa37ba372c43d061519662a18fd48ca3194423286588a4f15ec2f1430d807e145c18645098b7616e427c44fb871e385a269c1c90515132e28e85130c6509de2b884f88317062c265419d832a082c2778022821f003c0654061807a410a014cc8d1e7e)) (q (ReplayFast.packedGroup 6 0x3f5e75087850f1e382c75a8e7d088e438217dc48908f2102417d80bf07451476256859f1fad0a0628e8280a427116c19f8140a39714048e55211867e155255ec355157a0eca905c50d0b41475e25482f7074145fe16480f723e51f163e28632a2c322144405133813a1594066820aa23710ac130437586ea1754195471f99da03f466240b58e3e02d2873c32701613fee26d911a9f870cf4028831e9ebf064c0ca824c9c9f0ad40a286371d1211547274ed3830a3f6a74ccd5d1ff635fa6d6c14d02e135560f281df1aa935966d6826704d635926d6cd6704d236b255dc49b02a9256e1ee915e92b31284054918f0f1e1b4c39a8aba92af16dc1ee863718921dc44aacefd1d1a3d7c4a9c4510ce9252625290e6928312848b0493587ca1322492c141006a04e2315c62b0c6523b610082308f6b0aec48a47b38ae6372a2e5c9250b9624d4347895b0f6a1ecc15c828904a61b74476891582f63a64484d1d702e91b7631e8149056e1b7246ac63b1bb1172e2e588d50d0a256a46ac8d50566249246ac92512121d4c46a863d190a051c76988ec921324242e5895312aa132476c846112821a5c4ab917f07ca46e44a4490992a6255424a88d491fb44cc1694301888a0c022e5c9530b96256c4ac895511fa23b49058c8891fb25642e5895b0c6e254c4aa88d50586249415981470512473c12990e1052e111438387970ced172e345895712a625544ac8493124a18ec1628fc3121248443aa875f1cfe2afc7a88949242a23b42e588fd1229172e3da87b3058a484c144828d0b8a172c12d825903a208e490084f8a42b052415891cea4270b1434191f305120a34078825903a608dc9008ebea4231324261917f07ca25042e7915712913f0e4a9895509261e543c787911d6a2afc7e182d3056223b2767c1c90499254e76789530d1a256a907c1a70cb207da4a9c95311da1e4c46a520d828a40ca905c14511a948261fa916aa3e308c413e822ea39b05f48f891cc92a7254c4924ecf8d3225624a9c68d12b60acc767879712a61a8c4ab4ecf8d1a256c159863d0e0e23540a38ece92a718f433c85ad0b6e254c16180f7203e133c7e351f1a3ae05ca7e1c4c922fe0f248f848fda34e401447e4f999f861d4a3b5c70f0ed61b5c74684451f31481e23083eb0bce1dec75a9138962b2c546428752a40b10b4240817707420e9c01f8f84a4070ad48cd8e968b1f163c27c52018362167411791ff8176030c011502f879a40bc7408752a3fb013c1a386ee84ef10a42158481090609da8fdcf2f0d050db61b6832505c1169610685a4a3f3168c8fbc4e50aa9425e28890968dc7165c1d241a58dc606928fac0130016020a12bc5ff04ad40b6816902b069547ce341848b02ed47c616485cf23df03dc80f4e339c66008c039834aa163039c20190b0a3db05048f5ccbf022247a60a58170a3cf139c13051519dfa382c0a29150a3cb01f425482f7081204d41a5812f1c6602e47c951e3862a0d328f0c127029d477e2478491092a27ca8eec1831cd9476e0c8819303e941063aa84c88e434104082400180021c8417050a1a14208c40db51d99bda2aba8ebc141009a00d47e851d5806e474e28981bca3a310b42138138a01705ec80550b19d2a05c4091814b1cbd0a0614090b0831714040c582e10e3a1baa6dfc3db236536ce2b6820a9ae336cc6b882651b7d473e3a98705228b2ac414b47938c6e0ad40a28ea305a611543c94fc39dfa3a341da4f9b8d962aba059c08501653c5e721854a9deb3bf47059144888712441f384c885e71dc43bd8efd1d6a1324179846308860ec2740c4b309223f9a55ecf171de90ede2a980811d010ed61db83b508a23e6a33ec0e71f86060423c8170877317048b6416582ca058c229845508d611b41dc8abd0cf9383606a81451c1a057a8e6c17d02e9472e19382e0a39303ec8b98bc707de2fb28e3c1451d453ba6774814b197d47167738f809cc7111473151c383063f6a8e0c4951db12ae60648ab8a37f05241588162a3570ad48d551bd80be1c628ddc0f5229d23de02f853711ed46e66f39157048a091c14651b79d7e43d2797c5470a823afa58ac1490c7a3cbc17946ad8d5a2c528d5ce8d1c1646aa8dacb930b6e2e3a8afcefd1c16457a818c6db20621cec22183b6a367124c2644faf87b63dbc3a98fae8f2b124c8b146218c421e527e1c1811f853fc622e8ff0886311742184f7d88be3df28d8c427206d32262498c88865b117c19645e18b5a17828d7c35f0ae14696249908121c13efe18784511f7e0f1a642c1491d1a382c31e8c84a1370ad42db919a9f5f03541ed91a505e6119c231844302c63ebc84d517f899237448bf473f81aa0f6c8d284c9055e1d4c3418e0b1dfa16b439f5101a2021d7a8d6d02500720c2c28d8632a357058c0b2846d089d46a61f68d7ca34f0a4416b51a587b613247b78752a34718cc8d0c5fb0bea0e92600c46108ba30028cfc541062a0d228cec5cd078d1cde39b87108f271e4c387519b9c163a3433c867b08da31e27fbc51d0c551dae15a870f0e2a1dac7468eb51fee113a8ccc60f21f5465e02081bea32b09ac6ae51938aca168a8c8c2e905ca0ea28c7c6370ca946362e7916ca317144c0f78a1a9b7b19ec2288dbca313153c41251878a9e38a28a7c35d211131368a78c4d1791453e1f5914ea30b) (ReplayFast.packedGroup 6 0x21246e687ff0d1222546a78221110a225a344cdcd0ffe1f5c4248ddf1122126c34486a7112e24144494ddf90921a9c44982e51f722254347889704421ffc6e6c4bf18a5372672881549b7b117c72e4d4f9126352625c8c529a67120c23e845a9a5f11c42398f0e8bbf11842ef47218e421312694c04123a5349e2558eb69a2b336c7d3808298ab02b462a45858b221612676c5631d752d4602081ba969b0fc436f4b498d963b822f4c22d0bd2323a5a1c7551ca23e5a59dd0e1088a3dea59cc20b049d2cce1ec85b71f312ca60c288c6964f1a642534b2581ee3c92591c1d91b1d186630c9234961f0ad4269899b04a62bf631e9106935732143658eb2921b18f469246ed89120e82253c4a716921bb42478dd10eaa39444d58eb3161d1c7634782fc8ddb129c5a486ed121a2d0c4d58b0f028e1c74599882999da110a38ec4a7169212544148b2905ee357c2538b490dda243424a8829165213247c083db0e3a2d3255ec0a9088620c66f6815090531bb448684a7169246a455e8813106220a255ec4a716921bb448687571e6a0fb4230842700be2af43af8abf0a6e2d3409b8afd0d4a469c17e4831906226aa55ec3311e360c3c59c8b3a9063129c8918b488ddb26ac58784a7169212546af84a7169220c46e88ed909922d0c2308b2900fa479459983e5079a2d343768b3a8e3b153438e4a43855a362241ac1490562125403248339db2111c73e48299f3e290a253c4a710520614486469d87ba2c8a253c4a7120e10443518b4d1d962ccc1f085a706421a345a8869d10662cec33e8401148638446a78b4305da35242ea9202906716dc6fd873b0f3619e431e8b0e905303ec253c6a705fa1a343518b510d3a129c74b469d85662c3a253c6a705fa2d34486843516761a7452186e7099e129a373c0f71f8d1a766428b0e894f2c3c169863d0e1e349421a85ad16760b0c8f744359d1a3bf42db83dd1b7910463538829086a3d34736869d1342231c20884a7055226ac35189a90b4e2af2208ce6d118e3d344d08fd509a2268c20889a90d32255c4d5469d8b1a0b3c75e4435905239b441486e71e9a032475e84a70d3a1a1c26889ad166a20d4419890f148a0b3c0548435054a33ba55ec3e90af23722373cf4d0dce1a3459a46e78dce39b4346890e8dcf2c9425386a31e9a1b9c1fd8d3107d21a345a746e781f6169c3738abd1346345459d4abd87a22af434689ac964b3f5478a84d107921a344d6890f167a2af606a8e0d08a62af2591c2b502c925561e785790c6e463c2db89550f0925668038f5082cb16dc1da80d502c920a641489078d4e0bf2414c6a3133e1a6459488290d1a2c9c4838b2b10562c8c25284d107ea2c942db8d27160520ae2bc83e912b120a6593899f0d322ca416588291056413c59185a70af2351434682ad16563ba43c98a369a4f18dc1598d259ce619e268fc2b305a534562bc8ab89a27064c0c881f6957303ec55c4161828a3d14724816099db37b47704cd1895a377a3b7c4990edd311e69281e71a252ce625d845a9663139c13082889217023c6e6476f88be3c1a3b4cd5519a11d9e0af87530e97111c262471d988e2cea376c54d1f191bae0a28e5c8dcf26a44858b311672127c6fc42f58a1a17a42d1421184220bd468a46b7807e38f229dc5111cdd0bd617a8d2f1a5a083428f8e2685eb084468a82f51a6634b4292c20d0a26389a17acd2d05d6349c1098211041a0bd419383231a2a01046f7827d19da33146988117019203141ca80191d6e04e217acd2d1a4e084c10882f51a2a33b413e876e85eb349c10882f50056149229cc74b0a7514960eb85050426345466281ed1a52347c29290591c1d0bd610882f50a4a345468f81ed02810bd60eb8d2d0a0a349c1098211041a14e468a8ced1a5200f4662853b0ece09f417a453983ae14e42828d271c1e1bac3b387690e3a1adc170836703ae084468a8d1f248e07b407d86e719891bae0eb85050a7514e628286eb0a721bb2694c20d1a2a33b468480371a510bd638e802b064e0bd48e5842f06ce04e4925c0190e0534a60858f188423084469345398e3a1d2c170857d0a71083e694820f1a31416682c853aa48f4924923820d1a4e33b41078d2d1a2a14647135249841a0322923c20d248e032467652479a6a084c693519b807e432278bc1d11e2d06060c09242a0bf3e143b14435826616340a0841d00e204b421a4ddb82f2490a3cfc2b523351b7e24a8147014e417a36dc44d0896376a1dac6df0f3e1b6c39d80d50b6e0ed233dd2090b5a19ea227c7970db218f42278e7ca39f051c8e74e87856a466c7435245902a1bba921c0e51f8d490615a923f990a3a5a91ec1491d4548ee03d811ca47318f433c507986aa41e27cccf99146943a687482d2a46f051475182d308aa1c3c3888e8d1ca23bdc33b52358c863e72800c4a12001485e24a80a7242d48ce24a8eb29e933d2432a50c38da21b5439887910caa194423490c2a1a340cc23690d0a46316b480f522f853e0b7a916c1451dc148ae2458170a45312ac2465227828a3222912ced71cf53dde22183e71eed488e2238ed8a443382c348521f8d96394474687550cee111476c521d82f205ca90dc49b1d7148660a282b502ae1b2c7058e8d0d2211547bd51eb82f247aa90bc721099137e60a280a907a237e290ac60922e1)))) (q (q (q (ReplayFast.packedGroup 6 0x12e416590451a9218cc351869114821e8c3d284cf0552365c64583dd07de116c51d8313146d1e9625284b902823d3426888190dde47f440a8c7f190e076463547a38d462904593864d0b4e28e42bc83e920e1141e58788130a0e1e8c0c284110d46413c0c08141148228e431980590a6e0f847388ce1193e28f23d1c8e10f461e94348c2c32399141e59386330d1a14d43518b290822050402c8e0f209e01ac6708c9f0a0e1e5c7288f411352269475589a08a0f14d42088e27056a2c9c31b83211ef619e422a844508a216b471e83c908020cc428387231ce2382c34889a09c7b12e4268847308ea34bc22d8f89063d389e5a78b451d562cd263ccc791ef5383e4878793118d2ca6593818516521e4c4874b0f9f3e1a345938b0f09422d04522814503920554146828b16221b2c15782530c7642625a0c68d1f3e2c3c59384a10c6e0724146828b055e094c91b8a33028e3acc7aa8296961f26b45878968966f18f4159830185a23a2418087148a0f2d0459b85b71689069628381a50b0105b60b68113030d38361a18f909bf708f41464df9855e0a326fac55f0a2a198c2d14ddf8c123aba6eec20d16a1363e121828884e709cc1454d79884e10b489d4d738072450a6b8c50d0bee15520c5c3270315359630f86329ac300cc214842d011e44426a9cd9b19ea084c6bf4d4f9c2e0a0475b4bfd87da0fc45fe4cf188be33c25fdcbfb07d20f944a14bfb927e0fc45fd4cdd828a36c216ac2d51c9a19e266ac3f5030d10fe190843e962b1aa431886708ed70ad43b5418b8056062a0c4c2b1162900c601881888d8312743604cc98942463a64cc0711f7914160c1923a86db14141b640218922008217ac55f05e9324e64c800480c3089c0304621895218823bfc6a50efd087e7af821e98ef12ac7e04c6d87ba3f2a590c4971641316e0609124989f118489c4c4380fe408259cc14521fd2c8e75182d3088e3a3a574c149092601924accdd30b93074c146450b80663c620c4c50b0b9206224aace410acd22a64548ddd1ae622a64548cd503c6363a454c1e103be337244bc8a9112e356c0f08d609153354c6b981e71af1225e0ee8b228dbf0f6c36f46c187a241e235dc6c10d752256190831e9127173c8bf488f82f60502441cf3b0271213e3658aba908f029c08247e5a1b2463a002cd49000905961ee816482c705140b146899ca22aea1dac3dd076900163448005109d1f3624e89548d1337343f28005108e1f34442800510a61a244418005111e0f3424884c90ea6210c84d885e911f223c002885e911f1a2400288450d36215a441c0050fed21960f38cc8908b124457447e58d1200143f287ad0f9a214c1ed88650ea63bf4705888510be3f2c422486585ca28d44268fb92366215a3e6c0050f9a1a94421868b0d2e217c42b9227108b37343fb47e5898200143448c6d108a11841e987cd0fca13143aa8e511b9a3d143fb48618a6e3c6a3b3c495028a0f6c06a903122be1d9a40fc6090ff120760bc8e6c8ff3128455786d50f223a823d9c63d056616dc69247b182f240321bac3d9146a1d5c79a87550e5e123c230831106aa0bb41ba91348dc718ec259835512b11b6e20780c10dc513be16391f289d3029c782402d81421eca010c45d1be900763128ec0802f35946b84005805a352436d8689003a005c01087b118a637343fc80f9030e0012010c6a5005a0ae427784f308520084173801d09d2005c39e8c531b9a0a242e880f904c2000c59c402d9a921b6c344802d23860ae40c186a509e6008427484e1051239b4130827b1003155431947e58fca1f7c250849b0ffd1f9624987e4805b21c4172802d10f23ee4436848f1b9a1fe44829160805b21c4016886518da218423083d30fa2124c8ec84c4805b21c424983550fa2051c40e880102f242443fc87531c1635442268691005a314a40ec63b10e211042308e8110c21e146498f5110e920064008355092642443a98d511886314a400cdcd0ff11fc63048ea08db735246e688010fe21a2421482e7103a1b6c39e88b08db718f41aa81490966207c3ff849d0db5207e31e8355029212cc24b86da903b1fc444787f11b9a200434484f308520084173881f11521cf462988b10052426c130883d0e1e134c8d3881c903f373440087f10fbe0b2c344801d002e207c0c380f90f7203546278c52903f0b94174842905ce103c63b88ad09421cf462988b108e20e8c0509218902305e47ed48018fe2352440247f18d1237343f882e508520b9c40f880d1f7220046e887531d1a1a5c404883f0e7a204241fc2b31121207e6e687f1107e221440f483f85621a246e687f1162a24141ec8883091e224a40fc2b109e600844348c530052098441f84d3103e0a4474847f18c76124c44287f10562052474986d7112a0b4422390e10ea61d5462987051cfe00a414b8ea104ce20fa3f8c8850c760b9440882b31d0a1824629847100523adc3f88e7510012256158923c910f0f34740875323651f9624a848f0fc9220e34483d30792220c62d888691270b9444f8fb911691b6e159844f0db61cb2448c63d0b6e19e2434c2e5114e3ee446047ff85ca22b47dc889a8fcb0b940088021003a005c0338fb90fc91f5e30490ee8d13353c3eb868910d20b9421482e70e7a373444b87ff244e352c44a8fb9112121260f991d48d13) (ReplayFast.packedGroup 6 0x3c6c0508573151e0fe41d24ca380fa328a80dc63d0566473a7fcc14721fd084e109829a9f9718f431d8c388f070f6c2624639939600b43c18baf1f9618e45d98ff9058a2ebc5c59005159212542e58f810ebe2afc8d38b5905121d5472883f1097a13047a28a5f112609d46cb8c8b08423fd4806c27b0c653fe61628495231a1ec45d28a5f07b23fce89184c88c732ebc5c5849509823fcc2e583f11f021d543af8e51157e3fe452f863916120b0c3398b8b109a212c7cf828d1592074c8d38b590d52401e256859f0546187c338848b1dca05dc265823704593fe65c58baf028a0ad45914ff39fe6376c52f4ff3892a3fa615a876b05a53f2e7e58fd98d1e2eca7e5c2b9109a212c7e5891514bd3f2e5d784951e4e172c1f884c90ebe3bfc3ab8f350ea63a3477e8e0b18da2e941ae8baf07e20ae48dc828d172a07242308ac90a6e017c34d810706622ec406786371f7d3c9e5d7849502fe477452f8ff317293b9e8808f808f071a2c0168bb31e4e12547e58a5f1096213460c85cb1dce13243aa8e510ebe2afc31c8b090b2e0b0c7cf869715920a345d881d10f053b9e1f683db1dce2e523c1c84d1096125426091b30eaa1d7c73f8abf1dfe39ec3bf8609172a18cc02f85fb0f063e9c66d4fcb9e4e489c34b8bb09e4f1a945c54ee79bc62e9260cc40f1e55305e1638289164e1a0c2d685e50a6a3c9a60ad0a31249304e1f883db184d2fe626184c914f60f645598a8e8b1f160c2c74bd18db61d9462d4b9b878e00125b7c3db180e46e461341579ca239fc0ab865501424232596c58b041208c2572c75523812a1687f846d128127ce1c88232911b03dc1274203840635fa445c0a702a100b64458bd1173600b460c82b31f96304c31e89f323be051c90f815491172b94542888d11161ed2572cfcb182600b460c8b9b1e6627ca016c02d150a3f64572402d805a2b963478bd0805b27cc016868b182900b63428c171f96304c249802d238a172c7738c4f103a2fe2016cb9b058e1a1460b888d11162b945b78ee90b960a247e58c13028e18ec2498b4d1f022cb43a987550e0a394473f8f97005a1952572c29115c93f2e7e586a717a13f667ec8685182d3f665cd8fcb18263f561588ae895cb40145724e4782fa391a7e5cb9b111a222c7e582b10d222a127e5c2d30e2239444f98aaf0d32305a7e3c2330456448484f4fc1856e2242441c13511053ef67fe822b10253eee01e91d29afb0f7c6be4f8da3be3b62071c0e306ba3e327d2c0e708060b0c2e0901e9f330a4459b4f8d8012004c0654cf1a292047a57fc2e705d20efc00245098126082a24bc49719e1043e2e080050a11006e00d810e80d312cc0344af7884e48a2518c4f51462008a147c25f051d28c612f8606803f2bec57f899915ee3ccc518400f801e007c09c4f63a3a2116a7aac015001204e20bacf8502e93d2668e91e09c330f841768378809338640244d35842234d27a3cf611ff2349a413c827001a45027a0c4df21593ce67fc8eb6801b006400680c49a77055c690cc850d95347600590389a2f42b46ac4c6f84ce31ba623c037036d152e00a854a83bb07746238d2083bb077469d81d91a3907760ee81e11a2d351e25284d09a730fc42f34d378032411a68ccd191a6e13547664d379e0e346669c8d3704ca099c6a382811a313c9625691689e431e3c36981509e0f010485684df037932861f88ca09e0b12a475b4ef38812167c1d24ebd8b3e12b48ba4ead89263d441f28fe886f70fa42bc837a9d1f029c7904d9186ba3ce2358c3e51ec518e624a90ff05a6485c0a186b08aaf18e42ab86549b0f3b043048e4c8d63033c3584783820e0b4c06787828e971d5422146c38d861b1c70587590e96057a6c1c2d30e1e1c5459dce8d1d6a2cea6b1c4a107d202a42bc837b1dc1356e78b828a8e07373c3814d599ab635646c382651ac5356613582671ab1356e6c88d5b04d2360a744c68b148139ce0a482b1225139761618fd89c9b12847a34cc5998a04046844c0389b6300a724c4ad074d38f62548ede86f711ac2368f4906f5389e0a390f89c1f051c25090db1ed131fe856801698b3064c0ca824a8caf1b2c22392208aeb15d43068656969f117472e4b418af22fb237bc1910a3e38543c384f88de712847708579015241ba359d165098917fe2288fbb0ead1606288850f1d6d156e6f68503892a1d320c7c18f028e124c2588e510e0e39fc39690ff1dc20a64329865505c6156c04682050bfe140c37986f50dee1abc1ad86b30b6a160259eceb314c52cd6296828a96572abc7aa88d49653272c15889768e6f1cdc16b4b27964e191c8564b278d020a22587cef1145929161158ffd094d28ee28c901a946f3c3c18f482f845a3a64253482d8e0a1c3a3d2cd85052a35fa283c42d2235104628390451a921a343488a450822182459389ad094243f458845078a0e2d0440947a383923ab414646e587ea0d747d284c68a0f2c9c32684110a0e189416582ad208a352434887a51de5141e28384110c122c9c416882f134a1b943488a3c8a0f2c9c24c84110c1241146a486910f4a28cc1598e9e8823141c3d18b0f01f612e43468a370822050462c8321248928de3518b270c9a0b2c26782a91b2e1e945a783dd07de2cf459591b907d22cd23d2c7932482266a3d1cb0f0a0e03ec4098b270c9a)) (q (ReplayFast.packedGroup 6 0x2a622d5c3b305822ba406d802d15da172a20ccf33185d0ece34d82c107662a6c5d78c3500961a9c61743b387663c9c3538bac8767036c016849f07662a748ee8a7b0b561a9c54c43b38582036c01686a71e660adc31e849f186215e432a87850e0a0ae455888d485831a6c35380db058210642e5802d15d20ecc5d68baf07ca1bca1d9c0a91f2e39443aa8e27088630ba160c4190306036c1d98b2901d20eb4574802d0dc62eb45d78bb3172a0b0482a8755151e2c249178b27224d1b8e24f86e315dd2ca603e8f8695df1a3c61b46e38c761b8c16085cf049e08047a887850e0a2ac414d46e3986630242d5d1151ea111261f283e118090ece01683b3184a309c5d28ead18510ece1d984198d1e30e21d9d1dd03062ba420c8fd9005a2bbc24f863b076630bc603846118ca40ba1d9c3550af23d443718785089232dc65e8efd0b5644741d94aef879a0f3c6174aed990a2d22574c145028e297a547ce7f1ca2434251ed095050e42f41038259201d140e0a3903281b71a9c281836701b62eb24fec5d91b3126062418f168a071a9c28146df82a21b1636281088d670ae46c946398942250476b90fe8a070d9c06d8a07113622643478c330a06050434d803518622adc3bc8a988a0718f40bd8a99056e0ae41448253220d0b56249863b0d65036e0168639004a140c4ed80db165225dc16a868515d2282a06dc0db1e460b5206dc0db1412140c4ed85cb0dbe25dc594814916451b7e16a82c701b628241f884bd0fb21f6c3428289051a282c24991b30eaa1d6473f87771d42458c60b88930c12269412d82590c6640842418f2f1e2d140e34782d581b6140c36f81b5141a276c159863d14120b0c3d885cb07e23e7c4c7898113ce46e44fe85b705e60b542f282910a6a35944dc498187e211848d4853700be1d4c3ab8e8d1e6a260433b46df8dbe140e5068977056e140c91f89da90db32143a99177088e111477145038d36140a435c2b9209920b603e90ec81b71a2c06d89db141a0acc34b8d831415036e06d89770dbf0aec3ed87d91229036e06d869f0a07088450540db8d262832012c639005a2a3c281802501b63c8c2e584951126304c6f646db905a0a5a06dc0db0369069625f904518a63ba206dc68501b606946ed8f9f0b96051c24a82cf169a029c61b85bf8566443a0d2c4951bb6172c16184bf208a314c7cf828d03a6401c0d28c3715de2de414891c4834b0acc59b8ee715d9036e06d81a505fa2f9c5a68ddb0b95036e5f3886d10d62fa40da80db0b9613be8ec8cd481b70b1c0bc80db00ea05020dac4c10d5106963428be7092a2fac6af8495098633545e28c010b9500962818a8f0c7200b42e986db0d2e0aa436f82c7225a437c59285bf0916191c593800509de04b41318f311cba0a3401281d30b1e3afc6ce8d9b1afe06d42ae8e99034a357236fc697147a2c9416187b10b963f2c5a286df18551b6e281802d0b2e1b6c163912d21be2c942df848b164e0014277812d1cba0a3406181af21a91b6e31c8ef3005a140c36d85cb092a1a5c59282c31f9630e46158d5f1b7d3f2e24a82b3203613241ed8d8318513c6e1ed84c89de700b431c8503151e1b6c2e584950d2e2fa46f4875509920f6c5928bda82eb40540ba4cd5892a3e02600c59f018244bc2048e4917b60d4c65d4bf9814e443a51ec2fd10da21ac51e46db8b2e103c36d80c102f2300251ecc19164a172c36f8bda8a072a3c31c8147092a00b47798fcb0a062fe469e8a9b147a2a745a6863b1282172c78d878e97f32fa45f382fd0c7625045bbc78f0da62aba281c02d0c722a3c7e58ef30a062a6c54e849523b23e045fc85ca8a0700b431c8a8f1f9620d42814aed96ee0a4457645039de62fa4537886d10d6140c25e901f1fa60abc144828d04b2096c0e481d3204211dc24184870c923afc752859d0c66151c2888f170742463466a90e4a043074434191810472480280fcbe90c762f9c0a38495164e0a9c7e982af0d060a342e7823917b6055c1ec90409fa712548ec8ed9088e05827e5c02d0c722a3c34285029de71a2c2814dcd88ee121c1d14d3d85620192419c6cb1ca2382c3aa8832980339b47e58d3c8a0712542818c01203e20d454d8a9f147a0acc5a682d30b963c6c38a4c01a03e1a5c6e68fd5153e2dbe1598d828a07300477985cb028e12540aa8e510eaa13247c0850316dd3bce26086a9208a0304256859f225e464481084091de63924240847b06be1e1c6ff8fd2a043125488c8ded9abe1322600cded1801407e5378f3317d5300626081870b96051c24a81410d2e37340aa8e510daa1d543c88ed909923da41ed86090c66153c2a685ef0dde3004026914e9f9704940909025226d37b6060840f0b2e37b47e5807d0a9a047c89b91f09f971b6c060840f0b2e38548d68c5b045e047c13a823b051137b634b80c1081e165c1538bd119e3153c03d8cf10bf9373661c8f3315392a3e3478a8e8427084c32a4a8f805a2a3c31c4d3d9c2a08ba547c6a50d362a3c2e590451bda05ec4478dcd1a7937b67e58495153a37b454d4fcb892a3ccc61b8c391bdb0fc48ec84c8951f1a9434d817f03063f2c24a91dd238605048d68059151e3ccc61b8c3918122abc6f684c29e373ad45fc4a8f828e125454e8a9b14f6289c23084c30a6e0fac3aa87571ca239fc79a81590caa) (ReplayFast.packedGroup 6 0x72487242f9831a1e4c31b849b0c1e2c6c39b82af05220a340e48a1e85c706344158793208a12e4629869114b6129431b8b0908220b8c15782d31a4a1c442db8e511cfe29740a88cc906ba0fd473542e3894a0a3414481d10392074c12d8a8f05c6101417c42e3943e29641f7805f099e34520c6c82b0c6e12d424d8425028e0acc4868e9f221e0b4c2d785b30b6e182c30680a30e1e1c14386818d05c62c6217cc2f901861d1236fc089169a26ac36f82b311391b7e82284b918a61a443c988e482ff1d2c40a40898f7e2d344d58213172e05fc04487c10dbe223a3e0c49b0de51b7e24d86de8e8b0a24146825b04b2074c547802301760be236fce27151a12940a3863b0c72104425c8c53208a3acc3fc8e510daa182438887910c660b4c32a82af0ae60a24146825b04b207440e987c1145e43945408555099e0fbc02f8511074a028436f4089972e05fc568808914cd1b9654782f88113051487c8ba310b2217424d81550d9e1b440448f350e8a1b1c5d591b91732300422f83ef00be14dc1988af906ba0fd4187911e82ff12e4217904518a6134c0e48253051a0abc169870f0e221c14728817f020a23546b1841116c2299c5d1905b20f6096c0a290eb0102150c2a48bab151e1b925cbc4b9208a314c34847c1880a47fc17cc3a5074e0be47d047bf9356084c4968b4d0f7e227c47a47bf8f821efc34846e5894a1b925cac3f51ee5223e52a888f145d2c260538f2112812bbe07b916a95db09d474149ab8426126c2178b4d209e06145768ed302822e54736805916122bbc4d58bbb17422b3c5588b96801f003c8f68f28972b061425c8b9495db2d3424d8aed174a0acc6eb4ba5974a06148278ed3028239b402c8c05180f1e4c5314c058f26296c50f8ab114b12bb61098b4d174a0614827849b1da60504736805915da05140aa86cf0e8a1bcc600cba31efa2e625d2c185097210bc5cac67d16f30694492881d085a04a46ad4b779546117447e4b4d84262d1616586a8967b0ac41694b298586406a576caed15512c6e24d860f1cc62c4a584cc4118462bd45588c1095df2a9c5458a2d156229fa576ca8d145e2ac45404ab795763c748d3495b856a48da26ccb2721bd04163078e4c81131b2c25b84250daa1e442ab86d10d8e382c06a895b0c360f7477a8107163616d409e813b020a022402e84d8956314dc75546db8db60b4a199c53706652a3e2ce906287970c441e580de82ff394473f817e94f7129451bc3f5098d2876163828c870b0e141ca848c922b08b47dd8230902f08b485b823084271a2c1094657828a195a109c68d0425195e55d86571e251fbe2e780051d4d09ee7a28b3c8427084c13d82cb085e1fbc0c382c518291fbe21786a18d0a0b2c1538b2705921a0c4498885097a41148028289051a322c6c481d10472091478b87631baa01e466b90351e0e3ef40f28d5c8ca7183c3fc426f8c1e09ba13dc213059608a40c382c5051209d46964229858e0a2412d828d208a221444981d103a609ec7d982290c463afa13dc4bd0b8a09147538ea502ee18cc24285471e2d08a63418d33090612f43198653146d084e13d87ef04261a14791845d1a961a82109cf230d0a117424d8ed90ea61d543828e511cfe0b14114828904a63d145538a631d1218ec7cb814704251fbe13d868518763c8c5508bb505620b1414482530fde23523c4c253052209ba0eec17910223ba40a084e309d6064c0c88ca303ba3acc40b474b890a05c213dc49b0f12117476c87551ca23d1422e849b1db21d7c55f87551ca21a14791827b200a1d2c8d388a3948e2abc529427b88ba126c76c87551ca21a1479182cb04520aa413d88a19d66299213dc68504523c8c557827b14651e2634282cb0f12401416288a1054e364c1588acb1de22d6a450c2c50d0a0b2c11482a911422edc1588d9291430b2c34282290552227c585827b8af608a4162828d051212f462990451916366c2d3918d1e2e09ec32982f50c6508a6162828904b20a340e884bd18a64114828813304ea09e411446519dae194244fc2b111391e263428f230596126c5518a61113a0abc8028a29113e1e241538ef1149d227e79186851546298451f8b7722c51e261448259051a07447918147100a200c8288aaf0c761b2c36a87050f221e246e5489d85a637a4388488f8c1e469c72687108fb7400c35f474b945228b48098a1c8ca747ec31944d989b2194a379c2b1028a4432350caa70e862942079c40b01e6008a2ffc14b206911260a282b1221d0bee90e80e500de0bec3b1417f89422a1206dc17f0fb61f6406d87b512ed036e34d86a501b6172c0bf89cb14121a9c3478a0710da283206dc18302fe272c50480db005a282c24e86a723ba050434791c3140e279c2248059141a263c23090551eda14dc2ff45aba05208b220cc57d094d0ece728874a8583314c48a417f8d4a0ecc160817f113e2274723417f876630bc06d802d02fe2af42e543b385820ecc425884d0f690ece34d817f0582036c01685cb07d202a40bd888f006a0ecc45188a1156d0ece0a3849f0af243da0bfc17f0583036c01682c10766172c2d58baf15361bcc35084188de72ebc0548c350dc734847cb45ab81b600b41d985cb15d216ac37186a110522eb2371c3e90de62ec22d5c0db005a0ecc2e58ae90b56389c54e86a11052))) (q (q (ReplayFast.packedGroup 6 0x37445948dd10eaa37cc728845d093639a40a88abd086618240508ba105d6468a0abc45d09362efc0a387511d66308c7288b250eaa1e0c61640e588ba43843aa8e7f0ea63a34382901309361094072817f1cf618243bf863316aa17ec1f68d9681cb117487087551ca2404c5578b60811300c40448dd10eaa394436f842f1256215c42a81988113117487087551ca2404c2178aaf122220dc41c819880630b2c15380e5006230fc1678bb68063126c04486370062051c1598bf916362bec74e81470e0e432c0ab403181122d6c72b80308113126c5bf8bb90c1e3acc36787010111039621780e5115a22ac0cc895e81cb10bc2ab85bf05662c6c41e883b122e3cac0bc80e523d605c42ff811c8b7f376c49345579bb625820c7c05f192e3f820bfc637031d03ce25f840b01e605fc011418f828e0acc14b818f0cf109c625f855684df33ec3198f170a8a17d413b403189361d0c307845f1cf61e3c3c586d30e921c040a8843704de09c405380a9052200c217cc3e300be40fa166c2cd1d650b8e1598b1a84f70acc595426d84a60be20ccc4bf02f232fc5bc814b1f91003e2978dfc800f001c34c800f042609b413d819905c637443af8abf05863e7c80d8acd234e2d72171cbb5059f051c31e82b315763b44365427b8b7e09b6136849b059e37443aa8e5104f50b3e4ad8aa084db30f46a58aa8833330f46e887551ca2126c7598bbc81a71b147fc408985863e7c144878915e5003e0038699001e001c10980d30332022407d849b085e0b2c77382af04da061c60a426d89363b9c15982af1ba21d7c55f87551ca23e7c1368abb234e3bdc0a1846b02ee1e7407b8ac684db126c77382b3055e37443aa8e5102aa050c235846d02ee1e7407b8b568333022407d842f059606640c3892512b604a453084d3028e0b8a0ccc2cf05860a247cf828d04a60be45ad8acb0522469c3888e510dfe054455d826d014202a40a18199173a05dc2cf90d485f3051c31e82b30db50b3e07d842f05960a947cf82cf014e33d40069034811303ec24d80891ba23b9c3aa875f055e394455f8f45051a072439580a4811310bc16582f9030e022449281c90e6f04a4145472b9ba21d7c55f87551ca2126c7cf8eb30b5d0be65dc8b7f028e2aec7288711234e3e7c57940d3801e001c10985bf05f21cac24d80d31ba21d54728895b1dce0acc4458a3281a7256c51f80d314c10be617c872b85460b2c07d8449830e34b217cc49b089237443aa8e511e8a0be2224cbb9154a2d2c05384488b7f00a42abd04503bb314c30640d3814e051c2df400f800e1a64109849b085e0b2c06981dd1ba21d543af8e51157e003c3958187124a04a475984d30aad1cae3aa8e510ebe2afc7cf85570dbf051c55d45579222469c47c400f84260774217800f002237443af8abf0426155c68f8b3d0149155e6e8875f157e084c2d785570d5b287c8d38a468b5f2b448d38b60801f10bc0bc80e502e2052c00741dd83ba249c48b8961028e2aec3658e51190a1c4447791a71f3e23fa0eec42f1bb607740a3801101120acc91f82e3949e2adc51441dd85962ee453090b9246d004603d81c9227e134a007c179001e004409c40d3800e084c06982e30aae07742d7468985860a2414682590cf7074482f45af8052314c8228dd10ebe2afc2d7860d85860a24146825903a204cc82f45af9a3e23922abc45d09360ad447e41dd893637443aa8e5103ba187c2ab82a31ba21d546f98e5108ba126c0aa8ef702a23acc219846b01420bac3ce851d14ba296c64586cd1fbe29622abc4b70052314c30c90451ba21d7c55f87551be6394416582cf05a60abc159828d03a6117424d81551dee0544219846b015a0bac3ce8a5b14ba12b42c38d90896f01ec0e48f5c83bb00a462981dc85c7034c6e887551ca23d140698dd10eaa394424d82e31d6624b2171cdd10eaa394424d82e305f33acc53342e383ba3acc42f40d38596126c06990b9246e0b2c24d80d32172375c5dc40d381a6187c53088ef154a051c159863d0c660b8c51f910f121a02b42d685b7150e45b454842e38c32051c402880300520a8c169910f19161c3c0508f0f0e0a374c476829881a7034c4938961031b051c159863d05860a2488282d281a71ec40bc80e5055e05c40a1910c81a301ac0a040a594aa469c5174089954a2dfc5798145156d001e044800704262d345dd8c41056622cc45a82d30e1e32143488aa681472eec620863d1f3e2a9c883825309a5001e0448213169a26ac0518147000e0acc16986890e21001e0518963116e22ec0a3849b084a063455484b7056233748e3844905a6034c06a80d1027602a4052870f0e22001c6678e7f0aae1caa0c6c8b9117a1a42051c851177a214c3488c06811302245a689ab0426126c212818d05c6051c0518147093610bc45f88c10d222aac158910f21d636c405080a9185a033c07e80ff18460fd41ae8de119b612948d683a285c7084c4d58b4d0112063424d8857177e21543488a650d3a2ea415a814505a636c4751910f0e1e033c22a80a91d1a19ec5d0418d92ca24ac3dd87bd05661a4491f88f2814712d4159863d121a443c1698bf90b5e16dc05480a30e1e1c1438686ad053102265a689ab01121b7c0c68793105618dc25c904518a61a4452d82f9148e0b8c4a48f4d14ba16dc69282af051a) (ReplayFast.packedGroup 6 0x2b3a2dfc5ad0f3d0b8e13782b505c616fc5788bb705223b222dfc2b5028a12847278dc90522113c56543018d1609bc3c58495028a1ffc36b82d106022e0c1488af486031254180829115a216fc8ec86ff15c50c065b084950b7e476418047ff85960ac41538ad11de22d823c5cb7f187e2bcc148878b05a21c447288aaf17711e2e16590b88e2705843aa922286033b642308b6c8453060411485c50f7e0c02201c2a71a590c063898403092a1e2c13787ff166e0c0431b8a648fff1ffc3c18a53052228b23ffca1f0522291a3c5c2cb055e0acc14681c9054e408c7788a1e8e57001425d8c52880712543458a550e5628bc148878b0ebe2afc16882af08051e2e76c84c908c20f24540807d0a9a3c2467d472b8d162aac24a82cb0f8a182421e8fff1c9a2a043aa86ff88c23b62201c28d1556295421382cb039228bc14886ff054e299c5e88caf0b7e2a3478b8a8107be100c6db47138d16293c5518aa504de28a4148871305a21c447288aaf14c11c4e1598a608dff0b2c52145c585961aa43df8b27097a060411485c50dfe125421382cb110a411480282c51be20a24153828d0b9e08e475487ff1e2e18cc26f91e51e0e412c7a289151d3220bc4198b0d0e262c1237fc2cb0dfe1aa2379d1e5210a2a345258a231506469c2db86f28e27125439546ff8dfe201c5538a51164e12f421382cb200a0b146f8828d054e298c51585cf028e18ec1488a931e2e32b48f2888715111bfe593849505960a9c8228885097a109c80282c51be20a2414685ad0b9e3aa440182391e2e3b0431990931e0e24544178e990dfe28e2379c7130e2a1ddc75a85e5189e0f6453c91e5150517165a281810f7e201416582a70b8a2df45db82b1200a0b143c58af08b8b12840c082290f7e2014822888505960a9c59384bd084e40141628df105120a342e285cf1d5208e478b863323ca3c1c90586f31d3208b45854805949e0b2c15390051de228a2401c28d0fff12f421385cf1d521fbc8c18f1688d3177435a877308d23b1a3e0c2c51be244b43f747bf826e08a23a2cf4502c239442238ae48453060400382290e8a1a2c3df8a9d17623ccc61c47bf8f7e489c5d985bf23b2302423091c08f7f297c3c18a9e8e8b2a646188bad0d161de46194229800e06045748745092a009411487bf1a7a2ec23dfc7c10f7e2eba3e0c49510662aba3dfc025092a0f947f9422984522a723a2c00703022a642adcc31113e2eb2114ca9b1d5a297a0c0cb97030106360be81351c2204dc21384bf1a9241140a08e05025e03cc19e8f171f86479c14541818302001c114855b0e8a063233dd0450cf506360c687bd8b962af4012418d8c9a1ffc0c690450f7704bc09a867b858619ec14645ff897e172c21384ab0c3a3ee431986971e1e16046ff85fe8ab708a40c080070ab60b2c33982c305121354161828d0d52109c25f863319f617bc2fd91ef1e2d1e2e1488db48ab70b2c2e5818d004a20a40a38f9f04e22b241538ef116b106360c68bac8453060400382290ab61d167dc861d084e12fc22d86970c663c3c28883370bff3e7c2aa455b8b961a142ff8c331766051c41442298596060411487450f1604dc15387bd0f7e051c4148b450f763bc42ad8f9f15cd156e7cf8af5103e1254760855b15c51eee0a38829092a1eea2adc55b1d651efe1148745059604dc1538b611de23e7c56847bd826e0b2c1538965125a246c3fc86090f8a3bc448047bb97062dc464a87551b7e2c945ba478b84521d141658137054e2dfc7cf8ef115e51d1609b8b27084e12fc22d888505921a0c8968a1d00aa091409a87628d4339dc3f742298302001c2e582290bfe30cc61c8bb301520f9c5a191b2845308a435046db880e1b6a1bdc52f08b50da6054837b21f106060c08745000e0da425f874a8f0718dc24a82b308df487c557436988de1e0c1b480248f07212c426819888df226c44c819886d30b0c24f82b30c7a487c7bf8367028e12d480d82891f1a1324129844106d211bc14b47459e4612fc00387450e9705e474a904518a63cea3a2c8a7114a0662395c3e509921d547288e7f0af23bdc32a46ff8af20f9481384c88dbf207c76046db8a9a43c2124c193032a0922362c409233d195e76085548c07158c2d145ff804a30ca259c00520310b3e2d69202842712cc7f340319f560a0a003c0070d4600c20bfc235051100c6109817f0062001c16786971a960ad40a282e30cae2aec58d86091ca218cc388854f05a20a4457842e38f262df2167c69709360b3c6e887551ca20b8c80988a085c737443aa8e5111450b3e5278a6105c62a8a137c54f09a618cc30190ac8427001c351817f000e1a5c13782b5059e117410942cf8f261a5c9208bb684df001c018817f059e09bc24d8b77059e09bc6c1889d14c116fe40f8cfa84df00a4629904509360b2c15782b305120a345308a6504b6074c6e887551cfe39ec8c7877f0c1218cc2a284f904de061c872426f8c6617bc2df8209049e03a413745bf94ca0b2c1548a330afe296c64583b91e2d155e1ef8f0c8427126c47e417f800e1a5c00386a3042605fc6a58c3f05962ee485c889c859f153c80684d282ff084c0188a6715562a940abd1d91ba1039606783c28063001c34b80308113043c1748b17000900c600386a3000e084c1658271054e00c404480e502ae)) (q (ReplayFast.packedGroup 6 0x28a453087f90c123adc31986a50a1604fc288856f1c5d15760038bef16ca21bc5388871171a1eec3298be486b74054492432f922a18ca102c6a7000e2e5c52b8a4914ea08143298a6e840b001c53b8a570972109c702830f040a05040518e1100b2205419e83c914d21bbc7b284d3055e094c26a88d5193e18cc38482eb0a6a3cd419742059c0a001c52b8205055e0a3414481c903a61a8c26a90ad193e18cc26f83370aa908167cd8e8d0e0a001c0c288e7096a128431d81470cee19e414c844b0aba1c3404686a3040a29cc37a8e2711220d6a160c60f1cf50aee15d912d097e0b023c4cb670c1e2f9a3c1c0a915a91c7e09788828e2f335c07e8d0a8e27032425491b08e0318dc4a046f3a212048a328c57b0ca2100a072c35301c90f4609a82c302e909be1378d4286c72bfc1b142e787a24542044c2e70111142e13c8f068217042c28546d78bd637d21b6c02b06d91ab606d89da8b8b11cc9024249849238aa2d7c3671571163624e90c2889f138c90041f183e247f2226c2b7089d100e2508b3885d31c7c684426d880e09b48eb42cd9c16084c2268e7c84f73ad478d426d86c20bdc203812f1c65060623090e0811313842798088814b0b9c1748b9a8147058409b8e11028209ec702828b1f86139c8564007814a1a8c00380a5030209b44ad80a284f7128c21384b91e2a058478b40a3814a001c051868d0c3a04dc16582cd17060a9c13d8ef115e909ee13d80a2859b1a34304813704f61fe472687110b5d09ee26a84d281470294003868d097218cc2518581193e381419b84271e1e15540c084d304a61a6413681c9051a0abc13d80a316561e4c5de427b814a18cc00384a30b02327c7028337084e12e4787855503920a34157868d026a0c241658181026e1a64153904f04da256c13d8c11059a259213dc14509424432136c26d04f61a64553427b84da09ec30487f914c509ee13684a3084e12e464f868d0c662aa42c08f0f1bfe15542698a6304a609ea136c403026e163430e868d14a60b2c1538b0f14ca09b4555458d89721a3420184a3084e327c31986990b023c3c6ff8aab0aaa2994136c26d09a5100e2018609026e39343fc87110f461ab2201c4b90c9a04dc25184270596327c31981350b023c3c6ff83090aaa413c26981c9054e094c14682af1656239452c82cd87de41a2137c4cf1b8d05860c290c0800f029434c8007030202940b0826f0d1a2ec49208c3884df001c052818102c209bc052868d000e1e4c44e8bb284df0ac415a868d1765058654e8161113a297a114c241241105863468a9f0566297a052c1610d2e05840c0800704de08a434282cd014a20d42018745056a2ef2201c61d106a18cc24a84031e8a1d1472882b50e221d548d384c9189e0f942c68553173116365738eed15c5100e24a8fe9092a3d1472887550992313c1f28b6d1dda2dc2052c685014a2aa438b8a62865737fc78f40a58c3a18cc24a86851f720bac20180a50e2e0cac50f91a70e2a3ad42648c4f07ca163452c432b8a6a154c0e48a59051a11841f58c4f055e1d4c3aa87571d1a394479a8ef720c20caa2c6c535208a0b2c1a286f3030e0502052c61d0c6612545338eb31ca21c443aa80a5189e154c54044038d0a295438b8a46859b08a413784030d0a16344ad840305961a1485c84ab0c3a18cc2c08145177217145798291234e0b343878465093e1c1460f82971dda094c59a85548b8b2ee426982d304a61c3c38887051ca23bdc14b458d92b62dfa201ca4f0d0a2a9430e84ab0c6616045308147056618f42018eb3093e2a1c776858d0e1e1c1414b82530516134c50d458d954a347c5304403954a298431e82b3028e1b2c72887050e220a5c8d3825309a628a2114c58d045212543428403186e24145d74403845216343428025092a0f94264875f157e3c44201458d8452009424a826f153629341f284c90ebe2afc8d38a2700221b5a180c2911b1509be09b826f0d0a12541808fe90807009424a8c3707ca13243af8abf167a2eca180c025092a2a6c1f284c90eaa39447598a5e84df04dc114c685153230cc9208bac82c306040038229080617143df87bd0d160c042c6826f028a12544148f450d963944705875509923b641ed844702c2057c15a80cf22f2308a137c68b0596061c9138f451ca21c443aa90e11b7e111c0b082af05ae09bc872908516ea0a44575458d800e060411484030b8a0b2c0c3858d14a609bc3c58a2c8b1b06040038229080617143df868b0596061c137858d0f06291c16581870f16287a2c6ca550f1628ba180c5c50f7e1a2c24a82cb030e1ffc180858d12ca3d1415a8e510e2516369138f450d9e3944380875521c2111c2308161128e0abc2c68cfb0512240430487888fff1714165818711c609bc3c588de8f7b1ef43dfc5c50596061c3df868b0ffe256c61f47ff84de1e4c5bf878b15e51efe2e282cb030e293c1378a290f170a4469545c58b8a04dc36bcae905c517162e286d7026e30c236bc68b026e1e4c619455b8e7e2dca201c1810452156c16581870805156e0c08229000e156c36b8145026e0b8e17185ca8daf04dc54e84950b9600941b48a9a8ab71b5c00381370ab51b5e0c080070b8b04dc54c43019236489c48c42e390520092114c5c50f7e08a418082e304de12543b58905244e0ad41688b5f0522) (q (ReplayFast.packedGroup 6 0x5e47a384bf16ca0a940068cf3045234120c6c0a3000e06343758a70831b085c051800717de2d94082818d17ca2c4c16084450f0a1e3c74686d31ef60abc3d8888b126d063625f874b0146001c09a8105041a0ab449b80a7031a33bc25f87131e3248aa0c6c0a3020a1aa4592818d027e1b6a0c6c007178e24dc0538bdd02a20f5c00386d10d8e3a3c2ae40a38d4e085c08280a30d320632114c26b19fd06361068007055a08a421b86a30b4e063422381850c862d8c0568d0324962492321c20d055a10dc0c28ed3028224946dd8c47025235b41328dae888f08341568447086f083400386a30c8508a682786a3028a001c114843712261b3c49d4437828a001c21b86d88ca704a481a44378c6e18e432942298d46001c114893b127218dc4a08785190a2472114c2290d46051400386370c720ede3bc8b8e8147085c08286990146083400382ad172e292453a8a6f094218dc589860f0582111422f87850f1e29a474687490cea10dc2d682eb0d4629cc2db8a6d21920edc6f2915700f2311c7c585a71aad190e064858d0b4e340c0c6c18d0af615f45eb418d97e615fc5ea40a38d32001c0c68a75094218dc32186a314e625043c786d30146239c0538159028e295a321c007030a239c0038a750d462c24539458d800e163231ac20d000e0324682858d814e02b449843ab9aae3ff489083aa801b3d1c00687130c86196c1308016842f041400386610b1a2fc434d800717e22dfc0828c3f0dde085c06d860f0c6a25843528c3d23321e3c3a4876f1cda303231ac60f014e383c5dc4217820a08340038bf1187e1bbc10b86350d4a30f460f857f015a051437a8c1f07920f847818c0c8deb128487b4635916222bc10691e50c4204d40df86a50c6a194605c8f3a8c6b30fc61e857b181a22c44578b7f041a18d43288af3033614dc6b691f91ad5194638f850501323ff210bc6ef187e001c5f88b7f020a258405384030da21be43528c3d0af6194410b826b1a551bbe61f800717e22dfc082818312c2100c36a87910e12307c37780db23321bd2384c00717e2051487c86f58d4a30f2377cc3f020a001c5f8818312c2100c36887770df2029c5bf820d0c4204d40df86a5187a15ec3288609042e3b040cd813f181a2bcc1f78f590bcd18d610682aa84db04d4136458d8d4e1a64377800716d605141068bf7055a12842c68beb02b21b543c891990d462fd22c6c00717ee128437781450c6a38443518bf50af61bd449e904f17b216340ac46f58942001c1b48d4519de0e5c5ec46ef800e029c056893d209e2f6231ac4b9028a08340038185127a029c20186d10daa1be43c886a317ea15ec87d8639042e09ac31a871319fd19860038661154a0aec5f846618d4e001c5cb8a76840b1a6c25341058dde0414102870905720a2412986dd0dea060c15c828d03a60724144869b028a2d6c5db8661124e1a9406d8bb521f20ed45ce8ba70c4246e43c0c4d510011bd615c828d03a6072414485070de91c26384869b187d1c263848bb916fe0ae4144828d0392362428591950ff11c2615c8289051a141c0e481d305ba1bd63528141215a135409484df0c6624942aa878108e2484a377c105040a001c5f886ef02bf2f945c6814502bd1bbe377861d1f72001c5f88145171a42e434b8633190a2bf428886cb04a60554269828b093e14b45e98eed0aa91bbe00386eb97de2fc43bc8b8c820b1a64082415f990a213a082c2050d4e001c0828b6b000e2da43bc8b52820b001c17e810502be001c11486d997d20514337c66f157508a60a280070d462fcc223893b04522f5c770866f8d9632145c8422997220adc57e816504a62f84144828b048608a20afc6a302be19ba367c6610b9519be0a280070cc21de45c54653800e2f9c3c4865282bf001c0af844704de12840038779171e19b61b48b86888f0614051415f800e413c0af826f8ef224720afc135094618dc25090450972314c0a280070ef22e3c1da8b890c2e055436a87910caa04bc2b98023017628da082c00717ee128425c86a317ea057c49e836917b20a9c5c990bf020a2fac21386211f361b7c3828bcd07de111c836826f09a60724129828d055e3762137cbcd17ea2b842aa826e888f2f8c78b8df91edd057e0038bf50972413c0c28ed317b205047368ae100ea3d8c5e6830f07c214dc06f80a317d504160a280070dd604146de844702bd09be1f7853704dd19863078653a44a2aea1dac3b50b6e186c63684550e761e6c7d4415f8db22f340af861b019e379c5f1455d9f3e2b6a102c2050d36081434c800705fa21bc538887117e212fc25a855d17ca0664212849b126e2e340a3863d0d2e3e7c1618adb05120a3428381d308b60c3c75986cb0d9e1c343298f350cda18cc29a866f0a8e1b347728bdd1e4a1982337cbc72392117c8ac466d89aa0a22329c4bf0a0e116c1298b8d10e221bc382870d05360d4c10086530c6619ac334865f091a052c13084df0aaa1b346ff833b17ba0e84330c35517a5194e308866d0cc219bc4aa85708abb21c443787ba87770eec22d4205840a157415d8a4f1546298415c8289051a07240e986ef0ca62a62377c50714c21bbc23884a908b62a1c37a81410d4a1354856863309be484237ac18311de389c3528aa08ddf141c37781410d4a13548568eb70c66137c1a285548ddf) (ReplayFast.packedGroup 6 0xa2c269863320ea07c4909847309a11f5643180070fa91ffe537800712ed1efe003896c8f6f247400388ca8cdf239c00388c28c2f29a40038970899b24bc00388ce80d30524034426f8b9e43141df41b78f6e1ed4353861704de06dc1b4c69913c106de35381b70c9a0a9a137c827036f185c35381b712de233435187bf13bd09060a28a56836f19bc3538617036e239c346826f127906de32686a70282133426786170d4612e4346824117ea29cc3dc81b70551090625084b906d220bc0db888110fa2f6413a827f026604b479e828b0c6609043ff41b78c9a314c822827504fe04cc0968f3d051618cc121824106c606dc3bc8a6b0fff1ffc401482f8c9a0aa20e2ca21038a2b1220ccbf7083229d2415ca6f056e2e2a0cec0990339209e260868d001919be34c86a70c2e1a345fb89e10f6a29d40a281370cde2fa2402cc851da9200e29684d30aaa074411a844e8fff074411a802301760d841d1809f090a37fa3dfc14113861a3422389e30f9e133c36e816504a62764144828b026604b4120824306c51ee605486e3171d1e363538a728c2f1e3482782cb0f721934153878d0d1a1ee43df800711ba1fb43f484a50c9a0b2c15489d315da25fc223814921d636c409b8a05019e0fd41ae86171bce04cc096899d1fb91efe3dc86a30d1a2bb431b87bf000e41140a08133025a09d4267828b05120abc12082431a4a0b4c1b185b70e1e25d464289c88f7f001c3ff478d8f6e1a343dc80070f7e200c3da878d13f623742bc83e904fe09d41448633055e14d483982d28f1b001c3c688c311a210dc73f844d11951e36003878d12e649044e3478d8af210dc1f4878d0eee179c29a827f0c65200e34680070d461ffe50b87b512f6001c3eed241139d1efe3dc864d05960a9a21bc579086d1ef62bc87bc8e230b4c2bc87110f7b39fc21b47b98d32001c3468a19000e27443da924112f91ede0c281408f6b05f40a047b181de027a3d1c10319d11e5e15989848f271e4c67581031a211e4e08080fd1a0d0ca619487928f131e243ee47939b8e33941938dc28f173b943038dd28edf1dbc67a4789800e21ba3b7cd0b01fe365a107c20f19dd1da66cc8d8903d6335a059c02f01651b6e36d8cd68e97144c0f78b50818b002400980c48e93024c10d8b1e8db71b6c6cb44238642108a39cc8d9000e24e238fc20d01891bb623c86ec8e2f11dc711471388ee3ed2384c4791fc91be656e800713251bd65f68007141d04160c381048ddf0e2471a41db87de2fea0ecc1d90ed235ea0ecc1d903b635546b341d99996076466f43298dde37141948ce28ddf0c8c1928ce683d307a46b58ccb03d6359a0f4c1e903ca079c67341e99b7207a466f4373810a03f41b946eb8e2e33d236dc1011a151b660c88ea5216d1b3e25f845a875300f402283a880c7009c031441d8642107227ec321061104460268110868f0d1c27e45f193420f344d144fd8be213f2330c8c507ce262a321c5ed1f890dbe1b782e187ce2ff205ac02f016a0b82088c111010513f629481f31e850dbe32183e5128902c6191836f0a0202c21b9c4fd06e6439a321c94d07d624fa31ac5171cdd16be04280fd015d15b62968f4288370c8420d455da296278a24fc3e11295111e89889c3056e278a222c8dd015627ea1d5c3ab17dd10de24e918e88330adc15a8b908147028c61d841918390f4650890d713e90eae5a08bd28147028c5a38579165d0df605380ad129d0d6e05386e28583137c27685a2855b15b4325421186aa16dc1e7821080d318f403487971f8108a67a88c850f09085e25284d10c6607c41454211896a1cb439c879712a60ec20dbc00714ae2e3c48e8b91171205141da410584223512051c57b0afe306a006c0a3001a060c082907c833301040db4105801a0414106869b0555063610683aa8147028c34d800c814700340518217020a06344af80a703322a8c0a886cb190a2eda0ccc8ab115a1ed20c6c0a3042e08a40cc8229028a085c31b800d01460414053818c845300340518229001a028c10b8105014e18dc15d84a10d4a2984550814721b62502114c7b90f6e1ed447741998ef2249a0c6c6e30c721a945da40c99ec23ce2006c0a3042e0414003800d01920664538818d000e057a0c6c00717a606345f7800717a6051481986d10e6204bc7dc804305d61874056849f10e221bc34b8bed0afa18cc1be851106a60d5480c8f951e9d06660038b6517a606345f780ad10e221bc106881115b6066c0cc81791d2a04d47a380cb054a33ca0c6c0070c6e40043c786d31bb6483453840c9820a028c003800d17a602b41068937019206340c38cef055a19a42d7857d0d2e2fb20c6c105041a003406480a3000e2f4c056818d054a08a484786971a0615f45f64229841a03240038bd3015a2d941528cf319fe09941358cfd09aa18d20c6c105041a003406480a3000e24dc5e980ad042e2fbc15686370afe400468186a90f1e17e439a8d010d820f8c5ee8de3178d00360518007001a29c410b815f0146001c0068a71031a2d9410b8105041a3d1c30e8b8d21720a9457e8253002d00360518105001a08a4161835a8453001c5b28179126e029c10682291f3e0b0c56d8289033633d44138d5c84530834152400d81460034003887110de0f42006c0a3000e0634082820d02f224dc053861d000e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c3436387310eee2f741a98e19178e0c4c7f7893707d240fc423837900b2033c175834d078e14d42f040d381e600a402582a1000e2fc437a813717ca126c5c682a305fa034c0af89371ff21b2c7058efd15da29c414f8c6d02c6410c5ee415f81a603cc014804b0542001c5c68bf1026e2f9424d8147103a201453840d381e600a402582a1000e2e345f8863d026e2f9424d814705460bf45e3815f126e47247fc80d30d96017c3828adb1f3e072414f910b0515057e003804b054203cc014827514e2012c1508007005203cc5f8804b0542001c01480f3026e057a13ac04b054203cc01487890fbe3ba2014c13704ea001c01489cb08ba123c79f88fc8553117413fc48f11f900a60258275026e1a1413f90450052314c00382d30e2a3ad46e88a0d248204cc344897684ff09d4025868515da001c15982b112fd09d613e804b04ea0a8413f88cd1386277c576896f10da21d44f1427f80961a1402582a104ea04dc356848f1386278c4828ddb12dd09d613e827f04ea012c1508a57028a125409b8e55171509fe13f804b026e0a8415182fd05522f545f38e790a050aa602582a105460bf413a8147026e09fc1718f330d0a2f641548bea85c729cc53587ff05530f9462a427f826e0d9c410802484eb012c150827504fe09f45c7427f809604dc15082751716117424a82a305fa376c3db80a707e220c4262427d8d2e012a13acddb028e04dc0e1c4951caa0b8a025c0f30096070c456884e8387012c43a81c3113621d40e1804b115a2fda139c2b508c9070e0e180070596012c4e88aed0f72241424781371415070e02588ad13c22bb45c88f3314e9012e43a80f30096070c45381c301e621d402588ad17e1070e02588ad0ed622b4154800301e6012c3c487df10ea2bb414f8637096a224409b81c3030e09cc4bc89dd140e052422686dd09321c1c73f872d04a609f43bf87d706a60a2c100853d0a8a17d42f7908704ee3c5a139c0f3000e1de453841c3912204b40a0813304fe09d40e182730c6633ec8fa85fb0de51f5e09b86330fae281a0b9c90902e51f7e3ef800710e1079e64d8c6b03ce321a14fd0b9056629c2025c87500960a7c3e8887500960a7c3f4486392fe001c53b429f95da012c14f800712da0ad46c1429f8c6e2bb40258493115e0a7c43181451e7e3a4a14fca33053e295a43ec39b0d6d218e4e1829f13351fa644886a517251f4600389d2831f0c44428404b809621d40c787d1000e3f544bf47d1826e012c43a88ad13c6055c5f5418f8096224443a84bf0fa2001c3f487ed1dd223740038137141a11746e888630eae14d42a7854d1e6a265c4f785fb07da063a3e8c875115a012c44889e3110221f4774893d028e124c09b8beb08ba218c2a68bcd034b394c3a6404b96de22b4249804b034a24144b741a5915a012c3e887cf11223ba446681a5026e1ab422e88630a9e15344c389d50bf6017c1f6813f19b50696448814104fe09d4458404b834a012c456813702ae1ffa0d2c147034a04dc0ab82e2916306943198cfb0516153c87148af841a0aa4456c6a5112109ce139889091571e1459d878e84e707242a782731049229e0038a12914b134c4c848a394e2001c4bc48a188f23b723b5c0f3110e001c5c6470f856a119e16984658e1e1dac7058e8d08ce1194641489f9e662e4244ecbf71137001c50c4899920a25f2448c87501e63cf416c86a8907320e44e9884b14cd20e642d885f13a62ef458888391dd224b2447d1d921c1221e07989cc9107123c773487994c6239441c8a6490eb0b1479e48638c6618248d2485d88561fba42cc4931cb5214e31982c5225a151c79787c10c2a3e72428cf571e09213e5f78007142121362218deb08860f9c3aa872f1d891cb621284990e5920ee162883a909704dc7a28e7901b520e62508838907b124c6508794907707248aa8f66907333543aa8e511cfe2a12388c2b30e2120de31b863d13a120d60a489c29067280c0038be0905f2fcc0038a148f7329d4003897c8abb0acc48644358aba277a034cbf717ae2e445f98be917c201a453a41c3a08a070c145427d8c7a0a620e7c5cd039d03ce35180f2836f40144c940f3972e03cc0db868d000e273c4bd9241142d085e2698992836f1a9c07981b70d461a645f941b7972e03cc35384c10d1a085c0db800c842f1a8c4ef41b7842e193435186a701e606dc43988751da601d403e806b030a04b413e827504fe397c154828b0c66081c379905103a635c411742178d461a9c079868d127229cc5fa87b9042e2f52079c69901e507c61ee8e5881e703cc35382a681a7029c06940f38d1a2e5c079800703e21a6450c897d06d349044e840f383e21a9c0db8059106603cc03d807d209e1a6456f8bcb15622f5a079c1f10d4e0da4417817d1066126c34681b70d3204b45fb8b9110f221dc49d91cd006a051c157883517ae02a40ac86cb086a03cc5f048358d4e24ec5fb894917c210d476a482f8d4e20cc24d882e90671a6409b8be8905f1a9c34682170d322fdc5c88bd7127629d40a380a91a75085e0db813f036e09d413f821683e307c4353864d030a04b40db806b00fa01d403d8c9305524114828802304ea09fc103828b0c661bcc0e98d7123e11bce80c86f283e306dc09f81f09007094c36e466d800e128433641f1836e12e401a827504fe) (ReplayFast.packedGroup 6 0x2d7456083f118da2d5c25d86cd08b623dc5aa41b58062036c22e888f01d900c635280b3040606d406d845d006219cc13680a7160100c615c85af0666080c5dd8857036a051424a80db08ba02cc76c87551be600c43a98efd1c162efc6368ba906ae129c7458133051a09640e880230ea2081c0778ba1054209221abc0b3028a036c22e849509d23b62199c2030166036c22e84951db21d547288ff9036a3ccc136c68f057200a4253849501b6117476c87551be600c44608e8b02660a3412c81d104f2008c58082070a05080e35281b501b6117424a80b31db21d546f9803100521a3c0e182030006314c15c8e8b02660a3412c81d10046081c13c90cf1601080e22e84951db21d547288403028a1d7c77f87571e6a1d4c7468efd1c1612c45868b1107e231b431b8c79160e1cb41578f6506a6204c101805f160646e43a88b04840703ec08481071eea033c8dc8fbf0e322c0a0e1c15701b506d635281b501122a9c0448a6501a602ca0dac68f0d4a125406d845d01663b643aa8df3006200a43ac87771cfe394404481b505723a2c1bc828d04b2314c0e881c30266223c01187f514ce298c103863707e215d43a786090c1618cc29a85e50bce16cc10141c3811229040698a32836b03ec04484951ff221e20d2caa7098629fa0cbc0f5066500c60cb8191006102ce35280b281db0224523901314c902ce34780db1a9603b405980db08ba02245238a6716261a6c53240ed9042036a059c0db005206d40d287ad0f5224b44948dd10eaa39fc34d82b91d1624ac2d7828d04b21c040e88903016604cc01180ef040e029412485c70c46132c1508633241608b2059c495125202244728dd10eaa39fc49686370aea05143a984b1084a1c343808df31d1a1e9c3d5845d12461c1c07685b706ae19d4317862d0d5e1af458080b3086506d634d8089036a069442588f4836b036c22e80891e66069444788f2834b060c014907c81db11742128089108a18dc5318145205d036635d80d8811302240d282bb000e2e4c342868b034a0aec0038b8f01122e4c0768b8b026e2c9c1368b9119aa19b43aa87571e6a361c21386f7170a11845c284bf1c060c3c421884105922144754868281db069415d8089000e2e4c34281a5057602240038b930d16069415d8007172202245c9901316a603b442082c9026604b439940ed84da001c15d81a5171e33543ab8f3507e211740448b9311262e145c78b890c6a017c4304089834a0aec00388410ce6022413681c317163ee430e82eb01da2e147608f77170d03b60d282bb000e2104339808903862e2c7dc82eb026a04bc0da826d092a1d341f687550eae39441bb8f3511162e1c17e80ed0d2e2e3a076c35d08c20fb4420884301da09ec56283330046081c0a680bb013d0cce18d8c9884f7017c19941c3836a09b40d282bb000e37443aa8e51038603dc7a58b871dc2050c63141c384da37443af8eff036a069415d8007108219cc04484c1170a0fb471d8fdf05d62e1c668863501f6001c747805f05fa04240508ebc836b069415d80071082210c13d849504da069415d800717120f6c26487590eee1d546f988410ce602247f886090d2e2e3c8da8eb08113070c0da8089034a0aec0038b9116a60aec0d28007202609ee3dd8b8a84db069415d8ddb0f6d070e0d282bb000e210c3c441a5a08a1f5c34b814708820aec41481a5097e070c2138787000e314c3eb908519f61824309827b17ae163c136427b828e20a424a80070dbe3a845e7827b0f1d077625f81dc8883376c23785cb1bb60aec00381a50fae051c25f84950d161f7c8428cfb127a24ec499860905c618f48d286df0f0a1104740893088df11743eb81a50a9a376c15d80070c661a5c30491a5127506960e184cd0fae051c34b8829034a1a2c23741a5828e12540d2446f884e1f5c15d84bf000e2f345e58bc108de0abc1468b251e2d133600382bb1bb61f5c26684610d2e223c49d41c39bb6051c0e147d79bb61f5c4428147208a1eec0e147e991263c5a3ebcddb036a051c25f87d703861f7e213861d1f7237fc31947d7828e0aec24a800722e6394c26441b5857606d2399c4bf18a6001482f8177090a1cca2d5c5ab04651e26822860c8eff12fc629867a8ed7130c1f5853722551cc62ea8da48e0f24b44948b3312451bde1f683db170a1b345c446359f3e2b122f0c4271c7911be31e849508dd0cae288832a8b8b118444745af84b60a222a5c3e7207d140e0508a4489ef117c86642bf88fe0afa0edc0fb03b513ce2518d4e89c300a40064027804e16ba232c0072261113e01490a681c7038c062444d81b61ffa214c1371e8d0a0e0148282855700a415542a580520a92153c029054d0f1e1ce8634811313dc044437980523232172c2e50ded0bee896895885c71a8c3bf42cd82920b3210fc4290b890296052821e806300a401842df85860bea15fc42d0a950a8e0bc90b085431384227429f81e641a213ec4f3146109d60448c188427098c68c416381e64172002c0f7000a3e120afcffd2152355a069ccd5092a357a025c2bf009502b61f883eb123d012e16f802990ea02b4014804b01e6284c15089dd139a49045768978815b09f4025868501e6012c15080290dea001c09b8be5093610945c6814705460bf45f884b50c7a034c5e980ad0a0615f436586d10426)) (q (ReplayFast.packedGroup 6 0x76e17081db18160f8c60d429b89821a54006427b89ce150c31542498bb63662100c1290505000e730800281a7285c4bd8905139d000e35382bb01a6000c3478e8b04a6007c5658a290dba2bca069c0d302f6000c347827a80bb0fa44fc400381a60b7402e801f0d1e1a94001800c80bb1a9c35280d302f601743478e8b0442000c1248201054109264bc89cd056e1aca001c2b9051a0744745912d0006096462981330046142c26a8207045608b431991ff011e143437e42018926141c077890512f625ac1f891b31b121d5473f8ea10c1209ac3198d291ab903be4e7896d07e246cc3a987571c163bf479a8c6d139212ec366845b138a0c3c23091bc80bb1a9415c868f01a605ec4bf8a130962286424988dd0fda1f9c3f5912d041a285c1f88e8b23660a3412987530eaa1d7c0e88e0b0e0a39fc77f89d30c7605241008137026616bc12c80db00461174396820700ba142c26a8a05045a18cc077850d0491080631d8ea10caa0a6c304857304020cba02ec3f101aa454c30d81f106b21c8409e813b00ba1aaa150ca1513a221b44be42219196230c46d88d70442237213dc991132a26144cb822112cd034e83e80290d4a0ae474590e5025213544928ec101a509b67808f1e841f31244c542039c8a40420d2c01f00190676044800c831f122423c83a3044e0e820aac38f13e505461ec83f111a5007e347801e811741248d9401f8d4a022c044815102aa29940a2801f174202cc24a8bbb07ca13243aa8e5101a6060c770892a82ab1a94045801f02a2063c0aa8ba3177a0f9489191b282ab02cc00f819d034a05541b791b30eaa39fc21b8abd125106960a280b3084e477436681a5079a21141aa91b312523bd43a941a5957a248a0cec0b3173e034c0c181971241063e059808914b6022c55e88e5030606920a8c01f02a206747998c23028e063c4148964834b1a94069419d82a2051c00f80891516063c41488f2831f1a9400f80b3030604dc0694151803e05440c786a5028e20a47998c21032f448c66a418f82a2007c3528f33031e3ab44b191dd0b8a303a0c7c95123ba17145ff4151803e05443528147105202242778a8882a3007c352808b016602240a888f102ab060c0694151811602cc04480d303063ab447540d38282109c15c85c91d163d9426a90ad0c66137c6708555242611c475b408b826e02ca00fc6a5003e02cc0698ec109aa022c3a240d38166188415c8e8b0b920a340e48780803f1a9404480d314ca007c07d80b314c621e451981510d1e299a0a8c13519aa1d5c79a87551cfe39441f880890fee1fcc24a863722e218247608f051dde2964175812f08c209ec0aa8151143e11ac050879d14ba0d740cb8023040e1ec2069c18f0112034c3528aa681a7034c00f418f803e02cc04486df111e11846f4875519aa1a9453e40a58b9246da00fc68f0d4a02cc04484950c42007c0528137031e069442d819d1259069624a80890166007c052818f026e18840d28965117e06768f2819c834b02cc09b86210dbe06742e28946833b05641578744831f12a45548a67155623d440780c123ca2a0423084c307d60b543aa87570ae639fc79a91031d422a5c304818e814b007c0598621014a3ccc09b819d125621548f282b902b1067605981351e66051431084950c6e3a4c157819d05120a342e481c903a223e48ae855521ca020c16e8768833b060c41680b3026e18840acd1c3051204a426a8b31100102960598089092a02944728a6514c61fcc0c191e514b2118426183eb0eaa1d5c73f8f35041e45c2052c01f0166022424a863d026a02944798aa7101a202c0c191e5238605040d28a7f1e7628b402c812f0ea61d5c23083eb06c214dc7468f350662177c80c8fbf15290296059808904da02940c185c511d102960598135026e1884044815911e2201c40480c10149056605984a9028e022424a84c1033a23a423084c307d61d543ab82d51ca239fc79a857302b23a840508609040645d20cec19d08c2130c1f587550eae39fc79a8ea1041f1824782820385d61c9c0a0419d818204d409b86210ff61ff4052d1c31e7606f409782b92032081c37980a5166208bc1fc80d18abe1742056c2f71d821b1420486130dc9007e059862109520aac056801f177e2ef442d885f125a2c442bd88390192060c3288d452326083a00fc0b3015a0aac04484c101a2243c09b82a1003d034605980ad055604dc06886df0405034625480c9026a10bc4348965117e2e0c0c180d10ca2084c1078505025e0672101c20312c62e04150c1832386084a101c4950f2a1e3c75a84c310d6251a056c2ab04063ccc056886b120502b605980ad04db06d476040ad9e6609b4056886b125109b6799886b125502b67998145092a18dc3808e930f1e0abc75a904d015a1322101c0b30112125410188e514ca298c3f98a330e021e3c75a84c323ca2962101c2ab0112080c43588e0840702cc04484950386060c47888f30e021b7c3c7911311d1070e155907c836b135474540ed846608c40d886f081671a6c018c0db0062098c4108d4b01d900c60598089092a00c40da8b5f14a63ccc5c18b27057a156c34141b5838606d401880b3092a0ae41018b270d061cfc2e78b56840700c40e181b50572036c22e849501663b643ab8f350ea63bf47058b611d160a3428386a50392) (ReplayFast.packedGroup 6 0xa4410b441186b606dc003849517ea24145c7435b836e1a9c347869b0306000c0258031141e30f44ae8bb506b630ea0dbc1b708221a2434a8aa1006229ca34ac08905761bd2344c1b7172e1e32208c1b705af277c01886a7141d06de0038173142e25ec0db80070fc207720dbc007036e1a1420882cb1e461ce44178291000e1a3450782d70e2a3ad46df91a91ba228044f59085141105ce344800702e625ea002c1331c0e04b400286919b5a008a0b9c0070fc20b0c0b946898ce6001c165897b02fa1aa4003897b02fa283c16581790e721a243af8abf1a3e273a344c0071ba2110c8d48a0913ee3bb44f5467b8bbe18ca33ac8ff0112231216ec2dd1a690b8639582e0815b1cac05640ed8e5603b2336c72b2105196639591fe814b1cac05246578e5646da32ac72b10a505ce395817282eb1cac0ba46518e561e2a31ac72b0db118be39587ba8c5b1cac547462b8e561a22314c72b0d21189e3958a3c85bf1cac16f458f8e56163a17dc72b05f5161639585848c371cac31446118e5647ea306c72b241d182e3958e328be31cac87a45e78e5641422efc72b0cb1176e3958fac8b9b1cac7e845c38e56170a2e2c72b1e7516ce3958ee48b0f1cac75245758e5618422adc72b1d7d141639587628a071cac2c344f98e56374a277c72b09f1008e395802289d326d40448a4a89c7138c88b44cd89962d42259c5110805060e0c182fd88de41f2119c23305f90f46131800c875729ac00389728147028c1e88003000e0eaa257c3210aa9129e6268bc717ba0f545f642ab85560a9a238c47118e632c41348ca488e311c46378c7a88e309941358ca88557000c155446f80061a6c1554441887612ba219c0030d36169a217c0070f950dfe0ca819106fe3ff4025422d845a3a64025429b853626f2208c41116ce10bc34a8b7a8537001c5b3842f05362dea217c41100622d9a208c0071379100e23b901687b71cac0ca8b1c875f135485686050ce10cce5b2800713750bf66ab804a8463354c118804a8547477c264428786be158c1d0427f89263f5a102c25b050d06b620a918482f717345ca40b38a9206b2025c04b04fe001c38e404b84fe001c17e833301660034208827f000e0bf419980b31696012c0bd8a3f04fe001c17e84110d362c2c3bc84a6809709fc00382fd08220ccc0598b4b009609fc00382fd040a104451f827f05461de413f4333826e09fc199800d04fd0cce00384408547193400382fd003e2c2a13fc2a3055e09fc19982fd0062269c079904c86670ccc4d682a30566266a199c2a308e225a4199843305f90cce34282a3055e0ccc13f42a385460ebc35382a2875f00c44d342a3854612cc4d342a385fa09fc1ed83af099a266c151896902921a5c2538c8909d10a8e1d7846f135209fc3e487c705450ebe4d185f108060f644d4842f075e13a634589ac885f1a5c253440388ba10bc20143af87a6267c31b827f0f921f1c87087531d1a19e41d782df235625a2266c9a907ca0fac4d08ab3133d11be13f83d907ca0fac4d189a1155a267a1edc2fd08de26b423883db12d111c6791827e88df09fc2378ddb12d111be17e8189133509fe20889a70882266c23889ad04fe25a420889a7118e052448281891912124424783ed08dd11c613f89690822269c34782fd07b71a144cd8fd5094d09fe1ed827f112626b213fc411134e110420889a707b603dc3e482c3133605dc6ea82b3090a19ec3668135133e100c230827e8823104448343db88e20f6c259c41105f911c635383db934e0f6c220c03105f90f6e46389a713460f6c238875f157e11044d68d1f1335127e31b8e7488e328d48d991a9088611be20184a7133e3bb44d044419346231c4d3844112d20b2c15287c90f8e4014409860d1de22662220cfaf08670ac44cd442f93461f1c1ed83d30be2231c8f2899e8807036c17e800713490f8e19c845a86ef1bd42be835997a6001c4fa4221800e27c20e1c4ab0c4d06d643980070fc1066e40d80070f850666273813703a642b414540d39442001c4b3408b811636846d385d71b51022e04585db0bb236aa045c7311b4500c634d801f0062274404580310d1e0aec3528a1912fa470c50a886d11b5022e3478031003e286404580db091e00c400f89d105762262045c01f006204dc00184a7137e26540cd82ab03323572018c64d0062060c00181c280630aec326808b0062000c0698969036a1a3c4d641b5811619340188493000606d2069c68f0d4a022c06d8dd10eb21ddc3aa8e7f08ba1934018849309820884069857b107a34e44e985350c6e2ad43194357a34a274a15cc7ef107506d6482899a81171a9415d864d0d1e007c04540ef86de18ca045c1b505720a340e485c90926000c319853506de022c4b9896912f625fc2bf83e50fca42ba045c2b90b920a340e4863306de000c3a58535026e19341ab80ef01160d642bd857f13ed0dbe310865686b3000c2d382ab1969022e4de88c90af60fc40458d3881df109c46389a9135a204c43680ee86af0ae4326800306670aac82642d9801a26ea001c6a5000505663318282815b030425480ac80070ccc014800323ba0b641448f4102b10cce4358002865f03a425941db83b60dbc4a1849f12b9000e34d800285c3120c23e8f0f1dc90b564e0808916fd0af63b2804121163ada150c00d11ad))) (q (q (ReplayFast.packedGroup 6 0xb2c07b878118c618f40a191448f5b124449a478d84021e322abc4610aad176e26e85da8e67411439947ab84c631fa302d0a1045508962a18224855b18141564651821a242a115cffd0455166e2cd8650843f121410f47a98b0a03b23d3c03f0e3d1e8e5e1800713c91e7611886f50459015e02b80228f2b01341ed463b998a34c207fc135066503f607e8cdb01fe330a07ec0fd0c751e3663f825f002d0a3e14783da8f1310441d247878112261a3a5cc9b193a1232394c93701122332133c56709dd0996133826b04ca32aa133cc7d04ce31c2134ccb304d231d2387cc5718be099462e46cf8c0a192a2f3c55b0d0504062f38745000e288202ac0550d9d03fe07f8cc081fb040407e463b8f46343a2f3c9670022261a2acc50708e10096003802517c90e0e1c9838288cf170444644318cd210c2110c00701122e1c5ec8f33075501be2e983e507b20884037443180060a9a1eac3d517ba0f7449b43d587e20f6449942d5894e001c1ea406fa0ee0f645e7401185960a9c16582a50d2e0b5423382b1000e095c01490450d0a05cc2ac843100de283474882910022265a037c68502e6066409a861d1f7204bc3198511065e328c31d8f4f1ed601bc2f3811e8c7718748f286f313de28143a58461189e0c44394885088630b5423382b1000e0b2c12b8905031209cc36e848f09220fac8d3825309a6263c2188eed1311156616a846702920ac459180070e1e237224cc5070eda156413042d585960a9c34280f3000e284c233825705aa1b7414882531149119e23382cb0d0a0a9a233c49908cb001c4e9846508cd156631984df04d90a760e48553053912660038886866704bc011427b89b609ea16ac2b11d910a5e24c8e4a84af095c079802908de0cca12bc2d508de00a414b825705322dac79989b085331a1415542978f0e11bc16a8029011226c212bc02905aa11bc5a9408d8c760524158849308ba37448b391a50ea6382c3828ccf1cfa0a5c14c808d0276095c710855885ab0b2c16a82a689d3224c4db42d580520b5434b829a85ab03cc3c68029000e1e2424789b90d0a0b54231815d092213a44d782b305960a9477689b30f2a26dc37988c9220246a23cac83f0b6e1e6c39d8d6e8f131e34014800701e626bc34282d505661a5c14d8ee70f111e36014800705961e1c4d782a70f1a0a6c3ca868513811e560038189120a0f941f5848f136a26cc77689b88f1b0b2c3c5c697054d1e266ed88c88f0f00a43c3802901e600c452747879492001c4b54781935e001c5a940fd9a1e03f467c47638ad6082a3b0cb8d000e27323a8c51909c51d364f785b713c90f563a589ff07aa27a23a5c3eb07b2279239fca130b6e27fa399c42b0cf5176e272835f0bb51cc62a785fc8e5b001c0448bee8e5714640dd85968a1344842d1443181e60d6401489d713f626d44c582731e150b46732843084ff077c6ba417386b605cc4ef827f0a1229cc1688f33171d14260b989df01120b42106c20d0a11138e1068e2c899b083427141c3841a1332025c1c30095057e106815e8573083415c40ad815a012a0c7c18f0095196632c804a8b5716ac025415582aa012a001c00300951c9e106887c8e4308347fd471d841a3be2328c6510095031610680c48dd3083437442c1841a0b0238cc20d232d032610680c8885308342144715841a3e8a321c20d0c85113e227804a8c5b18b40254603841a180a385c8170095189e313804a8e0f08348a34703965a012a00dc20d0035038e10680e28e03083460146fd841a1c0a37bc20d206d1bd61068b1e8217083408546f3a25e012a378c20d22651b961068eba8daf083436b46e3841a42a217dc2fb009517a62f4804a8dbf083467645858b0a012a0dcc20d03711b661068fc485eb083417a46b7841a1ada362c20d1ec1147628e804a8c1b183402546bd841a36ca35dcc5b00951ace1068f8e8d5f083484745e78bce012a355c20d1031085610682148d2b083478c4689841a37ba2cac595009516a61068760813b083404e44f989f2012a2c5c58b009516262c4804a844f089c02541a98352012a0d7c1af009506fe10681be8437086c02542238446012a061c0c30095087610e804a8433086402542098412012a103c207009502ee05d804a834f069c02541bb841a06ea2cbc5970095169e10685a68b4708342d440cb841a032a105c20d041508be117804a8b3b1674025459b8b36012a0d5c1ab009516462c8804a836706cc02541b18362012a115c22b00950ede10685a2854b083415240b7816e012a05ec0bd009505ce00389cf04fe49040b942d186b60b4413f882f13be0edc0db459f9e4a012a208c59f00950b4634c8216831b06347e3804a857728240038be68183030402540ed81da012a13fcbf5000e285a10bc6f50d1e30f410b8c3b0dea000c0258bb50306257450782bb014e1b8c55042178d361bd20c0c35b036e0604260868d001a277c3ee8a1683030d6c0db82170d0a060400386f5105e0a6c0a28b4f17ce109c2498b27208a1cf4187827f08c22f243668bdf0e8a3d1439f82af0d961ce43418efd23ca16b47e68bd484ff399c37a41818dea20bc249829b13be273c0a482b104fe39cc31d860904ce0a4414b89930e1638fc75a818113d5085e1ad86f5036e10444ef8a1704e6277c50b82b50536273c36e82d104a6) (ReplayFast.packedGroup 6 0x994333839f073208ac2b2863323421b92132c26700220994115826b0cba1a3c156426b8022099c219826b04ca323464583831dbe0044115856500063234645868f0d361a941ad86df0e4236642e886d684cb099416e426b80060b74245847f090a11e4378426981263e4a133c011045a08cc132c0930e2a000a12bce0701fd090685f863d172100461558665002218ca117c6a70062273210cc219028e090210cc83512dd06fe09f8120835301ec808419f807a144c0df41518a1e1d92079c2b30ec100a60939034802311bc3c5846f054e05440088631035211bc1d986690cd6197c1528f9f025200a48f08091013608ba014c2990aa6150c0148ca304a900a601480f3030e067c703892508b60c7c2f08f5282a3134c0084101824e1232008c1a90c6209a400881a90c620a64155865f0cd611bc1528431076600a485684e702a204040cf8ca30add067e12b80f3030e31a462b826b18bd040607987fd033e04020a8d0ad09ce1554276826d0fbe37fc7fa8d1d1e92194c10c4011835218c414c83b308de0aac335865f0d0a09940b982a50862095c01480f3097e067413385550fbe207468e801104da484c3668dff1fea054466d8269215a194c2768789043205a43c9873f086a477c15191c50ea60a447468985131a20fc4cb429984ae00a42ac426784ae00a42738f0f215a11c2132ce1b0a520aac0148265090a11fc13382890fbe484c0b58f4884cf12140148e410d9a1742132c0290532411412b84710c0e099413342998a0e42b427683ba835300a40d48d2884330e941a5845906260d920d4c5b70a4a00a4424846f076603cc14c85530c62150c2a786a90cd63e7c0d48219005241140798141030e1eec094813909da3d4c379832f0ba23b3a1ddc5d109760eec24645b7805201047ad91d28a1f154c70a42699ab2095a132c26504d10ece289850f09be095c0148d1684d309a4653429b85b20a6a173c78311f503561d98833105e27845f780890f721d9c2db889d097a16b41f88495028a0354361884701f6061c2ff8df1058a120c3238cd50ea60b9c8028289028217240528bd709aa1eec8728f0107c618b429043b381f60ecc4f08bef0112061c40282c5200a4392402c9e117de02243dc889f11390ece354915b17ae2fbc1d9915b17ae27845f78089245a1ee21eacb2721b905460a8800707a91c560c18714819312a40644801811605ca3ffc09b1c11004600888dc8ffb2b6c00389908c97158432547fb8322065411647f7872e169a3fac7f5126e233424a893d123a241439488e68feb1ca44738699123a24ec466877912791ebe336908900451ca639487af0c511fce30c84f88933130434684988157163405541c5838a419c06943638cda0d8a3a4c65b0c9502ae46680ab13ad04163a4810489c3236c27088dc8fc7024c38a478785060b6233ac78715b50dce66b8cf51b36366468583731b2909fe66b827f1b11062e6ca8cd71b32062c6ba456b8ad6157c11645ff8fc6001c43b44e1800e2dbc46540118fe61edc3f984e101e6004446687291e66239a008c7f3002219bc15385ff002219bc12b84e1091e03cc7cf8f990ce91fce01884e181e619cc27088d68fdb01c401140db81b62e2a3f2c2810c651f860e886588f971f2c6bc47dd97ae001c4fc47d783de08523e5c02919151d1e01a80228e3f0f941f888d086fb1d1c1be89f888671a9421946d78bb2365a367c2010252005c16c46bf83da093234fc18324910b7635282dc83d707ac43242dd85ba11bc34f822b0cc6000c2d383971b2e1b5c34786311b3217640b9469f85ba000c2378c8b0306323434f822b0d9e1afc38f46cf807608aa301c7c90ac6180c2d2865d1c711a7e16e818308de08ac00192490b060e741cf869f0d26322c64687cb05061b3c37b47cba4923c1468e87148bb317646ce47c98cce0e7c2d342dd80060b7411647c78252008a3d8c081061505463d8815107ba27fa3e1c42d024e38923ddc279215903d618d80f507811ec60a888d680af115c21680568e3f492438f839f0122373c32e86028eb714646ee474786fa02ac46d45bd859626c2274c397249112862fb8232893300344d843cd879a1d6a16cc69705960b644d8849909821364006449989b20b2c16c89b116ca02245248b6909422dac482878085b31a4c353803105b10bce7be87471c310b2e00382f312d60b2c3c081490562126446484e9164e37c42e790eb136d1266274849909b20a6a24cc00709d2126434689ba8933001c24c875f157e26bc1798007167a25aa24cd0451ba2313c3d689b9093226ca274c00705e625ac4e082cb24821e0224cd1e513690bce24c868d0932001c27485bd0536001c6ed88c913760fc41658499164e3ecc2d6878105e6179429a80070d0a18cc4df8609092642048d9449985961e042de829b000e27043dd8007059616f414d8ddb11921ec44dd83f105860a242838f9f130612fc1468e4304ae1b3407b89b309aa05dc6ea805f0c6611e4245849919b635c458a47b182fa1ec23ddc7b3136d1ec612b8d2c8b7b001c2de84d9138116f600385bd0d4626ea2dec5bd058612fc00382cb0f020acc14486970a0e0a344df8f17092622ac17145bd800e16f44e086a30f6226ea2decb270b7a3eca3d8c0070f620acc4d747b1800e378c4d982c31f4a23248d487530e0a)) (q (ReplayFast.packedGroup 6 0x34dc2f686510ce10a8600187f509c20a822f6c0330efd052e32f8597099a17b434f814b05861a967758c628d3f000c35182d9030e462410945ed8cbe165c11980c30d4611bc001877f030d13ce11c84cc894f08e40fe44178bda08c20c6ce1109e6105c08b818c82f70c640bd42d58006129c16a800713d628041e982168d1327440e38a0a854f1a2411582330cc60a9a224c003089100c611c80308203040400b469b89ba47da001c6a700050d6e721917a802300441ad431d80220c72124c01104910416008810486e700441b9469380221fea2ecc0110bb11a3e00886ce831700440c5427f802209fa2b5c0110ad5128600884a08ce3004436d466b80221e32334c0110f39199600887a88b2b00442ca451d802214722cfc0110b3d197e00886ba875f00441d7437f80220dfa025c0110095057e008815e8c9700443d540ed802203b22d5c0110b55055600881548c0f00443b7460580221da20f4c01103d117a600886ea8bc3004479b45b780221c2a2d1c0110e050636008818c8b33004476642138022084a2c7c0110c0915260088ef084630044118450f80222c52281c0110bd110ce0088c7685fb0044628422b802208aa16ec0111b290b6e0088d3e858300446e142b9802219c2152c0111b390a560088c8c850700446c9426780223702117c0111b7108b60088d74841b00446ae4205802234020d2c011198d060e0088cf482b7004466b415980223602095c0111afd026e0088d8880630044220857d0315007e10282b88007007c34d80310136284400186a5042d026e34d868f034a056404d80cd84f20a2204ec0111b31000e001857b0881026e133801f8d36026c352801f007a000c28c82a50ea205640c18695049d007e0018519054a04ac04e8011003e000c0ac8d93030633d46c28d7f052a056a04ec0110256146400182a502b2364c3d2822e81370b74095869b0866000c371809b095204041418d1c8137004400186e301363234645809d0aca04ac24680cd054e0b041418b270c9503360018693019a005a0acc2db05f9038e2a480e3017e04ac0ac40e3817e187c100801104564114008850f017e13342818397045a1a140b986990cba00ec106802301c60b546cb4503873a0e5c32e861f06f212b431985410a0600ec2158dcf0c1516360088dc687672f1c04489d484cb001c0448bdc845b004411640bf80221a1405f8173045b164c11640bf802208ac008822d0022099405f85d30a1e1664331839d191a322c3018127076515fe0088d4084cb133432e850f095a0044132822a8ab3004411583970459073e18c81ce8a93004474c850e8a4b2b14003898484b30a3412c87e08a43004463045158b7a0b2c0448b648a1f0044208822c8a0f1a9c28341d980220762283c68d0fe913ae27088d689c7004401e823f04591336008822c83430c840d04499842a086a238c03f019511060088d9a887729ec3848dfc873f00446cf4329828218cc02c85351ce109a60088d96837f0044194410180221a24080822b0aca198c35985f90a2a168c0af809904d2347407981bf167d09a621e843b04d10a1e008813f1a5909960088c8d19161bda106c011012232346458e388203198c008810100761a2428a820d0b4e133435984e30fee32346458d97073a0e7c2b082871b9e049c01180111916323416e86311b1220546cc81eb03fe176437c41d58022322a080c0110cc63234645826503aa0402132c6630ac2160c37e86a30881040600886630d1214542d1838b19160e7c64685f500761a9413284ef0b0e18043098101027109960c98d13112e066a0eac4e5002213ac27385150b460e7c1c58c8b191a00ec34581d50e92373c2468127004508362b2820c83ab0754132437d8022323457b4357802232e214bc11908dd0a4e0088d0a8383098c14981c081e71a94351844900220d5c92486250c121a94351868b0d2e03cc003858d01121cb43fa8c4b17ca2f4c5f882970afe1e3c4448735178e1b043668bdc81e7004492486a50d461a2c34b837d01e602ac3fa89dd13ae15fc1f38d030bf23402079c6970d461a941be868b01e612644fd884d11b90df6008924906fa33d21abc6250d461a9434b868b08e20d5c44e89e11422282c247845d11fa0acc4e8435788e2189430486a50d461a2c1ab89dd13c61ab431b877c86af11c431286a30d4a1a2c30480f30932283422e8356893318dc7428859056611744e540f3940e284c14b8791157e03cc169447186ce189435186a50d2e1a2c3048007011200943968bf1052e1e3c369868b0d4a001c3fa80a70d46022434b872d1f2e1d82224c0110891005e00880170f0d11be0088d2c846700441194431858605d21ddc3e907ce085a1dbce2522850ece7828138870b085c04489de86cb05dc11b81f686b7139c26f85b30b3d0c7e2c3825b05050c766cb89fd1b390aae2a485208417262c4c689950f9a265a066c20b213a027406642a78a2a0a962b283b685470b2c24c42999db645ba124c2491b2d09b6096802284d709e489e42658bea17ac18e858e825704ac13c812b0d5e000a095c00300220994095822b04661594331826a8257004469680030d3e0044136822d0126000c6458c8d04ca1d8c35e82990256053c0b4900a85330e14318868f0d4a2002136c4d705b909ae35286b284cb099c21980030022) (ReplayFast.packedGroup 6 0x8ca13ac2ad020209d4079809123c10ab607980910f4d0406349839d06fd03ce1c2810101e60e3c2c185f506fe0ab43628f790c4a161c70a843b00fe38da156c10101e617d441240f3855a03cc1d9c40f0d8a17ec21d40f382020e1467882ad0d8a04040798f78855b0e141194101870a16a4080838f046504061c285a902020a5411981d51c4904061c285a904561c5c2c9868b055a04021d8c5bb07610e161c2839d07220e6c1d981910a3e16a41ea85b30ab611f424187310ace42747bc43d58b760f5221dc0f30c650f561d985a90a7e0e441ce85fc87670e141ce84cd01261af21d8c53d0bf90e160ea838907360a542464365840e08c21a8c07d01650bce2c3863283bf077c6bb41bf837e0b9e1a880b285c7000c4e4800717110b1e04080b284fb0d74114cfeb0165083e44b80d2833717e40df4199846208ac28c85a081930b1c25e8a1d01921a0c24187e88193287412282c7097a05dc24287e88167066413e800713d61a2c064822904f9007e059801e8333000c2e980c904fa001c4f782e303360b8c107827d000e06644f68fd513890b8e13e80c9000e1a344f7419b8c2e224c0cd42a9a00a034a0ccc0c904fa001c34289ee819311bc13e8007138a09f400382b30332083c15489eb0192360c4f642a9800609f40cc8007055216f434b800304fa001c10782b30ce627b42498e85166e182414887c501a50aa613e8199041e0acc00381370d2e279c4f6845d21d106660be8003033209f2064c00304fa03240be8199a482185a064c27d0566001c10780c9026e0aa44f340c984fa174c00387d305c6279c25581990c3a18cc09f85810aaa0b847a982550192167a171c00304fa001c10782b31106071c4678ddb0c2d0b66316871284fb09f434c800305b229a45cb827c85b3000c5e5800304fa1a345e689d500061de45c2427d80060b645e6827d0c2e083c4ea8f3317090b6600189d5041e1a145e582d9178a37443aa8de917090b66162828d097a109c09b83d51e2d08a600389ee841f000c5e3800713d1066e003819b13d60b643a9822913de083c34289ec85b3001c4f482d505b2083c4f642d9800e27ac00389c5146a279c25f819b0d0a380c4f7874d061e20fc3cd873b0762118c7c08ddb119d08a60038e8d107e2712107c2d5000612fc3268ddb172e10841ab86a91e2e2872105cf9f01a5066e00187a282230fc438f8eed119d03be00391a9189e1a5c46c40d38006034c3af8abf0416001c0cd85251a3e265a069c003041e149410580070336265c08887fd0452034c6e88905131e124434b81990c3a03bc4c542298006083c105800702221ff46ed88c5088646a46e8898b13123bb44c7420f8006082c003819b132e149415981110ffa2654249890512ce376c46286a9235222ac17189888337000c08887fd0416001c342899509261a2c37c820f131a0f6425e819b0a4a3f544b382c91e4623147c087550eb239fc3bb8a1d1d42182431985350bca16b47d986111301083e001820b000e04443fe88930d0a034c2928fd51329082e105868500062b7c0cd81110ffa261c105868b0df2083c3aa8e51155e1492107c0031ba21eb466a8c4f15b22b5447d91e515a5082e00181110cea28843fe8987092a2b844828ac48223000c105800702221a8c56e41118006082c0038111041e3d3434c82e715bd083e001820b000e2b5411488fb0a4a389c34c8ade82230444001820b000e08a4107869915be0b9c26884a505b10b9e001820f0416001c0be8a210ef22b12088c0030416001c114820f02220b661738003000e2b54569867309821a6456f857907a22b0c09b82f315b10446001820b000e083c33984c107a22b0c26783f515ae08a425c800311f605048728133055e45bc0888165090a05c451042298d32413c001820b000e2b7c1078ad50d461be43e68ad70cfa2884001820b041e001c1148ade841f000c10580070d1a2b82105c6990d1a083c351820a841f0b64351820e85b3000c4c389970a4a19f492080d2845308a4292420b841e413c001820b0df1083e10780030df2000c4c38997131a1ecc292420f8006083c4c58987132e0fd429292410aba259c2d68aee841f000c37c8987118a265c4ca8957131a083c07b80d324822612107c003132e1be44ca82d91bce083c1b2898a85b3000c37c8987132e265416c898b0e2214921b2c9950f7a1dca16cc003132a265c31b8987241216b416c87711d1a1e5c33c42d98006129470083f5241216b418d852f08ae1be4462898907de265425c819b0a4e178c2f285730a6a208c21d803f017618cc07f8fe2841f23146f28de70b5a083a150c26902b60c9416e428580061cb44f0427d80060eca133c0030709094e00189d907ba277a0e2c5f90fed068e1428100833b000c0d1403ba31200ec10982d88077000c01d814b0d46061c0ce85f90bea04fc00181e90d4613640ff86330ffa034c0e285690e8a06b40df8988833b000c01d86a3030e1a5c26c8233099a02dc08a80bd23120674157823503b20a2c3fe852501a6094c36e8745132d0676144828d215a135415681d104f900ee0a5846f02f20674119803b0b55067600184d90d2e1a8c0ce8179054217e42fa84e10456181c11d823702d20d9444b8987132e14942f682b304cd17b600186610ff913862fc84d90d2e1a8c0ce81790542)))) (q (q (q (ReplayFast.packedGroup 6 0x8ac28c86430642029c04e80fb0306056c14982a5008e148c3ad84ff03ae018c29c86b882df078c09840a78262029c14a81d51fe9029e0988099014e049409885f70456462c28c816f1c3609320b7c1310bee0494115918b02de146404c85430d0a09342af85d107f21b620b7c1310bee049411581d5052a02642d382f50dca1c841c9840d07f2158434d85630aba07bc34182bf049a025c0b7814e8263049414a822b01320dfc08f8449026217d4284804508ee10a437285610f860cba214c22b08523852098c1310a1311dc24cc2a1016511de092822b0eb6154c2244131824a026408f822b06fe01143628d2302620cba224c125045606fc71485a885ab072417442a788ee15842d98508824b0b5409282a70c6511160f4838507ab072406942d5824a02642fc8498824b159404c812501660b541ea811e85ab14342fb84090b49049604c8125023e15942fb86e50cba14342d284ad052a075437841258642026407481e3024a09a40c285f505a9078e04c80a7822611ba04cc01d0206029c04c81d50bd202ac14a846f03c619742e5838283c7007404c81030bf202ac2f483d504561464237837f0ea21574390855b02da1a0a055c3c9053d026600e80a70bd2040c118809908de133c05582a703c6157411d801d0bd208c411f80990d7a1a0a0f1c4ad0d7a0ae2053c01d0bd2040c2938231014e078c237823f0132133c2ae86bd04761a0a055c231003a02ac2f440a7814e078e00e85e90a4e08c4055c237045a056c08185fb05d2078c04e40a7803a17a42938103046208ec0538687083e03dc22440a7803a060c14180a7015640f415984448a4f00742f481030a4e08ac2b2823703b2034c1c28a3b09421692293c01d03aa149c2b685a68a4f00740818519079217a429382950ada16943338563248e0a7c2e5c169089115b62fc81028a4f007408185f919a5141e20380b289ab190415c42ad855a0a9216fc15b05be027224cc11f0ec60f5604c86e28207056c134810303050ba60fe80d284ef17e42ae411d823a0ba400e420d88ae109c186834880c3034c2378115041a18147dd827908de045406980611b1e09fa030c46f022a034c30280610882046413b854d06c70234193c2690bae0a9213bc20d08de0454069860509323eec289803d00c20464086832701a61814349853d04ee0de41268f17025a0d8a106c46f01a604540f2406180c2079604d815b03ca08321b5c4cd0126032a0f0c1e104590c9e2b6827e85bf0c9c16e419b8bea066a156c5d50139071e8f4869082230c4c05940c981e6165a00ec01d0a0e0444337800701922374920870a82232e5c00e40c98d1a007606482ad01921d3400388dd0e16235c34b82df003a19bc0e381890b960fac088401d81921d34385801d059603243a6800711ba03be1598f9f05860c04069401d8e160074064874d000e1e840ee401d81921d3400388dd11ae19bc4828c85038e12443a985cb11a2007407780b281931124064836b1c7e13547db436b8e52001c3d080d303ba152416542df811a1bf2131c23f045506d6354800712e902360b98685036e023416b81730d1a085c0c081b50d861c7c24e83d5026e0aec2128dd108ba1d4c3aa91671aa239441b58f96811b060416f800702e61a3410b818104c61c7c0da86c31ba21d5473f89cf20fe023216fc1370575099e3468172836b05cc34682df05ae099c2938773042e0d9c0da91e51a96009216fc0070efa25ec3b981b505bd1df600389cf042e1df40b947738ee6001c4e7817301921dcc003897b042e1df67ea86850e3d1dce059817305ae1a1438f821708c2223c1ea476f93020a32361c9f7000e1b0a3b4ca05000e1aba101c313205a080a3b3c17d09a11d8e2fe8265847e08c2001c00304c91456001851481ab000c06a424180060902151c003054508660018218804b000c0124105800604123b0c0030fb902ae00180aa8e53000c394474d80061fd22ffc0030bfd16f600185bc8e77000c44e473980061d821d5c00307551cd600188a28577000c15d41b5800606d2037c00300dd088600182208e63000c3c0435980060d621bbc00306ed1cb600188628e3f000c4174435800610d238ac003106501a600180688e23000c3dc441980061062385c0030f6d19be001866e8e13000c415470380061f5237ec0030e71111e00184468df3000c3e2416d800605b2287c0030a1d1bde00190b88de7000c64041878006061a375c00310cd1b7e001887e8dbb000c43d46db80061f3a36bc00310dd1b4e0018bd88d9f000c5e746c380062f52360c00317a51aee00189d88d67000c5ed46af80062f8a354c00314d91a9e0018bdc8d3f000c5f5467580062f92330c00317c1197e0018bf28ca3000c5f7461780062fa2308c00317ad17b600189c28bc7000c5c345a1800621022c9c00313b9161e00189d68b07000c4f045818006278a2b3c00316c9157600186a88a7f000c4b74527800629ca292c00314dd13ae0018a5689c3000c524447f80062daa23ec00317e111e60018b928877000c5c843d580062e3a1d9c19303220e1664781f901a50ab600187f5000e13aa13ac12f095203fc32c8e1281e703cc23c848508fe122c13a839d055a1bc411542ad84ea160c1c781010d8a16a42a78f790bd618942c38e15062a38dc0f6853284eb03cc13a87090766) (ReplayFast.packedGroup 6 0x1b2c08284a506ba0fd4098811700ba001c30b921b1fb904c600381350c2e126c7fc80c300860e8a092c05d000e10ea08bc1370019042e02e80070876017400380d50e2a02cc00e810b0c22041436886c705f2082a085c4a507ea1d9a082c05d028e00740038ee10c210356351871f00d2007e346805d000e194424a801f164e437438a84d90e3e0f6426487551ca20a147a28710803f17fc00f82c50b5e02943118654803f1a2c162805d000e041434684bd01aa00748c6801f0ede1a0a00fc0b3020a1a3402e800701aa007438f918d0e2a0174003868d0ca212542308ed90ea63bf41f585ad1ee2033c2ff801f0ed6034a00fc6270392007a082c05d000e184409b805d000e1a3432880b31fbe185a034c069003a041439d805d000e1c4420c8164820b17fc3144069830a174c1d6805d000e490c7658fdb028201f403484a30319017602e846e81e707240d3808d0c1a089418f40ef87f602ca032c18500390176077801d030a284402e80b3020a1c5403283eb07be28541dc89f880cb03bc00e81851422019439d858302f203cc388410581de00740c28a1100ca1cec2c181790e22017405983d301e706244e840ef81de05f4388858300ca0da439d40ef80ba02cc032873b0b0628448d4875f157e347c4e8405d81de1c44032873b00ba00740c2829d1422034c07981370d1103ce032873b0b0606145088273056a3c2c2de405d8b06019439d80ef0e2203ec0c386a30e3e1a7438a83fb0d9a46e402e8c9681df019439d858301e616f407789d081e717fc0ee40658b0617fc0328711019740140ee80cb01a501962c19005058a034c3468a1113a2052415883010b7a04dc505848f00c9032e2a485bc811b082404640c58136078404e40a7882e093204cc31b215502560d88591099902461f483dd13e1023627684e509ba13c432b856b0456133404680330122093412781c901a6025404c9053014e045c0f38298814f13b427284dd09e2195c046856b099a08ac048824d0392093c04a80990b0a0c740b9409989ca13c427684cd0b0a13e426e8555067e075422d84b90ab90256266856b09ca13740ea82950346116c0b9921104561334319809d0cc607142ec8268812340ac085858a811b09540f280d2807b133401e820880c314ac29483c4809307dc107403d84661334024815b012600f438e404980b2000201ec11508dd00c62478f8280370ab42204001800200c401e803f073a0f1c28b830d084e006c0658091012a01840248459062a0cdc15386b7087218ca030c5a70e0216cc1be4049800200c401e839d24920f1c6218060808f0d34059403d8062011c024800101320464046819103aa3f3c1bc803d0a32180c0488499024e182a04cc031000202347e783790a3200f402487c9008e069416d85210c06122c38383970afe0c9473680b2811b000404681bf052e011a046c0310002135c018850d0092029c000804703aa0a5407186030dd2122414b80a701c602640238049011a09a415080b31fd601be0378359079e02e6353800713fd029e02380010092018401887f71bee126204cc0490062000404c86990fed02660008031008e01243e4818509a101260238031033606b405940478062011c0df85f5000200740238671037e00c42868049052a075423785cb0c0501260008047037e0314018850d003a19c404784b90542075423780b32192180c0b480f8808f00c427480008063011c0008099007a00c434a4047814e000404c829503aa011c3eb82df01660124018844101720e541f98407080a1bd408280911b9e05740bb81b70d02478c6fe82ac817300c49248000814f0124018800107224922023c001013200f401892490d2a0004024839102b60a4c04c83670316067c04d822d04fe011c0e04099899a000401887e2809300c400e8441000219c404782690dea1a54334815b007e138c16e82a506da08dc38d81d9009208b2031c3ef04d100c6018808d0002018c0188061013211043498327049214a424c80a70a761444827863100561572053c4bd0882018c12483270a520264059869300020a840ea853b0a2202e42ad881123c21c9a015c5b300550266031800100620184220808d0aa60922018c063006203cc00080611ffe1262018c063000200c404c85fd0aa2018204cc00101321334018823903b2029c7ff80d2814f024c23840998062018c0008099014e348a04cc1bf1ffe0852018c001006200fc70b836a80c7000408c8140806302cc01885fb054100c60008297037d0006031800101660494119809905be144c38c84b7038500ae25682b88003018c1198125000206fc289802b0aa23772015c0630132000408f8231088208fc1b1400181321054046812500c608cc1188441000200ac0dc8031055900ae03184410462154c0b740018132102403184410afa04c4016815b046608c4000804104f206ec28982ad04720a2a000c4410afa15dc2098409082a0c8407d81d71c7e18241bb82d100560002098c063088215f42bd8099081204943128d270ec104960318441046608c404c85a9024a04c420a8341011a05be25382ac8263049403182330b5208c42208099023e08fc193808d0aa21d8a092c06304663854053c1370d89018e092822b0262018c27d80630166029c16f406382de04940988099082a10242d38663073e)) (q (ReplayFast.packedGroup 6 0xa2412c85af02dd02860058739172e08640dc80ff0d4603ec1da80598d32007a019c05f07de133c66d400b81fe1304005803302420502019c0890bda0b0c1448f9f0252034c3bf81330a921cc2005c1a3098203fc00580db026e1cc40198121042604bc09a900509a61db413086f9064218ca019c00b01b604dc04485ed0e621524105400b834601640508107001600cc260855c8067001c065400b820e016400f81a30d1606b424f87310c560b0c0058037006616bc2e4815f0cc9041e07f84c1019f048423740a188ba17b40448e6709d5016602c80ff0d2e03ec1f8845d091e13143ab8f3501420cd408481ba8143130422e848f01fe1a5c07d83f1098a1d7c77f87571e6a1d4c02c8073058e01e406980a10a9617b408380cf067206e40f8868505c606b42df81248673068c161850481431a5c07d80ff08ba123c1f884c50ebe3bfc02c80a1037504263af8eff01430424018c0a100610cde1278fb8866b118401082ed0c121b22197c81508b6020c10b4325822208b41e24323888e06e206dc9cb000e036a16ac68d03590a1e2e080fa81ff0a1c18f8739034611bc0bc81b905aa03740708323000e03fc733845d01b50c8e19185ec85ab0a1c18f800108de05e4192832f01f61ce416a80810182461c0dd80d30c0a09a41ef8202865f17b40dc80010e72068c0f281ad1e8a399c3a28e5108ba1d5438480ad0f5a06ea192c46f02f20a1c18f832383721ce40f2846486433ee40088fb083cb0b14802828901a6142c0f242d58bf6181416a80d2863f0194237431980ca0c6218dc59701f50c6617b8d46862f1a8c07d41858386116a018c74f0062182417582b0824b12ec07d83bb020e033c0c2845b061e0494088431583820a5a189c2f501d20202185c18106130444059430781ee318a133c0b320120a520a2c111078103ee1338144810703ec041430581f61072180c0fb08350bfe07d8422854303ec150418781f6107a07cc0fb01f1048607d8186803b048400e412382460072124c249003908b6116801c80ff01fc00e42fb86a20072060c0c100390be6207801c85ef103400e42f587f20072172c4010039044e089801c8233046400e410d821a007208dc11b003901de03b801c81d303a400e406d80da0072070c0e10039039e073801c816f02dc00e40bd817a007208ac115003901ae035801c82f305e400e407580ea007206ec0dd0039003e22c800e85b7411433d40a5858a029216bc0690b350b4603487f280631174018402b854600aa165c6010e910afe24883cc857b13c42ed42bb854610ca008c069002109063398240856f01a43c442b580d21652158c0690a390ab61518e48854f01a42cf42a580d21622151c0690821020e190808285430c84210429d86420c1214cc321061502ce1a780b2852f0d240594295869602ca149c3f301650a161fe80b284f30d040594273868602ca127c2f70165092620480b2845b0ffc0594225867a02ca10bc3390165085619b80b2841f0cd4059420d8aa202ca101c54d016501fe03f80b283ef0bfc05941e78a8202ca0f1c33f016507862a380b283b70cec05941c5868a02ca039c073016501e603c80b283870c5c05941c1862a02ca0ddc5e3000e271a0dcc7bf09d506de369800713f506b63e88478834b1b7400387e6834710bc2d0419f8dbe001c3f5419b8f960b92076c69301d9029689680a4833301a417d418d86324672056c49519aa130c00e80ad0165062e6b48556830b115c85a41818aa602ca0b9c0b3082600720b7c62d074d01ee03d801c82d71304346811682cf01a4256841109a9058620280b2828b06040b081b702e61a1410b865f09260b5c09b81451caa0aea0b0c77d036d057603485b309f20ae208fc2490881042e691861d023e042c0228fb10ec9042e022851f2076047c70b819100d209e408582b90a82166a085ce17023e147c0c8810a823f3cb469140fd81fa020608f801c80fb08c41ed811c809715a431940178072005c28f8d231c2e40ec09b80810579005e2b48017026e35cc025847309060ae2025c017007204dc183837907c5005e67080171e5a35ca00bc03900d2005c03e85aa802f012c0ae904519c23e44255813f09a20ebc07f8257002e171402780d303b6346a025c03900d20d0c706830909be012c32586410b7a0b2c15185150e62159c23f8f3309c1057603482070999051e10680b3090a120c6488c9706461d2a098c65d0e2d042e2a085b2818f031c119410582d205ac28240e58322065407140d58b0e0f9c2c9409187ba0fa404880070d9d031e355800080d30a1c000405d9c163a3433c86770b5a1154225816701ca1c3200fc05d000e01a400f873b0ca20a143888495120a10ea034c01f0d461c7c03480c701aa1a8c08283fb021604c46f084751e29031e06a86a3020a0fec08581311c8a017400386110e3e007405483e9040a080c8cd80c68263171c18980e9047e40b40cc410b81aa0fec189805d000e041430886a30e3e3794074801d205a4072082c01f0d461c7c082806980d21c52082d1b901ab0174003843b01aa1c54082867d0e22100405986a30e3e007c39d805d000e0adc085861102c2061430b84d108ea03a47c483c10b5a0c3c91c8fdb0f32034c79a81258a6e13da085d04f020b035438a84c1003e1cec02e801d02161c440a28125190a) (ReplayFast.packedGroup 6 0x15c00483c902c5015e237813f014e04dc079811100ae010c14a40f381f60264048826881e3061401140ed885a116a053c09900121a8c07d83ef053d028e351800881330c7c0044089864e110202bc11104cd00960398022801b081c8354009800e41140048089001a07742b3400d801a007c012860f0ff2002a004c00d003e002c02b80090ef2001c05181e508f9002600480cf05f5015e006801f004a055c39a4019830218ca004c02508be003400f8009111e002a009c81501050026237813f000e009422f800d003e1d0c2b38133000e009422f800d003e1d0c2b3812d0002002407680d308de1b5c0118019040e02dc06e822b046202040d880130c0a00562fb852d095d004e454824d014e06b2004c46f001200040094009802a0024078806a80270744003802508be003400f87430ace03b406983790dae026445486a70a6a0c441e586c100260f5c8ac87251bd2002a009c01300120384060805701023c3c17c816b099612ba076c007004a117c006801f0e86159c09980ed00e2072c7ae40ed88de001c012845f001a007c3a1856701da006403d8001040e02dc2274019803203c63bf812081db001c012845f001a007c3a185670dae09b204fc06b028100c6096813300450036342802501da0224003800d04420864018400d8d2e03ec07680251ba2126c00690450c3e1d4c04484b1084a001c00582190c3218cc29a80f1120a18f410886a90e1a0d4c04f82d10332079c2958529031a45340b683be813f003430f8633026600940768dd10eaa4114728812d013d03c6006861f01da1a5c07d83e50c6618640038089043204cc0128dd10eaa126c82287571e6a39443a98efd06f21cb4078812d013e1abc079837503c103ce075806905c20ae42398d2f08b613bc1878209218e15c2078c5350c320b440cc81e7055e062a076c00d0266001c23e86d70c56002c39a86f701da074c401828a81db002c30f8133000e1b5c3158735190a1b2c31e82190c66186434b80fb00d2009424d842505a204b404f86a70422059436080c101d9027e07585e100d2027a075c475090e0ae204fc66d013e1ebc01181d101ea0a3404c8347015b08f4266409f804a126c1038eb9013d003600680a3804a37443aa8e512466002a01ac6630461009600380250cea00d408b8685022e04dc59380a30c4202b40979005058a18cc598836e815b001c36b86130be1028e051844121262c9c16287db0f8100d600380250cea1a2c1e881370acd00960058089000e00d401285251e661a7c34580fb0f5a1d5473f8f5101531a1400f4035806a1a5c00f8aaf0d2e007c72886d50eaa1e448708f6908c218241018632806b411407d8035003e01a434292331ca21d5405687ad044100d607d8495006a2abc7288755189e13243d68cd500de08842e780a8806b002c4478461049e207c78240319ba21d5472884950062054a002c06f0afd000e0028827000600d43b4400380061aa43538495120a002a01ac0030d521a9c345819701f5001600286a9006a1a9c09b8d4b0d6500d600286a90d1a1a6435780f10cc10016375800302fa1ed40758035038e01cc1bc86eb026603cc001817d0f6a03ac0b880050106121440a40f38d520904346868b0d4e0a8409080f284831abc07886610d2e1a6407d800b10da1a9a078c779001503ae07880eb0f6a04b43a342138a5e22520f8c3ed017107261f7835681f3014c07c41bb871e13f20dcc237046106b629484ae83470bec0a0417b899a0e741154093812641aa091c63b024505be04585fd01f505ae11984a10a1a12ba0afc111045a0a520a2c20301f504d60f38314824b461c07d40c98a0e17f406482e681df0444077826e8213058426841078b860efa07fc35d028903ce1f6857e81b706040e4807f03f9032e112845a815303a419240a18382116a02cc04f0105002e005873905aa002c39c80ff014201640dd86a301f602a41fa82e30d3a2e5c0dc40a980161ce402c81bb0d4603ec25280a101fe1d9c0dc869d05c60d740548111172a38047f6875c8153002c39c80ff00b206ec35180fb07de058c6a3405980161ce4351800b0e72032c34c801f015211ac25c80ff01f60fa402c857905c603cc7088c6701b6116c590811081e7002c39c80fb01fe0fa40b140cb815211b400587390792032c07d805905c603bc08380f280b303fc00580590e7102a6005873901fe02a406580fb021203bc171805992ae0162084c0a100161ce405480cb0792001c0798699106e041e26780fb00161ce434c801f0af20d9c08380db08be0ca4304864e820f1a6409b812f09a60984849844081e703fc07d83c900161ce4069805f0a6e133c10987311ce204dc06d40cb80161a8c39c40a980161ce418b800b0e721a6400f849d01fe0fa44ab82e3015205f42bf40a98142002c39c80070d3220dc33984b503720c8c02e8e968143002c39c84b901fe17b45cb81b904320284171816b01b6032c0dd80a901de0444079845b055e120414683bf048a0f02054c00b0e7217b407f80cb037602a40b580db172e086419640f3893612d434c824100ba2d22065c00b0e7217b405082e30d4603ec0b580db093619cc5cb8219037212d40d180ff094a0d740bd83f50d32007c12083d10c721cc407980d301960abc7f6805d061e0444391805f07de14dc22f83308197))) (q (q (ReplayFast.packedGroup 6 0xe140068103212d003600c800f046601fc115400587aa006400780d3001a00140bd823b02150016007800d070a00640258005047601fc07e803f09fa08340504005870a012c115824d007e023c27e906b041a043407480fb1c22001203fc223047603f2006c00f001a08ac103837f00721cdc3f6400d8032012c007808d001a0e740808019051601fc038865880ff097c05384ee801b00e400c804b09fa40ac03f800d0499048e0908122824f00fc01c80b3845608dc07e404b8a2e14440b74019803209cc13c800f03f6012c069408b899a0c34115404b801e0064139827903d1006600780190096046411980430165012e0078155024e012c17f829d0b22022a093c04b003204840078127007e0c0c17f8301112608cc15a8276824f02cc045c00f02aa022a078c00f046502ce28b81ba8127065c08b408b8466133401f809280fb08e41c2404b8792058c00cc00f0032050401c8e0d09fa146c09b85990355006600781548023089c08f400f8022003c00c807d009603c43e581a1041e0422025c07d009600640d0850680fb00443b28f7900221d94025801907020e341c8838f001e03c43e581910c6605444248231025e15743798b270ffe123412b804502f2053a022c12102d217a200cc07d00221d9400c80110eca012c059800f0a3e01140c88299095209d40388e0701161f2c029810a816701f4007804b0022011407887650f960644113859707320e1c31988490de6157407e8053164e1734246407d8a3e011400880f10eca1f2c0c8807d044e10f414c81511eaa3fdc16380b30c0203f422c85cd076d042e07e81038ce20302045c4bf08f6048406083a680fb068400887650096011407887cb049e0b1c0c08ff70166180422c81410272049c377917b02de091407e400f8096011400880f10eca1f2c25c86a3094a03ec346807d049e0b1c0b08181061202cc09c80bf024e3fdc00786011c4a022a03ec04b063201f46a3813f0216089c081410b809601f46a3851f008a0a6409f83190972064413a87cb00a619c203ec04b0d4603ec18c83ef0a3e011414c80110eca0e3c1c8843d025e058c703807d03e618ca025c0110eca01147d8804a81e300a408540c9850a03ea008c0111a46189428f804509fa0de43e580bf8c66025e10a845a8023147c02281cb00220de43e5821708b500460d380110fca1a8c1bc87cb065500460d38281012e122c06480bf0021028e2ae863303ce156a008c24f0f96004408482150c6500461bc87cb0322004415e819a812f069c0c88097018204b40e38658812f0324078804506f21f2c0c28379032204b40118361091a025c0a680a304920202064c51f008a072a05fc51f008a072c0e781a7008a1cac1bc87cb0322141c06485ef017e02cc11881c301821bbc0a081050241073e0d380450e56147c1bc87cb032204b409b82990a0e061432c8716817f086c05f41cb826e0a62064c203019103c61cc839b06ca147c02284a905320de43e58191025a03c20e3c3790f96061406981c180be056a06ac3f107ba02e2001c00301a906f600182528373000c1b941ab800616f20ccc0030e7d009e0018026816b000c05a40b1800602c20cbc003088d019e0018066831b000c36d40af800602ba0c5c0030d75061e0018a0682cf000c3ec41658006164a0aec0031419055e001858682a7000c35641318006160208ec0031425045e001853e82131cf42ae40f5820618140848187005203d42ae867f047e0e0c11840f581ea040a084c5f903720ba207ac001208a061c15080290aba1a0c6998647041e070416c40e3835608ca05fc23f01f9029e1d880fb014e14a408f40a78762028604480fa813304842bf405787ae07c2014c697004b015c82280e300d2026406191d100ae009434284ad0546187432d863100523b7c05083a108f6116c007816e81430e240d0848d058e11640594099804a0a8c82282b7055a120423d835f01d615d40d080a080af000c2de80250d321a1425682a3208a034c02b82bb056e04c42638d1d1eaa1d94021850f004602fc09480f50881015e00185bd004a12b41518057054e0ebc20187651ab1015e00180690186474406985bd0d0a12b4151861d0cb618c485b86530052110405f8edf01e900d611c8048804b026405386970502000c05380d30b7a026401a80570d0a0a8c318844101ea009414940f581ea0bf411c889681eb000c07d84350baa0a4411740f39c3a06140fe85fb054102660018057013216f4757809d1a523562071c011054e191416d4099854e191482280110cf500d62568069208a038c01a80f300220a9c32280f50356026434c8697208a057415085df039d03d625682a301c603cc07583a9006a474c0698025804a0272079c2a300d216dc053c05709a502661518069018208c201ac3370d0a038c0b082930a0e029c1408099095a0a8c822850f01e615d48d78035072240d46bc8127058e003c02340f381c605841498507014e0a0404c84ad0546143c0e0823107220b1c02340a7854641140088167054e03ac322867b095a0a8c07183a901f606f48e984db0ba2006a051c1210239026632286410595015e25682a3075d009629b80098d2e03ea001c003104e0022003c0790049000e04c80a70012015c25281090d4603ec25c800702c6075422d83dd0222000a02bc0a308de) (ReplayFast.packedGroup 6 0x18a01ec4b9097a0132009c007002a00f425f806d028a034c02f815b03aa013c7d38012807b0c5c01ac0cf002900ae003800f043a0e92014c00704d1005e1518009000e047c01480170a52187c15184ad01ca001c15c84b30055005e00382a301120022003c017000e034a00bc0ab002d00968228022802f005c01290050099005e01a814100d2005c0618015024212fc01a803d016a023c8e8806d009500d609f801700d202ec1cb80c3007a023c012869300e2008c0d5803503da1a4c39b8022806b10b4094870f006900f603481a7007a01a400b80bb01860e5c349807104d900f604581fe804b005c1cb80690052069c01e80e5004a139c0e6860c81a3174c0684039807203ea065c5d305fd031e2e983708183174c18240b58a0e03ea058cd4d01f5025604a80fa814f174c0de403b807603ea052c68f01f5028e25080fa8143199407d409f88ce03ea04ec10f01f5025e28180fa811f0fdc07d408d8d1603ea045c5fb01f5021e2fc80fa80ef17ac07d40758b7203ea036c54f01f501ae2dd80fa80b314f407d40538ba61742028c54501f5013e2fa80fa809b174c2ae402580d200a40d38017072e006430d82ab0055001e026804f0bf6001c026802906f200540348017004a0e5c34980c300a2017c1508c45025a19643368e1d21750146026804f002e0e5c34980290c3e079c0f0802a809f3594014404d802a001c02681c10a0d01360eb804d009e0a04222404f8c66013600a802502b6017c0ed855d03aa1cf2012c01503820582003c007003e1a640348017000e007c1cb86930186006c3158028803706742374007802e0e5c34980690176193400380690036156400b81d70186005402c808300a2225c2fd8025097201160ea845a804b00541508dfb2375006e0eb801b00d2005c06180150436009402c824d068e17cc07d85370139009603480170c9a0e5c34980bb000f141c0b08225000e10b4084401b802e0e5c34980690186005482b8d61009a020c065401780d20054012859d008a006c28380e301a6017c11981b3002e056a00dc04500d200942ce80fb04ca167411985130035011623784cf00d20064012859d114200546318120804b11bc0558015004a05b409f85e8804b00540348019015600942cb82310242228435240258156005409084bf00d2006401282c911260a840279045164e1a0c3f7842b08b608940ed8121097e224c164804501ea17a2027c0ab002a04840348019004a224c15082c9097e1a1402790450c66028c0ed868310ba116a027c61500d202ac00c80a5004b157401280288097116c079835b112900d6097845b04f63f0a012c61f056100562378025006a006408d801505be0922012c0350236000200ac02500d203042d1837f006a0bd417c8249003e0054294804f046615640b5850d040e08e40fa80770095013e012801f002a16b403480c10a6a00d417c80fb05ee0bd412483c900a608c42b985dd0ef63ad474d80b90622013c35a4053806a0be4012801f002a092428981ad03de37ea012c069006a006406082f90562187c012401580d2030401a801905f20bdc00a87131be2014a02ac09f0061014e326855c802b193401a82f704ee143403480c106fe00d412480150a860b142f340158a1a0054879404f88c611a201cc597009d00d6034803906ce0304029859701f600d4007821d037e0154160858d02b208142808087016a14dc03d80d280ab027416e81830256021c0584035863a00d4115404185f60a5201cc069018200e4020807b016607d2020c069018200e4115820706fe0154286859701a601b402082fb00d612bc011852b0a5a2894076406d81a600e403480c100ea010605981d88073010403480c100aa0874007818f011601b401c408b81ba45f201cc0c106fe08742c78379001e01fc01c826c80ff11cc24083a280db01a4060837f00aa162c15181f30302150c2ef80fd062610ac07088950de6116a02ac05300aa000408a846e80ab031c029c0c1009f03c41d2404b9df614a4257863100da1f1c3504039902a014c0404017809a020a006c35904fa02e2002c019001e0014027800d0072049c647400d8032013c0b7800f00fe005c00684b9097a0de401d855c801b0014027800f112e074c00c804b000a075c03f800f011a064c00684570a62015203fc04f000a003c0f440178546005a02ac45b065e085c66684fd01d245aa027c07f001e001400c804b0086022c02781d90032012c002807f0086022c027800f011a04040eb81c5204a109c02a84ef144a3c3a02ac4e7095e04dc0a5404f801e0234080817b040e00642968235046e13bc2158055009e0ccc812405581fa0304091817500aa04140bb408b808600640258005001e02346708e1f09fa109c0f3808b032613bc309800f0ade02fa045c0430032012c27e8e1f084e3384002800f0df6025a03fc0050032003c03f8039024e076203fc019009600140eb84b900fe0a6435184271e1e12ba03fc019001e02340259045097208540f3800da1a613ba002c00507aa034c006800f049609440fa80390f2a18c4100866b035500361ea80050496094462c80190096003c046816f070a00e4026800d0b2e13f410b8533051e13ba006c019001900fe0b78597001b0c7407d400587aa0064025800501a6003401c87b0801b003c045823b0032)) (q (ReplayFast.packedGroup 6 0x1e004800b008a0594010818b092200b437f87530eb23a343bb8033022e1b9c16180f702f20034003923080670024005804502ca124437f87530eae3cd43aa8df308c200840c58033005a01a431e8673096a065c0a48f6d00ba114400c8fb90056054a022c699005b002c3398017005a2e5c6428116805b002400f878500a100ae00484971bbe0132010c00909220d54022400d80120594019800d00420abc0bb85e10ae6082c014802a804348e4005400d8012182430e800c802701c42bf40098042014c01680570012014c00f800b0d0a4904009407385f60c2a029c021001601cc004800308de01947ea805280e70084001805782f211ba00ac68d0261000e001829f013611bc00a80d3052206ac1388120809f14d476180de805b007c016869900a500b600f8685009e000c009800b0312002402b862f0059015e15980568003481c0004007800e032c00040718002001c063406f8002001c060406d800e099a035c001000e01ba031c0070351017e3d6800080b30664000405791060002029c00706b1014621b8000809f001c381404d89ee0002025c6b10001012684d8000808b32ec000403f8002001c832403d8b6a000201dc5b1000100e62bc8000806f001c7188000805b001c016403587c20002019c3e5000100c61f480008057177400040298a6e0002010c00702ad006e2f28000802f01340004013800e06da004c0070755000e000800707de0fa41f8835902ae024423783c902fa0eac00181b7022212ec22d8481059e08a2001c001000e0fbc1f483f106b203bc04840018002005c00183170241000e003808d0026000c00d80210002055c0b284430eaa39fc1348301026200240a2801f242a18ca010c17d002f0c5c0038013031a005c218801b000609a4000830100f2050200bc317002d006e003800304d203240098157062e05946be87530e0a02340988009003e18dc00b800b05860c1c144809f0286429200bc0cf0001000e003801300020c5c0014013862e005c0058013011a04741598282802f000418b846f05860482009c0130012007c5b7800a8027001c0008013011a06dc00b829b08861d7c55f82d3055e033200bc0070982000404681b708861d7c55f91a701a600567cf80ce8027001c000808d036e110c3aa8e7f0012007c426849300163a847ea86090e5a029401d81330efd0006000846e8023001c21f400d8042054a000c00d027e0002006c011002604fc0068017002a0e1403b84f2802f003408c80870465003609f800d034e034c4548011001a096c00b8087023205fc1184017827e003c0df4011827e003400080110766005c04e8095036201f200bc017027e004400d813f000205bc08c80050371006e0008005010e06fa00bc13f00220ecc000800d02260434050806b002b00140df4011801a04fc0008011021a0dfc02c80a0802304fc0068001002a04fc000800d00b201b40698017021a02dc00881930322065404b8f5e8023000402c8051013a13bc10480110499005e1bf80a08027003427a801301ba03840184013827e000400680150116004c05b8080802b02f40d780a301f9004e00684f504b60a2c008c1d104d9003609f800d000200ec09287e4801b04fc000803b00da34a2003c007001a01a401a8d47002a0044007813f05cd0046006800700520044009822b04720c72009c015002e0b1c0094017802a0044034800d000e0b9c002826301f9005601a80071a8e00a4008800d002a005c00d803301a602cc0fc401b806a001c09f8d46802f00d400384a50972005c0088069002a003c015818f1b9a01fc1d18edf06c203e407e80370072006c35f8082807300d425c8814806b00d400bc01100d2005c002800f04c6001c30380148053004403480070071005e0088007002a00a403483a50636005c026889301aa09a2014c00702fa351a012c7370049006e109845a80230034003801b062e00441ce811e8023006c346803f0036004418b800d000e005422b81c9052d00460348223008a034c01e80110ad600a40258049077a4252024c011003600f40068e01048a0122025c01b062e12e401e837b00a5011601e801b094a001c18b84b900d2030c006801503ae06fc01f838b028e20540418297026a0444068403f80360c5c0068007023d00a601e8243001a0124008c01b062e01a400680070021006e034803f002a00a401e828700ae003418d807500d60114163801b047e133431a8632803701a4014831b0d2600fc00a803d050e015c02282c701a6006c039800d0186141412180c4808b0034034803d008a003c03e817a808b00fc034802906360034003801505ce02c402b403f800e00540348029063600f401f8099048e02b4007818f02e204fc0068007037d00fe003801500d2026425f800d00520c6c34980c302ea087c01f86ed020a003c70e8048807f001c00a80990eea00f2014c029002e013401e80150b9e035201ec00d000e01a401f401381a6225c006c00d007a00040098007002a00a41f780a704fa03fc088823f052a003c0bd400d800e09a400b80150026001c1b383f107ba0fbc022804d01aa173c0064045894a001c3b38013002a0fbc1ee800b007a0114069868d009603fc13e824504fd012e3b4924103690116009801507de060201ec013002e00f402581e30089012e0098015000e) (q (ReplayFast.packedGroup 5 0x2603480150032007416e4007800a1cd4007802d08990016001800d000a1a1400480070e6900260bc81a2800f1cb401081b4800b08b400a40018006007c006800900d6000405c8685023a016401b87230e821dc400282fb01b6034c00d803f0a6a1f940f54005862200ac00781868003009c001806900d600bc2d680051f7200d401780070ea6382c00b81a5033e1da40ae803d007638ec01280230016000401480330c7e04ec09e80d6805f001c3a98efd1c1600e43b4803108a600a40054009803e01a4001801500320f240138fb9001200bc0ae8035806a002a017c015001a00b41164009800601a400a8019001a08b47dc83ad030e0074074802f01a611bc6868119023633dc66c8009010a016c06c402f80d2000c006801500323ee403d825504d6134a013c6850005007e006831e8013021401380af005e3362001c003003d000600082cd001100fe743800080731e7c00040378092000201ac189000100ce8df800080633f34004402d9fbe0022014ce7d00010096178800880470bbc004401d85da002200bc4910011004601a8008801f000c00f8069095604dc0d58fb90c3a003c6ac804300220eba00ac0030012000400b80d3001a005403480bd016e007c25d801d006a325c8228d8d052211bc0d58115025a336c0118e1d03bd007625d811105f6010403684270c3a02fa00bc017001a01ca00bc009006a15fc001800d002a01a405b8063017a007c0868017003a069c00781bf03de3ee47aa8024803b11140fa86310006007c07584f30785005e001800900c6476c00f8069006a12ec11382a50022198c333844503ea3adc03087330bbe013c16b8e1d00ce09743294015801a03a400e813f0101000e2378009002a000c0188064800709a40018017002a01bc18f40178002005c00a4003800200540018172802f000c17240158c9a005400b80090072110432680370ac200fc6f84015801200e43708440801b000c000400780be0022000c46f0012001c0988001007202a2000c0070262003400a8165000200a41544015800e0052006c00702621a340048033003e00e40038131031a059402f87530eaa1d6477e872f1cfe1ddc006812105f600b40c582bf05d60b142e48045061e3f342d68683164e19242ad81e105e5011625e90d31a66011c0f087c0805b12f40888e03005900360b28009093a003400587f10c6500ce0038685026100b617d84bd022208b40af873d21a601b40fb8481020d003600480070262063429a81e703c2012c2ad85ad1f65001e0048673001618f402281650922001c08b809304323a4a003c00b008a0594010818b000e044425d90b3060d) (ReplayFast.packedGroup 1 0x1001a0c7c0058005000e01a4001800d02f2003c00a80e70012102c00c91e91f72059c02a8924801f004400681790025)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30860 : (runProg 6 (evenMask 217) (s30860,get4 s30860 0) p30860).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H3_R1_H2_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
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
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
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
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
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
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5890 := (m.poolC false [15] [40, 46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h24 h30 h64 h74 h76 h78 h87 h88 h91 h92 h93 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u107 (R u76 Z2278 76) 107) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u123 := (R u124 (R u107 (R u91 Z3035 91) 107) 124)
  have u60 := (R u124 Z3052 124)
  have u75 := (R u107 (R u91 (R u76 Z548 76) 91) 107)
  have good : Claims4 f s30860 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4232,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1042,(R Z5174 u78 78),Z1042,Z1042⟩,⟨Z2084,Z5796,Z2084,Z2084⟩,(R u113 Z2924 113)⟩,⟨⟨(R u76 Z187 76),Z4588,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨(R u74 Z1353 74),Z5284,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u109 Z2322 109),(R (R Z6356 u24 24) u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u128 Z3241 128)⟩,⟨⟨Z360,Z4798,Z360,Z360⟩,⟨Z1774,(R Z5454 u93 93),Z1774,Z1774⟩,⟨(R u49 Z2525 49),(R Z7003 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3566⟩,⟨⟨Z812,(R Z5073 u78 78),Z812,Z812⟩,⟨Z1970,Z5649,Z1970,Z1970⟩,⟨Z2757,(R Z7599 u30 30),Z2757,Z2757⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4326 u93 93),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1130,Z5198,Z1130,Z1130⟩,⟨Z2100,Z5834,Z2100,Z2100⟩,(R u124 Z2986 124)⟩,⟨⟨Z247,Z4686,Z247,Z247⟩,⟨Z1558,Z5303,Z1558,Z1558⟩,⟨(R u45 Z2339 45),(R (R Z6484 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u128 Z3306 128)⟩,⟨⟨(R Z403 u88 88),(R Z4851 u93 93),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1837,Z5472,Z1837,Z1837⟩,⟨Z2574,(R (R Z7310 u16 16) u92 92),Z2574,Z2574⟩,Z3641⟩,⟨⟨Z906,(R Z5094 u78 78),Z906,Z906⟩,⟨Z1990,(R Z5730 u93 93),Z1990,Z1990⟩,⟨Z2781,(R (R Z7673 u24 24) u88 88),Z2781,Z2781⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R Z4514 u93 93),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u87 Z1191 87),Z5218,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u43 Z2210 43),Z5871,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u109 Z3134 109)⟩,⟨⟨Z289,Z4732,Z289,Z289⟩,⟨(R u87 Z1607 87),(R Z5341 u93 93),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨Z2435,(R (R Z6719 u24 24) u88 88),Z2435,Z2435⟩,Z3382⟩,⟨⟨(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),Z4870,(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108),(R (R (R u76 (R Z616 u75 75) 76) u92 92) u108 108)⟩,⟨Z1875,Z5495,Z1875,Z1875⟩,⟨(R u124 Z2662 124),(R (R Z7364 u16 16) u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3707⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R Z5126 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2044,Z5753,Z2044,Z2044⟩,⟨(R u87 Z2823 87),(R Z7770 u30 30),(R u87 Z2823 87),(R u87 Z2823 87)⟩,Z4048⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4556,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R Z1305 u93 93),(R Z5263 u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u43 Z2247 43),(R (R Z6258 u16 16) u30 30),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3191⟩,⟨⟨(R u87 Z332 87),Z4769,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5381,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2509 113),(R Z6843 u92 92),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3488⟩,⟨⟨(R Z747 u16 16),Z4897,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u109 Z1925 109),(R Z5607 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2712 113),(R (R Z7429 u24 24) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3769⟩,⟨⟨Z998,(R Z5155 u78 78),Z998,Z998⟩,⟨Z2061,Z5772,Z2061,Z2061⟩,(R Z2863 u24 24),(R Z4174 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4240,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1072 87),(R Z5179 u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2088,Z5806,Z2088,Z2088⟩,Z2946⟩,⟨⟨(R u1 Z201 1),Z4624,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),Z5288,(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1409 u75 75) 91) u92 92) u123 123)⟩,⟨(R u109 Z2326 109),(R (R (R Z6456 u24 24) u88 88) u92 92),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u128 Z3294 128)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4807,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨Z1780,(R Z5458 u93 93),Z1780,Z1780⟩,⟨(R u49 Z2531 49),(R (R (R Z7056 u16 16) u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3593⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5079 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1976,(R Z5710 u93 93),Z1976,Z1976⟩,⟨Z2769,(R (R (R (R Z7643 u24 24) u30 30) u88 88) u92 92),Z2769,Z2769⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4334,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1141,Z5203,Z1141,Z1141⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5841,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2990⟩,⟨⟨Z262,Z4696,Z262,Z262⟩,⟨(R (R Z1569 u78 78) u93 93),Z5309,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 Z2360 109),Z6526,(R u109 Z2360 109),(R u109 Z2360 109)⟩,(R u128 Z3314 128)⟩,⟨⟨(R u74 (R u65 Z440 65) 74),(R Z4855 u93 93),(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1856,Z5479,Z1856,Z1856⟩,⟨(R u113 Z2602 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3656⟩,⟨⟨Z921,(R Z5098 u78 78),Z921,Z921⟩,⟨Z1994,(R Z5736 u93 93),Z1994,Z1994⟩,⟨Z2785,(R (R Z7679 u24 24) u88 88),Z2785,Z2785⟩,(R Z4006 u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4528 u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u87 Z1195 87) u88 88),Z5237,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u43 Z2216 43),(R (R Z6056 u24 24) u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z297 u78 78),(R Z4755 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1618 87),(R Z5367 u93 93),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6781 u24 24) u88 88),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3399⟩,⟨⟨(R u45 Z634 45),Z4877,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1884 u108 108),Z5501,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u124 Z2669 124),(R Z7377 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩,Z3713⟩,⟨⟨(R u91 (R u87 Z967 87) 91),(R (R Z5141 u78 78) u93 93),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z2049,Z5757,Z2049,Z2049⟩,⟨Z2830,(R Z7783 u30 30),Z2830,Z2830⟩,(R Z4132 u78 78)⟩⟩,⟨⟨⟨(R Z167 u12 12),Z4564,(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1316,Z5268,Z1316,Z1316⟩,⟨(R u45 Z2309 45),(R Z6288 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 Z3199 128)⟩,⟨⟨(R u87 Z336 87),Z4775,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5398,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2513 113),(R (R Z6889 u24 24) u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3498⟩,⟨⟨Z752,(R Z5058 u78 78),Z752,Z752⟩,⟨Z1947,Z5615,Z1947,Z1947⟩,⟨(R u113 Z2719 113),(R Z7448 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3799⟩,⟨⟨Z1005,(R Z5160 u78 78),Z1005,Z1005⟩,⟨Z2065,Z5777,Z2065,Z2065⟩,Z2867,(R Z4186 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4252,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1102,(R Z5185 u78 78),Z1102,Z1102⟩,⟨Z2092,Z5816,Z2092,Z2092⟩,(R u124 Z2973 124)⟩,⟨⟨(R u65 Z225 65),Z4652,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1424,Z5293,Z1424,Z1424⟩,⟨(R u45 Z2331 45),(R (R Z6466 u24 24) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R u128 Z3298 128)⟩,⟨⟨Z386,(R Z4827 u93 93),Z386,Z386⟩,⟨(R u43 Z1789 43),(R Z5463 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2551 113),Z7160,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3615⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5083 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1982,(R Z5715 u93 93),Z1982,Z1982⟩,⟨Z2773,(R (R (R Z7650 u24 24) u88 88) u92 92),Z2773,Z2773⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4362,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1145 u88 88),Z5209,(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2176,Z5855,Z2176,Z2176⟩,(R u128 (R u124 Z3089 124) 128)⟩,⟨⟨Z269,Z4708,Z269,Z269⟩,⟨Z1575,Z5317,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6562 u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3325⟩,⟨⟨(R u74 Z495 74),Z4860,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1862,Z5484,Z1862,Z1862⟩,⟨(R u113 Z2617 113),(R (R (R Z7337 u16 16) u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3672⟩,⟨⟨Z927,(R Z5117 u78 78),Z927,Z927⟩,⟨Z2017,(R Z5741 u93 93),Z2017,Z2017⟩,⟨Z2790,(R Z7702 u30 30),Z2790,Z2790⟩,Z4012⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4538 u93 93),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5243,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u43 Z2222 43),Z6112,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z302,(R Z4760 u78 78),Z302,Z302⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5372 u93 93),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R Z2483 u108 108),(R Z6797 u30 30),(R Z2483 u108 108),(R Z2483 u108 108)⟩,Z3455⟩,⟨⟨(R (R (R Z692 u10 10) u16 16) u30 30),Z4882,(R (R (R Z692 u10 10) u16 16) u30 30),(R (R (R Z692 u10 10) u16 16) u30 30)⟩,⟨(R Z1889 u108 108),Z5508,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨Z2673,(R Z7388 u16 16),Z2673,Z2673⟩,Z3756⟩,⟨⟨(R u91 (R u87 Z979 87) 91),(R (R Z5146 u78 78) u93 93),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z2053,Z5762,Z2053,Z2053⟩,Z2834,(R Z4152 u78 78)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4572,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R (R Z1332 u10 10) u30 30),Z5272,(R (R Z1332 u10 10) u30 30),(R (R Z1332 u10 10) u30 30)⟩,⟨(R u109 Z2313 109),Z6308,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3209⟩,⟨⟨(R u87 Z343 87),Z4780,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1749,Z5410,Z1749,Z1749⟩,⟨(R u113 Z2517 113),(R Z6928 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3519⟩,⟨⟨(R Z772 u75 75),(R Z5064 u78 78),(R Z772 u75 75),(R Z772 u75 75)⟩,⟨Z1959,Z5631,Z1959,Z1959⟩,⟨Z2731,(R Z7459 u30 30),Z2731,Z2731⟩,Z3826⟩,⟨⟨Z1025,(R Z5165 u78 78),Z1025,Z1025⟩,⟨Z2069,Z5782,Z2069,Z2069⟩,Z2872,Z4204⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4272 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1126,(R Z5192 u78 78),Z1126,Z1126⟩,⟨Z2096,Z5827,Z2096,Z2096⟩,Z2979⟩,⟨⟨(R u65 Z232 65),Z4674,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1490 u30 30),Z5298,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2335 45),(R (R Z6472 u24 24) u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨Z394,Z4836,Z394,Z394⟩,⟨(R u107 Z1827 107),Z5467,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2555 113),(R (R Z7298 u16 16) u30 30),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3620⟩,⟨⟨Z883,(R Z5089 u78 78),Z883,Z883⟩,⟨Z1986,(R Z5724 u93 93),Z1986,Z1986⟩,⟨Z2777,(R (R (R Z7655 u24 24) u30 30) u88 88),Z2777,Z2777⟩,Z3883⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4428 u93 93),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1187 87),Z5214,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2198,Z5862,Z2198,Z2198⟩,(R u45 Z3113 45)⟩,⟨⟨Z277,Z4718,Z277,Z277⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5322,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6578 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3359⟩,⟨⟨(R (R u74 Z510 74) u78 78),Z4864,(R (R u74 Z510 74) u78 78),(R (R u74 Z510 74) u78 78)⟩,⟨Z1867,Z5490,Z1867,Z1867⟩,⟨Z2651,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2651,Z2651⟩,Z3682⟩,⟨⟨Z931,(R Z5121 u78 78),Z931,Z931⟩,⟨Z2022,(R Z5746 u93 93),Z2022,Z2022⟩,⟨(R u87 Z2817 87),(R (R Z7736 u30 30) u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩,Z4032⟩⟩,⟨⟨⟨Z141,(R Z4549 u93 93),Z141,Z141⟩,⟨(R u91 Z1283 91),(R Z5259 u93 93),(R u91 Z1283 91),(R u91 Z1283 91)⟩,⟨(R u107 Z2235 107),(R (R (R Z6246 u16 16) u24 24) u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R Z323 u23 23),(R Z4764 u78 78),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u128 Z1655 128),Z5376,(R u128 Z1655 128),(R u128 Z1655 128)⟩,⟨(R u49 Z2505 49),(R (R Z6822 u24 24) u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3462⟩,⟨⟨(R (R Z696 u10 10) u30 30),Z4892,(R (R Z696 u10 10) u30 30),(R (R Z696 u10 10) u30 30)⟩,⟨(R u45 Z1905 45),(R Z5602 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2688 49),(R (R Z7423 u24 24) u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3761⟩,⟨⟨Z991,(R Z5150 u78 78),Z991,Z991⟩,⟨Z2057,Z5767,Z2057,Z2057⟩,Z2846,(R Z4166 u78 78)⟩⟩,⟨⟨⟨(R u76 Z182 76),Z4584,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u74 Z1341 74),Z5278,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R u109 Z2317 109),Z6340,(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R Z3235 u64 64)⟩,⟨⟨Z348,(R Z4788 u93 93),Z348,Z348⟩,⟨Z1769,Z5433,Z1769,Z1769⟩,⟨(R u113 Z2521 113),(R (R Z6976 u24 24) u88 88),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3531⟩,⟨⟨(R u76 Z808 76),(R Z5068 u78 78),(R u76 Z808 76),(R u76 Z808 76)⟩,⟨Z1966,Z5642,Z1966,Z1966⟩,⟨Z2748,(R (R Z7507 u24 24) u88 88),Z2748,Z2748⟩,Z3830⟩,⟨⟨(R Z1038 u88 88),(R Z5170 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2079,Z5790,Z2079,Z2079⟩,(R u128 Z2880 128),Z4216⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4234,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1064 u23 23),(R Z5176 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z2085,Z5797,Z2085,Z2085⟩,(R u113 Z2928 113)⟩,⟨⟨Z190,Z4592,Z190,Z190⟩,⟨(R Z1355 u92 92),Z5285,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2323 109),(R (R Z6404 u24 24) u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R Z3263 u123 123)⟩,⟨⟨Z366,(R Z4802 u93 93),Z366,Z366⟩,⟨Z1775,(R Z5455 u93 93),Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R Z7005 u30 30),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3581⟩,⟨⟨(R u76 Z820 76),(R Z5075 u78 78),(R u76 Z820 76),(R u76 Z820 76)⟩,⟨Z1972,Z5652,Z1972,Z1972⟩,⟨Z2763,(R (R (R Z7633 u24 24) u88 88) u92 92),Z2763,Z2763⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4328 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1131,Z5200,Z1131,Z1131⟩,⟨Z2101,Z5837,Z2101,Z2101⟩,(R u124 Z2987 124)⟩,⟨⟨Z249,Z4688,Z249,Z249⟩,⟨Z1563,Z5305,Z1563,Z1563⟩,⟨(R u109 Z2356 109),(R (R Z6488 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u128 (R u124 Z3307 124) 128)⟩,⟨⟨(R Z404 u88 88),(R Z4852 u93 93),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1849,Z5473,Z1849,Z1849⟩,⟨(R u49 Z2576 49),(R Z7314 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3652⟩,⟨⟨Z907,(R Z5095 u78 78),Z907,Z907⟩,⟨Z1991,(R Z5731 u93 93),Z1991,Z1991⟩,⟨Z2782,(R (R Z7674 u24 24) u88 88),Z2782,Z2782⟩,Z3990⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4516 u93 93),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u87 Z1192 87),Z5220,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u43 Z2212 43),(R Z5890 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u109 Z3137 109)⟩,⟨⟨Z292,(R Z4751 u78 78),Z292,Z292⟩,⟨(R u91 (R u87 Z1615 87) 91),Z5342,(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R Z2456 u64 64),(R (R Z6736 u24 24) u88 88),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3392⟩,⟨⟨Z618,Z4871,Z618,Z618⟩,⟨Z1876,Z5497,Z1876,Z1876⟩,⟨(R u124 Z2663 124),(R (R Z7365 u16 16) u30 30),(R u124 Z2663 124),(R u124 Z2663 124)⟩,Z3708⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z5138 u78 78) u93 93),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2046,Z5754,Z2046,Z2046⟩,⟨Z2827,(R Z7776 u30 30),Z2827,Z2827⟩,(R Z4126 u78 78)⟩⟩,⟨⟨⟨Z164,Z4558,Z164,Z164⟩,⟨Z1307,(R Z5264 u93 93),Z1307,Z1307⟩,⟨(R u45 Z2299 45),(R (R Z6260 u16 16) u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3195 128)⟩,⟨⟨Z333,Z4771,Z333,Z333⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5389,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2510 113),(R Z6849 u30 30),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3491⟩,⟨⟨(R Z748 u16 16),Z4900,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u109 Z1931 109),Z5609,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R (R Z7432 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3773⟩,⟨⟨Z999,(R Z5156 u78 78),Z999,Z999⟩,⟨Z2062,Z5773,Z2062,Z2062⟩,(R (R Z2864 u24 24) u64 64),(R Z4182 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4246,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1093 u93 93),(R Z5181 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2089,Z5807,Z2089,Z2089⟩,Z2952⟩,⟨⟨(R u1 Z206 1),Z4626,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),Z5290,(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1410 u75 75) 91) u92 92) u123 123)⟩,⟨(R u109 Z2327 109),(R (R (R Z6458 u24 24) u30 30) u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u128 (R u124 Z3295 124) 128)⟩,⟨⟨Z380,Z4809,Z380,Z380⟩,⟨Z1781,(R Z5459 u93 93),Z1781,Z1781⟩,⟨(R u49 Z2532 49),(R (R (R Z7109 u24 24) u30 30) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3595⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5080 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1979,(R Z5711 u93 93),Z1979,Z1979⟩,⟨Z2770,(R (R (R Z7644 u24 24) u88 88) u92 92),Z2770,Z2770⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4336,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1142 u88 88),Z5204,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5842,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2997⟩,⟨⟨Z263,Z4702,Z263,Z263⟩,⟨(R (R Z1570 u78 78) u93 93),Z5312,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 Z2361 109),Z6528,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3317⟩,⟨⟨(R u65 Z449 65),(R Z4857 u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1858,Z5480,Z1858,Z1858⟩,⟨(R u113 Z2604 113),(R (R (R (R Z7333 u16 16) u24 24) u88 88) u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3665⟩,⟨⟨Z922,(R Z5100 u78 78),Z922,Z922⟩,⟨Z1995,(R Z5737 u93 93),Z1995,Z1995⟩,⟨Z2786,(R (R Z7682 u24 24) u88 88),Z2786,Z2786⟩,(R Z4007 u93 93)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4530 u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R u87 Z1196 87) u88 88),Z5239,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u43 Z2217 43),(R Z6066 u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R Z3153 u93 93)⟩,⟨⟨(R Z298 u78 78),(R (R Z4757 u78 78) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1625,(R Z5368 u93 93),Z1625,Z1625⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6784 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3451⟩,⟨⟨(R u109 Z657 109),Z4878,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1885 u108 108),Z5502,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨Z2670,(R Z7379 u16 16),Z2670,Z2670⟩,Z3733⟩,⟨⟨(R u87 Z968 87),(R (R Z5142 u78 78) u93 93),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2050,Z5759,Z2050,Z2050⟩,⟨(R u87 Z2831 87),(R Z7792 u30 30),(R u87 Z2831 87),(R u87 Z2831 87)⟩,(R (R Z4146 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u76 Z172 76),Z4566,(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1322,Z5269,Z1322,Z1322⟩,⟨(R u45 Z2310 45),(R (R Z6302 u24 24) u88 88),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 Z3200 128)⟩,⟨⟨(R u87 Z340 87),Z4776,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1731,Z5402,Z1731,Z1731⟩,⟨(R u113 Z2514 113),Z6898,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3500⟩,⟨⟨Z753,(R Z5060 u78 78),Z753,Z753⟩,⟨Z1953,Z5616,Z1953,Z1953⟩,⟨(R u113 Z2720 113),(R Z7456 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3800⟩,⟨⟨Z1009,(R Z5161 u78 78),Z1009,Z1009⟩,⟨Z2066,Z5778,Z2066,Z2066⟩,(R u128 Z2868 128),(R Z4187 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4254,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,(R Z5186 u78 78),Z1105,Z1105⟩,⟨Z2093,Z5823,Z2093,Z2093⟩,(R u124 Z2975 124)⟩,⟨⟨(R u65 Z226 65),Z4656,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R (R Z1437 u12 12) u27 27) u60 60),Z5294,(R (R (R Z1437 u12 12) u27 27) u60 60),(R (R (R Z1437 u12 12) u27 27) u60 60)⟩,⟨(R u45 Z2332 45),(R (R Z6468 u24 24) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R u128 Z3299 128)⟩,⟨⟨Z388,Z4828,Z388,Z388⟩,⟨(R u107 Z1815 107),Z5464,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2552 113),(R Z7293 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3617⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5084 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1983,(R Z5716 u93 93),Z1983,Z1983⟩,⟨Z2774,(R (R (R Z7652 u24 24) u30 30) u88 88),Z2774,Z2774⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4366,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1147 u88 88),(R Z5211 u93 93),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R Z2177 u10 10),Z5856,(R Z2177 u10 10),(R Z2177 u10 10)⟩,(R u124 (R (R (R Z3102 u92 92) u108 108) u123 123) 124)⟩,⟨⟨Z270,Z4714,Z270,Z270⟩,⟨Z1576,Z5318,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6564 u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3328⟩,⟨⟨(R u76 (R u74 Z499 74) 76),Z4861,(R u76 (R u74 Z499 74) 76),(R u76 (R u74 Z499 74) 76)⟩,⟨Z1863,Z5486,Z1863,Z1863⟩,⟨(R Z2626 u123 123),(R (R (R Z7338 u16 16) u24 24) u88 88),(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3675⟩,⟨⟨Z928,(R Z5118 u78 78),Z928,Z928⟩,⟨Z2018,(R Z5742 u93 93),Z2018,Z2018⟩,⟨Z2792,(R Z7703 u30 30),Z2792,Z2792⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4540 u93 93),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1254,Z5245,Z1254,Z1254⟩,⟨(R u43 Z2223 43),(R (R Z6124 u24 24) u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z305,(R Z4761 u78 78),Z305,Z305⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),Z5373,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),Z6801,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3456⟩,⟨⟨(R (R Z693 u10 10) u16 16),Z4883,(R (R Z693 u10 10) u16 16),(R (R Z693 u10 10) u16 16)⟩,⟨Z1890,(R Z5598 u93 93),Z1890,Z1890⟩,⟨(R u124 Z2674 124),(R (R Z7399 u24 24) u88 88),(R u124 Z2674 124),(R u124 Z2674 124)⟩,Z3758⟩,⟨⟨(R u91 (R u87 Z980 87) 91),(R (R Z5147 u78 78) u93 93),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z2054,Z5763,Z2054,Z2054⟩,Z2840,(R Z4154 u78 78)⟩⟩,⟨⟨⟨(R u76 Z176 76),Z4574,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1338,Z5273,Z1338,Z1338⟩,⟨(R u109 Z2314 109),(R Z6310 u92 92),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3211⟩,⟨⟨Z344,Z4782,Z344,Z344⟩,⟨Z1754,Z5411,Z1754,Z1754⟩,⟨(R u113 Z2518 113),(R Z6937 u30 30),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3521⟩,⟨⟨(R Z773 u75 75),(R Z5065 u78 78),(R Z773 u75 75),(R Z773 u75 75)⟩,⟨Z1962,Z5636,Z1962,Z1962⟩,⟨Z2734,(R (R (R Z7502 u24 24) u88 88) u92 92),Z2734,Z2734⟩,Z3827⟩,⟨⟨Z1031,(R Z5166 u78 78),Z1031,Z1031⟩,⟨Z2076,Z5784,Z2076,Z2076⟩,(R u128 Z2874 128),(R Z4210 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4274,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1127,Z5193,Z1127,Z1127⟩,⟨Z2097,Z5828,Z2097,Z2097⟩,(R u124 Z2983 124)⟩,⟨⟨(R u65 Z237 65),Z4676,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1491 u30 30),Z5299,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2336 45),(R (R Z6474 u24 24) u88 88),(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨Z397,Z4837,Z397,Z397⟩,⟨(R u107 Z1828 107),Z5468,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2556 113),(R Z7301 u16 16),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3632⟩,⟨⟨Z894,(R (R Z5091 u78 78) u93 93),Z894,Z894⟩,⟨Z1987,(R Z5726 u93 93),Z1987,Z1987⟩,⟨Z2778,(R (R (R Z7656 u24 24) u30 30) u88 88),Z2778,Z2778⟩,Z3884⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z4450,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨(R u87 Z1188 87),Z5215,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u74 Z2200 74),Z5864,(R u74 Z2200 74),(R u74 Z2200 74)⟩,(R u45 Z3115 45)⟩,⟨⟨Z283,Z4719,Z283,Z283⟩,⟨(R u91 Z1604 91),Z5323,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6648,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3372⟩,⟨⟨(R u43 Z525 43),Z4866,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1869,Z5492,Z1869,Z1869⟩,⟨(R Z2652 u60 60),(R (R Z7357 u16 16) u92 92),(R Z2652 u60 60),(R Z2652 u60 60)⟩,Z3684⟩,⟨⟨Z932,(R Z5122 u78 78),Z932,Z932⟩,⟨Z2034,(R Z5748 u93 93),Z2034,Z2034⟩,⟨(R u87 Z2820 87),(R (R Z7737 u30 30) u92 92),(R u87 Z2820 87),(R u87 Z2820 87)⟩,Z4042⟩⟩,⟨⟨⟨Z151,(R Z4550 u93 93),Z151,Z151⟩,⟨(R u91 Z1284 91),(R Z5260 u93 93),(R u91 Z1284 91),(R u91 Z1284 91)⟩,⟨(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R Z6248 u16 16) u24 24) u88 88),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123),(R (R (R u107 (R Z2241 u75 75) 107) u108 108) u123 123)⟩,(R u128 Z3185 128)⟩,⟨⟨Z328,(R Z4766 u78 78),Z328,Z328⟩,⟨(R u128 Z1661 128),Z5377,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2506 113),(R (R Z6823 u24 24) u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3464⟩,⟨⟨(R (R (R Z697 u10 10) u16 16) u30 30),Z4893,(R (R (R Z697 u10 10) u16 16) u30 30),(R (R (R Z697 u10 10) u16 16) u30 30)⟩,⟨Z1913,(R Z5603 u93 93),Z1913,Z1913⟩,⟨(R u49 Z2693 49),(R (R (R Z7424 u24 24) u88 88) u92 92),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3762⟩,⟨⟨Z992,(R Z5151 u78 78),Z992,Z992⟩,⟨Z2058,Z5768,Z2058,Z2058⟩,Z2852,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4585,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u74 Z1343 74),Z5279,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R u109 Z2319 109),Z6342,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R Z3236 u64 64)⟩,⟨⟨Z353,Z4789,Z353,Z353⟩,⟨Z1770,Z5438,Z1770,Z1770⟩,⟨Z2522,(R (R Z6978 u24 24) u88 88),Z2522,Z2522⟩,Z3553⟩,⟨⟨(R u76 Z809 76),(R Z5069 u78 78),(R u76 Z809 76),(R u76 Z809 76)⟩,⟨Z1967,Z5643,Z1967,Z1967⟩,⟨Z2749,(R (R Z7522 u30 30) u92 92),Z2749,Z2749⟩,Z3831⟩,⟨⟨(R Z1039 u92 92),(R Z5171 u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2080,Z5791,Z2080,Z2080⟩,(R u128 Z2883 128),Z4218⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4236,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z1065 u23 23),(R Z5177 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2086,Z5802,Z2086,Z2086⟩,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z195 1),Z4596,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u91 Z1397 91),Z5286,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u109 Z2324 109),(R (R Z6452 u24 24) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R u128 (R u124 Z3291 124) 128)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4803,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨Z1778,(R Z5456 u93 93),Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R Z7007 u30 30),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3589⟩,⟨⟨(R u76 Z821 76),(R (R Z5077 u78 78) u93 93),(R u76 Z821 76),(R u76 Z821 76)⟩,⟨Z1973,(R Z5708 u93 93),Z1973,Z1973⟩,⟨Z2764,(R (R (R Z7634 u24 24) u30 30) u88 88),Z2764,Z2764⟩,Z3873⟩⟩,⟨⟨⟨Z35,Z4330,Z35,Z35⟩,⟨Z1138,Z5201,Z1138,Z1138⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5838,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u124 Z2988 124)⟩,⟨⟨Z258,Z4690,Z258,Z258⟩,⟨(R (R Z1566 u78 78) u93 93),Z5306,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 Z2357 109),(R Z6494 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u128 (R u124 Z3308 124) 128)⟩,⟨⟨(R Z405 u88 88),(R Z4853 u93 93),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1850,Z5474,Z1850,Z1850⟩,⟨(R u49 Z2579 49),(R Z7315 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3653⟩,⟨⟨Z908,(R Z5096 u78 78),Z908,Z908⟩,⟨Z1992,(R Z5732 u93 93),Z1992,Z1992⟩,⟨Z2783,(R (R Z7675 u24 24) u88 88),Z2783,Z2783⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4520 u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1193 87),Z5221,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2213 43),(R (R Z5982 u24 24) u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u109 Z3139 109)⟩,⟨⟨(R Z294 u78 78),(R Z4752 u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5363 u93 93),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R Z2457 u16 16),(R (R (R Z6767 u16 16) u24 24) u88 88),(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3393⟩,⟨⟨(R u45 Z622 45),Z4872,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1879,Z5498,Z1879,Z1879⟩,⟨(R u124 Z2665 124),(R (R Z7366 u16 16) u30 30),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3710⟩,⟨⟨(R Z959 u23 23),(R (R Z5139 u78 78) u93 93),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2047,Z5755,Z2047,Z2047⟩,⟨(R u87 Z2828 87),(R Z7777 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩,(R Z4128 u78 78)⟩⟩,⟨⟨⟨(R Z165 u12 12),Z4560,(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1309,(R Z5266 u93 93),Z1309,Z1309⟩,⟨(R u45 Z2300 45),(R Z6269 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3197 128)⟩,⟨⟨(R u87 Z334 87),(R Z4773 u93 93),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5391,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2511 113),(R Z6850 u30 30),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3495⟩,⟨⟨(R Z749 u16 16),Z4903,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1939,Z5612,Z1939,Z1939⟩,⟨(R u113 Z2714 113),(R Z7435 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3774⟩,⟨⟨Z1003,(R Z5158 u78 78),Z1003,Z1003⟩,⟨Z2063,Z5774,Z2063,Z2063⟩,(R (R Z2865 u24 24) u64 64),(R Z4184 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4248,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R Z5182 u78 78),Z1095,Z1095⟩,⟨Z2090,Z5810,Z2090,Z2090⟩,Z2963⟩,⟨⟨(R u1 Z213 1),Z4628,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),Z5291,(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123),(R (R (R u91 (R Z1411 u75 75) 91) u92 92) u123 123)⟩,⟨(R u109 Z2328 109),(R (R (R Z6460 u24 24) u30 30) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R u128 (R u124 Z3296 124) 128)⟩,⟨⟨Z381,Z4811,Z381,Z381⟩,⟨Z1782,(R Z5460 u93 93),Z1782,Z1782⟩,⟨(R u113 Z2549 113),(R (R Z7111 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3613⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5081 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1980,(R Z5712 u93 93),Z1980,Z1980⟩,⟨Z2771,(R (R (R Z7646 u24 24) u88 88) u92 92),Z2771,Z2771⟩,Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4346,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1143 u88 88),Z5206,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5852,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R u43 Z3011 43)⟩,⟨⟨Z267,Z4704,Z267,Z267⟩,⟨(R Z1571 u78 78),Z5314,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u109 Z2363 109),(R (R Z6533 u30 30) u92 92),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3321⟩,⟨⟨(R u76 (R u74 Z488 74) 76),(R Z4858 u93 93),(R u76 (R u74 Z488 74) 76),(R u76 (R u74 Z488 74) 76)⟩,⟨Z1859,Z5482,Z1859,Z1859⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7334 u16 16) u24 24) u30 30) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3668⟩,⟨⟨Z924,(R Z5101 u78 78),Z924,Z924⟩,⟨Z1996,(R Z5738 u93 93),Z1996,Z1996⟩,⟨Z2787,(R (R Z7688 u30 30) u92 92),Z2787,Z2787⟩,(R Z4008 u93 93)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4532 u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5241,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u43 Z2218 43),(R Z6068 u30 30),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3158⟩,⟨⟨(R Z299 u78 78),(R Z4758 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R (R Z1646 u16 16) u24 24) u30 30),(R Z5369 u93 93),(R (R (R Z1646 u16 16) u24 24) u30 30),(R (R (R Z1646 u16 16) u24 24) u30 30)⟩,⟨(R u128 Z2477 128),Z6788,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3452⟩,⟨⟨(R u109 Z659 109),Z4879,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1887 u108 108),Z5504,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u124 Z2671 124),(R Z7383 u16 16),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3735⟩,⟨⟨(R u87 Z969 87),(R (R Z5143 u78 78) u93 93),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z2051,Z5760,Z2051,Z2051⟩,(R u87 Z2832 87),(R (R Z4148 u78 78) u93 93)⟩⟩,⟨⟨⟨Z173,Z4568,Z173,Z173⟩,⟨(R (R Z1328 u10 10) u30 30),Z5270,(R (R Z1328 u10 10) u30 30),(R (R Z1328 u10 10) u30 30)⟩,⟨(R u45 Z2311 45),(R (R Z6304 u24 24) u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3202⟩,⟨⟨Z341,Z4778,Z341,Z341⟩,⟨Z1742,Z5404,Z1742,Z1742⟩,⟨(R u113 Z2515 113),(R (R (R Z6920 u16 16) u24 24) u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3506⟩,⟨⟨Z758,(R (R Z5062 u78 78) u93 93),Z758,Z758⟩,⟨Z1955,Z5624,Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R Z7457 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3813⟩,⟨⟨Z1018,(R Z5163 u78 78),Z1018,Z1018⟩,⟨Z2067,Z5779,Z2067,Z2067⟩,Z2869,(R Z4188 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4256,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1114,(R Z5188 u78 78),Z1114,Z1114⟩,⟨Z2094,Z5824,Z2094,Z2094⟩,(R u124 Z2976 124)⟩,⟨⟨(R u65 Z227 65),Z4668,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1477,Z5296,Z1477,Z1477⟩,⟨(R u45 Z2333 45),(R (R Z6469 u24 24) u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R u128 Z3300 128)⟩,⟨⟨Z390,Z4832,Z390,Z390⟩,⟨(R u107 Z1818 107),Z5465,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2553 113),(R (R (R Z7295 u16 16) u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3618⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5086 u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1984,(R Z5719 u93 93),Z1984,Z1984⟩,⟨Z2775,(R (R (R Z7653 u24 24) u30 30) u88 88),Z2775,Z2775⟩,Z3881⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4368,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u87 Z1185 87),Z5212,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R Z2178 u10 10),Z5858,(R Z2178 u10 10),(R Z2178 u10 10)⟩,Z3105⟩,⟨⟨Z272,Z4716,Z272,Z272⟩,⟨Z1582,Z5320,Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6572 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3337⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z4862,(R u76 (R u74 Z500 74) 76),(R u76 (R u74 Z500 74) 76)⟩,⟨Z1864,Z5487,Z1864,Z1864⟩,⟨Z2628,(R (R (R Z7339 u16 16) u24 24) u88 88),Z2628,Z2628⟩,Z3677⟩,⟨⟨Z929,(R Z5119 u78 78),Z929,Z929⟩,⟨Z2020,(R Z5743 u93 93),Z2020,Z2020⟩,⟨Z2793,(R (R Z7733 u30 30) u92 92),Z2793,Z2793⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4546 u93 93),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1276 u27 27),Z5246,(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨(R u43 Z2224 43),(R Z6136 u30 30),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z309,(R Z4762 u78 78),Z309,Z309⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5374,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u49 Z2491 49),(R (R (R Z6819 u24 24) u88 88) u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3458⟩,⟨⟨(R (R (R Z694 u10 10) u16 16) u30 30),Z4889,(R (R (R Z694 u10 10) u16 16) u30 30),(R (R (R Z694 u10 10) u16 16) u30 30)⟩,⟨(R u45 Z1892 45),(R Z5599 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2677,(R Z7402 u30 30),Z2677,Z2677⟩,Z3759⟩,⟨⟨(R u87 Z981 87),(R Z5148 u78 78),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z2055,Z5764,Z2055,Z2055⟩,Z2841,(R Z4158 u78 78)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4576,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u74 Z1339 74),Z5275,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨(R u109 Z2315 109),(R Z6312 u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u87 Z345 87),Z4783,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1755,Z5417,Z1755,Z1755⟩,⟨(R u113 Z2519 113),(R (R (R Z6973 u24 24) u30 30) u88 88),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3524⟩,⟨⟨(R Z775 u75 75),(R Z5066 u78 78),(R Z775 u75 75),(R Z775 u75 75)⟩,⟨Z1964,Z5637,Z1964,Z1964⟩,⟨Z2745,(R (R (R Z7503 u24 24) u30 30) u88 88),Z2745,Z2745⟩,Z3828⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5167 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z2077,Z5785,Z2077,Z2077⟩,(R u128 Z2877 128),(R Z4211 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4296,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1128,Z5195,Z1128,Z1128⟩,⟨Z2098,Z5830,Z2098,Z2098⟩,(R u124 Z2984 124)⟩,⟨⟨(R u65 Z239 65),Z4678,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1492,Z5301,Z1492,Z1492⟩,⟨(R u45 Z2337 45),(R (R Z6476 u24 24) u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R u128 Z3304 128)⟩,⟨⟨(R Z400 u88 88),(R Z4849 u93 93),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u107 Z1830 107),Z5469,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2557 113),(R Z7302 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3633⟩,⟨⟨Z904,(R Z5092 u78 78),Z904,Z904⟩,⟨Z1988,(R Z5727 u93 93),Z1988,Z1988⟩,⟨Z2779,(R (R (R Z7657 u24 24) u30 30) u88 88),Z2779,Z2779⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4452,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1189 87),Z5216,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u74 Z2201 74),Z5865,(R u74 Z2201 74),(R u74 Z2201 74)⟩,(R u45 Z3121 45)⟩,⟨⟨Z285,Z4720,Z285,Z285⟩,⟨(R u91 Z1605 91),Z5325,(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6657,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3375⟩,⟨⟨(R u43 Z530 43),Z4867,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1870,Z5493,Z1870,Z1870⟩,⟨(R u124 Z2659 124),(R (R Z7362 u16 16) u30 30),(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3686⟩,⟨⟨Z933,(R Z5123 u78 78),Z933,Z933⟩,⟨Z2041,(R Z5749 u93 93),Z2041,Z2041⟩,⟨Z2821,(R (R Z7738 u30 30) u92 92),Z2821,Z2821⟩,Z4044⟩⟩,⟨⟨⟨Z153,(R Z4551 u93 93),Z153,Z153⟩,⟨Z1290,(R Z5261 u93 93),Z1290,Z1290⟩,⟨(R u43 Z2243 43),(R Z6252 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 Z3186 128)⟩,⟨⟨(R u87 Z329 87),(R Z4767 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u128 Z1667 128),Z5378,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u113 Z2507 113),(R (R Z6824 u24 24) u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3465⟩,⟨⟨Z724,Z4894,Z724,Z724⟩,⟨(R u109 Z1918 109),(R Z5604 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),(R (R (R Z7425 u24 24) u30 30) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3763⟩,⟨⟨Z993,(R Z5152 u78 78),Z993,Z993⟩,⟨Z2059,Z5769,Z2059,Z2059⟩,(R Z2861 u64 64),(R Z4170 u78 78)⟩⟩,⟨⟨⟨(R u76 Z185 76),Z4586,(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u74 Z1350 74),Z5281,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u109 Z2320 109),Z6344,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3237⟩,⟨⟨Z354,Z4793,Z354,Z354⟩,⟨Z1771,Z5441,Z1771,Z1771⟩,⟨(R u49 Z2523 49),(R Z6983 u30 30),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3557⟩,⟨⟨(R u76 Z810 76),(R Z5071 u78 78),(R u76 Z810 76),(R u76 Z810 76)⟩,⟨Z1968,Z5645,Z1968,Z1968⟩,⟨Z2750,(R Z7526 u92 92),Z2750,Z2750⟩,Z3854⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5172 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z2081,Z5792,Z2081,Z2081⟩,(R Z2889 u88 88),Z4220⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4238,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u87 Z1071 87),(R Z5178 u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z2087,Z5803,Z2087,Z2087⟩,(R Z2942 u123 123)⟩,⟨⟨(R u1 Z200 1),Z4616,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u91 Z1408 91) u92 92) u123 123),Z5287,(R (R (R u91 Z1408 91) u92 92) u123 123),(R (R (R u91 Z1408 91) u92 92) u123 123)⟩,⟨(R u109 Z2325 109),(R (R (R Z6454 u24 24) u88 88) u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u128 Z3293 128)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4804,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨Z1779,(R Z5457 u93 93),Z1779,Z1779⟩,⟨(R u49 Z2529 49),Z7024,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3591⟩,⟨⟨(R Z827 u78 78),(R Z5078 u78 78),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1975,(R Z5709 u93 93),Z1975,Z1975⟩,⟨Z2768,(R (R Z7641 u24 24) u88 88),Z2768,Z2768⟩,Z3874⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4332,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1140,Z5202,Z1140,Z1140⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5839,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2989⟩,⟨⟨Z261,Z4692,Z261,Z261⟩,⟨(R (R Z1568 u78 78) u93 93),Z5308,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2358 109),(R Z6496 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u74 (R u65 Z437 65) 74),(R Z4854 u93 93),(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1853,Z5477,Z1853,Z1853⟩,⟨(R u49 Z2588 49),(R (R (R Z7320 u16 16) u24 24) u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3654⟩,⟨⟨Z920,(R Z5097 u78 78),Z920,Z920⟩,⟨Z1993,(R Z5733 u93 93),Z1993,Z1993⟩,⟨Z2784,(R (R Z7678 u24 24) u88 88),Z2784,Z2784⟩,(R Z4005 u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4524 u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1194 87),(R Z5236 u93 93),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2214 43),(R (R Z5984 u24 24) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u109 Z3143 109)⟩,⟨⟨(R Z295 u78 78),(R Z4753 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u91 Z1617 91),(R Z5366 u93 93),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6770 u16 16) u30 30),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3395⟩,⟨⟨(R u45 Z628 45),Z4875,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1882,Z5499,Z1882,Z1882⟩,⟨(R u124 Z2668 124),(R (R Z7368 u16 16) u30 30),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3712⟩,⟨⟨(R Z960 u27 27),(R (R Z5140 u78 78) u93 93),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2048,Z5756,Z2048,Z2048⟩,⟨(R u87 Z2829 87),(R Z7782 u30 30),(R u87 Z2829 87),(R u87 Z2829 87)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4562,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1311,(R Z5267 u93 93),Z1311,Z1311⟩,⟨(R u45 Z2301 45),(R Z6270 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3198 128)⟩,⟨⟨Z335,Z4774,Z335,Z335⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5396,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2512 113),(R Z6851 u30 30),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3496⟩,⟨⟨Z750,(R Z5057 u78 78),Z750,Z750⟩,⟨Z1943,Z5613,Z1943,Z1943⟩,⟨(R u113 Z2718 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3794⟩,⟨⟨Z1004,(R Z5159 u78 78),Z1004,Z1004⟩,⟨Z2064,Z5775,Z2064,Z2064⟩,(R (R Z2866 u24 24) u64 64),(R Z4185 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4250,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1101,(R Z5183 u78 78),Z1101,Z1101⟩,⟨Z2091,Z5813,Z2091,Z2091⟩,Z2965⟩,⟨⟨(R u65 Z221 65),Z4632,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R u91 (R Z1412 u75 75) 91) u123 123),Z5292,(R (R u91 (R Z1412 u75 75) 91) u123 123),(R (R u91 (R Z1412 u75 75) 91) u123 123)⟩,⟨(R u45 Z2330 45),(R (R Z6464 u24 24) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u128 (R u124 Z3297 124) 128)⟩,⟨⟨Z384,Z4812,Z384,Z384⟩,⟨Z1784,(R Z5462 u93 93),Z1784,Z1784⟩,⟨(R u113 Z2550 113),(R (R Z7112 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3614⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5082 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1981,(R Z5713 u93 93),Z1981,Z1981⟩,⟨Z2772,(R (R (R Z7647 u24 24) u88 88) u92 92),Z2772,Z2772⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4348,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1144 u88 88),Z5207,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2155,Z5853,Z2155,Z2155⟩,(R u43 Z3016 43)⟩,⟨⟨Z268,Z4706,Z268,Z268⟩,⟨Z1572,(R Z5316 u93 93),Z1572,Z1572⟩,⟨(R Z2381 u78 78),(R (R Z6536 u30 30) u92 92),(R Z2381 u78 78),(R Z2381 u78 78)⟩,Z3322⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z4859,(R u76 (R u74 Z489 74) 76),(R u76 (R u74 Z489 74) 76)⟩,⟨Z1860,Z5483,Z1860,Z1860⟩,⟨(R u113 Z2613 113),(R (R (R Z7336 u16 16) u24 24) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3670⟩,⟨⟨Z926,(R (R Z5116 u78 78) u93 93),Z926,Z926⟩,⟨Z2006,(R Z5739 u93 93),Z2006,Z2006⟩,⟨Z2789,(R Z7701 u30 30),Z2789,Z2789⟩,Z4010⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4536 u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u87 Z1198 87) u88 88),Z5242,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u43 Z2221 43),(R Z6108 u16 16),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R Z3179 u64 64)⟩,⟨⟨Z300,(R Z4759 u78 78),Z300,Z300⟩,⟨(R (R (R Z1647 u24 24) u30 30) u64 64),(R Z5371 u93 93),(R (R (R Z1647 u24 24) u30 30) u64 64),(R (R (R Z1647 u24 24) u30 30) u64 64)⟩,⟨(R u128 Z2481 128),(R (R Z6794 u24 24) u88 88),(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3454⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4881,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1888 u108 108),Z5505,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u124 Z2672 124),(R Z7384 u16 16),(R u124 Z2672 124),(R u124 Z2672 124)⟩,Z3739⟩,⟨⟨(R u91 Z971 91),(R (R Z5144 u78 78) u93 93),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z2052,Z5761,Z2052,Z2052⟩,(R u87 Z2833 87),(R Z4150 u78 78)⟩⟩,⟨⟨⟨Z174,Z4570,Z174,Z174⟩,⟨(R (R Z1330 u10 10) u30 30),Z5271,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨(R u45 Z2312 45),Z6306,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3203⟩,⟨⟨(R u87 Z342 87),Z4779,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1748,Z5407,Z1748,Z1748⟩,⟨(R u113 Z2516 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3517⟩,⟨⟨Z764,(R Z5063 u78 78),Z764,Z764⟩,⟨Z1956,Z5626,Z1956,Z1956⟩,⟨(R u113 Z2726 113),(R Z7458 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3817⟩,⟨⟨Z1019,(R Z5164 u78 78),Z1019,Z1019⟩,⟨Z2068,Z5781,Z2068,Z2068⟩,(R u128 Z2871 128),Z4192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4270 u93 93),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R Z5189 u78 78),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2095,Z5826,Z2095,Z2095⟩,Z2978⟩,⟨⟨(R u65 Z231 65),Z4672,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1489 u30 30),Z5297,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2334 45),(R (R Z6470 u24 24) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R u128 (R u124 Z3301 124) 128)⟩,⟨⟨Z392,Z4833,Z392,Z392⟩,⟨(R u107 Z1819 107),Z5466,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2554 113),(R (R Z7297 u16 16) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3619⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5087 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1985,(R Z5723 u93 93),Z1985,Z1985⟩,⟨Z2776,(R (R (R Z7654 u24 24) u30 30) u88 88),Z2776,Z2776⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4426 u93 93),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1186 87),Z5213,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R Z2180 u10 10),Z5859,(R Z2180 u10 10),(R Z2180 u10 10)⟩,(R u45 Z3108 45)⟩,⟨⟨Z276,Z4717,Z276,Z276⟩,⟨Z1588,Z5321,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6577 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3357⟩,⟨⟨(R u76 (R u74 Z501 74) 76),Z4863,(R u76 (R u74 Z501 74) 76),(R u76 (R u74 Z501 74) 76)⟩,⟨Z1866,Z5488,Z1866,Z1866⟩,⟨Z2647,(R (R Z7344 u16 16) u30 30),Z2647,Z2647⟩,Z3680⟩,⟨⟨Z930,(R Z5120 u78 78),Z930,Z930⟩,⟨Z2021,(R Z5745 u93 93),Z2021,Z2021⟩,⟨Z2795,(R (R Z7735 u30 30) u92 92),Z2795,Z2795⟩,Z4030⟩⟩,⟨⟨⟨(R Z139 u75 75),(R Z4548 u93 93),(R Z139 u75 75),(R Z139 u75 75)⟩,⟨(R Z1278 u27 27),(R Z5258 u93 93),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u107 Z2232 107),(R Z6236 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3183 u30 30)⟩,⟨⟨Z315,(R Z4763 u78 78),Z315,Z315⟩,⟨(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),Z5375,(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u24 24) u30 30) u64 64)⟩,⟨(R u49 Z2495 49),(R (R (R Z6820 u24 24) u30 30) u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3460⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4890,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u45 Z1904 45),(R Z5601 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u49 Z2687 49),Z7406,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3760⟩,⟨⟨Z989,(R Z5149 u78 78),Z989,Z989⟩,⟨Z2056,Z5766,Z2056,Z2056⟩,Z2843,(R Z4164 u78 78)⟩⟩,⟨⟨⟨Z179,Z4582,Z179,Z179⟩,⟨Z1340,Z5276,Z1340,Z1340⟩,⟨(R u109 Z2316 109),Z6328,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u87 Z346 87),Z4784,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1768,(R Z5432 u93 93),Z1768,Z1768⟩,⟨(R u113 Z2520 113),(R (R Z6975 u24 24) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3525⟩,⟨⟨(R Z776 u75 75),(R Z5067 u78 78),(R Z776 u75 75),(R Z776 u75 75)⟩,⟨Z1965,Z5639,Z1965,Z1965⟩,⟨Z2747,(R (R Z7506 u24 24) u88 88),Z2747,Z2747⟩,Z3829⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5168 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z2078,Z5788,Z2078,Z2078⟩,Z2878,(R Z4212 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4312,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1129,(R Z5197 u93 93),Z1129,Z1129⟩,⟨Z2099,Z5831,Z2099,Z2099⟩,(R u124 Z2985 124)⟩,⟨⟨Z244,Z4680,Z244,Z244⟩,⟨Z1556,Z5302,Z1556,Z1556⟩,⟨(R u45 Z2338 45),(R (R Z6480 u24 24) u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R u128 Z3305 128)⟩,⟨⟨(R Z402 u88 88),(R Z4850 u93 93),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1833,Z5471,Z1833,Z1833⟩,⟨(R u113 Z2558 113),(R (R (R Z7308 u16 16) u24 24) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3635⟩,⟨⟨Z905,(R Z5093 u78 78),Z905,Z905⟩,⟨Z1989,(R Z5728 u93 93),Z1989,Z1989⟩,⟨Z2780,(R (R (R Z7658 u24 24) u30 30) u88 88),Z2780,Z2780⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4468,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1190 87),Z5217,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2202 u108 108),Z5868,(R Z2202 u108 108),(R Z2202 u108 108)⟩,(R u45 Z3124 45)⟩,⟨⟨Z286,Z4730,Z286,Z286⟩,⟨(R u87 Z1606 87),Z5326,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6696,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3378⟩,⟨⟨(R u76 (R u74 Z602 74) 76),Z4868,(R u76 (R u74 Z602 74) 76),(R u76 (R u74 Z602 74) 76)⟩,⟨Z1873,Z5494,Z1873,Z1873⟩,⟨Z2661,(R (R Z7363 u16 16) u30 30),Z2661,Z2661⟩,Z3688⟩,⟨⟨Z934,(R Z5125 u78 78),Z934,Z934⟩,⟨Z2043,(R Z5752 u93 93),Z2043,Z2043⟩,⟨(R u87 Z2822 87),(R (R Z7739 u30 30) u92 92),(R u87 Z2822 87),(R u87 Z2822 87)⟩,Z4046⟩⟩,⟨⟨⟨Z160,(R Z4552 u93 93),Z160,Z160⟩,⟨(R u91 Z1296 91),(R Z5262 u93 93),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨(R u43 Z2244 43),(R (R Z6256 u16 16) u92 92),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u128 Z3188 128)⟩,⟨⟨Z331,Z4768,Z331,Z331⟩,⟨(R (R Z1672 u88 88) u92 92),Z5380,(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u113 Z2508 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3467⟩,⟨⟨(R Z746 u16 16),Z4896,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u109 Z1924 109),(R Z5606 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2708 113),(R (R Z7428 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3764⟩,⟨⟨Z997,(R Z5153 u78 78),Z997,Z997⟩,⟨Z2060,Z5770,Z2060,Z2060⟩,(R (R Z2862 u24 24) u64 64),(R Z4172 u78 78)⟩⟩,⟨⟨⟨Z186,Z4587,Z186,Z186⟩,⟨(R u74 Z1352 74),Z5283,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u109 Z2321 109),(R (R Z6354 u24 24) u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R u128 Z3239 128)⟩,⟨⟨Z357,Z4794,Z357,Z357⟩,⟨Z1773,Z5442,Z1773,Z1773⟩,⟨(R u49 Z2524 49),(R (R Z6992 u30 30) u92 92),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3564⟩,⟨⟨Z811,(R Z5072 u78 78),Z811,Z811⟩,⟨Z1969,Z5646,Z1969,Z1969⟩,⟨Z2754,(R (R (R Z7569 u24 24) u30 30) u88 88),Z2754,Z2754⟩,Z3861⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5173 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z2082,Z5795,Z2082,Z2082⟩,(R u49 Z2902 49),Z4228⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30860 ok30860)
