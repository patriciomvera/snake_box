import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1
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
private def s33217 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359055) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 94567664025616) (lf 26940786663433) (lf 26940786663433)) (node (lf 59928551710733) (lf 123159127523406) (lf 59928551710733) (lf 59928551710733)) (node (lf 68727060930637) (lf 12617613324) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 92918464454789) (lf 3473789) (lf 92918464454789) (lf 92918464454789)) (node (lf 8707655931444491223180) (lf 8855193846986918133790) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9003002018649834406084) (lf 1080969471202000960) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1085498367919587504) (lf 1044926383753330726) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 26939175854089) (lf 94568939356204) (lf 26939175854089) (lf 26939175854089)) (node (lf 170432221560870) (lf 94569274638376) (lf 170432221560870) (lf 170432221560870)) (node (lf 794717) (lf 9372063005305799114848) (lf 794717) (lf 794717)) (node (lf 16980599027) (lf 8560081975002093977638) (lf 16980599027) (lf 16980599027))) (node (node (lf 12550627475) (lf 1080971125838446656) (lf 12550627475) (lf 12550627475)) (node (lf 106115691421873) (lf 8264979109117012951084) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443613413) (lf 7231862342004387381256) (lf 16443613413) (lf 16443613413)) (node (lf 3473689) (lf 129755526299716) (lf 3473689) (lf 3473689)))) (node (node (node (lf 1335443) (lf 3391835) (lf 1335443) (lf 1335443)) (node (lf 128104447402121) (lf 136349106503696) (lf 128104447402121) (lf 128104447402121)) (node (lf 131405666967695) (lf 139654889193596) (lf 131405666967695) (lf 131405666967695)) (node (lf 1135037413930598572) (lf 846766899428884494) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 5033517067) (lf 13087408144) (lf 5033517067) (lf 5033517067)) (node (lf 11216124826914660876304) (lf 13423067166) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1728711) (lf 9372062987713613070400) (lf 1728711) (lf 1728711)) (node (lf 13724918087124272316500) (lf 129754989854828) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 97316511015049) (lf 1638467) (lf 97316511015049) (lf 97316511015049)) (node (lf 105015911276715) (lf 7822257249148155150376) (lf 105015911276715) (lf 105015911276715)) (node (lf 1827023) (lf 1728672) (lf 1827023) (lf 1827023)) (node (lf 139104664527069) (lf 8707664936990316838954) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 105014166282395) (lf 136352529055820) (lf 105014166282395) (lf 105014166282395)) (node (lf 1663171) (lf 1144008871808434220) (lf 1663171) (lf 1663171)) (node (lf 15638257863) (lf 12617580552) (lf 15638257863) (lf 15638257863)) (lf 3195173))) (node (node (node (lf 13221568645) (lf 3342691) (lf 13221568645) (lf 13221568645)) (node (lf 129205167038635) (lf 9150449830861283524624) (lf 129205167038635) (lf 129205167038635)) (node (lf 62127843418129) (lf 1080966172667117626) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762366017742) (lf 738678309751390228) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5167521805) (lf 864780749256523806) (lf 5167521805) (lf 5167521805)) (node (lf 1080961228892078224) (lf 900825489194090526) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14564368585) (lf 1135039060915486832) (lf 14564368585) (lf 14564368585)) (node (lf 16443547861) (lf 7674593222366639472676) (lf 16443547861) (lf 16443547861))) (node (node (lf 7674566190327676371080) (lf 16913031292) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 16980123837) (lf 1144024267790204968) (lf 16980123837) (lf 16980123837)) (node (lf 876645) (lf 114361826435152) (lf 876645) (lf 876645)) (node (lf 1148555360443547838) (lf 1098981674983522352) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 123158188531870) (lf 1144030866671910996) (lf 123158188531870) (lf 123158188531870)) (node (lf 13893181639) (lf 105565599039546) (lf 13893181639) (lf 13893181639)) (node (lf 136904835915977) (lf 738678309214519308) (lf 136904835915977) (lf 136904835915977)) (lf 3309873))) (node (node (node (lf 11208302727) (lf 3506545) (lf 11208302727) (lf 11208302727)) (node (lf 59926403915789) (lf 9298086833846011674640) (lf 59926403915789) (lf 59926403915789)) (node (lf 1080978823360086160) (lf 9298239979323086733370) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 62129454063665) (lf 104463537258516) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 87420906365067) (lf 109962438402088) (lf 87420906365067) (lf 87420906365067)) (node (lf 12685041813) (lf 1134993975838081054) (lf 12685041813) (lf 12685041813)) (node (lf 104576584825608356753915930) (lf 8265096221399022469198) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1693419988264583256) (lf 97867541135396) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671546503) (lf 1080971125435793466) (lf 10671546503) (lf 10671546503)) (node (lf 140200686117051) (lf 9372062974519473537064) (lf 140200686117051) (lf 140200686117051)) (node (lf 8929278100447367282850) (lf 846754804398145544) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227913) (lf 13154877508) (lf 3227913) (lf 3227913))) (node (node (lf 11611218085) (lf 6862900443329807499280) (lf 11611218085) (lf 11611218085)) (node (lf 128107668906121) (lf 138551351017536) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742795) (lf 6567806579146423091212) (lf 7315742795) (lf 7315742795)) (lf 3473729)))) (node (node (node (node (lf 1106053) (lf 3342673) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 8264916043329066860560) (lf 57727649128485) (lf 57727649128485)) (node (lf 59928551661581) (lf 136353669906516) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 8781587004781436207116) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 1450033) (lf 94568603549726) (lf 1450033) (lf 1450033)) (node (lf 9003002017000365523092) (lf 7822347334334842257472) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7852679219) (lf 1062942981286101034) (lf 7852679219) (lf 7852679219))) (node (node (lf 44531361882121) (lf 954870334929666092) (lf 44531361882121) (lf 44531361882121)) (node (lf 2039977) (lf 11274911784) (lf 2039977) (lf 2039977)) (node (lf 8389369933) (lf 9372081032898448162936) (lf 8389369933) (lf 8389369933)) (node (lf 17114816747) (lf 855787294433984550) (lf 17114816747) (lf 17114816747))) (node (node (lf 6241296397) (lf 1135014321366990912) (lf 6241296397) (lf 6241296397)) (node (lf 106115691323553) (lf 109962706124844) (lf 106115691323553) (lf 106115691323553)) (node (lf 16443547813) (lf 6567788562548890320904) (lf 16443547813) (lf 16443547813)) (node (lf 3391773) (lf 130855843250256) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1409359877) (lf 3375457) (lf 1409359877) (lf 1409359877)) (node (lf 11342749833) (lf 900822189719633936) (lf 11342749833) (lf 11342749833)) (node (lf 8781650092566125297806) (lf 7822284280641524072506) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574799) (lf 846773496498749454) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 13624254603) (lf 109964250185744) (lf 13624254603) (lf 13624254603)) (node (lf 106114751766697) (lf 131951999451166) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023623) (lf 131954818023500) (lf 2023623) (lf 2023623)) (node (lf 139104664576213) (lf 13154648132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 114910844559503) (lf 14227767331) (lf 114910844559503) (lf 114910844559503)) (node (lf 9224227824150620029098) (lf 9297996775047603634216) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 12986944728738600517712) (lf 1004399484933111844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548160517701820) (lf 1062952877561839658) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 105014031999119) (lf 139651063988300) (lf 105014031999119) (lf 105014031999119)) (node (lf 11953940561512599404548) (lf 9150539918246993887276) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16040911015) (lf 8560226073697495678984) (lf 16040911015) (lf 16040911015)) (lf 3162407))) (node (node (node (lf 11074183301) (lf 3309929) (lf 11074183301) (lf 11074183301)) (node (lf 8633913990596238000266) (lf 927851484065415184) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 123709085573321) (lf 7822347331036307374138) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788341966) (lf 1062937482922655764) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 95117487743115) (lf 89620801486878) (lf 95117487743115) (lf 95117487743115)) (node (lf 1466419) (lf 8265006123018195828766) (lf 1466419) (lf 1466419)) (node (lf 16711885001) (lf 1117005965339246668) (lf 16711885001) (lf 16711885001)) (node (lf 8121147495) (lf 6567806592340562624548) (lf 8121147495) (lf 8121147495))) (node (node (lf 7674638256168252833928) (lf 109964250529850) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1564735) (lf 1134999473396219944) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 1827004) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 8560226095687728234544) (lf 3162371) (lf 3162371))) (node (node (lf 319523) (lf 1135030259721961507) (lf 319523) (lf 319523)) (node (lf 13893165191) (lf 123157785346106) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899593) (lf 936836692819181580) (lf 136904835899593) (lf 136904835899593)) (lf 3277107))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 130304007577771) (lf 9371954874934276915216) (lf 130304007577771) (lf 130304007577771)) (node (lf 680003) (lf 9372080998813587701818) (lf 680003) (lf 680003)) (node (lf 13577312605488242360368) (lf 765702107344224292) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 113810124955787) (lf 1008898686447255592) (lf 113810124955787) (lf 113810124955787)) (node (lf 1548437) (lf 8855392005370522796062) (lf 1548437) (lf 1548437)) (node (lf 2056413) (lf 9372062995410194464846) (lf 2056413) (lf 2056413)) (node (lf 16712130793) (lf 1062952877159186468) (lf 16712130793) (lf 16712130793))) (node (node (lf 18791202836) (lf 1144021520219095098) (lf 18791202836) (lf 18791202836)) (node (lf 139650863194298) (lf 13423181868) (lf 139650863194298) (lf 139650863194298)) (node (lf 7047258181) (lf 6567707497755597504520) (lf 7047258181) (lf 7047258181)) (node (lf 3195149) (lf 13960183888) (lf 3195149) (lf 3195149))) (node (node (lf 8412490009117514285188) (lf 8855148803294062952464) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8560262138234951729288) (lf 15034024032) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040960235) (lf 7010555458514021908492) (lf 16040960235) (lf 16040960235)) (lf 3195205)))) (node (node (node (node (lf 1597573) (lf 3473749) (lf 1597573) (lf 1597573)) (node (lf 11342766245) (lf 9371720687753653223440) (lf 11342766245) (lf 11342766245)) (node (lf 100344827939109294114947084) (lf 136354475212896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 139104396091621) (lf 129751768203276) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 900812294115631238) (lf 3506559) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62126769446957) (lf 7600833264370896437278) (lf 62126769446957) (lf 62126769446957)) (node (lf 680007) (lf 8265096213702441074752) (lf 680007) (lf 680007)) (node (lf 68727597867123) (lf 1062946279820984368) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10035389090457605750796) (lf 12483584058) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 34638576115755) (lf 131952670539816) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980386013) (lf 1004399483054063624) (lf 16980386013) (lf 16980386013)) (node (lf 2072701) (lf 12617826342) (lf 2072701) (lf 2072701))) (node (node (lf 156136825372684) (lf 116561655914580) (lf 156136825372684) (lf 156136825372684)) (node (lf 12953460897) (lf 1080973873275338796) (lf 12953460897) (lf 12953460897)) (node (lf 7449944167) (lf 846773496096096264) (lf 7449944167) (lf 7449944167)) (lf 3522845))) (node (node (node (lf 2483134469) (lf 3490145) (lf 2483134469) (lf 2483134469)) (node (lf 15637815465) (lf 9150422809263519252496) (lf 15637815465) (lf 15637815465)) (node (lf 53331750412365) (lf 9371810782835944980538) (lf 53331750412365) (lf 53331750412365)) (node (lf 13503521126143666995278) (lf 936852086116188174) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 13624500363) (lf 1134996725959720976) (lf 13624500363) (lf 13624500363)) (node (lf 132504104607917) (lf 7084387480700872769566) (lf 132504104607917) (lf 132504104607917)) (node (lf 1777753) (lf 1008919579651211342) (lf 1777753) (lf 1777753)) (node (lf 139104933028053) (lf 1071984265401319528) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 97317584773261) (lf 15033720928) (lf 97317584773261) (lf 97317584773261)) (node (lf 9224227823600260169882) (lf 8265006128515753967656) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 123709890896033) (lf 1044957720103157796) (lf 123709890896033) (lf 123709890896033)) (node (lf 14093884496544902529118) (lf 130853293113386) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 8191210140627843072142) (lf 1080980466318344227) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125908377182341) (lf 9298167914032467279916) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 720654015100207116) (lf 66528037642343) (lf 66528037642343)) (lf 3326247))) (node (node (node (lf 1105927) (lf 3244397) (lf 1105927) (lf 1105927)) (node (lf 26941055131661) (lf 1135017066924834832) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085573265) (lf 8855392020763685584954) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856946257) (lf 846770198366470164) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 774698310208405636) (lf 1008913529518686238) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550824083) (lf 9371810767442782191646) (lf 12550824083) (lf 12550824083)) (node (lf 761883) (lf 1135030259721961548) (lf 761883) (lf 761883)) (node (lf 17114800375) (lf 846773497975144484) (lf 17114800375) (lf 17114800375))) (node (node (lf 1220629) (lf 954865381221548067) (lf 1220629) (lf 1220629)) (node (lf 4362592287) (lf 9298113868637915480104) (lf 4362592287) (lf 4362592287)) (node (lf 1925351) (lf 5239505895649074839560) (lf 1925351) (lf 1925351)) (node (lf 3260675) (lf 1044938479589195826) (lf 3260675) (lf 3260675))) (node (node (lf 1368227) (lf 1117024662070427760) (lf 1368227) (lf 1368227)) (node (lf 128106595147913) (lf 139650460008506) (lf 128106595147913) (lf 128106595147913)) (node (lf 136904835670185) (lf 6493992581253686394892) (lf 136904835670185) (lf 136904835670185)) (lf 3424567))) (node (node (node (lf 1122313) (lf 3506553) (lf 1122313) (lf 1122313)) (node (lf 97318390243469) (lf 9298275985030361579536) (lf 97318390243469) (lf 97318390243469)) (node (lf 1990867) (lf 1008916280579457088) (lf 1990867) (lf 1990867)) (node (lf 132507192074449) (lf 936838893184614436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 927820697673220230) (lf 1135014319756378152) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 2007189) (lf 8855446048566051340318) (lf 2007189) (lf 2007189)) (node (lf 2056395) (lf 9150666041026793046100) (lf 2056395) (lf 2056395)) (node (lf 2056315) (lf 8560226089090658467876) (lf 2056315) (lf 2056315))) (node (node (lf 253979) (lf 105564055633984) (lf 253979) (lf 253979)) (node (lf 1581121) (lf 123156845821996) (lf 1581121) (lf 1581121)) (node (lf 7315693605) (lf 792721504474628104) (lf 7315693605) (lf 7315693605)) (node (lf 3293455) (lf 1071986466303623276) (lf 3293455) (lf 3293455))) (node (node (lf 126455112851618) (lf 92368640737296) (lf 126455112851618) (lf 126455112851618)) (node (lf 7181279307) (lf 13825065036) (lf 7181279307) (lf 7181279307)) (node (lf 16846282987) (lf 846774595876175884) (lf 16846282987) (lf 16846282987)) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 97318121824393) (lf 9664299024) (lf 97318121824393) (lf 97318121824393)) (node (lf 100949364644900102929465414) (lf 138554572243056) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1135039063399416036) (lf 792721504877281294) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885787659) (lf 878296495001272336) (lf 2885787659) (lf 2885787659)) (node (lf 62125695639569) (lf 9297933719155262193694) (lf 62125695639569) (lf 62125695639569)) (node (lf 1827033) (lf 8855446067257749012544) (lf 1827033) (lf 1827033)) (node (lf 68727597867093) (lf 104466222415934) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88520417992845) (lf 12886237248) (lf 88520417992845) (lf 88520417992845)) (node (lf 94905178124557991190806554) (lf 7084387486198430908456) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 778319) (lf 1004407180440879124) (lf 778319) (lf 778319)) (node (lf 1711436586065756252) (lf 846773498377797674) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1288081172555055118) (lf 116561319460940) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 581699) (lf 1008900880974053420) (lf 581699) (lf 581699)) (node (lf 7449927719) (lf 8560090965708674318344) (lf 7449927719) (lf 7449927719)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3195235) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 864770298393133072) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 1117002671233892410) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507192058063) (lf 8707800029585975410702) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3020005387) (lf 10603487262) (lf 3020005387) (lf 3020005387)) (node (lf 132503030800529) (lf 8264979101420431556638) (lf 132503030800529) (lf 132503030800529)) (node (lf 8120967257) (lf 1135023667752697940) (lf 8120967257) (lf 8120967257)) (node (lf 16712114389) (lf 15973220462) (lf 16712114389) (lf 16712114389))) (node (node (lf 114909770817673) (lf 16107044931) (lf 114909770817673) (lf 114909770817673)) (node (lf 12685107373) (lf 927851485676027944) (lf 12685107373) (lf 12685107373)) (node (lf 1013431976714764448) (lf 116011094638640) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 115457101795695841518534718) (lf 882808892869345328) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 123708011454623) (lf 1135023665269669972) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412670170696942895236) (lf 9372026947921477763116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 13282160193960349040680) (lf 78074720927756) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3326251))) (node (node (node (lf 2617368583) (lf 3342703) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964941) (lf 1116971880478769168) (lf 59926403964941) (lf 59926403964941)) (node (lf 132505178546321) (lf 8855446063959214129210) (lf 132505178546321) (lf 132505178546321)) (node (lf 62129856716849) (lf 855787293226024980) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1171471) (lf 1144021518340046878) (lf 1171471) (lf 1171471)) (node (lf 1466533) (lf 1117002669354844190) (lf 1466533) (lf 1466533)) (node (lf 679963) (lf 1144046255204073548) (lf 679963) (lf 679963)) (node (lf 1144050661371822310) (lf 8707655926492527198244) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 14295408787) (lf 1008913531397734458) (lf 14295408787) (lf 14295408787)) (node (lf 8523341883) (lf 9371954888128416448552) (lf 8523341883) (lf 8523341883)) (node (lf 1925315) (lf 7231754255613330292744) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 1098982775300456510) (lf 3350935) (lf 3350935))) (node (node (lf 10773096719422698307588) (lf 1144052856904466556) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128106595131529) (lf 116561118134336) (lf 128106595131529) (lf 128106595131529)) (node (lf 9150634525732254580904) (lf 8707601870102859120652) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3350935))) (node (node (node (lf 2751602697) (lf 3375485) (lf 2751602697) (lf 2751602697)) (node (lf 130303739076749) (lf 6862945487022662680606) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327135043605) (lf 1144024269400817728) (lf 64327135043605) (lf 64327135043605)) (node (lf 132507057856689) (lf 11007164452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1187857) (lf 878304193461829676) (lf 1187857) (lf 1187857)) (node (lf 16443023509) (lf 9298239963929923944478) (lf 16443023509) (lf 16443023509)) (node (lf 1810525) (lf 9372081013107238862932) (lf 1810525) (lf 1810525)) (node (lf 8523833459) (lf 130852890460196) (lf 8523833459) (lf 8523833459))) (node (node (lf 3959676955) (lf 954868679756505152) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028272) (lf 139649520484396) (lf 175926223028272) (lf 175926223028272)) (node (lf 15906709733) (lf 10738532360) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 16376103028) (lf 3522833) (lf 3522833))) (node (node (lf 1384489) (lf 8264898028930557345808) (lf 1384489) (lf 1384489)) (node (lf 1053955576127045770) (lf 16643981388) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 15772246187) (lf 1044938477039058956) (lf 15772246187) (lf 15772246187)) (lf 3391821))))) (node (node (node (node (node (lf 90117) (lf 3408207) (lf 90117) (lf 90117)) (node (lf 57727649128487) (lf 6862963493724590800912) (lf 57727649128487) (lf 57727649128487)) (node (lf 59928820162629) (lf 131955220676686) (lf 59928820162629) (lf 59928820162629)) (node (lf 68727060930605) (lf 104463000387596) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 110510650499205) (lf 3506557) (lf 110510650499205) (lf 110510650499205)) (node (lf 8707709976289488486540) (lf 9150341752166807830558) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8117540287063797563540) (lf 1116998268757835840) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1085498367919390896) (lf 11141382182) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 44531361898505) (lf 94563100811308) (lf 44531361898505) (lf 44531361898505)) (node (lf 170432221659174) (lf 102265856147496) (lf 170432221659174) (lf 170432221659174)) (node (lf 6241820749) (lf 9298276037806919712880) (lf 6241820749) (lf 6241820749)) (node (lf 16980599019) (lf 96768163708966) (lf 16980599019) (lf 16980599019))) (node (node (lf 12550627467) (lf 1116998271643877440) (lf 12550627467) (lf 12550627467)) (node (lf 106115691421857) (lf 8855274919476792344620) (lf 106115691421857) (lf 106115691421857)) (node (lf 15906676933) (lf 8560027915313891016712) (lf 15906676933) (lf 15906676933)) (node (lf 3490073) (lf 130855037943876) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597587) (lf 3440987) (lf 1597587) (lf 1597587)) (node (lf 11879653541) (lf 138548129792016) (lf 11879653541) (lf 11879653541)) (node (lf 131405532717199) (lf 900825491073138746) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135039063399366828) (lf 90169483231246) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 9597722763) (lf 878304191582781456) (lf 9597722763) (lf 9597722763)) (node (lf 11216124835161333661712) (lf 10603823134) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 2023635) (lf 9372081002112122585152) (lf 2023635) (lf 2023635)) (node (lf 13724936101522781798484) (lf 134153036365940) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 114908697059465) (lf 1638595) (lf 114908697059465) (lf 114908697059465)) (node (lf 105015911211163) (lf 8264979106917989695528) (lf 105015911211163) (lf 105015911211163)) (node (lf 2089183) (lf 1310815) (lf 2089183) (lf 2089183)) (node (lf 1139548161054703836) (lf 882808892466692138) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 88521357582479) (lf 138549404860492) (lf 88521357582479) (lf 88521357582479)) (node (lf 1613893) (lf 7822347323339725979692) (lf 1613893) (lf 1613893)) (node (lf 15638257831) (lf 8560145008904202862600) (lf 15638257831) (lf 15638257831)) (lf 3227941))) (node (node (node (lf 10000375941) (lf 3178857) (lf 10000375941) (lf 10000375941)) (node (lf 837764100167843978) (lf 9298023783451228373008) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 62128917192721) (lf 1116994970222952506) (lf 62128917192721) (lf 62128917192721)) (node (lf 1144046262788374758) (lf 765699907515662356) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 42334217707533) (lf 878307491057238046) (lf 42334217707533) (lf 42334217707533)) (node (lf 1080969475564863632) (lf 864777994974527518) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 16711885013) (lf 1135043458961997944) (lf 16711885013) (lf 16711885013)) (node (lf 9298276040563618513108) (lf 8560036937906308562980) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 7674638247921714299016) (lf 17047249022) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 139101174472877) (lf 1008898681950797864) (lf 139101174472877) (lf 139101174472877)) (node (lf 876647) (lf 1540179) (lf 876647) (lf 876647)) (node (lf 1148555359906676926) (lf 12617908272) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1008911880453079184) (lf 1080987066810892384) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15503794375) (lf 13423296570) (lf 15503794375) (lf 15503794375)) (node (lf 136905372803301) (lf 765699906978791436) (lf 136905372803301) (lf 136905372803301)) (lf 3162419))) (node (node (node (lf 13355786375) (lf 3178869) (lf 13355786375) (lf 13355786375)) (node (lf 97318390292645) (lf 8855446040869469945872) (lf 97318390292645) (lf 97318390292645)) (node (lf 1080987069898670224) (lf 9372026955618059157562) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 13577312605488510992464) (lf 8707800032884510294036) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 113809185431691) (lf 109964250382376) (lf 113809185431691) (lf 113809185431691)) (node (lf 16443220147) (lf 1144001175227039774) (lf 16443220147) (lf 16443220147)) (node (lf 1827037) (lf 8855392031758801862734) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164312) (lf 882808892064038948) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 86871553228934) (lf 1116999922454822970) (lf 86871553228934) (lf 86871553228934)) (node (lf 140200686117023) (lf 9372080988917983051816) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876069) (lf 6051198663690790535176) (lf 1876069) (lf 1876069)) (node (lf 3293449) (lf 1044949475376562256) (lf 3293449) (lf 3293449))) (node (node (lf 15369314469) (lf 7084261372214724771856) (lf 15369314469) (lf 15369314469)) (node (lf 8560262142083443769540) (lf 139650862661696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 846770197829599244) (lf 7315742763) (lf 7315742763)) (lf 3506497)))) (node (node (node (node (lf 1138821) (lf 3375445) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 8855211853688846254096) (lf 57727112224777) (lf 57727112224777)) (node (lf 100344827939109294114947140) (lf 138552693194836) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 139104396091627) (lf 114358605185036) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 900799099506311300) (lf 3408255) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 35737416605737) (lf 6862963501421172195358) (lf 35737416605737) (lf 35737416605737)) (node (lf 729171) (lf 8855365002464456196160) (lf 729171) (lf 729171)) (node (lf 16577880243) (lf 11409817642) (lf 16577880243) (lf 16577880243))) (node (node (lf 44533509398541) (lf 1008900885470511148) (lf 44533509398541) (lf 44533509398541)) (node (lf 16711688361) (lf 113260972589096) (lf 16711688361) (lf 16711688361)) (node (lf 761933) (lf 950349690455752712) (lf 761933) (lf 761933)) (node (lf 17114816699) (lf 882808892198256678) (lf 17114816699) (lf 17114816699))) (node (node (lf 156132396138508) (lf 1144021520621748288) (lf 156132396138508) (lf 156132396138508)) (node (lf 12953559217) (lf 927851485944463404) (lf 12953559217) (lf 12953559217)) (node (lf 15369543845) (lf 8560036922513145774088) (lf 15369543845) (lf 15369543845)) (node (lf 3440925) (lf 130857722298476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 2483101701) (lf 3408225) (lf 2483101701) (lf 2483101701)) (node (lf 15637749925) (lf 837748700628860944) (lf 15637749925) (lf 15637749925)) (node (lf 8781650092566125265038) (lf 8855301948771138011194) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438324303) (lf 7674638246268285353998) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 11476787339) (lf 107212048007184) (lf 11476787339) (lf 11476787339)) (node (lf 97318390276241) (lf 136350046027806) (lf 97318390276241) (lf 97318390276241)) (node (lf 1630359) (lf 136352864600140) (lf 1630359) (lf 1630359)) (node (lf 16980549875) (lf 1044949473497514064) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520417976457) (lf 14227767363) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150620029082) (lf 9371783751342576058408) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 12986944728738600517712) (lf 116011094540324) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 9335178535360133824700) (lf 1098981674580869162) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191075032088930599054) (lf 1008922871206674467) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 11953940565910645915652) (lf 9371900847131911159852) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16577781927) (lf 114358336749576) (lf 16577781927) (lf 16577781927)) (lf 3211559))) (node (node (node (lf 13221666949) (lf 3342697) (lf 13221666949) (lf 13221666949)) (node (lf 1053944578863022218) (lf 954873081829687312) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 132505178595529) (lf 8855364999165921312826) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144045712696983758) (lf 1071944682177413140) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 95117487743109) (lf 107212987531294) (lf 95117487743109) (lf 95117487743109)) (node (lf 3959840787) (lf 8855301933377975222302) (lf 3959840787) (lf 3959840787)) (node (lf 1117015867454554312) (lf 1135020364117164108) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 991351) (lf 846770199440212004) (lf 991351) (lf 991351))) (node (node (lf 3422724115) (lf 102259682132003) (lf 3422724115) (lf 3422724115)) (node (lf 4362592315) (lf 1144006672785178664) (lf 4362592315) (lf 4362592315)) (node (lf 1990885) (lf 1099000917376532542) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 114361021104176) (lf 3187075) (lf 3187075))) (node (node (lf 352291) (lf 1135030259721961539) (lf 352291) (lf 352291)) (node (lf 8486430125394151096454) (lf 131953878499386) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905372803273) (lf 1062937482385784844) (lf 136905372803273) (lf 136905372803273)) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 95119232770189) (lf 9150666003643397701648) (lf 95119232770189) (lf 95119232770189)) (node (lf 942163) (lf 109964048302144) (lf 942163) (lf 942163)) (node (lf 132507192107241) (lf 792723705108496420) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 113810124955783) (lf 1008898681950724136) (lf 113810124955783) (lf 113810124955783)) (node (lf 2007229) (lf 9150539910550412492830) (lf 2007229) (lf 2007229)) (node (lf 1810587) (lf 9150593983432754987092) (lf 1810587) (lf 1810587)) (node (lf 16712114409) (lf 1071960076413943844) (lf 16712114409) (lf 16712114409))) (node (node (lf 153937533632520) (lf 109964049014848) (lf 153937533632520) (lf 153937533632520)) (node (lf 1144019871287689374) (lf 11543347244) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7047258149) (lf 9002677715489687502856) (lf 7047258149) (lf 7047258149)) (node (lf 3244301) (lf 1062977068025610344) (lf 3244301) (lf 3244301))) (node (node (lf 1368103) (lf 9150296708473952649232) (lf 1368103) (lf 1368103)) (node (lf 8560262142083443769480) (lf 16644636792) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16846266603) (lf 7674638245168773726220) (lf 16846266603) (lf 16846266603)) (lf 3227973)))) (node (node (node (node (lf 1138823) (lf 3490133) (lf 1138823) (lf 1138823)) (node (lf 92919941079177) (lf 102264245534736) (lf 92919941079177) (lf 92919941079177)) (node (lf 100344827939109294114897932) (lf 138553498501216) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132507057823917) (lf 130851279847436) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900812294115631236) (lf 3539327) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62125695672337) (lf 8264916051025648255006) (lf 62125695672337) (lf 62125695672337)) (node (lf 974919) (lf 8855392024062220468288) (lf 974919) (lf 974919)) (node (lf 66528306159701) (lf 1071953479075741744) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10035389090457605750792) (lf 12482797626) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 11585104751532957909018) (lf 136350717116456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 16980353237) (lf 1044951121154342920) (lf 16980353237) (lf 16980353237)) (node (lf 68727732084845) (lf 8560226090190170095654) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1279072873453092876) (lf 131954818703472) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 869299194305052832) (lf 1117002670294368300) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7047274567) (lf 7010555456314998652936) (lf 7047274567) (lf 7047274567)) (lf 3359007))) (node (node (node (lf 4630618117) (lf 3514795) (lf 4630618117) (lf 4630618117)) (node (lf 128104984289417) (lf 9297996761853464100880) (lf 128104984289417) (lf 128104984289417)) (node (lf 62127843434573) (lf 109963645648954) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735787) (lf 1044938477173276686) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 7453250302387237781643) (lf 1135014318145765392) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 132503030833297) (lf 900822190659158046) (lf 132503030833297) (lf 132503030833297)) (node (lf 6510288981) (lf 1080977173689270350) (lf 6510288981) (lf 6510288981)) (node (lf 16980582645) (lf 15570567272) (lf 16980582645) (lf 16980582645))) (node (node (lf 114909770817677) (lf 15033172035) (lf 114909770817677) (lf 114909770817677)) (node (lf 12953559227) (lf 8855301938875533361192) (lf 12953559227) (lf 12953559227)) (node (lf 123709622460577) (lf 1004399485067329574) (lf 123709622460577) (lf 123709622460577)) (node (lf 14093884496544902398014) (lf 134151828045866) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 8191210140077751713934) (lf 1080980466318344259) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1026937276696404162) (lf 9371954890327439704108) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 66528037642341) (lf 6493893502061884063756) (lf 66528037642341) (lf 66528037642341)) (lf 3162411))) (node (node (node (lf 1006706695) (lf 3342701) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416811) (lf 1144024266179592208) (lf 59926672416811) (lf 59926672416811)) (node (lf 132505178595473) (lf 9150539925943575281722) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129856946225) (lf 93468420816916) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 94567664820362) (lf 1080971123556745246) (lf 94567664820362) (lf 94567664820362)) (node (lf 16308986035) (lf 954873082769211422) (lf 16308986035) (lf 16308986035)) (node (lf 778315) (lf 1144037459110920268) (lf 778315) (lf 778315)) (node (lf 16712130791) (lf 7010555471708161441828) (lf 16712130791) (lf 16712130791))) (node (node (lf 172051) (lf 954865381221621818) (lf 172051) (lf 172051)) (node (lf 8523358271) (lf 8855446054063609479208) (lf 8523358271) (lf 8523358271)) (node (lf 1990887) (lf 720652915320127496) (lf 1990887) (lf 1990887)) (node (lf 3285391) (lf 12617924658) (lf 3285391) (lf 3285391))) (node (node (lf 1400995) (lf 1135039060579942512) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 13423345728) (lf 128107132035269) (lf 128107132035269)) (node (lf 9150666052579048063176) (lf 6567779557548658819084) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359035))) (node (node (node (lf 1140924423) (lf 3539321) (lf 1140924423) (lf 1140924423)) (node (lf 130304007577765) (lf 9372062961325334003728) (lf 130304007577765) (lf 130304007577765)) (node (lf 1728659) (lf 1080973874617516096) (lf 1728659) (lf 1728659)) (node (lf 132507192074417) (lf 1044925284241702948) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 927828394321764490) (lf 11544059948) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12684927125) (lf 9298167906335885885470) (lf 12684927125) (lf 12684927125)) (node (lf 1663131) (lf 9298239993616737894484) (lf 1663131) (lf 1663131)) (node (lf 8523849851) (lf 114360215797796) (lf 8523849851) (lf 8523849851))) (node (node (lf 221203) (lf 107215269232704) (lf 221203) (lf 221203)) (node (lf 175926223028272) (lf 131952938975276) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564549) (lf 103364831543304) (lf 7852564549) (lf 7852564549)) (node (lf 3326223) (lf 1099008064067895404) (lf 3326223) (lf 3326223))) (node (node (lf 1035920284480454790) (lf 6862945479326081286160) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5167996939) (lf 14227767372) (lf 5167996939) (lf 5167996939)) (node (lf 16040943819) (lf 8707664920497642422284) (lf 16040943819) (lf 16040943819)) (lf 3293511)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 128104984289447) (lf 116557896908816) (lf 128104984289447) (lf 128104984289447)) (node (lf 100948774286038799349235726) (lf 139654083887216) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9298240007368016167084) (lf 103364831592462) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033271307) (lf 9663963152) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446929) (lf 9371720695450234617886) (lf 62126769446929) (lf 62126769446929)) (node (lf 1777863) (lf 9150666030031676768320) (lf 1777863) (lf 1777863)) (node (lf 66528306045013) (lf 107764757299268) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 97316511015053) (lf 12885450816) (lf 97316511015053) (lf 97316511015053)) (node (lf 105016045559963) (lf 900822191330246696) (lf 105016045559963) (lf 105016045559963)) (node (lf 1040479) (lf 12617777235) (lf 1040479) (lf 1040479)) (node (lf 1711436586065690716) (lf 8707655929791062081578) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1288081174635470874) (lf 123158389325900) (lf 1288081174635470874) (lf 1288081174635470874)) (node (lf 614467) (lf 1080958476085723180) (lf 614467) (lf 614467)) (node (lf 6912794663) (lf 855787292420718600) (lf 6912794663) (lf 6912794663)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3228003) (lf 9463472261) (lf 9463472261)) (node (lf 10994736873683535806474) (lf 7600923328666862616592) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434513) (lf 1135017069743407162) (lf 62127843434513) (lf 62127843434513)) (node (lf 140203907735759) (lf 114358739402766) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 5167489035) (lf 10603749406) (lf 5167489035) (lf 5167489035)) (node (lf 132504104607889) (lf 8855274911780210950174) (lf 132504104607889) (lf 132504104607889)) (node (lf 794713) (lf 1144030867007455316) (lf 794713) (lf 794713)) (node (lf 139104664461525) (lf 16375873652) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 114910844559497) (lf 16107724912) (lf 114910844559497) (lf 114910844559497)) (node (lf 16980091067) (lf 954873083440300072) (lf 16980091067) (lf 16980091067)) (node (lf 1013431976714698912) (lf 1044957720908464176) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 140204578889919) (lf 936852088397889584) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 123708011454609) (lf 1135023667417153620) (lf 123708011454609) (lf 123708011454609)) (node (lf 1026937276495052932) (lf 9298276000423524368428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 136905372803303) (lf 720657313635139596) (lf 136905372803303) (lf 136905372803303)) (lf 3178801))) (node (node (node (lf 4765048839) (lf 3375473) (lf 4765048839) (lf 4765048839)) (node (lf 26941055082509) (lf 1134986279256686608) (lf 26941055082509) (lf 26941055082509)) (node (lf 132506252353681) (lf 9150593969139103825978) (lf 132506252353681) (lf 132506252353681)) (node (lf 62129722695761) (lf 1044938477575929876) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 43432789811215) (lf 11275624488) (lf 43432789811215) (lf 43432789811215)) (node (lf 1466517) (lf 1135017067864358942) (lf 1466517) (lf 1466517)) (node (lf 1007691) (lf 1135043453861691468) (lf 1007691) (lf 1007691)) (node (lf 2039929) (lf 96768029491236) (lf 2039929) (lf 2039929))) (node (node (lf 14295408773) (lf 1080966172666970147) (lf 14295408773) (lf 14295408773)) (node (lf 69823216705567) (lf 9298239969427482083368) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925283) (lf 76974940848136) (lf 1925283) (lf 1925283)) (node (lf 3547567) (lf 12752224318) (lf 3547567) (lf 3547567))) (node (node (lf 88255274378863047984037892) (lf 6198817656675055681552) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107668971721) (lf 123158187999296) (lf 128107668971721) (lf 128107668971721)) (node (lf 9150666052579047833768) (lf 846767998806310924) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3375425))) (node (node (node (lf 9740061023700435124228) (lf 3391869) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 130304812884109) (lf 900812295054360606) (lf 130304812884109) (lf 130304812884109)) (node (lf 102762974726248130400632900) (lf 927847081589702720) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 132507057660081) (lf 792724804620124198) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 9346855575561) (lf 109962706837548) (lf 9346855575561) (lf 9346855575561)) (node (lf 1098981675118133396) (lf 9372026940224896368670) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 6510321749) (lf 9298240000213807661152) (lf 6510321749) (lf 6510321749)) (node (lf 8523833451) (lf 846770199574429734) (lf 8523833451) (lf 8523833451))) (node (node (lf 10671579283) (lf 954870336271843392) (lf 10671579283) (lf 10671579283)) (node (lf 175926223028272) (lf 900822191598682156) (lf 175926223028272) (lf 175926223028272)) (node (lf 16443580645) (lf 6125057697579801018376) (lf 16443580645) (lf 16443580645)) (node (lf 3375385) (lf 130854635290686) (lf 3375385) (lf 3375385))) (node (node (lf 26940786663461) (lf 8855193839290336739344) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535388921925) (lf 16912449612) (lf 44535388921925) (lf 44535388921925)) (node (lf 1941613) (lf 1062952875548573708) (lf 1941613) (lf 1941613)) (lf 3440973))))) (node (node (node (node (node (lf 90119) (lf 3457359) (lf 90119) (lf 90119)) (node (lf 57727112241161) (lf 900814493138124816) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388872717) (lf 123159530176596) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129722466349) (lf 107761535320076) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 110512261111941) (lf 3539325) (lf 110512261111941) (lf 110512261111941)) (node (lf 8707709974640019669132) (lf 9297915704756752678942) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9003002018649834406036) (lf 1135012667535753280) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1085498367650955440) (lf 792727003643379754) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 44533509398543) (lf 107213927055404) (lf 44533509398543) (lf 44533509398543)) (node (lf 1581225) (lf 105564391079976) (lf 1581225) (lf 1581225)) (node (lf 8389369941) (lf 9372063014101892137072) (lf 8389369941) (lf 8389369941)) (node (lf 16980598971) (lf 846774597621006374) (lf 16980598971) (lf 16980598971))) (node (node (lf 837756402512576650) (lf 1116999922857476160) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 12953575601) (lf 9150422824656682041388) (lf 12953575601) (lf 12953575601)) (node (lf 15906676901) (lf 90169080578056) (lf 15906676901) (lf 15906676901)) (node (lf 3522841) (lf 9003074071839315427408) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121808009) (lf 139647641436176) (lf 97318121808009) (lf 97318121808009)) (node (lf 8781650092566125297862) (lf 864793388137316410) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 846767998940528654) (lf 1957999) (lf 1957999))) (node (node (lf 10403029131) (lf 864780748316999696) (lf 10403029131) (lf 10403029131)) (node (lf 11216124835161333628944) (lf 116558836432926) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 1827015) (lf 113263120072780) (lf 1827015) (lf 1827015)) (node (lf 139104933028083) (lf 1540256) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 97317584773263) (lf 1597516) (lf 97317584773263) (lf 97317584773263)) (node (lf 138001528610987) (lf 8855274917277769089064) (lf 138001528610987) (lf 138001528610987)) (node (lf 1826975) (lf 1826976) (lf 1826975) (lf 1826975)) (node (lf 1139548161054703804) (lf 936852087995236394) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 105014166282391) (lf 138551552344140) (lf 105014166282391) (lf 105014166282391)) (node (lf 46734412128261) (lf 8265096202707324796972) (lf 46734412128261) (lf 46734412128261)) (node (lf 16577847527) (lf 104462731952136) (lf 16577847527) (lf 16577847527)) (lf 3309861))) (node (node (node (lf 11074117765) (lf 3211625) (lf 11074117765) (lf 11074117765)) (node (lf 1053944578930204834) (lf 9371810759746200797200) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 12396644407632502292496) (lf 1135009369000869946) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1080995317913796814) (lf 792721505279934484) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 5167751181) (lf 109962102816798) (lf 5167751181) (lf 5167751181)) (node (lf 1080969475564830864) (lf 7600923336363444011038) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 15101272265) (lf 1144050658216755320) (lf 15101272265) (lf 15101272265)) (node (lf 2023543) (lf 91270471270436) (lf 2023543) (lf 2023543))) (node (node (lf 7674638256168252850316) (lf 864793393975787578) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 16980091053) (lf 1080956277062467624) (lf 16980091053) (lf 16980091053)) (node (lf 106994141370981130044981282) (lf 1728700) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148553160883421374) (lf 104465416306736) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 123158188531856) (lf 1080987068958376032) (lf 123158188531856) (lf 123158188531856)) (node (lf 13490512007) (lf 12482871354) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388489) (lf 792721504743063564) (lf 132506789388489) (lf 132506789388489)) (lf 3195187))) (node (node (node (lf 10134610055) (lf 3277173) (lf 10134610055) (lf 10134610055)) (node (lf 103915728511147) (lf 9150593946049359642640) (lf 103915728511147) (lf 103915728511147)) (node (lf 1080987069898621072) (lf 9298276008120105762874) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 111225344864161882050265136) (lf 130851816718356) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 87420906365063) (lf 954870334661230632) (lf 87420906365063) (lf 87420906365063)) (node (lf 16443138213) (lf 7822347315643144585246) (lf 16443138213) (lf 16443138213)) (node (lf 1810643) (lf 9298113889528636407886) (lf 1810643) (lf 1810643)) (node (lf 1693419988264484952) (lf 936852087592583204) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 18790645768) (lf 1135014320964337722) (lf 18790645768) (lf 18790645768)) (node (lf 140200551866527) (lf 102266124582956) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315726437) (lf 6124985639985762959368) (lf 7315726437) (lf 7315726437)) (node (lf 3326217) (lf 1062963873886077008) (lf 3326217) (lf 3326217))) (node (node (lf 11611185285) (lf 900806796556615696) (lf 11611185285) (lf 11611185285)) (node (lf 7969930299079227113608) (lf 1638476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960523) (lf 8707628891700623392780) (lf 7449960523) (lf 7449960523)) (lf 3522881)))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 9150359758868735950864) (lf 57727649128457) (lf 57727649128457)) (node (lf 100344237589254090412032012) (lf 139652204838996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 132507057873069) (lf 127552744914956) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 7379454313395251101828) (lf 3441023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 26941055115281) (lf 900814494077648926) (lf 26941055115281) (lf 26941055115281)) (node (lf 729159) (lf 9150512907644345892928) (lf 729159) (lf 729159)) (node (lf 9224480056519836713138) (lf 103365905481776) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 44533509398537) (lf 1008913530458210348) (lf 44533509398537) (lf 44533509398537)) (node (lf 16644571304) (lf 116559507521576) (lf 16644571304) (lf 16644571304)) (node (lf 1024093) (lf 1004392885984198664) (lf 1024093) (lf 1024093)) (node (lf 16846315707) (lf 1044938478783889446) (lf 16846315707) (lf 16846315707))) (node (node (lf 1279072873453092876) (lf 13423370316) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 12953559201) (lf 954873083708735532) (lf 12953559201) (lf 12953559201)) (node (lf 9003074085041038983332) (lf 91268592222216) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3473693) (lf 134156257230956) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4630585349) (lf 3440993) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 8264979093723850162192) (lf 128104447385737) (lf 128104447385737)) (node (lf 8781650092016033906830) (lf 9150449853951027707962) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826438291535) (lf 96766553096206) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 13624270987) (lf 1008913528579162128) (lf 13624270987) (lf 13624270987)) (node (lf 132503030833321) (lf 138549069316126) (lf 132503030833321) (lf 132503030833321)) (node (lf 2023575) (lf 138551887888460) (lf 2023575) (lf 2023575)) (node (lf 16443662549) (lf 13959954512) (lf 16443662549) (lf 16443662549))) (node (node (lf 97316510998665) (lf 14228676692) (lf 97316510998665) (lf 97316510998665)) (node (lf 9224227824150619963546) (lf 900825489865179176) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457348696) (lf 1004407181514620964) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139544861982818492) (lf 12617859114) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 8191210140627843104918) (lf 1008922871206674499) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125908377215173) (lf 8855446056262632734764) (lf 125908377215173) (lf 125908377215173)) (node (lf 15503777959) (lf 127552476479496) (lf 15503777959) (lf 15503777959)) (lf 3227943))) (node (node (node (lf 13221798021) (lf 3178861) (lf 13221798021) (lf 13221798021)) (node (lf 1417261) (lf 1080973871396290576) (lf 1417261) (lf 1417261)) (node (lf 114912858284177) (lf 9371873833230728282170) (lf 114912858284177) (lf 114912858284177)) (node (lf 1974385) (lf 1098966279941685268) (lf 1974385) (lf 1974385))) (node (node (lf 774698310208405636) (lf 954870333990141982) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 7718002739) (lf 9150449838557864919070) (lf 7718002739) (lf 7718002739)) (node (lf 761931) (lf 1080987063388209228) (lf 761931) (lf 761931)) (node (lf 1040503) (lf 8707628904894762926116) (lf 1040503) (lf 1040503))) (node (node (lf 3422773267) (lf 102259682205754) (lf 3422773267) (lf 3422773267)) (node (lf 35738356244511) (lf 8855364989270316662824) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876163) (lf 13154017348) (lf 1876163) (lf 1876163)) (node (lf 3227907) (lf 127555160834096) (lf 3227907) (lf 3227907))) (node (node (lf 417827) (lf 1135030264486920288) (lf 417827) (lf 417827)) (node (lf 114912455614661) (lf 136351925076026) (lf 114912455614661) (lf 114912455614661)) (node (lf 136905372803241) (lf 10738565132) (lf 136905372803241) (lf 136905372803241)) (lf 3359031))) (node (node (node (lf 13356032135) (lf 3424633) (lf 13356032135) (lf 13356032135)) (node (lf 130303739125925) (lf 9298239956233342550032) (lf 130303739125925) (lf 130303739125925)) (node (lf 1745107) (lf 927851487286640704) (lf 1745107) (lf 1745107)) (node (lf 132507192107217) (lf 103365100175396) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 711647915559436422) (lf 1008913530189774888) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 1351829) (lf 9298113863140357341214) (lf 1351829) (lf 1351829)) (node (lf 1728715) (lf 9298167936022699835476) (lf 1728715) (lf 1728715)) (node (lf 16712016089) (lf 1098981674178215972) (lf 16712016089) (lf 16712016089))) (node (node (lf 18791202824) (lf 109964250579008) (lf 18791202824) (lf 18791202824)) (node (lf 1144019871287689374) (lf 113261241024556) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7852630117) (lf 81372987424776) (lf 7852630117) (lf 7852630117)) (node (lf 3162383) (lf 1071984267280367720) (lf 3162383) (lf 3162383))) (node (node (lf 10847144904496058220550) (lf 9297870661063897497616) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8560262142083443753096) (lf 16913072252) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726091) (lf 8707655913298387664908) (lf 15906726091) (lf 15906726091)) (lf 3260741)))) (node (node (node (node (lf 1204359) (lf 3539285) (lf 1204359) (lf 1204359)) (node (lf 128104447402149) (lf 105562780467216) (lf 128104447402149) (lf 128104447402149)) (node (lf 1695823) (lf 139653010145376) (lf 1695823) (lf 1695823)) (node (lf 139104396091565) (lf 134149814779916) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1138699) (lf 1597475) (lf 1138699) (lf 1138699)) (node (lf 35737416572945) (lf 8855211861385427648542) (lf 35737416572945) (lf 35737416572945)) (node (lf 12618104422856315781190) (lf 9298113881832055013440) (lf 12618104422856315781190) (lf 12618104422856315781190)) (node (lf 68727329415253) (lf 11812470832) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10035389090457605734408) (lf 13087752250) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 11585104751532957843482) (lf 138549740404776) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 138553499295956) (lf 1044957718224109576) (lf 138553499295956) (lf 138553499295956)) (node (lf 14020088513050675347548) (lf 127554489745446) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 156136825323532) (lf 138551888470140) (lf 156136825323532) (lf 156136825323532)) (node (lf 1597507) (lf 1144024268058640428) (lf 1597507) (lf 1597507)) (node (lf 7047274535) (lf 8560081958509419560968) (lf 7047274535) (lf 7047274535)) (lf 3408159))) (node (node (node (lf 2483200005) (lf 3539297) (lf 2483200005) (lf 2483200005)) (node (lf 15637749897) (lf 9371783738148436525072) (lf 15637749897) (lf 15637749897)) (node (lf 44535523155985) (lf 954873084648259642) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507192090831) (lf 1062952875682791438) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1155085) (lf 1144021517400522768) (lf 1155085) (lf 1155085)) (node (lf 106114751733905) (lf 837756397210255390) (lf 106114751733905) (lf 106114751733905)) (node (lf 8120901717) (lf 1135020369217814606) (lf 8120901717) (lf 8120901717)) (node (lf 136905641205973) (lf 1071986464424575084) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 114910844559501) (lf 15033983072) (lf 114910844559501) (lf 114910844559501)) (node (lf 106115557187757) (lf 9298023796645367906344) (lf 106115557187757) (lf 106115557187757)) (node (lf 1013431976714764496) (lf 1044957720237375526) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884496544365527102) (lf 8707664940288851722288) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 106113677910161) (lf 1080980471888609364) (lf 106113677910161) (lf 106113677910161)) (node (lf 954873085387358340) (lf 9150666019036560490540) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 66528037642281) (lf 846754804666581004) (lf 66528037642281) (lf 66528037642281)) (lf 3195179))) (node (node (node (lf 2617319431) (lf 3162479) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 1008885487811264528) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353737) (lf 9298113878533520130106) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856913489) (lf 846773496901402644) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 94567463469188) (lf 1134996726899245086) (lf 94567463469188) (lf 94567463469188)) (node (lf 1089973376418857106) (lf 1008916278297755678) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 680011) (lf 1117024657037197388) (lf 680011) (lf 680011)) (node (lf 17114783987) (lf 7674638258362913259556) (lf 17114783987) (lf 17114783987))) (node (node (lf 172037) (lf 954870335869190202) (lf 172037) (lf 172037)) (node (lf 69823350956063) (lf 9150593959243499175976) (lf 69823350956063) (lf 69823350956063)) (node (lf 1892547) (lf 6493884492663606050824) (lf 1892547) (lf 1892547)) (node (lf 3293443) (lf 882809993186279486) (lf 3293443) (lf 3293443))) (node (node (lf 1466531) (lf 1144046259834699888) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 12885524544) (lf 114912455598217) (lf 114912455598217)) (node (lf 9150666052579048063144) (lf 846766899294666764) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3391803))) (node (node (node (lf 2751537159) (lf 3187075) (lf 2751537159) (lf 2751537159)) (node (lf 103915728511117) (lf 9372080975723843518480) (lf 103915728511117) (lf 103915728511117)) (node (lf 1744981) (lf 1117002671636545600) (lf 1744981) (lf 1744981)) (node (lf 132507191877809) (lf 1062939682751217700) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 927828394321764486) (lf 13087637548) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 16443220133) (lf 9371954882630858309662) (lf 16443220133) (lf 16443220133)) (node (lf 2056347) (lf 9372026969911710318676) (lf 2056347) (lf 2056347)) (node (lf 8389615723) (lf 127554355527716) (lf 8389615723) (lf 8389615723))) (node (node (lf 221195) (lf 954868679756480547) (lf 221195) (lf 221195)) (node (lf 175926223028272) (lf 136350985551916) (lf 175926223028272) (lf 175926223028272)) (node (lf 7852564517) (lf 855771899257929736) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 15839232108) (lf 3375377) (lf 3375377))) (node (node (lf 1035920284480454790) (lf 7084306408210998558736) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15772278987) (lf 15033172044) (lf 15772278987) (lf 15772278987)) (node (lf 16040943787) (lf 882808890453426188) (lf 16040943787) (lf 16040943787)) (lf 3342663)))) (node (node (node (node (lf 1335435) (lf 3539287) (lf 1335435) (lf 1335435)) (node (lf 11342766217) (lf 123154966773776) (lf 11342766217) (lf 11342766217)) (node (lf 100949364644900102929465358) (lf 138555109113976) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1080994218402152620) (lf 1071944681774759950) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 2885804043) (lf 10939924496) (lf 2885804043) (lf 2885804043)) (node (lf 11215908654132547092496) (lf 102265185058846) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 2023641) (lf 9298239982621621616704) (lf 2023641) (lf 2023641)) (node (lf 68727329300565) (lf 114361827065936) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114908697059469) (lf 13087801408) (lf 114908697059469) (lf 114908697059469)) (node (lf 103916399583387) (lf 837761894768394280) (lf 103916399583387) (lf 103916399583387)) (node (lf 778271) (lf 104464342736958) (lf 778271) (lf 778271)) (node (lf 1711436585663037532) (lf 96768432144426) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10551960982613777399822) (lf 131954482479180) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 1116987273641558060) (lf 1614019) (lf 1614019)) (node (lf 16040927463) (lf 936852085713534984) (lf 16040927463) (lf 16040927463)) (lf 3522847))) (node (node (node (lf 10000343173) (lf 3260771) (lf 10000343173) (lf 10000343173)) (node (lf 10994736881380117200906) (lf 8265006115321614434320) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192781) (lf 1144024268998164538) (lf 62128917192781) (lf 62128917192781)) (node (lf 140203773485263) (lf 130851414065166) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1140957189) (lf 13087522846) (lf 1140957189) (lf 1140957189)) (node (lf 864788446778294416) (lf 9150422816960100646942) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 991321) (lf 1080987069293920352) (lf 991321) (lf 991321)) (node (lf 16980549861) (lf 6494001601647080685604) (lf 16980549861) (lf 16980549861))) (node (node (lf 114910844690577) (lf 16644595832) (lf 114910844690577) (lf 114910844690577)) (node (lf 139100906021037) (lf 1008916278968844328) (lf 139100906021037) (lf 139100906021037)) (node (lf 1013431976446263456) (lf 1004407182454145074) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 140204578824383) (lf 1044938479454978096) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 105563922088080) (lf 1144030862041055267) (lf 105563922088080) (lf 105563922088080)) (node (lf 6912794631) (lf 9372062976718496792620) (lf 6912794631) (lf 6912794631)) (node (lf 132506789404873) (lf 846758103201513484) (lf 132506789404873) (lf 132506789404873)) (lf 3211569))) (node (node (node (lf 9597689991) (lf 3457393) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416805) (lf 1143993478645645328) (lf 59926672416805) (lf 59926672416805)) (node (lf 1080987069898670280) (lf 9371954898024021098554) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695729) (lf 1062952876085444628) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9961376916589078724614) (lf 13087604776) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 2007219) (lf 1144024267119116318) (lf 2007219) (lf 2007219)) (node (lf 614427) (lf 1144050653250650188) (lf 614427) (lf 614427)) (node (lf 13872496543863466164312) (lf 846774597486788644) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 116558232961156) (lf 1080966176089964602) (lf 116558232961156) (lf 116558232961156)) (node (lf 8523341855) (lf 9372026945722454507560) (lf 8523341855) (lf 8523341855)) (node (lf 1990851) (lf 720654014831771656) (lf 1990851) (lf 1990851)) (node (lf 3178761) (lf 1044942878306795588) (lf 3178761) (lf 3178761))) (node (node (lf 10773348921001831055364) (lf 6346391609265000529936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 119311039013001) (lf 131954281152576) (lf 119311039013001) (lf 119311039013001)) (node (lf 9150666052578913616040) (lf 91268860657676) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3408193))) (node (node (node (lf 92918464454791) (lf 3416479) (lf 92918464454791) (lf 92918464454791)) (node (lf 6936768500368374268044) (lf 7822176178857304195102) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 102762089264516544363790356) (lf 954868679756578880) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 132506789224625) (lf 103365234393126) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 26939175854093) (lf 109964250415148) (lf 26939175854093) (lf 26939175854093)) (node (lf 4228276263) (lf 9298275992726942973982) (lf 4228276263) (lf 4228276263)) (node (lf 6510321741) (lf 9372026976508780085344) (lf 6510321741) (lf 6510321741)) (node (lf 8523833403) (lf 846773498109362214) (lf 8523833403) (lf 8523833403))) (node (node (lf 10671579275) (lf 1008913531800387648) (lf 10671579275) (lf 10671579275)) (node (lf 21475369008) (lf 837764093791649836) (lf 21475369008) (lf 21475369008)) (node (lf 15638241477) (lf 6493992579054663139336) (lf 15638241477) (lf 15638241477)) (node (lf 3408153) (lf 8707800059272789360708) (lf 3408153) (lf 3408153))) (node (node (lf 22542605918217) (lf 9150341744470226436112) (lf 22542605918217) (lf 22542605918217)) (node (lf 44535388921869) (lf 17046683724) (lf 44535388921869) (lf 44535388921869)) (node (lf 68726792478797) (lf 1071960074803331084) (lf 68726792478797) (lf 68726792478797)) (lf 3457357))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3539279) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 774698305845559312) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928820162573) (lf 131955623329876) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792233005) (lf 8707800028486463782924) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 110512261177481) (lf 3359103) (lf 110512261177481) (lf 110512261177481)) (node (lf 8707709976289488437388) (lf 9371702681051725103134) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9002984002601856041108) (lf 1144019866924712000) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1085497268139327664) (lf 103365502828586) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 26939175837705) (lf 954857689941966892) (lf 26939175837705) (lf 26939175837705)) (node (lf 2040001) (lf 13423149096) (lf 2040001) (lf 2040001)) (node (lf 761941) (lf 9372081028500401651824) (lf 761941) (lf 761941)) (node (lf 17114816755) (lf 8560090982201348735014) (lf 17114816755) (lf 17114816755))) (node (node (lf 1812111373) (lf 1135012670153392192) (lf 1812111373) (lf 1812111373)) (node (lf 12953575585) (lf 9371783753541599313964) (lf 12953575585) (lf 12953575585)) (node (lf 16443547845) (lf 6494001586253917896712) (lf 16443547845) (lf 16443547845)) (node (lf 3375389) (lf 129756331606096) (lf 3375389) (lf 3375389)))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 128104984289445) (lf 7084387473004291375120) (lf 128104984289445) (lf 128104984289445)) (node (lf 8191291231262545068174) (lf 7600923351756606799930) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574827) (lf 846770197963816974) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11476770955) (lf 878307490117713936) (lf 11476770955) (lf 11476770955)) (node (lf 91882494649641645356941328) (lf 123155906297886) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 2023647) (lf 123158724870220) (lf 2023647) (lf 2023647)) (node (lf 16712114419) (lf 12751994942) (lf 16712114419) (lf 16712114419))) (node (node (lf 114909770817679) (lf 13826023502) (lf 114909770817679) (lf 114909770817679)) (node (lf 7010609527555859234970) (lf 9150422822457658785832) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1843297) (lf 1004393987374891044) (lf 1843297) (lf 1843297)) (node (lf 1139548161054572732) (lf 1044938479052324906) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 105014166282383) (lf 139648916504652) (lf 105014166282383) (lf 105014166282383)) (node (lf 11953868503918561476612) (lf 8855392013067104190508) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911047) (lf 107761266884616) (lf 16040911047) (lf 16040911047)) (lf 3326245))) (node (node (node (lf 13221601413) (lf 3228009) (lf 13221601413) (lf 13221601413)) (node (lf 1053936882281627786) (lf 109960827076624) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12396716465226540220432) (lf 1144016568389828666) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1144046262788374734) (lf 103364831641620) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 81000834017446539126980612) (lf 109964250300446) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8855301943827363070096) (lf 7822284265248361283614) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 16711950553) (lf 1144052857240010876) (lf 16711950553) (lf 16711950553)) (node (lf 8523817079) (lf 6494019616045590200356) (lf 8523817079) (lf 8523817079))) (node (node (lf 7674638256168252850312) (lf 878307492936286266) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1135012671898730668) (lf 1116985074618302504) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892581) (lf 1540191) (lf 1892581) (lf 1892581)) (node (lf 9408965512754617893054) (lf 107763951239216) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 303139) (lf 1117015865977405536) (lf 303139) (lf 303139)) (node (lf 15503843527) (lf 116560715481146) (lf 15503843527) (lf 15503843527)) (node (lf 132506789388457) (lf 103364831576076) (lf 132506789388457) (lf 132506789388457)) (lf 3227955))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 97318390292621) (lf 9298167898639304491024) (lf 97318390292621) (lf 97318390292621)) (node (lf 696403) (lf 9372062984415078187066) (lf 696403) (lf 696403)) (node (lf 13577312605488510795824) (lf 134150351650836) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 113810124972175) (lf 1008898681950502947) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548453) (lf 8265096195010743402526) (lf 1548453) (lf 1548453)) (node (lf 1810635) (lf 9298276019115222040654) (lf 1810635) (lf 1810635)) (node (lf 1693419988130267224) (lf 1044938478649671716) (lf 1693419988130267224) (lf 1693419988130267224))) (node (node (lf 153937533632520) (lf 1144016570873266234) (lf 153937533632520) (lf 153937533632520)) (node (lf 105565935583390) (lf 105564659515436) (lf 105565935583390) (lf 105565935583390)) (node (lf 7852597349) (lf 6493920521460625080328) (lf 7852597349) (lf 7852597349)) (node (lf 3178765) (lf 1071971073140834384) (lf 3178765) (lf 3178765))) (node (node (lf 15369347237) (lf 711647911062257680) (lf 15369347237) (lf 15369347237)) (node (lf 8560226109437932765320) (lf 14228717652) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449960491) (lf 846773496364531724) (lf 7449960491) (lf 7449960491)) (lf 3547567)))) (node (node (node (node (lf 1335429) (lf 3424597) (lf 1335429) (lf 1335429)) (node (lf 97318121824421) (lf 9297933711458680799248) (lf 97318121824421) (lf 97318121824421)) (node (lf 100344827885064449117683724) (lf 131956428636256) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 139104127639725) (lf 8781713105571002810380) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 900812293645844612) (lf 3473791) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 35737416605713) (lf 774706002426953758) (lf 35737416605713) (lf 35737416605713)) (node (lf 974937) (lf 9371873836529263165504) (lf 974937) (lf 974937)) (node (lf 2007157) (lf 1044931881311469616) (lf 2007157) (lf 2007157))) (node (node (lf 10035389073414974177288) (lf 1144021519279570988) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1531963) (lf 123156577386536) (lf 1531963) (lf 1531963)) (node (lf 15101305045) (lf 950356287525617672) (lf 15101305045) (lf 15101305045)) (node (lf 16846250171) (lf 1062952877293404198) (lf 16846250171) (lf 16846250171))) (node (node (lf 156136825372692) (lf 113263121031246) (lf 156136825372692) (lf 156136825372692)) (node (lf 106115557105825) (lf 1008916279237279788) (lf 106115557105825) (lf 106115557105825)) (node (lf 1892455) (lf 846770197561163784) (lf 1892455) (lf 1892455)) (node (lf 3490077) (lf 134156391448686) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1409392645) (lf 3473761) (lf 1409392645) (lf 1409392645)) (node (lf 11879653513) (lf 8855274904083629555728) (lf 11879653513) (lf 11879653513)) (node (lf 1712209) (lf 9298023806540972556346) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541573222) (lf 855787292823371790) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 11476885643) (lf 1080971122617221136) (lf 11476885643) (lf 11476885643)) (node (lf 106114751766673) (lf 139648580960286) (lf 106114751766673) (lf 106114751766673)) (node (lf 9076798002143725928598) (lf 139651399532620) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104933028069) (lf 1062977066146562152) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114908697043081) (lf 15033172003) (lf 114908697043081) (lf 114908697043081)) (node (lf 9224218816401005428890) (lf 864783492532666408) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457315920) (lf 1044951123033391140) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 2089087) (lf 107763548586026) (lf 2089087) (lf 2089087))) (node (node (lf 8191210140627843104910) (lf 1008922877850550356) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111478853765) (lf 9150593961442522431532) (lf 117111478853765) (lf 117111478853765)) (node (lf 1908841) (lf 134149546344456) (lf 1908841) (lf 1908841)) (lf 3309863))) (node (node (node (lf 7231862348606289805445) (lf 3195245) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26941055131685) (lf 1117002668415320080) (lf 26941055131685) (lf 26941055131685)) (node (lf 132506252353743) (lf 8265096210403906191418) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129856946281) (lf 10738630676) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 79174300680324) (lf 1008895937332641822) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920815357025861650) (lf 9298023791147809767454) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1007709) (lf 1117015860944044108) (lf 1007709) (lf 1007709)) (node (lf 16712130803) (lf 6567833613938326896676) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 107214866579514) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 69823350956091) (lf 8265096200508301541416) (lf 69823350956091) (lf 69823350956091)) (node (lf 1876131) (lf 15972810835) (lf 1876131) (lf 1876131)) (node (lf 3252619) (lf 134152230699056) (lf 3252619) (lf 3252619))) (node (node (lf 1351843) (lf 1144037463741677664) (lf 1351843) (lf 1351843)) (node (lf 128106595147973) (lf 138550948364346) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789159081) (lf 6272631652368769122316) (lf 132506789159081) (lf 132506789159081)) (lf 3408183))) (node (node (node (lf 7305658333200028598407) (lf 3449251) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 130303739125901) (lf 9372026932528314974224) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728707) (lf 954873085050912832) (lf 1728707) (lf 1728707)) (node (lf 132507192107185) (lf 882795697656070180) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 7600770206283894702214) (lf 1080956277062393896) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 2007205) (lf 9371900839435329765406) (lf 2007205) (lf 2007205)) (node (lf 2056403) (lf 9371954912317672259668) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 12617809956) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1269787) (lf 105558217064483) (lf 1269787) (lf 1269787)) (node (lf 139650863194270) (lf 116559775957036) (lf 139650863194270) (lf 139650863194270)) (node (lf 7315693637) (lf 738678308946083848) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 15570796648) (lf 3244303) (lf 3244303))) (node (node (lf 92370185240710) (lf 9371657637358869921808) (lf 92370185240710) (lf 92370185240710)) (node (lf 5302231115) (lf 17047289982) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 96766418878476) (lf 15906726059) (lf 15906726059)) (lf 3293509)))) (node (node (node (node (lf 1335431) (lf 3359063) (lf 1335431) (lf 1335431)) (node (lf 11879653543) (lf 13422952464) (lf 11879653543) (lf 11879653543)) (node (lf 61028331806735) (lf 136355548954736) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590573) (lf 81373390077966) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1006739467) (lf 774708755769425936) (lf 1006739467) (lf 1006739467)) (node (lf 62126769446953) (lf 9150359766565317345310) (lf 62126769446953) (lf 62126769446953)) (node (lf 1777875) (lf 9371900858127027437632) (lf 1777875) (lf 1777875)) (node (lf 68727597867109) (lf 11946688562) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 79724190736521) (lf 12885426211) (lf 79724190736521) (lf 79724190736521)) (node (lf 11585104749883086422042) (lf 139649252048936) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 794719) (lf 116011094343692) (lf 794719) (lf 794719)) (node (lf 1711436586065756268) (lf 6567833617236861780010) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 1302559) (lf 139651400097918) (lf 1302559) (lf 1302559)) (node (lf 565315) (lf 927836086473424940) (lf 565315) (lf 565315)) (node (lf 7449927751) (lf 96766150443016) (lf 7449927751) (lf 7449927751)) (lf 3440927))) (node (node (node (lf 4630683653) (lf 3162467) (lf 4630683653) (lf 4630683653)) (node (lf 8560081976655523119240) (lf 900825488254566416) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 62128917192783) (lf 1080973874214862906) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735783) (lf 12617629710) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1140957195) (lf 756694358199435294) (lf 1140957195) (lf 1140957195)) (node (lf 132504104607913) (lf 7822257243650597011486) (lf 132504104607913) (lf 132504104607913)) (node (lf 729173) (lf 1008922878186094676) (lf 729173) (lf 729173)) (node (lf 16712114405) (lf 15839002732) (lf 16712114405) (lf 16712114405))) (node (node (lf 97317584773257) (lf 16107044899) (lf 97317584773257) (lf 97317584773257)) (node (lf 139101174472891) (lf 109962437689384) (lf 139101174472891) (lf 139101174472891)) (node (lf 8302034753247350751392) (lf 103365904850992) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14093884494345342271550) (lf 855787295105073200) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 123705863954577) (lf 1117009268907638868) (lf 123705863954577) (lf 123705863954577)) (node (lf 1026930679425286276) (lf 9298239971626505338924) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 108807751488355205487820840) (lf 7674485122781442850828) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3244331))) (node (node (node (lf 4764803079) (lf 3285391) (lf 4764803079) (lf 4764803079)) (node (lf 59926403964965) (lf 1080943082922934288) (lf 59926403964965) (lf 59926403964965)) (node (lf 123709085524113) (lf 9371900854828492554298) (lf 123709085524113) (lf 123709085524113)) (node (lf 62129856913457) (lf 96766955749396) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 94567664820356) (lf 1135014319085289502) (lf 94567664820356) (lf 94567664820356)) (node (lf 1548467) (lf 1080973872335814686) (lf 1548467) (lf 1548467)) (node (lf 1007699) (lf 1135039055815114828) (lf 1007699) (lf 1007699)) (node (lf 17114783975) (lf 8560081973902582349860) (lf 17114783975) (lf 17114783975))) (node (node (lf 696341) (lf 1008908582051905594) (lf 696341) (lf 696341)) (node (lf 4228341791) (lf 9298167911833444024360) (lf 4228341791) (lf 4228341791)) (node (lf 1990891) (lf 846753704886501384) (lf 1990891) (lf 1990891)) (node (lf 3326211) (lf 1044939579771912254) (lf 3326211) (lf 3326211))) (node (node (lf 1351717) (lf 1135043458626453624) (lf 1351717) (lf 1351717)) (node (lf 128107668906181) (lf 113262583201856) (lf 128107668906181) (lf 128107668906181)) (node (lf 8855486620552901755048) (lf 7231862344203410636812) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3506491))) (node (node (node (lf 1140924421) (lf 3219847) (lf 1140924421) (lf 1140924421)) (node (lf 130304007577741) (lf 92369580261406) (lf 130304007577741) (lf 130304007577741)) (node (lf 64327403610133) (lf 1135017070146060352) (lf 64327403610133) (lf 64327403610133)) (node (lf 132507057856721) (lf 1098968479770247204) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 927828394254614662) (lf 837764099630121004) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 16443220117) (lf 9150666011339979096094) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956932425629850) (lf 9298276022413756923988) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615675) (lf 129753378816036) (lf 8389615675) (lf 8389615675))) (node (node (lf 483355) (lf 954868685058244672) (lf 483355) (lf 483355)) (node (lf 21475369022) (lf 138550008840236) (lf 21475369022) (lf 21475369022)) (node (lf 6778560549) (lf 1044923083607834632) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 15973449838) (lf 3457297) (lf 3457297))) (node (node (lf 126455045701766) (lf 900812294114836496) (lf 126455045701766) (lf 126455045701766)) (node (lf 13893197963) (lf 16107044940) (lf 13893197963) (lf 13893197963)) (node (lf 16846250155) (lf 936852085981970444) (lf 16846250155) (lf 16846250155)) (lf 3375437)))) (node (node (node (node (lf 1597579) (lf 3359067) (lf 1597579) (lf 1597579)) (node (lf 15637749927) (lf 131951059927056) (lf 15637749927) (lf 15637749927)) (node (lf 100949364644900102929432590) (lf 139654620758136) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1135039063399415980) (lf 10738581518) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 2885902347) (lf 9664225296) (lf 2885902347) (lf 2885902347)) (node (lf 11216124835161333661736) (lf 105563719991326) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777815) (lf 9298276011418640646208) (lf 1777815) (lf 1777815)) (node (lf 13724936103172250681444) (lf 127555966599272) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88520417992841) (lf 1638435) (lf 88520417992841) (lf 88520417992841)) (node (lf 138001394393259) (lf 7600896320263237877800) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 1310803) (lf 1843423) (lf 1843423)) (node (lf 139105067245805) (lf 846774597889441834) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1288081174635470862) (lf 136350381572172) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630403) (lf 1135001672419475500) (lf 1630403) (lf 1630403)) (node (lf 16577798375) (lf 1044938476770623496) (lf 16577798375) (lf 16577798375)) (lf 3178789))) (node (node (node (lf 11074084997) (lf 3309923) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 8855301925681393827856) (lf 102815948431499) (lf 102815948431499)) (node (lf 53331750395921) (lf 1008908577555447866) (lf 53331750395921) (lf 53331750395921)) (node (lf 140203773452495) (lf 134149948997646) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3020038157) (lf 878304192522305566) (lf 3020038157) (lf 3020038157)) (node (lf 1080969475564863656) (lf 9371783745845017919518) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 15101272277) (lf 1117015866312949856) (lf 15101272277) (lf 15101272277)) (node (lf 16980549845) (lf 846768000416923684) (lf 16980549845) (lf 16980549845))) (node (node (lf 6493974569610265067656) (lf 16912769148) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 12953559213) (lf 1080973873006903336) (lf 12953559213) (lf 12953559213)) (node (lf 843877) (lf 116011228954686) (lf 843877) (lf 843877)) (node (lf 1148555360443678942) (lf 1062952877964492848) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 123156108132496) (lf 1144030862041055299) (lf 123156108132496) (lf 123156108132496)) (node (lf 12027736546106338197510) (lf 9372080991117006307372) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132506789404841) (lf 81373255860236) (lf 132506789404841) (lf 132506789404841)) (lf 3244337))) (node (node (node (lf 10134560903) (lf 3482023) (lf 10134560903) (lf 10134560903)) (node (lf 59926672416781) (lf 9150512881256066826256) (lf 59926672416781) (lf 59926672416781)) (node (lf 1008921229322158224) (lf 9150666026733141884986) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 62129722499121) (lf 12617678868) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 9961593089371192508422) (lf 878304193193394216) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12685041829) (lf 1116979577060163614) (lf 12685041829) (lf 12685041829)) (node (lf 1007643) (lf 1144052852273938508) (lf 1007643) (lf 1007643)) (node (lf 1693419988264583272) (lf 8707664933691781955620) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 10671546515) (lf 1080966172667043898) (lf 10671546515) (lf 10671546515)) (node (lf 106115691405471) (lf 9298275998224501112872) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990819) (lf 6493893499862860808200) (lf 1990819) (lf 1990819)) (node (lf 3211529) (lf 1062957276816310340) (lf 3211529) (lf 3211529))) (node (node (lf 10773348923200854310916) (lf 86871082516496) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035209) (lf 136352327729216) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 6494019602851450667020) (lf 7449976939) (lf 7449976939)) (lf 3440961))) (node (node (node (lf 110510650499207) (lf 3441021) (lf 110510650499207) (lf 110510650499207)) (node (lf 8707709976289488486564) (lf 8264898036627138740254) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 102762974726248130400632852) (lf 1008911876090331200) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919587536) (lf 936839992696242214) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 44531361898509) (lf 94563100622883) (lf 44531361898509) (lf 44531361898509)) (node (lf 170432221659186) (lf 9372062969021915398174) (lf 170432221659186) (lf 170432221659186)) (node (lf 8389402717) (lf 9298276029010826690656) (lf 8389402717) (lf 8389402717)) (node (lf 17114833147) (lf 7674638259462424887334) (lf 17114833147) (lf 17114833147))) (node (node (lf 12550660251) (lf 1080969471201902627) (lf 12550660251) (lf 12550660251)) (node (lf 12953575613) (lf 7822257251347178405932) (lf 12953575613) (lf 12953575613)) (node (lf 15638241445) (lf 846766899026231304) (lf 15638241445) (lf 15638241445)) (node (lf 3424537) (lf 114362363281476) (lf 3424537) (lf 3424537))) (node (node (lf 57727112241189) (lf 9371702673355143708688) (lf 57727112241189) (lf 57727112241189)) (node (lf 42336231399437) (lf 116562057658446) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930661) (lf 1098981672567603212) (lf 68727060930661) (lf 68727060930661)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p33217 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x441e23686bf21e9441625c85010a59440e28b86cb0dfa0d64880c733213a14b287fc45b0a7543f61a58376a1f714941b28fa0a1f3114c21550e1866e4382829c18f20a6221a87bc52521ed439e37990e70335129e25384ad21ef0d7c7d050f58a261212879c889110e425a849c501212540be236902ea14f429c849479d8fce1e723e8c86f0fa143c628084bb212643be0b490ed905a43ae437877e9f1b18047c650e98da61b3c2b050e79f5a4252872c6f321b9438e37e90dca1c31c1439350df8fb61f8c44488330f2620c40cd84d10a5943761a9908fa11e425a82dd05b110d436e3ed8374a187146c28090c2a1b318ec21250d78a460d8c0d684f50e8143561ab90d4a15742ac3c950d58976145c0bc90b70335434e2108644a1a31c243838560a19f006c06a509f88e21c1c3464ff988da3fe23cdc79b213e0de2866c5230e160d943a350cb81ce109a864c46d0909431e05a8190890311b424050c5906620c2820c5e90cd64102861c4bb2183428c29650bf82ee063a85ec18f2177419c3be50b982e2415c0cd50b79f6205a285ac16101270f1425740918122002404950b38a221c9a839c5c320e540762ce8579203942be06980c11c011abe35386b70ac11a9636885230d4a1abc37f90aea0f3055c2339078a1631bdc38c50af8e7e42b631986370ac142a628d90a8a157222441450a98a5a429e41488890f26066a852c4b72107119c8414f999f32428e1bb90a19062427e41987e2a13b20a484dc889110d426607d818ca12f146c36683530e65425628d86cd06ba1cca849c4bb0a594246399908f910e22243ed8376a0f7147c83d508d87820faa845c87d10f5422628e834d02f2066a407c86f101d421e28d86f320b21ccc842c87b10fa222a841c47f02d24206406887d0ef941fe38586d120fb148c1b08740a0f7131c832507988fe203c437878b031d41de2ce873ea0eb1c642968fbd9f7a21ea839c6d10a4616ec2b087090c661cfa838c0db022541be3478718a0db1a943578560a0d720cc3cd50699f7e063a833c87d0f1141962888538a0c720c44198870a0c30d447d2905f86ee41763c9905b91121f6a82cc6f30e31415e0c790558f26414e44487868c47147c31141db8072076a828c4bd02d9413e1fb8fb4a09b029c7f447a980f61ea443a875c8b5b16b42d584aea09717d432141f583a216b40fa504990e21e0e4198782a08f029c06650458af21752821c57b0ba941062bc861ca07f046c066503d8bde029c137824890a7214c3d0503b815e13da06bc5810e4d034e069800b01ad3fce2d485f51fe607da81cc5ef048940de2f39030a06b168c10d8ff09faf126c24e8fd6a06716743215031813a08ea817c50f090940b60558246a057144c39350299bae03523f7c8270fdd409e1c282c4a04b0f140125023872e11e41d550218f42214c14f501f898212ba80ec66b0bad07d603681f4908f219c423418183060604012501b80a200923b4c8770ed140663db874f1fc91d263a48006a02f03f414e501583020caa809c7a910ea1eec14e50118b0a186a807d00105491f0e26084848f0b21d43e1475b82da1cb63ad87848e4b1c94274872c87770e741dd500d80da12ba432c59d0bad215e2ce85d48fdb1fb442b8864a017214c427474b8bc6072c3a54ff180ce07ca429c8770f7921360f781f100261544125474b81321024304884d0e963fc23acc75910a5402643a87a88f5b2134304474f8e9e1eb2420c5450eb22102803c619200b17ac2f684f6a0070a7c800c7a910ea1eea7ffc7ab0f6b21dc3da4ffd800e1a847fe87489feb083c0e78fff03d2151c2a48ff49fff002400581f30aa2091a7fec87510c51f262f782468ea71d4c3e447678f661d9a7fdc39d009a162c1db4ff98986121a3d9c8750f653fde3d587c590ee1f127fac1f31fe7004c12347eb90ce1faa7f8c7b304753fbe0e7804d0b1607a27f6c8510f47219c3d14feb8bf202c4124483b8e9e20ec2a24fe98bea091a7f3c7b310ea2132311c50f097e14da30fc61f0a92188a7f2c1cb00b207b27f1c7751fc322243c940f58b061c8a079c0f3002603d2524cfe1148e29342198a489fc33f84654843519653f86220843b19493f7e02a859503d93f7605884f69fb7158431c861c9fb321b443787de9faf147c299873f09e210927eaca7b15b216d456b45dd8a3e131422b85368bb717742a385da9b07080c0fd8d829fa7147c26385389f6f14847db4fd1814e099c0664fcf87ae0f3c2574fcd8bea1912387c70f0e1a15821f6c17d00490f9e1f6849b07cd17c62f985f109ed3f2e4158fc990fa2032059c17d01653f1e0c68fc5901e3f0e437878a9f8314040c6852b1f7f1e247dec87d10553eee1f7840c9f73131428f84491f6a139c29a4bc397860d945f74fb7878210aa7dac3c10a3e11242134fb38e161d0a324c5f50495191e32485510c8d3ec63c988890ef53ebe3998fad8f3620cc4484fab82ee0c4a194c31d015e0922193c32909ea0c9a7d4c29b08823e9e06081109f4b14740b88f9c9f47183c30b85609f4305fc0d64f9f897a1b827cec35103353e6e32a86511ed53e6628b84b309f614b27cbc4fd087e10327cac517088612ec2974f9389fa145c21f8529897614a26ebc0a5015213da6c0c1c703b535666c08031005635626c0cdd7004e36027c8c043019d) (ReplayFast.packedGroup 6 0x241e17487268eff2e048e085110a6a0dcc3ef886f0efe2dea47dcbad17222e0a0cdc51d0335221e2838157217d20c6242847d16ce2c0437f883122ae0d2428b9155229920c644385171061221e5da91550f27145c8a5448588fa2d9c3e68b01090a1e4c26384c923862e3a3c9cb6716021f3423e8485172a241c4438bb917660a5c3c9834b06e51e4e8d587db0fbe222443787930efe3e9454d81b7142201e48dd88fb02c9221e28d86fd069e2eac28f85110a6a2e4414b837321221f6c3ef848f111221bc443877f0e6a18a4885816902a243d45c6844917452e46288851f0a6a2e448b88a0b06e601e43ef91bb10de2e9c3bf90f5177b05440b24b9188ae2e425d5cbad052e0dcc84887df091e21bc3bf9188972b241c2428b8317020a5c28f85110a6a0df43ef886f0efe47045bdc16500f2280c22b8b7a920f2d9428b91ad177220c614b9149212512162428831120e46dc26291bc920f2e042628b7a906312c48da8831098243045c24485920e2d948db8511090a2ef45dc82970b6a12f41be87df10de21b43bf86e70d1e442c0b48bab140b054486444858a221bf41a7911f176a0a5c1b990910fbe123c437877f221605a45d481510909241e4189107170923f638187010ac123ee0a88b949063145c25c9105106220cc3f1887111f646b41be8297177123ee5c18b870b6a1b1c372447d861a28145b384c70f9a13245c791c316f623ec58084b10986132437f849d09321cfc280847d074618cc31b817711fa241c24b8e5b0dda0b5c173868d215a18442c6447d8a022dbc2338157217e3f1423e4e5b91fa1bfc39286110cd619bc856868d05b62dbc0ab91bb1cb6083472a49078d1e41b483c8906940b0c3450286d12366172c8dc51b3861a281436891b323731acc37751b3861a281437f86d10a461cfc2e1866b0d661c9439182d709ca1a3447e88fb215928165b387cd140a46cc5b291ad16f146c630891b0972b43d45d54a0596ce1f348e191c5172a2d9c1a78b8f237214445b38b010a4a14d487f842f140a0a5403c83730fc2217c3bb811501822e228e3c77f10de1f7c1bb51c58f9a2dea8e1cb7b235a2e528e0c15102ae43d45bf51bfa31e0dca8dbd1b71765430628b850121822ef45d5910502ae1f9e41a90bf0f231f9c3c851bd972a447c5c951bb8a0e055c0b290bb217d46de88f8baea20f46dc2808517220a447c415887d0f1242fc0a88157220e2eaa8dcc511232943fe28890fea36b2dec8da91b7a35a2ef28dac4b921822e528d9d1af16e146c63058560a35f144488851ad8dfa0d3c860848f2121447e28d86fd223d46ae28f9064a183140428b834f21811f1e43387c6a353418c37251a78ef64696444888723471bf428d83590d9a1cca854c5010dfa05dc1ad90a9091e3eba6e4c0c11b9143fe28f81b721fd432e29283c1089a432a8d0c6cb0dc9467e292863b01ce1cfc25490f8a33b119c23e519b818206428ccc0c1087e382a3cdc1710f35465e8b4837ca32b147c29c85352327116c0de51918a2245ca3cdc51d0f35463e83387dca31b03045cd518b8b6a2e42898c50b226146268858169174a05448c3c4c321e946161a891828f9b1f348308b668eab001c4138754a30714040b890a78a3a429a7f4c1d31fd14606414917f91121e4c7d2517d80f205b28bdca1101822e828bcc151031d45d628e835d033543661e090d88f9b45d43e648139066204a8bbc0d3018237ba3bcc7e70ef145d62889173061920064448800a2e71c1419d86b30e4d45c614b8295141545be01d80cc8f93074c3e4516d8dde427c83947cd86761f328b5c4df099e063a8b4c16922cf43ac3ef50f588da43d28b2c0c1086a04428b1c7e506f945861a98376a2bf217c42e515d818206528adc6d30b761bba8a9c4af0dde172c1e547cda2a61f3454451598b6a1b928a2c51722891f365b8870506ca05fc19587cd0e0a455c5ba47cd8592145c882882d10de1dfc418883310e220a444487cd160212e436591430dc9455e29186d10e811f0e23685130d7e1f0a8a9cb7922a62d9a87ac6b121e9455614b8b72a2a72dc48a8c3532185453e25b910aa29b4284849514ba20a452641888330fc60df28a3c44b1f6d45168509104a2870c04102816ca283055c0c7512d8dc221ee896887aa27f422c3ee513da17605a289dc35b1f5f146c7d7512f897a44ba7e1c50b01821dfc7e1818ca27312f4286846702ae1a6423f9137a2321b82848c51b2121448e2338157224544d60ad8159004944ce289872aa26303040c651018a2e13fc3799100901b1414406512f82d24124370512d90fa21aa895c78f1066220a406c6f30d8e119c25a8699101944a6283815721493ebe7d7819aa21b148c886512789d213ac195512588ce448e34c847e890b11b435f8484a243143425e869920f1447e363834f21211e6e3cd819aa23b1084079505ba0b60de288dc51f21fd203623f880d102621f4419886b1116220c36e87310c9e1c5288ccfc910d5421e3639086a0eb145c25c84ff20e91f3e17f83130f9e1f5643e87d4a22f22243e65115a13621a240bc889102e1252844c6d50dae158282fc35120be4222850d0a106f5444e26f9094a223147c22a84c50a691f963f387e4a21f223c402c85f1009443637f8740a0571afc815510b82ae05a2884c0c11b99439e28e835d21cd)) (q (ReplayFast.packedGroup 6 0x208c3d645e18bc21f62925c119084d4926855852aa48f1bfc755c6d10e7d162e2c583ba9cff3aac73f81ff1ce14916402882ea4870d5c920c179033548fe26e8198a47b17a430e523ba46e1df291cd067031942e687690b8a46f030490752358b3a191289bd13708fd48ce1ad819aa463011c1db522f90261c52887c419221e1cc2916c72d110948ae05180d0a45312b40d65227889647ba881d10308fd48961d181510905488e20892218ffa1e328fbd1f7229d487e37992138d8e484a90cc601243148761b2921b8e161d0290cc0c11c21485e40287988127019404952158de61cc2909c6290e61484606c810ea41f142c83387f9031a483626e840ca417136c398520989be1cca903c3af07c948167f0909b2227444c8ba4fdb897e3f6a901c3f50c6a1092900c88b211646e28ffc5df0aca16e43048839108947f637991fb8d8e1cc2824c16d209246828fcc17f036547de3968892a3eb02ac7f451f382da41248da50958e921e7a835c35d20d642528f8d0890e7d281636387328be31a3c50244238be2108c1fc51ef8782109a8f6d15b11fa1c9a8f5c6c7220147a62db881f903e21128f3c041076947962c0861aa3c7028c06a51e1898e14f2835c89120d6067a8efd1d71015477626385349f8f14340ab8fc710b9476e0b88198a3b3140429681711052475e7f08198a3ab021c26485d12299474e7e4882b0a5920463fe8810a3a320ac29551cf82be00928e6c6c70de61cca333c6010ccd472e35f8488a393161c1db51c58d32141485248539b02214c1534fcb8a563f2c23f414f82be053a8e1c5a903ed470637f8742a37b1d5441051bb8afa0eda8dcc50d216145c61878346a20b12f40ab885d220742040b350f98c02198a878c6ff0e7d437e878873ea1b30fbc20c50b98a0246da85ac4812192056c1db507980960eda3b5c76b018d41662e883e68ed71d343b5503987820f8a818c03d0082120a031c063095d3fce3478fdf82a2121a7edc50f0a693f062f48fda9b07145c86f48898a3a42e243ec50720f121de28b8fc090eb12e4881474b84b21d2a437c44b21b121b6145917090cf148487c41db8aee076a42fc50d20b1216628b910490ab149485a484d83a62132427c1d32071212e0e49030907f074c7f9483d8402360a419c2051fbd067628e819c8a5f145c29742cf839a0b3a0f6c1c903d908ee0e5823a847b072c11e43a9872e0ea21d5c39707550e9e1cb83a683bf071c0ef441b8a32106a23fc46708fd11ee233847a8e67146c39941998a3a06620cfc51d033d1cd628d87348e63146c39847398a361ce220fc519083d106628c8418883b146420e41dd838e07720ecc1c703b11e3e419878e8e9b219c3a6476190ce1d8240fc877103d1fa643b87e88f4321dc3d0483990ee213a3fec85f0ff91dde42f87768feb21bc3fa481b90de21b240cc87d10311fe643e87f88fb3222440d47d391121f4a3abc7d90ead20de3ec8858904f1f6442548098fb220223f8c7d90fe10efe41383be8ee3209c3b84763904e1d8a411c87510451d2643a8748904b21d442a476d90ea1db22a2c83d0a89208e41b8544904320fc2a2481f90721512270c82509c1207641184e09037207c27048199042138224ac81d09291fd640d84948fe7206424a43bf8fe60efa3abc7f5077d001e3ab80068ea31d44003474d8e9a001a89dc6fd02f244ea8dbc4bb0a57145c29547378a361cda8dac6cb1f3d3e7628e8f9ca0ef148c83b51b38376446a832c52320c940de0e59036a05b074c8164ff183a23fc2826c1d320993ece2d48fcc8d1b148c7d9464983a619221d9c39d07650ee61ce83b888e711c4346432983a60ca20a7c473029d07a60e781e883ef07440fb424383a6090a29dc51f0a7514e628f85388a6f147c29b45358a3e14d20f9c1d103e507c60e881f083df07440f7448988da1222241c46d0905121e236848687f30e841fc43b5873a0ed21dbc39d076d109e29084268a7b147c29e43cb873e0f2a125c1d3049509160e982448493074c124424783a6091a214c52108511096290842488571484215442d8a4210b23a3c5230e8d1cfe291873e8e87148c3a142d583aa0b520d8c525036106ae29281aa9f4314947d041ad8a4a06b20d7c525035d1d0629187408e8b148c3a251898dfe455a84fc6d5213d40f60e9903ca06b074481a4feb83a63faa7fac2631fe906ce29281b2a2ab10f43008f86a29b0f0422683eaa297187c3008eb6a2470fbc20545298976145c0b690ed0a511d6e3ad8834a23f132488cc5cb0ddd442e88a86e0a20f00ec04450f58aa6175283bc6d720ed43c635d86a921594306305908887a30f4425750938a3e132422a853ca0eb145c8784e5b8a1a42fa5d5c17121cd2e8e44187ff90661ffa409c81311052e562bf85d69723145c8494b7b897a1a6442e91190dc523ee07080e50049217625e850d224520c61f383e50af616842ea452d8a2e14b23f0c6cb0dc11f3637b90748f1342f40b2477f82da199682486e4890b21ac36e447d90620c3423e84c709922e3a23ec47d090a1bfc18691570da2148c39f8625069220c45b387cd160223ec14b83730fc2217c42e877f0a2214d421786b30dde1c8c2d785fb0cc91dfe5808b67061a121437f915706921f3423e883111f60a5c291877f06e61f7443e8789110e2e94358851321ea) (ReplayFast.packedGroup 6 0x9298bc4c107d54c562a885d2a627010c023848291f74bf447d50df8dfe430486f53118af208da47dc8fb07db4bf40d881af02c20fb2987d0890e890206040807d00494ade05180f0a173110495b44d5a172453a1f8c44b0c761a121dfc4d507de0fc440b882100ae0efa986c4bb0a5941f6385907ca617021c0a353098b724c1e41387a6a60b06d41af8392a6070d7c0bf832aa60305fc0d75063a36a418c5c852cb810e4b2a97fc6cd22014bf60bd815f0359474e27d91d2a4e349c41d4414f82f6053a97dc35f035d4be6370887b0e394bde2dc807b25eb1d8c42444a78e16129c3a052f390562e42978c42108c54bbe01d80cea5db0fbc20e52eb8d1e44ba974c6150e51473e0b091cea5cf055c25b92e582e242da971c4510a754b86914853921af127424f90d6a5bf131422b83eaa45313ac274836324524b761b1874096f71b2c5bd52db898a115c29e52d98c2a1c9296bc6010dee1c6a96ac4c508aa14f2969c6c722714b462ab861ca59f18ec07852cd8c0e1c6a965c5cf08b20f9a964c49f0a714b1e30a8286a5834b0496492c71e314b26127825b1bc54b1e12a8de6a5833b449608ecaa58b093c12e8f28a587095c79f52c184a2375295fc61504fd42de85b819aa57b16842cf84ae99d712ec67552b58ff21042957c5030822204423f52a18af64afa885c1cb049e076a399c6f322161cca94cc6e1252f418c2954871897a21c2946c00b048d49de227853aa4c709bc3e45255814e4a3290cc4d1099e3eba8efc0db1c6d47161548286a31b09042b0515d898a14e27f3d1b51c3344548d147b58f6a1ef26c1c1770a1a06426aecdb11aba041c70c4bb7888646da5dac50124a92ece1a88d8306ed1e0e3c18b6e976302446ad4ba1a5420f8a5cfc7410e861b5486090ad15231af43924a8d8bc615b43048fe70475283e3d9823a912f419c0c8478396ce225c0dc81bb0f062a445468a0e95370d043924a978d8e44ea54ad0eb229d2a368d781b9220a2a32507cb67141e0c1c5ba4a0f82ae283a548c157037206ec2838a0b152a05c4829868f15222edc28890e117062a5c93d879520ce46340c64a978376282c0dc8a9515222a5c5db4a91973e0c1c5da47d78f1e1f5a44bc89716ce4acc7d88a93036a28240ab8507229e1df4833915d1731242e21f80c110ed225e5d892770f062d9c8e291df02ae141c44b890d12162ebc5d986cb229e1bfc852877b0d1e445c1a087250c224304886873f069242b417f82c9213d225e54881b502ae141c1c3838d112e055c283914f214a43ac347882d0e4a14ac21f8ba0912f0e341c3889711322844852910d0d1e43043924a9182ae141c8348a9b0a461bfc8a790a521d61a3c416852b151e0d042188727151a2a44273886e97432e844808905218244328efcb671762477c94c8bb2a3bf2d9c93b8bb102ae141c1c39189229e1df487590671f9220b45d0919d0a5610fc2028a11031a06d40b88a9aa38b055c2838bad229e1df487590671f9220b48ce852b173610fc2028a0b031a06d40b88a9497632ec45b3517b8992172c1f14bb1860e2ec45ba509982ea1d525d8c157238a41d45d847838f062dba4eed1b921161e523c1cb6713ba1e0a829c171096e055c283910308fe202c40a8fe10f2242640cc49dd93ba06e454b8fb102ae1444283917b20a62a2a8bdd2bd21c12a5e25b81570a22141c0dc910515364a6454b86cb177644dc0bb868f21c22a2a882c1711777055c2838a99a17a453a4eec157037206ec4ee8a0f941e2eec54c4fb1a29e2efe7d891749533471454c4bbb96ee2e7e0b88fc710ba441407d91de941f471450749dd837206ec5dd8b9f13ba2a64326861f01a648645474b9f896e055c2838171173e44f40c64b9f82e22efc06090e7173d2efe8738a0e9777055c28381b903762eec1838a97255e2e125ddc64d177e2eec506861f01a648645ce4bbf8c9a41fc5df861f22f6034c9318ba08f071e0c5b75159a52e1e1a3c1d2b524ee1e0a438d0eb02d11e0e5b392b3175e453c3c188710d960c148ac52bf8af21c9295ec68f2149414e0bb905323454aee4208073000d4ae60ab91c4a56f180420852b5860e2d9a959c15720e940462f79010a0d3055c283817120d22e42958cfbf17214abe1ab8888a55b19ec29a52ab89ce14d2954c68f254f206c8da52a5814e091a951d2051051441e0309106a54301041dd529f874213da94ec4fb0a554a6e31d8424a5330e1c8c446698b5e19a294bcfe124854a562ce90d0a52712b40d9529186ae05e44148fe1033545668ac8b00a51f17e40588246a2272234889528d8a92091a945c5e90ac14a2683191b4a50f1c2c19552858b6a1b9a91fc0db247e1072941c0db021d4a0606d8198a4ff0b2493ec1eb060149ee0bc9232a4f307a400481f2a4ef12dc25d8ba4a4eb0c14580527380f214a2938c7f10f4d3d1e7a384791cad49be31f863d0ac149b62c183b6a4d71b2c371517582e245d2934c17103350f2e1e584ae88f7140c7dd881108f5499e3ff8890a3af475c3c35165a2ca194c20852658b0e0eca931c6011c2149863ce8872a4bf4314296525d8e161d1a92dc4a907d549661e08424a4af136c208525582e2063a929c883218a46da860c611218149461f787d8a49f011c1da43b98b0e0ee28e9d1d308fd493603381f68e571c1419d872a8f5b))) (q (q (ReplayFast.packedGroup 6 0x139c2c2858326aa36646c4931f205a109c09d8e809b132c046c482d5002a00340478e819aee3a040fe8e729b332c048c58b929b132c0417d88f924963b846cc820b03fe36226cccf0703fa3662925c03d011d3c7e4ae924b164b1bfc1a087430cde2a4258ec95d0a920d0488686d709521bfc3a1824d164a43042c0872709ce4cac58e80d29be33b7478f82551be14d56254849d26a94cae1a08b250b0215242c2932b252d4d5622683e2a52f4a5c77753539dca09546fb532b8dfe0d0439384e7049a443436b84a90e8640b432284271e1a492e18282c09e1b04f47524b2586822a4258ed24b0c8925761888341221a1bfc3a190890bd21c9416e8f52912f257444b8de304ae375244bc259112d25766fd8ee904aa3ca247bc371055e1e0a418c95d221911ee2c2872486234434182937306220d0437f8743059220c423d85e926550c461648341064e0c4448a82c906820c9c8c486ff0e86443436b847b060a4dbc188935b205623dc39393610a22430458e8f0d17992c7658e8b2516422c8c26ac43d09a9493606982c125813c365e585b51e19492e08d8135084d3c3e1c992c10266492a47bc3410dfe1d0c886847b060a20c42f48f5711ee128c29186bd0e42493430e866f26a90c4637f874308f617a49ad8831068244341878f0f26a64d9c0fb83109e1f0c3c37f874308f617a49ad8341205620c4164910d0dae1af42c282fb060a23e40f983110492312e005801b02b923e6004801502b923de37f874308f617a49ad834110620b2488686d7265623dc188830503e123de16483410dfe1d0c418847b0bd240ac9b2932b064e19bc88686c523122e145be8b7f1706187428186bd0e4e14441828b811bc22c0223dd35b0dfe0d0481588310592443436a874323121ca439284f90a22449c35e847b01a6312c7878a0326be23dc47c8b7d170249bc856843f08c6382a787c34110621bfc394910d0e864d6c39282c9224e1af49b38f0e989720c41a086ff0e524624886874320564d6c39284f90a220b2489386bd08f64d9c62591d11e1f25741884c4b90620d0437f8729231244343a1902b26b61c9427c85110592449c35e847b01a6376c4aec30526e511ee9b3868f0dae1b5436284a9093a0c149b9831126ea3c3c23d86330576493417792c126d2035400e90ac88f7175423d8605163a310c2da8f1488f73104628896112ba317c62c84b5018a49bc625843108f630dc1d183e907c604ec09c8392a6eb4d945c28b7d17024a6415d8b82a53312e421e929886230c4477d53738dae07c29adc2fd26b54dc60ff82031da14dbe3359044a6d3007c00880d4a6cf074c2fa936904914d961b8878307254d7e50180c116f94cae9958ec8a6a7005c00c90889eaf161492681e89da716140f448df83fe080c76948318682443436a86d70dfe20c4394830511be3c4417e8f5a86230c4478448df83a207cc00c8fa290630b241a0910d0dae1b549b1883111be3e8c4b1c2ef0e49237e41882ef1062078488686d7003207cc0f3851303ca0eec1a082c9224e144427c86c523121c94139826d0c2a411417688df1eae258c9a9831105fa3bea9a9cf091e6e39647aa820308f223924b1cf5906223caa46fc8df12c2258c6f089589063144c16483410dfe1d0c88688310bd21c8430b924d26a64d7a418c34105924d8c288910d0daa127437f874323121c9435e936700224934856926f0bea09fc14282a9055e00ec023846310624d929b3c3410592449c37f874326ce09fc14385f5014e092a9b6c95526d7490c466536786821c9435e82c926c6449c37f8743221a0aa415882af26ce0a142fa864926d3007c8445367a21a1b5c8c4834123521c9435e85130776144436a84a9093a1bfc3a180cf003e49bc23183e326cb29249b24fcb89663f2a9b2c3911d394d8e289801d001e073c0e993610e4209fc14282af019d4d860e78021001e4d7e0ae82faa6bb10fc73f535b86823d6a9acc2af07253d5e7ab83111e4d4d5e3bc8834822b030408a5355849a40a496052979c02095479651d1818a02fc51551a9a542175244bc2611d951aee44b879481eb144c35d80f509013fae7df81909e6b419c8e84f219d6e09647454f1786223a2a194cfeb0bea0ca427b4edfa52e1b92764c5f504893af6105820d1be7081475e4de1897216d48d4852c9ba737846e9825704aa37ca6e9cedf04b2374a6f0cf211d9209846f04ecf9e2e3b3c79a824f1dbd3b3e12982571d9d3c5e7908f1704ba3b229a9c02100464222926c00f002242220cac5a92499062e0c584d10329167e2cf86d8a6a312e4296534f8a26184435d8722a69b1074266852aa69713f4295534986c623ea9a3c4fd087a14aa075c0eb01d200929a2c04726814d0e99c81aca683028c067533f814e033a99ec68708421a0240fc81f0b714cee0248488a6730dfc75253378092013424153358aaa156432253338a9219120fbc1f70dae16a43a352198d9612e41ae921925474a8c29650df8e52437c39353319e9604cc6f7532f8692460a991c81b21d64c8a996c1c9039a0c02995c3270656060c1235239a4721e52994c4bd02d14c9e25f850f0a714c8e25e932323694c9626d8418a64717c40b4526787de18a420892670e614c861c68538a63f13a4275832ca63b11642e783eaa22b1b8488a8730a6370024067531987ee) (ReplayFast.packedGroup 6 0x11b480f40ad89ee02b421153c38d661c929e0c88b21161c52933c43324cd4efe25f850f09014ef61ce839f0aaa1534262845707c60f9404385d4a777031445553b990261c5a9dbc64308594a6611281e89daf24ec761c6291285362e27e9298907b20c476b883d1d86081c6c55353a6a63c929dac32309ed4ece486827ea7631c1439453af8e0a13da4c7c98d0862263a94dc45307420e7c94d4f018c2a0d143924ed79062365476b81fd1e0145ee1ce839f22f54eb61139382a75705dc38e53a984d218729d3c163095d038e07183f7084d4e9675a86190bd61cfa9d1c505245e11fa333c4410ccd40e6225903890fb143c241471d896e21f238bc717099e1c729d0c35723054e7e5c8909da13a468a9cec4cf09be429a70cc4bd1c3246823a5cd3d0e954e6e02393998b060eea9cbc357146924fe49f89410ac149e62d1820f0afe49e29c7c243048a002c9c7539583aa074c1975263814e498a9c9c4730ac13c1602c8f0490670724419539180c20222686c37106191d2e686874a9da70114769538f8a9207a29c6c0a704854e0e2bf8f1f808a07a26a5c689059d34f62d181f09a4b34941b8851f0a4a070269dc57f045a34d601f81e89a63088469a4d2d8ec61e92694c5510c3934663b680de9a2b094478f4d0d9a1a34541038d309a1b08246864d1187be02323a5cd291a22082c69d44e38ade1d2a23bc5e304750db629285231a920cfc19c836d068a093417382e905ae0bac9c184e30932432429185251a5a352c68c8d3d0aea00d4344814b03be1e7c3c282cf08ee438c8308aae88ef148c28f852517b22f845ed8be3153e141423b92a29a1b083468640318062077a9c5c5a903e14e2616c832aa70b019c0f75383a706148c292938517c54e1e2ef8608a70b0d741a98a9ea707148c292938317a20d5454e53838a4614941a6834f155d4e0603081f2a6ff01840f7537d8f6a0a8a69ac0611a67168c0f94d279a664df469382091a694df610181fb1a6134ce6948d3b03fe34ca585c62916153eb67d68738a6f740249b0537986ba0d64558535d80aa4d729bbc21900c216a40f95375813a08ea9b9c5e704754d9e32b93658b2216e29b1c0f9019d4d8602c935d8b3207b29adc5210a4619ac32353558bce3c3a9a0c059265716540f6529d81561922941c4b3253949363b087bea49716e48c5c8270f613c3e04e8f0f053944562d48ff0a1a7093c860c02b1b01420e2f7826920593fb67f68608a00316448004f1f81323c7a800c56b26123d5a7e2c5e90b5219b48694f57806236027a8c3d51ff53c7e2f382a11e1f1ed411d4f0780b21654782c2a1200207b2770c53f0a86182276ec7f10ec93b3e04c823a996700ec08b9340995332cc6544ca5887a3292653c433194d329621b8ca4996710c46594eb58bd21862749c4c30a261ac42404e818c720f1c2124df1886a4a0a6e9c47f1f8a44c26ccc5790b021bba448c06703ed223e4478891100a431420c848d0a5535ee28090a30a5927466f38ed104c23cfa486c2450496029c14348e1808215f41ec83b6913317bc2c2826d0c39135675a8e930cba3ac2188c26b008a0352074c6c72229033637f874306820c4406680e90032238439487250a26144426a830503ee004400f82dd05de449c3248d7b0ce619d41c882b1057603546e98905160224349ae889889ab44348c4834111c21c9406680e90dfe1ca4289868f0a2213e4362830509aa361c4e88d9891c3238428980cd01d200442ac801f0a9a0d0437f874306e237c4740861d01aa1e0c3378305048e07a49604e8191c2144c06680e90a2213e488686c52312185418284d5126a274495989b493a3378495988e489ab26dc4d089d109aa271a6f8c8e10a26033407480230022057439085590a9a0d0488686d50dfe1d0c1c9866f0c3a09a4139931f05aa0bea6ccd129135d361e89489b4964b12f428381572105238637f83410e4e0b7418883411ea5236e28983ba819b03341a0800f0a9e1bfc81583ba819b074c0e781d10a9e0c441a0910d0dae12a424e9189019a236c6c382af04fa0e4c095813307ca174c11b8b25106223826c3c8f303a60d040ea81cf062237c46bec00f003a035246dc1d306820754193855b039e0084007801d0622443425186ff0e86148c1b8863b05760fe41c981b5030a13dc289815d05f64d8c3908ecf0f0503360e981cf03aa0c441a0910d0dae1bfc3a1918911b603349b791a90e5219cc2898d7b9d9e09fc9b240cd83a60d040ea81cf062235ec0668df111e5236e18288da9af7074c0e7800f003a0d0415480cf04f90336007801d0199236e1a0831103aa073c46d8edd164a07440ea81ff1e092c960ea8f5092bb160c2c38724906320c41048203041a35ea418cd7d041607fc6c340e98dfe0d044ae85490e86443436a86d710622c941828d99072612a425686bd0e4e1c9427384eb0a223e8c860864526ca03a4787904d1be73a047a14d7d9be635f2740ceef04b63802074c1bf249a06cc07482469b331b5c36a82ef0e4a17a47d18f569b133c9c773824f1e792fde7738df904b63cf2592c3410dfe40aa58ec63b08be1a1a418c341221a1b5c36a895d10623e8c54848f7943e03045fb48319e3e20c44ae8b1d0dfe1d0c88686d70a922c9424e80f511ee0d0432282b516024a8418886d50952462435e87270e4a)) (q (ReplayFast.packedGroup 6 0x5c44148fe10332014c83a815502a603e418784b9295620b440d86db061a07e403d875d0ebe1e143d087e10d221a5c16781dd1d2e0b6473c4c27a0c22f5483a8151299e130425c94ab105a43ac41587f920ce20a47f084ff20c2431c68f851d185610f4756844d184e418c1d1868f090d1476415906702e2147437b93f11b05309e27f8c2b184e180421e9122a18f05c486394bca0d341a463754d1827e03141558b66a99f41845e954bd82e205b40cc807101b2050409f867b056652f45b354cd86ae429a958d2b11b05532e34c87cca14f13fc85354c989fe21eaa63c379298b463c0c85469a8d2288a411c82310c5530e28580c50321530675d82eb1d4952a6a5f861ea7e320a4415908b29513e161748ea490db21b49f88f8513f552fe19c8ea4a97b181c0628dcaa9770a3c1bc54b9817e0642a5bc29106f952d636d830ca9674c4c067545d8816517438a54ad9fae18ec22784e709d21094254873ea4af180428680c1088206443c687910ffa221492b522187de48842064faf905252b47d754b1897252aa892c505224952be14a837ca95b134429654ab89fe14b2a54c5090fb2100438d54a78a121c6c26d840aa94b44ac0c854a388b21a1aa50ce951af2081c73c51d781b6475c0c8549f8a16030414d8191293b463c1be549b852e0df2a4cc45b0a79488e06092232335525e1d183e6a92b0a541bd4bb389722ecaa49c1e105f552460f08286a8fb51f427b504784d6411aa47c295161d52362c183b286eb0a2c1ba548b8dfe52261b38740a59b142496654878d7a1aac2b05485889e3f6aa41c6051b955206262947f889214d2a3ec70b1fba0cb4a3dc5f907f151e614d837c9f7710d47dd54779ff60a1aa3ac62524b94f0634c93c0a8e7151c322502f897e40baa38c4c5078211241f25025873e4092a37c28f16f151b61d1887ca87712fc989943a974311241e084c517424fcaa35c7690ebd51a614d8c18a8cf3fdca32c7df06f5518e2fe91bc8dc312f436383550dc1518622080c30c0a10427ebc63b089e49dc7eb8534a7df14749f7449189222062a2fd0ad0e7d4fbe1f780db086a4fbc0cc849110321e52a2ec3a30d1e4efaa2dc24f1ddd174e2bc85d2a8031424a004ff7903643ac3e893cd236a4ca482882ff06061a240a58ff68f5320cc02a87a8a8b3303c1488b70a8af1a3c9425455981e0a5c5874ff7859e3fdc41954538d321c62a28c35518291f163d587c5059d513e36b8746940b3f8484d8a04a89b11347db544b847209f2a24c3ef10021f6424890d8a88f16b40f954218a8e5082a22c5550aba1b649f454438a9a15542e953b78aaa0e7c2ac83a1276d44de25a9136a88301740765209a1361cda2c5c04d0b1546a683b91a88eff16049d446e18dc221a47f0909b2412066a18cc0790efd07361ef85da8397072c0e68318a87f153c2ad861ca87b07bc0f8806b0b5950ee25f902f239221f2a1cc3d520620edaa1bc6050526030c6f654358162092a211c3c508454b462a592d0a86717bc1245431839e074c13e44138c0a3ada207c40f099a104aa17c35706ba3172a16d261248550ae1b093fb0a7150a603c94278b6a41228e2c1e1238946ee1e991baa24b12d4892542584d24c7aa11c5ef0c3150862a88618a83f17bc125441b81b6106a9cbc35d272d507602e8088a7831bcc9e0541b8a92155c36154198b1209c478f53c1a7824732a0bc49909ed50562c085830911504e24e8746a823223c39b540f88624d2aa06c80f1039502e11f832ca54f4a9c43f54098b021b0a2a2c2ff06060b3c2cd8544a2271e5c88941db8c76076a8f8c3871d490fc637f872883b7076c1f884f107ea17148f8540786c21a32a02cfbd2161500e1278e78a8031bdc96653ff8c1a158258ec57d163a1a02908c07124214ff630380c308214fee24e921aa7f30f0407153f7885210b41e084649fbb148c3858fdd065921ee0b490ed26191b7e43d86de93ef16d44fb4abf86a60d2c55f53f58012002c07653f3898a112484653f190da0a3c58053ef87de036c0cc921708353e1614b829116013df67c28e6308f23df292bc71b099e495a95ac4dd25691c5e3008716940b281426f819aa7db0d3c82d93c698c318143038c60a7d712f4372477f897a1dfa9f4c39f08de12ba7aac0c90196009279cc5490aa2176272acf391e8211e472a4e599cb23d5423c8f58a7cf0fac1f293e58afa0eea9f1c05d00760232373c4670a0620622a2c7530a891b7e36f848f0dcd235646a88d700494b260d781b109d64b229f0c44d23dd4f7e36386fd0c52443a9eec4c5089214da9edc1b1035e127c2758536a617116498553d988a214dc24d849f084e13cc0d54f0784063c1a9ebc50125454f563658de0a6bf47449af52d78a124b5a8cdc50b23354f4e25e917ca3e712f48f95285897a4a12824c4bd20914ea62f793a8a6f30d4c9bc53d184a23b3a654cca51951329e21b8ca6a79f00f40444fcb89f63f2a869c20721a5129e1b284a6a587093c9614ceb897a33aa9e6c4bd23411d5e1cc8756a7971bcc84b536f8b3a4dba188c0a7062121be055824283b7148c43741c7838e076a406c51b101921f625f887ca5c306e497053c98a2247729e3c6fd069e28129e2c705067640aa992c2d3213d1cd631493250e694c66215842907924c6280fc6d70daa434485687428847) (q (ReplayFast.packedGroup 6 0x3aaaaacc4ff0976497c87e55579eea3bbc12b8f2caaab1c1419e8728aaa740c48e4520b88624d2c9058828aaa30a7c3df874f26c1406680c884a8e8b1b443a25415a82a122486484c124612cee2d18ff094972cec03c8a4aa6eb178c9ba554f88060ea2aa6c24d0c391fb623c90230fda1a82aa5c13501a507d60fa81f300d612baaa4c3d92a6d551e009800b011955167368e8d03f639f2aa1ce951c3e03f46e655418026002c044553f8ca64e1a1edc3e10121077637683db0bb500d62ba803503b954ae016952b00f554f63d887b9000b07b4002823aaa774d1465983e4aa7306dc96d55378afa1762a9ac457098a14d2a99c363019905ee0bd81aaaa633f840b89280a443142c81793bf02a20e8c910818a9b5311446d44f179d4e3c5c74b552f83fa081c781541fa83e0a1aa10d421208954b68548b60aa5734b40e355298a1614346684edf89723b7a3a5c74b2879549e25c91d8aa4b06dc2ee5357a6ae0442837d06f205d548e587828b16e154861b2817f24361a3425691f50365547e76e83a89e6b14240608f351b055476029802701f601eaa8dc5650b2a196c2dc55198ad220cc1d487e90f55545e1178088aa2b02ac1255513887250d26eac05d0116002c07849d193a23752a3ec36502fe1c2c291947ca52702b4949489183ee22440b081b2a1572dc45ba90ab151109262fb8248aa2312e429755099002426c20e54fd8a0a54229e3c50d20ce422c72d8e772161485e3c388791cb646e473bc15129bd39be2128429079203b24e8ce6f13a2096c6fd4e6f84c209746f34dd59dd237544e84e419cee390423c8e6e879716b41e550c58dfe42ca430c6cd0605216e2fb8244899b0d149e1448d9fc24a0220cc85b10c2200486291b70a5e13342468418a417146427e9250a2cb144c37f8722883f0dc41d5441d883e1074249920a9b53039c90b81b709ce13ac21384ab035531fe414909b278e20b436383531fed201e21c923f105236a4a7e419f887231fc0cf419987de10d406d850b018205c40cc88070f2a1e643fc877722c9543e385873ea96b0c843244c7181f252d463854e986a6416c9e5479b86a21e6a8a5c71122954fee22d91e0976f0a6c8a48bb6a28717bc81650aba4322de40b884b921562ddc1a080cd0dfe0d2481594e916dd42ae90c8b7921562d941b093fb296220ac7e4885d16de20b4875881b279a42ac5b2833324322de41b08829222e12e43659323224e0b248a19274a157490c85594b0aa1b140443a550b8a0214b2a84c1571111541e2e485c121a148fe4008fe1247d31fe3cc8c7f100a123420f54fda36e1334403543589fe46da9f1cfe1100253f41a487450c4a48fa0ced4fd105206729ecc82b211648ce27f934c957f0d4455f5217836e4f622fcc11727c5134e2fc9434877f134c1df5153a2b6454a6e9c5071ba5440e25b910289a313fc9a7441b82f23f84919419d81b610e4a83852f09a21334246819d242e106a6d4c4d1236d201e06d880708391d1e21c9507236e0d2441487471fc220043128da8aa0b4814a825507887246dca7e88289bab097c6ea5505905246da715c6f30e3536de6db81071c55208e411869e8e6b1cdc2498734878f0f1c2135503888649caa80c4bb27ad532625d94c8a9ff006400f839f01da109aa7ecfe1273b036c0cf4fafa7320f9a502d39d09721b1c5028faea7f316140f0861c889b11349fc54f98b8a53e2a7dc045208d53e62de85608e2b1bc438a54f78c0e1042a7ac29b17954a7e237929ea9a3110c2975209a41220a2a67c7a31ead52d651b844318e54d3e7de871aa69b1bdc985c6030e354bae2e783e2a22702442ed883ca0d305449754da9887248fa420c691108132464ae88fc98ff1e647f0880510524d3263ec13302621a1a4bccda91de207f478946638b5e198a4bac5b5234111fe0ab847e8ccb14049ea451d897a16d4332914e875714741d54749a646444a28ec51d0a221774a6743f38dfe4d3c80f43aba96a4184a7a83ab18fe31c4648808702ae53448a743ab83f212f40b8906101f22e444148fe103320364834930b172220b4875882b0ff21404959907502da31f4649897512f205540a98053087a01ec3ae875f0e921fa405d83f3081a10442b783aaa9eb418428e94f518fe31c404384bd0f8605440b494d18a1605c43bd877d1fc2419c0cc818d01b202d4a6854f5a0c253d428e43ff87fe1b9aa7acbd320ea53ce0a887c2a9e3432424484c11ff5407e80f8740a9cb39e40fd8e82a1234244a728376a9df40240f654ed8936109aa75c8370f61472624191c92191497e92f87e2a9d3055c85b54e79af239e40fe8e8290ef054443b5179a2f24322a72c7dd20ce45aaa01d4031d15446e288911aa9c70cec75254e18d7e40ba832d065093a4432a6fc68f205d5376100935ca6170ae498554db83aa074c19351338d7e44caa6cc4e90e81535e39f9325215953562c185810901534e021815c8a3b418428e8be0900f201c3ce81988a3b05c4890906117b24c9c28e54bd85d20bac86454a983c20aac14353f189d25222891c50d22451476830851d17b5448e30394c3184f44ac38d451d8a3a309a863c07102d9309e8308be08a3b12e48308c27295620b4875882b20ce20a47f084ff256631f48638c931a3e180428e8eb7295230a2613cc27097252ac41690eb02da) (ReplayFast.packedGroup 6 0x129e3e88860836306c41b1835f2b5d06c647981b511ea129c0d88b6510de3c5c16b8ea491eb06d447a88fb22022de436695ef21ee4c04a71849f0956039c3798b6d16e212ec5c892b3105220b45b7909b21d61cc40b6862900e22dcc5b48459240d44060da8b7116f212ec36695f316ca4404a7155f3a73e2dc2a71d4e316ed55be0bf870506be0cdc0d7832b065a55bc98255af96f22dc49cf8b64a8cf426c833916b212d4fb6ac9849f21ed4f7ead787dea1b70a6c1a9873521b52afe365835327da519a1b5c36b157e3a9a7d4c0d91f51208e23f919d0ae6208a9cec68f08fd487eaf98f92a3f703047c9910f9f7e062a20ec43b08391cd684d88010c5210ec39a441d86aa1072867c4330c021bcc71586292ad221e2248c6f30d8e10cc1f7921f0c521244887481f8c5247ec34dd3df09231244445441d883a4e72021c043219e0572349c69b0d26207aaffc44f0a7957f63148f8b8c023e2aafdd09b0e7157e60db93faab1305c4ac491309b6303046d854738bd251cc91e4f9d8a0e450235dc50b018205c435d8f9ca01b069c07943cba01a0f2aafbcfdb205e4efc02591baabeb41540cd55f39f7e466aaf3c17122ea579c3ca55f1a176059aaf7c35916c957b644395eba176453aac0c02d2b01459635f9164abd30064011816327d14a563688745252a1d02af3d0672335579615d8392abc712ec8be51ed9d261ac4289895d23d955be16e956eabc307c49c586d721e106c60d881af095a13d496e43ed83e24e140f7855500120fb20c2c01f0046061494f55df88964962aeec5530bb1576e1c380ccabb310fc93952e383764b8aaebc50b23ad575639482eb0e45574e3d181c6a3274c9c8c98fdaa1bf144c37f90deaba311547ed4fd79fae18ecae7c4e91d552e3e5c784311711573681582e929c1186e2bc866b0c35572e2f4866f0c3939be73780f2ab93011c81455c78afa48c2ae1c5952b8557168048832ab8716e48c58fe4ab8319442cc841701be18c441b8772ab7f209431855bd9d4a0b9cade524b840a492aaded5bd1cf1492e2ca802d0ade546441986052495408e01b9022aaff017c0444d4b8b2a0164abf414b8296352a81fc0a3207d56f612b8e8a9cd339a46e355bb88f23aa2adcc5952afd291ead98a4705ce39a2523ca472b6e09342c28d79253300fc94c4a47948e56ce74582551cf14cee25486ee9e433a1c12a8e6c948f0bb4523858b05ce3a6c72382ef2b660b9c7514a47948e0bd47524dc3817e370a523d5b7049a0bb4a788a470a260424790861f0cf63ab2523d5b7049a291c7904e699d4209647434a47844616140f48fef2676121c28984c10c3e19ec7548ead080a291a6e1c0c514b137067348dc3049e3702734c25b04a239a2adbd5b11b9a3a541288e8aab6b155c31055b388f202fc50d55b1849a034aad7c6cb1fed1dd606d8171017e0a3c088848d891a1dd2a4ed49d03153fae3f290fc900b130c86447998a0205dc05f8feb236d10763ce88930f32201406d8629083956b626284492556496295dc06701e101de03b92baa677013499d55ab86a24b9a1a6c50702ae0d3444453fd87de4ff28b6c6d122d9556e368955b0ddd1cce34c86c70e654a269449350a33b055c8ce55a983820eaaad3c355230548269048b90ab4b1b4490d55a383763f4aad0c50f097e1ae49df958721692e8e5d1871aab3f530c26f92ccab3b0abc982447f8a0e11faacdc37d2a63459c0b24dd382ae12dc6e94df1818254c43ba8df0a8ff143c25f947e811700ec04595998026033aacbc50702ae0632acac5d12b09564e0dc91aaab231b4490e558f8a2613daac6cfa3099944ae8958192ab174d5c8db51d782e203048eb5589aa621e1a1fcc5f307f151968759464ab0f15f4377558589920faaac1c4210c8d536636894d91fa556062b483a892f305fc3858365065900162cc85e70009212e80487b31fca150c42541d783ae3b04102897883af075c1058978aaff07b48c585b6aafb1b1c39b4d59805a3562a27c1f12716513aabdc6152aa955e61b29188a10f141434c9086aaef4b0413e8b66aaeb428c5c852c582a240ba961c0a5019d47960ea81d3066145de14d8a20a2970a2c5884dc59b8a03ec6b84f9b86a20d2c54e4f719ee239aa763c2591d8d3dc674282551b893d9ea0d91e49ec72f041ab8a9e96e32dac5b843198b6a0c625b5cf7116ce3d8c5b581b715120d449738b6f1fb6115c5b44b6b94023d9c7ed8b6f096e055c5b580c1227a062a7b3cf7116d23d8c29891111ecd3dc67b18371037606e43c18a0115123f6c2878b69222211245b98b6d03322daa178c2f1277d3db6288870506761c9a7b3cb6b16e62d9c50082c3053645da7b1cf6325aa2da27b1cf6316ee14448ae8b689ec72dcc8a58b6a9dd33ba47cd8f630c9e3d92774cf671eda196c7b84ecb9d964b149618f189d973b4477482531d95204e34c91b910264492ab9d0e7182555c60be81aaa3531bfc8d4556fa1061c92ab6c3610199502e012818128152a463088a908c6b18d492c556b8ae209847ab52fb83724beaab4c8012136559e86c84930e6155963038601174d4c2e286930aaac7181c6fd5085a10a4b5aa25c1771b060c5405a944aa6973ef49a54fab8dee3eaaab0c615099947ae25c91eaaabf497c1bc555d8d9a0d4c848406d80da07caaadd0730e0e))))) (q (q (q (ReplayFast.packedGroup 6 0x6144e996491b7626d40ae89d502ae3c5c1ac8e60830b0e744098885136903a649388ad030a12642ac855505ee190407489c10d8e18a489d8eb903722332074c2f70a06249c25e839d277e592434789d92c5618a407442f78a06249c4568185061e0e7400f801925c236ec46b89bb10fa4efc99382f7037622cc07791de8a07249c0c2839d0a06221470b879521164b5c4cc4e17915a4b849b5450382ee0e74281888590fa4efc0a8868f1109140e2868519138212444cc41859026004423a802302ba12644568ff9030a055c28193bd1329140e493801f003222cc28192e111ae03bc06d8e168a07249c2ac85550c8227643148e64830b05dc00884750046057424c88ad1ff20c3c49385590aaa36ec32081850a061314ac996571195140e0ab8e650c52265a0c2c30f1b76141c1f784330a0606144cb4dbb8a22147cb0e41858a22147c18784c5277a564c0c291d70de21bfc93d490f8d3226ba281c5190dfa207a24cc503126a22b41878927097212644878dbb0a4654cc06686ff0692061428990ed24821e5c7f090eb1052503c8a78998a1db54cc25c88cb25ba43b4a074dbb857612e46dd89a9281e20a47f0834124862364905c1b51e2e0e4a6ddc9250dfa05dc25c920b1a3e06d46dd490f97225014218890ea80b20ac833839d134a1f34a658e5b0d1e26640a88487098226329cec33f2921243e280882b20ce05dc0c8882b073a12e448780c516ee0cfc7b484591329353619f8d42921f422c833850102ee1bdc6c1920b0e3610246a64499914222b4493950d0932140425c84390a5620b4875882b1f9220a47f087992c6e243ca02885d1e6a2662487d2dd121e27049ce8f00a5bb54cc8a788cc8933140425c84390a5620ac83388291fc20c3c1ce87992c6e1264a0287cd1e6a396c3478151090e122424e84e913524b7446544998a261262a02c30524e623c224cd4050932475ca99890f0d7e3c028ebd61b11b136ee4a190a91179140e45689270a0606ec96d91b322364c9c27c8dbb1332204c4d24dbb925a0fbc28c8467132a1bdc42e81772819140eb1f8011003e033c28188ad131a36ec0dc88bc9b770044011932702ba26440ab8dbb018222a2281c8ad0a3e0c3c493819702f259540dd963f2c96140c0c284f90a22596c4c881792242475c45945038de2596437f81790a06596e4d291211331140e0bc89910a064fbc4505659acae49ec4c85657952e26a2b2ac01100464b54993815d1322055c72756538c2a1a024c9c9930b6a238a954c6991329387676b8e1c938f22bc9de89c4915b271c491891d115a275cb29839d2bda4aa44d7963f2a7241844665653898a13044eb95ed135d58fe1ce8011073e006426292eb08aa58fa456c9c7123a275c456565183c208da456cff9124622b49de8934a55345a487e81510fbe4aa424348ad938e22b444381571fd721c43c548ad923a05dc4568a1b136a0a6c4cc850b01820d2ca6348ad9fd6249c008801f2c962714456843b08c6266c06780c11c15593e3ee90fca80b0e74b284feb938e24744ebcfeb10b1271e4918ff9138e57b44db49c7873a50144e3887d277e0544347964913ae22162868e5b0f222214858540589820e74a0281512c9e594628986bf0901593e25d89d70fcf13fc3f394aaa80b13041ce8483090e13e4289868f172250144eb564d868a2daab25c39d05e30bc443e563dac7a46aa71fc0db1c7d59261ce96478d7e4efab22c50b2445590e06d8e3aac833cb47a182531ee958fe04483e4ac7b127499a90f09027055c409563b90fa0be49df44858e32422c24252eb873a0e7c262845525d53fe67fc8307123958e649385590aaa1934314864108c63e22b1bc1792501588e1ce815102ae588c4e05635a66a491a924d24924d123561ce80110046007c00c88cd1d262352b14c5010a1a141cb144db181b636c2b19d5eb1cb549ee1f781790a32140c37393ef0f2a49ec45a4767818e1d9c23b5631a35a265ab15c6fd0dee27627f5cfeb106946b622a917a9ff33fe48d653e988b245ea8d6d62b2bda58bc37e93e9235a58a2b17c39d13823a4c4ec5629873a58a2b16c7dd06ed58aeaf686f727d24394aac89cea7d3589c86e89c09ff30dc418793e920be58ac46b8ff910562e4446896272bda23327fcc39d20ce422c4438e5b23723fe4466562b8a460e7400880230dfe3a4c0c288cd02ba14440ab81c11c9d58a64e68e93135d3fe60a8868f1ff14fa6af693e8941f1c6c166809904b2178c2b686a18d42283c43153e9925a1b44261852327d20e7426186d10d72120424382e909d23a940d28740ac4f0e7435c93bea2d312f48b490fca17b05c485e8168ac4b1c1494f56238986588635c8486ac3f4874af4529f8a4a05fc94f561da5c2586e37f8184ac33147c26393e8aadf06d4ab756179d2a080c74156158e0a449c39456138a261202b08c337066a187ab07c13301a5583606280bf14b94ffe30993fe906f144429a47b9906e1ee2ae0c5df2b81582e26386eeac133d842048e00ac0f098c94c56058bc64f42b01c361203d580619f8ea4abe7110c3cc55af8f0e466aa71d19b17e54c6e1768f9104f9481e07e8d52a403028c98d92b6a3db35e4880c079160d3c5e1c3933896e7473434c920091eb23d41ce8e9296db468c5bc4b698c523ae247ac4c323d911ee177847b03d1) (ReplayFast.packedGroup 6 0x6496a92eb08aa0f940dd8088821f043c45e893d0832102c39a86e7091e262c4478502891f1b9c39a8419127a41fcb188735127a41fc3738419124e27544d48199116a06ec24746e7927a0c1c373474783764b6a373c419081624f449389730dce10cc44a46e7881610643a3850f12f605c449385190a222624379897307de1b9c4458803127a201c44ac88f1301201e31490d9092648523a3c747081624f420c84c70a6a201c22b896c900f1d1c493840b114e036c00c810f003e03bc20c893d100e223e8d6896c900f1cbc49385590aaa260432086291c791d1e183893c8e6b102c49e80e9060e251a316c51f074211bc28893ae8a0724f42ac85550da21914a87440b883224f407489150816250c2ac855d0aaa15347d2879d11264f2c8c8893e881703a448a893d0832131c28f86d12c3d067e1ae86cd1f5a45d2087c10f126a102c49e80e9033e140c31689612b222752316c0e9235a265cac889148a07589c3168961136a453c3bd909b2796140c4e9462dac4e46b44c8914f0ef6426c9e589490a0626520cfc93d2c4e102c0cf80e9124e1cd4316862921b6286c1a986cd23ee1cda39ad6272b22228c4aa866385360e561ca837c8c5b589c45a89c10536588c25b91968a071444b12440b833e24f449385590aaa153420584c70c5a198c97095930c82186428188ab116a22ccafe88ae8a07198c008801f0372033c07485032212253a331c8a70022008c00f962702ba25ec0ab80cf12e603046df462da35a25b48d680e91292140e00f801901e21262205c10f127a0c1c4be419f821e24f40cf893501d2102c281898b2b22251a281c1b725c2123e96d8996881757e449385590aaa1cbc32089252bf206dc83d854d0ab2186470b893b1f1625020cfc10f127a249c0cf840b091e106483d95f91276250428490ce891f06dc20cc10f1269102e20581b71335102e49a907b21ca26921caca950fbd067e08780e91286067c4ac81b725b625220cfd5911279043e49e819f021e23c4ac88942821f23c449e810f033e2494493843109fa0fbc1ca86cd081650421cac34908320d4c1ca4419886213f498080d9097614ac4149509081718a44568922872b06d448e419f924a03a448a893d021e067c1ca88bd0da2249c99a925d069210c427e91b710523f849344395927615642aa86411286249c3148527124e10c41ce839f08323ae47c18f89027204cc22e8e130992102433183e8833f24f4281810f927a03a449388a1072a043c730848f0c4a067c40388be833f1894493843908161b4490d8349033e232c46b92ed248a544a205c625124e10e440388cb11ae2364379840a891f15642ae85550a9a24fc247862d117e19a446c462d8c5a250c334c6d12a1d18b621c89690da24f8c4148908891f3984379906b1179102e27e83ef111e55a43988829091e14aa089c66d1c1603f47a5410f881622842938927073a0e7c2e6845f0992172c1f480711cc21c4421c81131196235427e84b30a56030441a8779021d044e1ce8e93087218b49418df1105220d491f87790c4a043c08980bf0512594c482462d9be226622e6d17b1245102e49388a10872149c1ce839f08c6173431687110816036c46988c311aa58d414d928311b2231c417862909920f8c8af86688817149c2318019003e03bc493840b114118b629384630032007c0778927114210e407485590a9a186431687350da21c2c7308e39112a234c4ce84fd0e8d225644a819d100e0d24a3a48959196180446b47358a9a156430c852708c6006400f80ef124e10e47fc913b22aa38ec06d88d28c5b15342ac8619129e259445f896101b6180471c45cd8a4e118c00c801f01de249c450843901d21734b2188be8b9b149c2318019003e03bc49388a1087241fc20580db11a658e446c440b887238ea1cac93d060e247449e90ed124e228421c85270022156400f85550a02033c1ca84630c82102c8db88290b9a26741a987348b9b10e40608ed71c11102e008801f019e10e44d489d501823b0c7044395927a43b44a185011142249c21c91b71052426c1ca86cd06a61cda1cac501124e228421c91b7106a1f9441587f91052426c326862d0c5617341a99097292a136c37c8925072a225420545cd924e14044508439236e20d43f28353292a249449e8011003e033c45091410b961734471514181823832205d1e90ad21594205513b93b258e44e950edab2223c27fcc99d2c7226a2730c0db1179385e314893a9b7718a43668730921310e41ce951325062594749895491e303a448a48ada7d224ea281d3e9124512660bf92fa81d33fe4074893c830b06ec99340e9924e0c3c45680e9097205dc2808185086e14ac414882b1fc2426c83382f7093214041ce8885031e140c0a885132395221628091408a072704a99936c893303a42808927115a126425c8185086e14ac415908b20ce3fe42aa854d110a23c437b934d23721a6438d89090bf60cfc6c180b5238a175428185b51edd23c62808177228226ea442c92701d222b424c81850a0212e421b852b1056422c44292d7280922162a685590c32140425c84370a5620b440d882b20ce05dc1ce89a5031e06448cd94c302a202d44598b77055e26549ce84c111e2515c243450391e2532c47242f78dfa484a0c2c499127503a649a849901d222b418780110046)) (q (ReplayFast.packedGroup 6 0x1b0e7898eff04123b022aec5730fd90fa643783e889ab15c4860448f82ee448a230c43527f9106626a84190ca6195c75744199d22193c74743e9835e05f412143239c163e1c1308ef2833b152c87a410fa1f612b486640ef86be039c98040e985161e4a011c0e900462472074d06101d1008e08780e9033a008c0b880ef07d2273487389ce81df23c4087819d00460d84077839d20fa1274199893520c61a3c46b40ef81de22b448789cc81df44a483189ae8047067408786db0aba153401186c3030a15740ce854d021e1b6c011839d0d8621f40a888f10a1e12fc074892701de106429a852701d205c40ce810f124e118424792812b121e744d283231352224c8fe448f8db614644e388b3115622d4286849081df0e7443e815108162634ac488a080470674074810f0db6249c011840b277a03bc459840b13a606644d240ef924e043c07488f1033a008c2478019032e007c36d840b277a03bc2a686990db2501c75a8e3f115e3e3445546d9821e03a401181970db6131428f855d0aaa1b64af4448f873a4efc36d840b277a286c4da81991331008e08780e9033a0e749df801100460574400899102ae414c72681bb11510c8e4ce8629135106760ce893511e2043c0748323123a55b41f4441d891e503a0cec323033a14448d7841d236625b220ec0e9032e23c40ce8323021e249c00f801901de201c9b48b6b111e107406d8db8883b144445390e12c921a3c5928a1a8647067447880e9032e249c1b8841d06461ccc217880716d61dd4450488f817e4eea403c5112af51cce288862d837a14ea191c0e9033a10748d7845b1fb60c8c4cb835525ce2642191c41d033a116c41b849d0a2203a447891af0e0a18b40cb8011003e153400c90f1221a03dc18d832325d21ca45b593692b96050c9608229011d123e7df94c2883f11642ec441d926a03a45d9810e833b23c420f956d083a123c074810f124e0eac0ce897d114e12e406d91d8833b23c420f956d083a03a4247810f0756249c450893506a2067220fc10f01d210741f48934883b123c47885590aaa1ccc320841d083e23c44938011004659240ae8807131625ec31481571c95201eb24851121c21a3c5b491291381107e288898121c24c9c3478d86883b15642aa864101d2065c0878927003e006420e841f01de22bc06d8e1c883b03a41b88197021e249c008801f00320eac07780cf083a22d46d88bfc883b10744504733891e58f2281c49d21e1123e07490610a06123c074810f124e25f44c086db0e66229c9de896c8e6706644b94503891e03a40878bb31239123e074810f091e4864478956d1285044605f8110891f15642aa88f12ada190419b870501d2140c24789cf0a2206ec3939649116a1a3c82989c08a07271428881bb0e4e5924457868f20a626d2247c0e9032e249c0088023003e0064314893503765924077815d1c7a399406d815714350fa690c894281d303a428183e912b2123c39991af12911cce087850301d2249c45e83e912b21ccc4b486c7091e59244aa81570a0e44dc3478011004605741ce85590aaa25843208629100d123e28180e9021e1b6c008855d004615344b2848f12aa1b0c0ae869902ae399a247c0e90a06043c45e83e912b21ccc4b484bd073a4efc347848e8e670e74399896525720bc44aa47338a4a0e8423785112c921bfc4aa84f70a0e055c0b78a988a07140c45e817f003e006448488e3112a249c08788bd0e66223c0bf862d13121b2c89c932712f524264848895124e043c45e8733111e12b436d93bd266a433476b896d0db6510c18289931d612426493810f117a1ccc447849f293222f40bf8895003e0064b1f896d11c703c497d4895924e043c45e8733111e238c0bf862d264e22548728940900f3e3c4038f8291cb19ec29e48e3917a1ccc469c4ad2439223e256817f0c5a06dc0d2888f24360e7446990e5112a21f49df86cb20d1234e45989d921b6274cb1f8994911f06e40bf862d073a262436592b912f621f483493be8e6722f400f80190e660d9487d91f9036e03c2399c8bd02fe18b4292810f0db6511425884c5097e223c46990f71f4226244bd898b06921cca469c1b912d9223e08786db117a1494a2284bf06e222f40bf862d111e043a281c93507d322f41f4850289071b2c40b443189020be424143e99246043c478843106be06d498090f7093e0fa436d85550a9a0ccc18285d505764c121f4c39d073e0f8c09183e88863234c347810f0972249c1ce88e30982121c240815109f210c4295882d21d612e40b448e3924e238c218c439086222aa471cb91105a43ac471914f1435238e5c8882d21d614048a79273060a239246cc4791b7d235e243848111ab0b6c89348d3a0c6043a45fc15723a5140e45e88f1123a140c45f8942919731fc42c48c78a26589245fc925124e043c25c940f106a1f948b048ad925a216441690eb0dcd223e447889593824ae44ec488f8ab215742aa854d127e439448e480788f23992400d2a913211cd60e293008a071cd4385929f09f2043c25c852d105a43ac40d882910020e744968503236a3fcc0b4450386ca05fc24e849f098243340d9862501b2140a39ac70b253e13e408784b90a5a2a5441646e782ae4ca2281c927131e4bb44c6448f8d8e44b442f44198ab215543229406881713141ce8011073e) (ReplayFast.packedGroup 6 0x36da320cba717062ee41ac8b728833190420c4f8b86c20e4a7c4d07f06c2175442b86d724b9140e28191aa914f12ec4534f8788864d5c7ca4a81950e2a04542880d14f93e0e441878f03153dc65818359162d3d8e1c58ea496330c1404848e785a611ca3d6c56d0f5922a684291a282f305e453b475389fe4b5c21e925282f305e458147518d96418c9e6815320a2014c3a887550ea61ebc444c14b10660c020bccb191ec62d542868357111223ac47386cb0a1a0d5c0bc86f711521a4434b8f7110d21dec3c388790e36490c3ca87970faa1f447d583150596178c82893cd02aa360c18180991f0301547bfc59523793dc67f092409ec72c6427f817924861e547f09067211620a40c894b109fe1bdca1a871b080e2d1a58cc307163241845984b199b82461458c4f4f8e16407a5d1c4410c022e8a7a5c1571f86453a7a4c43d21f13d1e8b5871a9e7f06dc83d45e18dea178438d4bb78a022edc5e54f1b8e160cc276cc291229537b648a8ed91e3609546f647ff81821e3c3ff920d23353cd62868441018218045d1919a9e330e040664f13848e4a3c122818309ed3bfe25192929de3132436891189daf4efc83c902e9dab113c8f04ed3871a3a522e6c3650b993b3602e842102463ac2761c64f270d00ce2b7803307513b0632791fe9d6302ac0784eaf89920bac3774e838ce619d41f54e678ad6082c6c04e6580120eea694c5471a51398610287a89c9b02640fe825504751ea601387a89c97046c95b4e3f83a652d49c94e3d97ca10fc50b47b584a604044c787b505412e8e26e84df1746104271cc17724ad387636090c899d712dc6754e1782ee1434a5291b89c130e44752493b9276176a383c7070e1242b49874de58072214a36fc6df2371376621e934b25ad373e2f892f2885b0e7c0118949117a18ec21642fd85fa3a0a6e0c179299936c6a6a86810af715f42bd84809b0f00340464d7b89760d2c6bd4d5983823a923ebce5b0fae3eaa2f8c50d0de213a4833908b031e17c438c4d2faa6a06f2689c5852621342e14a8b14984f2c5c1ae8a7696d30d4c60d4a9987aa479a54ac0fd1e09277632985df081218224ecc9d90412081c68949d99a16083469749d584064d024e9c2112715273e19c8b66894311b425084972732523402083ea939b084c9c049c78ec61f0414e4991823e50724a1c041273125062b581ff0b2a16e2237c59d08dd24ee2be83e4926b04f429a447189ca125c956446f88e211bc2bc928a925b014c080807a924b125ca0b405981fe0162491c59926c253ac318491d9e7e379c12c8f18922b245412d825f04a23b3248ac9151bb2093c6f2491584a609746e748dd8a8e152432148bd8032007c07648a180ba26423bcc7791c0a3dfc2038f808ef31de47c384051c211de620184091c151b7605580ec8477179c9ae8fff04750c9619293b48a5f009c084807a80b3016404b95c089a3134429746679b823dc22e6c17f250d15361d992652b0d0a4e01182930a9a112c491454d80460e841cf84270b9a039c45e829301b2153449a892322f6549c49e45cd8a9a24d44508011003e249406791988a9b0a4c2a68023089e17322a6c2930a9a46bc491454d80460a4ca568943127a1b1c1cf83a1089e1094312854d128247f4446881b2c9624b434c84b50dba16bc5d0892285272494333891511ba1de414986d12c32248c011839d0742007c7da94710346047ca2046678526199c41b84c51245199e149866700452376149802311ba14449ee892291bb237448ac93b1282180414980230cce271a46ec2930046199c8f0477980460a4c1cf83a10ab2155432184250ccf112449142938cce008c1d08293117a432c49142938cce24d4491802307424f8406c84bb23b1044614981108ccf247449d88a10cce0a6418288dc8ccf24d4450893b08861de449e866701b258a44e9958a8ccf24d4450891d127625944928f93105220bc7f0915f122a199c4a04779923a24d449d88a1088654444148835105e3f843bc915f139e24544a089cd0ccd274e0608924939f25944e6c0d91f4e249248ad56d2a66245492188bc8ccf008c1d0839f085a18943338924923b24ec49a88a1123a14045db49c79276008c1cf83a1084a153475a89c7277a248a4e3c9250022007c45080cf0882030470349c18146047421092ba936b19d4978499d9f363d8a4cdc1b5269126660169518917f10fc79a47ed80721fb2259c4b3117d11862848460932f13f4aec4995896e46724c9c56f2a9d264609b9516931f094c9ba498d84da40424c5c1b927d92606368960a8c3717a430d497d80e2356231ac11d268911fe25b847e87eb0fd431a43db846a0f6a4bdc573204525ce280952892db144493b48d78742235a4b2d3b70045258613893ac92ab09e4769494f816251ea4a4d29b004524fe7f8855120590efe1cd83be924f008c8a9490f8e16535a484c519289123c628494f691c7060c7ee48d7a9fe008a45ac087263922be28892e8915b143ca1d48ab868240aa454c9dd2485229e280924889b7142c45384dd09b6309c8cd48a78a16030420892230ffa137c440871a912b030428490672116466c0c584df02a241ba447c1712971200601d922a8fdb15dc93881c68f273c5c1b44775808e4e6c98b926c8db33d1c7a746c38d861b6476a82031de11b660ff81fb1e91))) (q (q (ReplayFast.packedGroup 6 0x23ce15d8243002203dc182852b0d4a36440158d890b4215ac32680f90d0a1aa4466d38b1df5219e004801301a91aa602a859525ed1a9612182bb1b121684326812b025e045c342938b1df63a142b595c31c51168615d81ff04163bec9bf8d908a570aec58085a10d4a3d340ff820b1e0614ac6cb46a58576082410381fb1b5a14ac78a45a185763bd476d820d04063614762852b825e01848e1868481ef0c1407b42e5810208da07bc0f704860aec9608b6b060e2c0417286a510dd0b96580937f05761a94a5042458e0a0cba07bc305152207a400481ef0576004454881e9009200fc7f7837101ee2c041778ddf0f06585c75940f78576090c07c86e31bde364477e8e611e79004612182bb2542091429581cf1a7616840da86a905ca08ac0a1825303d219ac18382ef0012002c00880f7123a1c9c2738e8124b21762394cf430dc7378c79646a98576091429585a106e21e0c289822b05da3fbc17784888b4334ec17281488a57090c15d852b25821aa458085a104860aec29592c106e206d43c18b6b11e623d485546a984860aec29592c116d60914185823502921a960da90aa8b7f037c3b887c08a570aec121852b0b773cb4a2d8f428a570aec1b88305160214ac35487830b4321bc69894a08a570aec2958b6b048a182c33583051afa2c042a892a10ac216842d1886f0232219c5c54551873e0e8421280228a57091412182bb0e4a3b2c341830506e22c0435f8783271621ba122c243057619dc1228133025e0b941828ecb1ce90b961159382848b19dc392845904860aec129824505de1c9495083050dc62c042d1886e848b0aec33b824304a61c941b886bf0f05090e172824504860e340dd81b50e4a14acab689b70a261a92295c2450a560aec4668551048a090c29582bb2c1e4134341455184860e34950852b06e21ca43c182450e4a2a6c15d89d11a7637ec22c86ab0b7e154437142438a560aec1828243048a0d04ab6956f0e4a1afc88d82e50d490916295860b0c220b9415d8371048a498c12383370e0a004c00580af0b7606ec1c3832b05ba1c9c28983050f0607bc0f48b0f1e562fdc33b852b0c16091c0058611048a0cdc38280af0b760e1c19582dd0e4e144c18281e906e21e0c93182bb05ca06ec00981ef161e3cac5fb80ab1536074c0a1808f05a653e2795d3711bb63bf412d8ebe9d130b4480a4a9b873e0e84011845315a91ca6289852b15350926053903d04921ca2722c70510b532fe0538f3895ab2b542124b8f89364cea56ad1f5251e109a2dfc7250b12074c2b085bf114f4a340f445bb85760e4c295860b24c6091c055814508b20c1456a42e58a560b942dd8337109d16ee29582e5109e0b9430588a708b24f1429582bb060a2b541c981330b752b561239263070e004c00580ab011e04fa453d3c5114d28162df8560914f14ac172860b0576229c2dd824701560e1c0a245bb8e0a0dc42dd48a7a4c60b922ddc3930f0637cc17782d9224e1c9a172c52b03a60aec2dd8a05171e0cdc4db872509ce0b943418c7d0bea47d4722948685cb0cdc3928371085e229c1a4961507260b940998ad4971f0d043928a050b7614ac15d8a911d921a0c340842f08b2229c1a48393197e2e3c3714cbf86e20e4c1778ad593a21e0a502c52b14092a6e1a08fac8b7714ac2dd8a058682144c7d689b7866e4ec2466cec90d0116ee54d82bb0b7615242a885f50d061a0422c86e3860a1bac2ec45bb8a56074c37188cd048a140415d93050b75233619b82448dc70aec34781571f9610bc341852b23ea14040ab910300e24a940a1452b83a60aec30a83430e4a1a3c2959305100e55b4aaa824109f2144c35286e3225216ee34782bb119a4a2457585bb29462b4a371c3430c2a1c9434782bb22523034944835d114e10bc63e9561136e521a352cc150d1e1a948948ae68d4b1a3c8ba87951f9211fc602452b83a61a941a182bb0a5606d43c983928a570d0c15d81d30d4a14ac1a483930686185439282bb05de4b1c05381331f291a961a186150e4a0aec4a486a5060a2a4435582ef215a3a249d9452b86861854392868f05763fcc7ff82ef258e029c32486830d0210bc22d84590b5e33ac2958cbf15aa1b2c5028ae7285a1b8a295c5010a5620ac4168fc910363f0c9358f2a9f873f0c0ab8fca9fff185439286eb0d0217d47fcc2ef27653fce1a18fdd8c2a1afc3924ad5a5ce2b52502cc4f140a314a7e1c5010a5620a47f0924325122baa7d6c84f10b61ca263ec6830b3a1a1a5c7c13318fa167434146a98a261c0435487269717008ca7c8f69171e2e2a77dcefb049e3bf2722c39f1c8a008a7d3c9d1271a3b2a7cac6490d053e3e0b895eb2b2d3cae23f8c52940b315c5028ab69e533d046ff82511e5537ee0a1929d0d05378e1288e00923b13c474088fc84a724741298de304a237ea6f1cf2904a7097c1298de29f1b006c00680d49e7300ec06a4ec78a92192a748c46d2b1d39d6a508b0090df539474a4243a71a090c4378145027e004c0058459011d391622984269c87055c7208e45049e390a6f6d5bd1cea37b47484e898d061a0422c8f389ceb56f47444ded849e39d25dcc11d01a5245648a8bb89bbf144c244435b86b64b9a6e8c5e90cd640ca5dccded177209847634bb99ba2095c6ef45bb8b7641b25c1c60524cd2dce144810d0202) (ReplayFast.packedGroup 6 0x550a40fc43507de146437e93ef15d2207c57547f795de066467a46418a22142c1f890c50bf61a3c20887f70ff63f8440d91b51f9512460dd92db17cd061e60588e3030e124402b81b925aa30d402b81b925aa05dc3798bf322463a9419f8b8c8bfb14f424f93428923015c65c88e2830f0c1c02b88e325c2061c62a8cf319ee33e470c85b512a1061e5f98cb9030e286c73d80c11b0646943c341878de6146c9708bf30a1636a42fe8c5318a2312436386011b761244933888d030e21c22fec0f90de6146c5f9850b06e205dc45489b1136633c43658ce31c32468c7f3835907de159c445888d0d22422c40c87d128021c6c18186410bfa1654157833f107634dc3df82a29a9b187c069948316d532e69708c0c91c70c1c4714b7f8da236649d24ae583765802471cba915ca238c5bf835919720e341c38f5a99734ce47534b7fa1ce2ada572cbf300ae32e473a8a1b16fe2fcc73a8a1b018232e402b8ae5295a315c57791591b052b965f98e75143603045d48d4d15ca3a946e6833f01a5353655b95d718912b96060850b06e21bdc6c191230f0e1e443c18fe115ca14641f78d4d09c12b969218ae49ceb015c65c91b30376116c274853d093a303499c874099732fcc65c8a1b1cf639d46054e7b98a63144a1490689ceb030471c8d8320aa3f0a65cc05703764b6c65c960119cb2fcc30f95651d6d2ea60b88177156d2e9e0698e0096ff33e457694ad2bae3392471cc5515da2a5c67b405780ae238c5bf8e7b18092dfe6028c07060e2fcc285830518121b2c6f08b0c96a34fdc23149bba1d645f2471cc0500ae238cab689ba932f04f40988e0a91eb180422084da91c7302c1838c0511c6015c73d805711c630145f98b911056254c199850b11ea0c14ace8a1b132e2c321dfc597077d238e4718c05137739d460649b989e213cc1954953a116419cacf48e380ae1454602907f0e160d842918b91105a43ac40d882b20ce2fcc19994db12a60c1483e9407289e128c31d88e300460fe438384f702de530c60490ab161a4f3482882b103ce3af24a9c057180a41fc5f9850b1e8123d65d48ba727aa49d202bc30700ad13f627384f10e4d015e5e384fd17e6301402b88f512a6004450d8f931052426c79c4953a73e33e247ac4fd17e6301402b88f506820044a9981bf1d4923d64dd89b9172220a44158fe120ce3fcc2c9836316ee1c1c15885490c26079c47a44fd980a015c77f8bf3172220b440d88291fc213f467589532a6603347e18fcb0692460c740495399ee33cc4ba8951860a2d422c9c1772985015e6028ceb00ad13661c68d1e80af414c28b8bf30a122dfc26c84df02ee05cc0ba895112a6314c5c890630d9620a4415882d20ea205c34b86912116206c8758155279a414438d859300ae518a5bfd05b18a62e44415882d20ce206c87594c3279a41445bf82b1067e0c14590820d1e85416e37b85170a120dc45c89123105220ac833908b1b061c6c20087d91a86347c19f8782a0a72fcc284905320b6314c62893d520d30c14590505b917e1bdc50d8dd9273e37048918cf515d22e9c1b181b5067e4d62829c4df02ee314421e860109a140f665d8bab197140ce0b890e7181940b65d58ceea04702fc6e6501f87d256f2383c707203d2ce625c8b38a02b0b0c7a15011817e0a3ca634fff820e35e27f9d24315d93f2e9218aea9f87490c5744f9582ee52e27a0cc09180e4f541828b0c9e73468c6064f2b85620d0c1c94effa73e303277ed0e518153bee6f98eeda4c616ea759c28900e216bc1068b0d1d0f08dc17393889d0b2e444148fe1154a3e945ec4e7b86660d7ca6d8b91105a43ac40d830718124f348288305161a578c1068205143606d415d83ed1cf53a069ea830514f903be0da80ee9bc70d4c25d8de28f8b1be410087c526b939d6a808aa49bf702fc0c54de3966e0dec267925e96732ce4a6848d391a643ea6d6c70b1715363e3018eb69b130e3c6e54bf78dee512a5dfcbbf20a12e2e0bf852506ca487477f868c96730a6c8504b37a0b6425a449d1fd22c6224a54dc1770dee448a4b1c5110a752476143827d29aa508a192c94f064923d619f93b28d373fec218431f8c521bcc284860107de55a43fb887928b90c7618f831d129e13da17bc2f707de1a6a479d2c104fa2c02466cb010d4b3684777820b1edd16867008f7504b23cb2295c70521c20cbe275832e88a73bb47a0825b1bfd090e2a595dc80230aec008834304864afc30a896281ef4e149bf813e80230d0407b8011008a2a4418281e880730c144aa40118576004401c8ed080230aec121801101ee0c142958d8900720dc432680f908a635fc2d08ebf0d4a04cc73646a585764e2c34245a1841a403c4194453857636241b8864d01f204bc08b86851c424e2c75f9371049f403c9a04039802203dc182852b08a6093c15d82431b12193401c84590d0a2334104856b01f2250442190092682389c08b8d8f00561aa201cc0110576090c07b83050a5636242298209049e15ac76586110c9a03e49188f2300721684342938b1df61aa44a08d8f1086045c80493411c4d16860998e8688a7004415d824301ee0c142958d890ad63b2c2fd80b50c9a03e42d086a51b2200ac479842f08b61164229866d02660e4c1a486a9167a2ce459b83ef09fa10443fb91170606218436290f11681)) (q (ReplayFast.packedGroup 6 0x15363e7897b036e54e42a649d79d5626044dfc30920ee26f699985d68a9b131c36884750a9a3aa44d98479298126ce7c28e4e8aaf155c322497b8f9e12dc0ab897b1317262caf68bc892f7055c25b897b131743bc5c8497b981e55e460984b702ae05a4495877d21d617ec30190670fbe062c1be80b516e20a24a2a895186725242495c157096e141c0b4877d20ce422c7a340ad8a2a02b23e7c7cf2b562a8a494c511248e1bfc35989810e460c2480e47cf8f9e055c8c4834925ce41d45538aa108ae4f22471d1c702d11f3e8308aad02ae12dc283913d22d62aa43008169245a1c6a351c81f0f9e1a8a465c6130b8e1a1a3e7cc090f9e232c0d7881f11c6301442c88350fca20b4875881b06ca1c2c0bf837d11224f347599050919706bc40f87cf11c630344658c0491c7238c3858365295a1d04469849d095a12a40db91f91b5a14c450d8bf301822ffc21a8e0b2a762f9a471c8e321fe286c4038b6b051e0df43ef881b1eda1a3c8da48e39dfa30323e7cc09103e06bc5e387cf13ae30123e7c7cf181646bc5f347cf925624a437a473586762e7a350c3790fba419ca7145b382ee06422d8c3650e6906be0d78c06859b0b342b386a0892334bc8ae41af9812207c0d785b30b620c3c351879b0d9630341a98abf1fee0a6c4468a1b2afa36a4248479b8e0a14445c546a3a0c22a922d8c81f0b661c442d88bc6835f301c604881f00ae2fcc3e78a1b038a0a6c06084410f362afc35181af16723e1c1a480d90e6a2a920d7ca1b196e2b9c677817f021e43ec1b281af093e12ac978953b1b911a8e50d86a3178d1f3e365881f17e6142c67585b30f9e0c3c3828c05172210f49ea85291dbe2ecc416883518fe3fdc03885af0fca0d24a5b8aa502fe30345868b6f11220aac74347cf8f9e200e6bd8bc68fc30bec93f82368f9f1b2c62790fd069645a43ed87dd0fbe054488b906710360bfc2c991b512ea0b245d2868f169e0d14a4946a382ee527a350c6a32b8a218a17bc6fd0a360bda2d9c5b3181117fe28681770dee0d2c40190fd0fb61f743e9906721163eac18a8d8323721c6c16685e3013217fc3504753a8f2463c79a45b38b66301a37ac6cb0a1a05dc37b90fd069645a43e787db0fba1f7c0aa8153059a445c3e990672116206c8758303062a360c8dc871b279a414402a80990d2e178c7bf45b38dea302a2d8c6cb097a0d2c87e87db0fbe445c40d90eb06060bfc4ba87e1279a414402a82cd0b6216cc35194ef10c51bd640f86f50ea6286ca3c87dd20ce3cd45f9475391c625440db8ea519ca0ce43a94951a0c2439457748e38ea641845528821836e234a3a9c0f9178e1b2c25e90fd06961f6c3ee87df222e419c40d90eb0606360c4ba93cd0f52414237ac057103e1bd46028bf30ea614545e38dad1d091bd628684bd0d96238c5f98b91087a362c76f860110561a5c34885b109a2419c3fc908b0de61bd48b594a7137a26fc41048e3a1ca33ba410c8210fde25ea40fc05717b1200e286934d0fef44fca5b4499841a468220dd33f04fd06663028b76830f2b9c8168cec80af015c0cc818717e6106c0bf835f037212640d692d5093e058429e845b089e286c0608803256e375415b8a4b1aa5106e02b8199030e2fcc20d91af100e00445b580d3018a1fdc15b88708fef201c5b580c5002246bc1828a1b149602446aa828d1619106e0cc805717e6207c96a8951143603043fb82b70562106a3fbc19900ae207c96a81870fee238a401cbf3143603040cc805725aa061c401839292a3066440f818705761fdc60590331549207e1c3881e8c970f8c1e1864a903f061c40f833500ae06ec0cc8951089e2f9c26291110782139c98f8427047e4fd4a2093e692a30cd4a6d82b103762fcc01189511366444422a84e9263e262c93182412c061a0c63e864a936706ec1828a1b17e6292c5528df117fd254607983050562286c060895108aa26c66f78db9020a382a4c5c6130b8a1a1a4a8ca1b018221c65258bb0903f0e3402b81bb17e642bc50d4803866a0c1420dc0d31496106a320c2d904fd06c600495988333301c5f981b1143603040cc818700ae06e41af8fa1093e262c32083350a720e4c98f82671b99190650d8bf3018235320d8c057030e06649708da90c8e12440dc835f1f42127c24c898b17e614f4094811d260a0cd4b0881b1018a21c47074199980e2a945f98057030e200c40f8a1b0a220664320481f8a2255b40dd92e3103d23d6224853c9007302c6038803143623d45f9480380ae061c40181bb25b6238e81e8ad290e355943028cf2903f191c75c8491981a12445ff4819866a3a92401c05703760d84385942b20fa501c275849d0dae14f42288fcd06660cb23fbc36106660e4a20dc0911aa5061e02b81870a22106c0dc915d186a2fcc02b87f721fe286c06081b91b9a034c78b8f2a8fef05dc02b8511037245745f9850b0fee286c0608dcd011635e41828a4a8fef06e49708da90c8e2ffc4b1842f0a320fbc60686fd0922353c40c88031116559a248c629180d106e0c38ba9178e124402b91af15a61fdc248801114362fcc02b91af103e32ec20d95ae903f52b45ff47f78922004450d8bf32bae2a92248c0570922015c288864197fe52045f34491860e2fcc2488a1b086a0fbc20a80c10a16207c3fb864101e60e341a18f1901a6) (q (ReplayFast.packedGroup 6 0x134639c95910d72130c2ff87f509a235ec5e744d1972220ac84587f920ce12ec2688ad32ae91fd66bd8bc48bff17fc6078c1317924b5c89f90fc8bff30fc66885ff19991d5e213802289a310f430084d1294e45ac1d18fde875b0eb42434739800e1ce45f9874d172220ac8458c0b178e4b5c603474d800e301239cc6d1219a1894385836502fe2fcc602889118162e44417915f106a1f9441690eb0976301c1be816d1d663d22315c501172220ac83390bf17a117fe00385fe8357127c0d5454d96d6362c8c794ba829b0d3c5e64007800e43940a643758a3249421b4c17102ee2af20a6d5ed0299001e003854d183d0d367d2905d06e9001e003834d0a9a33dc1b445ada1ca2bca1b4c4b702ae141c85e85ad22522b7434783688b370d545534295852a2c5a24ac2611b8d0e961a994c71bf60de21cbc2930049016ea378a24800f0d3402d83972bf246442a6834d074a001c8d795ed18650e960ab91af074a1252266c78b03151256af68c46872f2dbc1a6805b2bf215341b48495069a57e418484cc829b146c25b84672252453c366835319c61dec3be90eb102e0e5c2b9911721363f24430932d029a0bfa266d0e5229e0d4c00390eb1692296c3ef9494892b055c5fe83a594a60304331436982ae131c28384550b961bbc254958507c601c41d18cbb02c9016e1a6854d06d2016c95983a506e25584184847d229e57b41a990eb0fea2c8a1d2d5ed18b9016e2a6834d06d21d342664007896e055c28d850708ce44a48a786cd06a6338c3bd877d0e5a12541cb8573074a445c84d906705fe2184996818f22d61a2402d859b02ea05cc39c8007237a18ac3ab474d869a0dc4ab0830908fa45440ab874d1686453c1a990eb0feb1f7c1ba44cd82fe1c1419d939506e25584184847d02ae13343a6c0c50cc757ac0c544cd8d660cec392860b152226a4874911f195d0ef63a6883b077a1fd21b4c54d10c643949598c12869b24ac4ad84cd06d24644388834c86d31534495895b099a306c79f850706e21acc8c8836916d2207441144cd9256256c2a684cd279241ec1b881bd08a2191c83d93c906e206f409e84510a2212448c8836f1f362fbc7a28f7b052e0c2458544cd92b624ac79f87110a9a1334331889b113e33e2266cf3f099a289208ac4410229256e49587110a9a218c0ab9075126624bc67c486382ae41d460a434d8a9a0d34af683530d9a146c233895b12be12dc8a791290ef61df48758ce3222e426c40b8fc90ae60bfc430814d8b360532411d5ed145d20767ad834516d60a3c34f434d95f60d3463145e580f22d02266c6b30a220a6c40e8345099a1c9c38085e5110e0d2c8df45e58c1e179240ec157229e42ec6c5469f8a22383c1a9834506f21c9c3ed86f121e5179630b91910d66131c4b489671f4643a437785c1187916b6ad592b315e901b625785ad00d9053634484b70a36141c23388230d3e1bec43187390f0a1794167814d103933e628d8467096e1b348a7877b102e0d4c88b88610b3644a417f86890efa3f2484d850719f2425a707c35316d60de48088dfb8fb6137c8794df1853637561a98dc9a8ca453a6dcc0792a6251e26c5cdfb16d5353e8728c1a9a9b02fc7c1930a9a6f01e4acd4d2f86962f42495c54d1256308467bc353149524ae872854d19ee2ff4300892a8fef1fdc9854cf98df6208a67bcb69149533ce19e92d885bf0b7c48a4cf1a0c22aaa676c6ab26492e2e7d28aaa8e6b1cd45c591c099cb45dc60b495186962f3243dc34b18b51e6e7e6897905ae2e7a2a6c79b0a9a56ac555479b8a9a25443cd854d10f652b41b280230e1605fc8f28735183a055c25b81690efa419c671892b031610245fc479b8a9a1e6c4a8d5ed17991e6e43d879b12a20a241ca49518a9a30742a68157096e44a40b4892b0efa43ac2fd871320ce422c3ef8c1703164c2ca4d80b516ea254458948cb855a232a39ac70b0e6921ee0ab854d08ea33ac283887b1821338e283914f197742044ca4cb981ce1b5c7e64cb791a607140928bb0961b127424f8b0c98ff391c74d84791d4531560e288d298a701bc7aa4c49867225e25d9c3650d192ec690e8365095a47e25cfc36502fe0cc23e7c03b2a8e033a2a6c54d0f9e2e7c5b783710da2131c62995f902ae3f5c01184751de226045d88929186a397c62482e7068e007400781d3019e0a04339867d1765314e9f8919498933f5c01184c7176245b416b8e5e986b19dc3358bb3ab9e47725d8c2db22da003c010815c973f3f5c01184c70da20dc4334870b243a18cc31b919509ca13ac5cf82eb272a1aba5cfc6d1243a3f5c01184c70a4626049929073002e00840b18926971b02448f647cf8f9e065c5c68f9b25cd2e36368921b06924b9a216c3a108592e2e31d8022961b1d0427a81ac8f9f2c343e74b6f8d1e44a2586c6d1243a486c1a48b0c967319a431d80230e161b4419d86b322e62a442759395121d2c367cc8aa68aaf154c2ab4aeb852e29da574d0d11d552b4e1a58bca93170d2c509454d8a9a262a4d9c511248e1bfc35989290e4e1c8c7dc834528e5262e1b88157131606f44d94aa1abda2f3a4c5d591131657b45e5498bab22262a525c4b702ae238a4c5c157096e262c0b4916728f1262e0ab84b7131644f4443498b82d243ac18487df293627ca4bdc30905891f3e0ab84b71315) (ReplayFast.packedGroup 6 0x2fcc062850114fa0a2c1d28aee86371b4459c948a852f2b9c5a783510699061e8a48b90802f091400b8007052a41840c3872f22a200820c3d06106e2070c5528187052e27bc4b48ae2852f1ae4261846d1a4a0dc43688ef12bd2058c184915b012207d418d8296830f1ae426183710042233c46886d102c6456c14b416389861ad42e186ee802f061c122829502c64184aba8017069f0d4c5574163848a061c14a801720c200862d68af4802f0dc44a486d10a46130c23686b90dde456c2e18297002e00840b189270c7619a41b387448637073ca7388b6852f4344487948883030604012823f1e350a56122829520c20c245c888350fca0df45758aa8852b41841228aa6830f09140038187052a0a5c77f834e852f2fcc280851717520dc436894890de20a5c7d287951fc21e7483388290322542c8db848b07fa138214bcaed2ab22ada0c3c2971a4a0dc40c389490382145433486370c6618ec368870b0e823484752831b09ee0fe400e86af1de22f9a0c3c30f030e0d3e8c287c515dd0a5e6038bf318163014552843d230250d214ad06115cd091600382450c560a54288834f0d620a5c8888ed70a9e012a14bd1910eaa461c0a89649052e1344401804b1d260e8c8c38151279210bc69783730e32269a025d1871d26012c35896492792131c8dd86ef0da657341748c9089a3461c9e484c705120a3c2688b6b003a074c1a2931a852f461c0a8955d052d13468c38e9300961ac48dd86ef0da61b3c184958d10d90a5e8c38151146a29bc1a5829706e61f7483390bf0a16297214bc297061227fa1a7c34f232241ec2689189034e26ca1a7ca1b17e6030428891112ac20c241a744d19436134450d86b321c6314486e829b099e1a7a268ccf518ae0a6c1a581770d410d3e0698870852b001c122862b052a13441a787550a1e1d3451185e50d7220bc8174719a46e1f722f2cc691a0e05dc14d834b06e61f74833919b19bd0d3e31584d1000e09141a78755052a2074872850f23ba113c2f2434f8eaa0a5440e8719069e53d4a7447198e721c6240ec755144a0d3c50947558d7257dc4c047538d1e48822f2c50f23ba10bc286875302ee143c88886b9205e0c240a885e50f111d4e6238c4d01821ae49104739a78e593a38ccc630ea6311a268c0071816001c1228a1b0c560a545f980c1178e360c833964e852b134414a87190a1e1ce43a6d11117d91ce6a3486b9205e05445118353166e0dec26f87dd20ce44c45fd4719a1ca0a52268cefd052b13444b3850f2b221ae481781510e32444418482951a6e2d0238cc9672b22308435c902f02a21c6466c80c10316419c3ee94af06122d7238cc50d120e36e41848b4a8c57091400387190e9a1ce441d862b14362fcc3aa8f928c5720ec315474d8e320914003874d0e71200e1a9886306f11d3605883531006286a39cc719048a1ce4872874d06a6256c5fd474da1ca288a39cd0e518251c6612280070e321d3440e87f50e72305240eca1b103a2fcc6778c5702ee487a40eca1b23120d24401cc0512b62fca3a6c2450e321d34401895f135225a440e49a994ea556451a495f8e321d3460a8803848a200c4af89ab06e207144d449ab86e207144d59559144526ae4af8a1313531ae41848ef11719257e4af8d7b176d257e6bd8a129007200c5e4834b182614340bb8309291e531c0608bf49007091450e474d8e32001c401874c92b7428c7c94719800e13440588007048a13444af895b12ce10fc060850b2b22130c7c991fb1056054483387f92116466c26e84df081a0e8c243868f0e3230824b4c0c109863e4c8fd882b02a2419c3fc919b09ba3e5c1d1962092cf5644512495fab222ff24add591182924ae1d78486920f03045d1925689a356446064245800e134412281b71e7e57e49938906869f0d3c9e3962c920f36a45f98c0b0a16301c8678bfe90c71f6ca3387dc9077461c417c1512ab91f165c8882d21d620a484d911709761b341a98de320ea218484b920905fe05b40a987c482df13ac0b79178848b13448a882448163231c0584245800e134412286cd06a643948488151230e304a3aac8350fca0ddc1a78bc6848b0d4caba82450c57438c62742459dfa1acc5f98353218626ac4d689af0d9a1c140bf833b272a142c18790dd06ee424426f86f90fb61f740a8815502a6445c83382ff2986064416482cf174a02ec17d814f048a1f2c0f2823f20361d52268c4d10c56208e0db93268ef311b4a6a90068c5713440038c0d036e36a4afc95391fa613a475282eb13ad134600384d10ef21c44b178c15181a461c0a880b10c551fd68c3815120e902c6382817f06764e54292851302fe11b438284f7230e3a4c02586b109860cec395815924da4014a6a90e910aa009405882db04891de626880070fea1de46979574903b334c6bd8c468feb1494606846d098630545fe8c21172220d43f2882d21d620ac25d895316f20ce4184943d06fa05b458b82011e211de62688c148bff254c3ee94b689a3001c26885ff0e731bfc28986b1120e461a2ffd5790bfd134600384d112925644368873908da130c35c8ef10dde170c85a84e91d56467c3a086330ce219ac33983490fea1de4ae3848705d20bb416d93b31afa45b23bcc6ef0b8614943bc83b711c200240a481a5124d1fd6aba8bf48e7356442ffc8031809)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1aee2b28ec28d6b0e2c76946ad825226d2350c2052a351a7e8a280068c571c2c5cf460d8056399a019c4090065182e38688e68bff045c40045e5a572001a2e3c507132916b601689928897011c8dd43f588960fd22a6c859000d005e36d80168a8b18dc319863b00461582266c1292239124e249854489070ba498d41138cde044a23dc2e708f511f625e8482883345a400343ed83a20fb21fed2d10e49075e03881d687f3164476043cb8a1a223a1b9c00903dd0d566ae8dc50202481a189c50f097e0a1c13f80a7296505360a69326834340941f5414d800e053428784bf26461f7c8b0414d829a068461042e1818216b20a6c14d06e2464c87281b703422ff4003850f097e4c8c3c58a25018222540c5886b02a2537c8da429b800e12f40b886e106aa1a3c96290b68517105c49141a186e60534a56800706e2464c1458bfb0a1612f40d0815106362f3a0d0c14d097e52b4ae8837305360dc48c98fdb085e2fec287869b0046147c2368e1d2aa647241fe81a1001e0d240d2873b21a20b841e592bd051208dc68541a1829a0dc48c983fd034212fcae8850f2392003c81786ad1c3a001ca5686db0516008c28f846d28be13dc84484d30bda0c4a14dc14d06e2464ca56828b06e63f6c22d829b14650c4e456902f0a1e12fc34d82eb0626225c5b54373829a52b41b8919305160fe41b981510e72001c28784bf178a4c8c06084cc86e7001c25f850f07fa0d241b943fda95a008cae884bf0a1e38748e4800f0e0d0fe60038fdb08b6143c25f898b06e70ddc99187de863b124456e429b8a1e12fc1fc8006829b001c14d814d0a1e12fc99187df06fa43f4a7a414d86e605340db8a23053605340db87391425053614d814d06390fe699187df21f9053614d8739000e418428684bd0a1e12fc55a86010d964c8c97c878b10fe05321b9c373036e287a1b9c29b1796417c554431d979e417c556429b863a0dcc1fc8c1907f20a6c0038abf18410fe66a7850d0536241c5fe80070d8e14341be88930fba1f7c845881b1c56193c9f54379a4de4332145c17f0e160d94145431d863a288c18e8a1f06e20dcc18e81bd0a3e12fc287817f0ef20de437987f707f23dd43008a1887f30ce4500437997fa18042ff8f750672284218ecfdb0a1e12fc28f846d2a6a114409e81330d360de430f8b6b122a0c744e843798a1e12fc1fc43738a1e0dc41b98dad03790dce0db8373036e001c830850d0a1e12fc991878b10fe2a8c55487170c0205321b9c50f097e001c99187971f4a2ab20a6c71b0d1e4b148b54007829a001a1a6c6bf264e143c25f846d0a3e1bfc8b290c501ea0d1430e923d200a06843a14313861a0ab4189431ba27a42fa189c50f097e1a6c81791c9115a0bac005828704fa183412542e18182142c1fe83728517143c236851f09ee253c19882e106590536189831b029a0a2c23e8313002e0de44a886ff29c240ac0a883450a9905361bc831308fa0a2c00b814d08320a6c1a64419802e34148718c5e86f30c4c18d80170832171c23e80f919ca0c4c145834d86f21f74833834d002e03e467288030316030466e440d82a251b42064313802e30742f2801712a20c4c5e645e5802e307420c80170bc9106620c828b05c7143c6d642e185c20b8c81745e5a1ca307a20cc47d002e106435d8bf88b8f0d4c60f447d88fa005c5108823051516ce17482eb205d16b670b84350ea50ff63ee87e320ce1ffc912818a87f30ce448e43a58d7e4efca70815b0a224594248926c869b0544a70431b851646bc00b8bea800f005c0038c0885170d3400b828b0636569c555428b85160ff21a6c28b069a0e9414580171a02316c43d86fd211d0d361fc8525069a05fc2d68705000e005c351851308da1afc19d872b0c161854789832d069255d22d6c007002e1a8c289828b069a34041a986bf0e5618546678baf0a16031486e837709be53121fcc28b0b5a0e94187828b07f216b600b8d0121ca33fa268c43f0f3102061b2870b02fe47944a483391892173411f824105a20b4c040848a85170a2c0c3831a85170a2c6bd831a8517134400b828b06a22aaa145c017127a0a2c5e64515a3062bf2268d57506350a2e385834905120c6c00b834d06e205fc44884bb172220b4875816d00e20a2c5ba8c49067209042e682d3061a122e8f28e870b8e2812145c70b02fe4794144801705162c4c74385c71e9d0c4e37b81770a1a001c1bb87db0fba1f4c833908b06260c542d98a0f216111f600b8cf08833005c555434d86360d345c888291fc2005c5c5434d802e0d3420c8ce508fa0c6c25d8501002e557c0a6c14d183d11f61b8834d038a005c6728e95297e0b0a20cc31b06e2005c1a681c511a633945c888350fca25441bd43fd802e307a1a6c34d06360e9418783f9802e1f1460f43a59af6005c3e28c6686d70d147d19132869b0c6c1a6801712a255d21a6c70b243a2ec45d986d701ce1e6a18dc01718210a56073944c848b0a6c5124017852a005c12286b9205e056c9df850f098e0dc49938fdb092206f40998139027a46ec34d926d06120ba414389d111990a5e9df845108ae3b5c93691bb0a8e152420c4295a0c209140038aa4802f091400b8295052e0dc40e08371278a0c6c1b54297802e0a54122800706e25584184847d052e2fcc18d834d02e2530c8bf8786869b) (ReplayFast.packedGroup 6 0xdc4365841921fa0d2c0a8815302aa1f6c3ef86e1222e206c875868f05fe0c0c99691a120a20b240f5820500aa16bc03881f703c20bec11b827504ca0aac0e28d1f1a4639e46e68e8b08fa00d404c8399212907de02d800711d61bd45ab4081a7be0dda039c07306020b942a6882d21d6206c37f8345000e12f400b837120ea418c04091a1229e41440a8868f069216bc35180711bbe1f0c8998ffb24da002418681f7046e0a240c342e5852601cc180848b0dfe0d1400384bd00b6005c5e48931181e1b2c8308aa706ca31240bf85cd06d608fc44882d10d46453c28e87810e5a2c3c3bb887303c246845fa85af05ca016c1b88a1d1f5216c21b5c8c719da1bfc1a2846d0a2644cc1b586170dae0de4a3e448b8dfe0d1400b8f0120560d4634791290d450c0603983010a9a20b487580170f8a453c0ec8bd0860301cc02d8017182a2f2467b81d9a78a1a8a040c54d105a43ac003905100e212f440d91a10b5e1b2c4149117002e0dc434f8303051207acb28830c80e702042a6882d21d6001c828807120c612f440d91a10b5e1a3c41491170d964cb483a815502a6054441a87e5049a005c1b8837d0512126418681e1046e07ac18082c902960bec3e5878506721d8c3cf87bb1226076403982a10cc2197432b892d1de63bdc77c8fc51c4501ce2a6882b20ce1404083807321320642040c49300b6005c1b890611a1a2a9c5e4829306ca0ce4624817f0e160d442e6823f0482224465b82d3091602040e285b1021e017496744938da6124c003854d106a1f941be8289105a43ac40d8829222e55d40f084bd0d96454483a90632342414469781510d1e16bc03883390fc1124e02d80070d96305428d835321ca458486e955d0dc227244e587db0fbe135c37d86f902a6445c23e881b0926159c9f546d386e2005c186469396ca530c5e245e5893a522a2cfc64f0dc9133e02d8aa6890311e40d743a586962f221cad26d050d0d3660a8931069a304a1bdc6f326150b9615582e486a3234c5d8921d1766312465c81c4867b0e8c6ef431d976248745d98c4901ce1b5c1208644852f05fc1b2889101020c32122c5b121f6043c0b0863b1d61066e283850b17e50536227873280b741840cd805b048a193400b814d035e22ec45c82968337016c122819b063a0d448d7833c86a3438c559431d829a005c351831d03350cf68718aba863b2dbc7b64245833614441229525029a005c3518921123e0a5a122c14d002e1a8c1228df1113e226c14b4245829a005c3518245126e24e414b4245833643fc871819b235e053400b86a322521a3c7808f6d16d628a41478394831b0ba46df405b80b60cf40bb819b063a053400b818d035e221c38e90670d1e1f7486294b72c99016e0cd851100b654d40c6824515ad0cf60c682450336144402d9535002e05340d791290d1e3db4559431d955e09160c68245029a005caf681ae848b016c0db819b048a41940cd85112a4a2f0a122c19b00b61444a928bee831b016c0cd837108b643fc41b849d048a0c3ca45818c848b016c0cd845b106e127487f818d129243c431b8633153a46bc7b688c5290d063602d819b21fe14441b8831c80b7063402d8245029a005c351819b02ae44a48a7868f0efa4314833834526be062a122c14d002e57b4351405b848a289402d8b6b029a005c35180bf02ae5272122c18d067a09140a68017072a1a8a19ec19b029a005c35191af1e021a3c5fe833d275628d219ecdd302ee30f218dc33d2aaa536c7d1418d83360c6c0c68b6b00b60a3c14889df113a287c1a6c3650e69063618d818d0a0e066c403833d02ae429434790c5048b091460d419d833a167a18dc19b06e20d341a483510676405419d94db16d61cd4b06831a86a30d340c685070336144419e8157214a1a3c39590c5144a066c19e81570a0e429434790c517fa17ec40380c10a0e453c5b4877d1e96110495a434d9b92063218dc33b174d0a5e00381570a0e429487184b50d8e0d4c6ea914f1fee1dec396888d222e21cc84b957d10c21b9437d86570b220a5a14dc8f9279d0a5e10186928337053400b86a319ee066c14d8aa10319066e14b8171031a0d440cd879721d61b9c003429785360a5c6108a2310422ab214bd061031a0a5c14d8aa1155a03e418d946907290c6e0bf870b06ca4794a56802311a63d3c6d68531072a0a3c68588cb16d50a6e2f2818c852f06342f28c20831b053400b86a2829b001c28784bf029a53840a8818d052e1b1c25e8abf06a64c8c0b4888d0e5a1cdc439865727d50a5e00384bd029a53840a88371052e0e945fe850b0636053414d829706e20e945e84297853606340a694e102b6054435f86d32c9212fc287834d17fa142c2409525036e42d4311854f052e23ec144834906f61f7483390bf187912060a686d3069a2ff4285829b031a143c25f86bf09020e8ca708151099e28d485f90670fba1bc2267c00701821104907877d26510a6e9e2814c831b1b4c38c829b15521c6487186d31796001c38c814d29c2056c0a8850f097e1afc24086d30e5649b4a9293230f16223484b88f709be133c0c64719829a1b4c1b88719074a306a38cc14d0da60d3460d4717a31a0cb2378c24506f91b861bb8fd91f3d1b4e0a684bf0a1e444435f94e1090242d4174895c8abb16643184037806e1572367c5512631)) (q (ReplayFast.packedGroup 6 0x1fbe08f8ea48fdb03f478347dd84d64132091c05d02451bc61ef86f08543197c0828f050542402c770406180c208843ee47e5882a19123f1d53f29ba1aec2b7856d1e223dbc7b08f790b46085402683d32a6e1ae41dc428b8b0a09ccae58f77062201144aa89610fc23cb481f81f9041e3dbc7b485e71c6e3c4432a828a8fc304d43efc27701a51cbe39780d28f8b049475247b984c24002204c4091ec21e6e1e98ffa8c63105431846f18ce21e6a373c1271d49001606982711dde099c796824d0a4e36840288f6907ae13543cf87b3000a4dd471b400581a609341388eef09aa1e9c413879f0f6640242b882671e5a1ab47bb80051e2240d410b8f6e800315ac2ca89411086211480487a103da00046c0458fa6e6000c6c0455d8bd21a1222fcda11ec20f760168569125a4bd49b3408d83f200ec6a28d49025e411c796845f1ede080c78880612afe02341ee944688bf178c09783df0fba119422f85f900c2193433884151c6e3c447bb898f0f721572068cf4300763dd40978f511ec215bc8238f2d2c821b9c1ef80d11ede38dc32e898f2b861edc78888470b72163c4e646e7807604bc8238f2d1e863dd4232845f082a1f1471b86f1131e3dbc34087b70c721d3c4e686e68de3193411687dd0ce201843788f768fbb00ec0978d108fb7100c3f647538cb63da2068cf751ede15947a1865d008a028c08e80d104d63cb42f186fb1e2227047bb868126ce16442318843082a56fa37dc5950b72209ca9e43d79dde36846a28d4903f21a940fe867d1e220774a1e42178c9e4d92028ceef1b4235146a486fb1ec201440fc86a503fa571c1eb943d1e210146023842f0ae2368401584d50f4a1e9c3b18759104e1d4c3ed85470afa3dbc32d86a100f63c44028821703e51f6e0238da124620eec260807b00a2014c02a8e371e2240d48468e4a8ea703e421f84431fa21d4c30446fb9dde15c46d0802b0df616b23e5c58504e64a62091c12301191f1601f805d267a08b4046479d82723a923cdc59d045a2e523a9c5e31e59134e269827c8e9b093430646e18132025c3708f2c8e733da47ba868708061ce239dc58324611ce6ae38f608e6f04647524735826e3a92399c12b1d491cbe0998ea48e33101c2048f6907aa3d8238bce4d1e211c3e37481f48df71fbc3d281de84673dd479685e303f20934119822504323dbc1428f111966165480c8e368df3498c4aa85ba8deb3fec7b046f19e22177c49146e793aa3c42370d0831c6d1b4e2108fcc8d3f07f458045f7898a23d22d8c5f72a29166e6538cb0842f07e4118822f0446085c7b78da11dde3c442b590c1260e25022a6c3570699152e12a8e0089a717bc269851da076092a26bc5091c550fce5618601159d06661f98cfb033233421f9c3f3175a18045cc42f5988a336c54b8ae085e70bd417994f0899f30b41d58ab0892b001c285850d1909064e2839125102a203c3c8887f0326137ca294493800e2fcc4548c92891b001c56588a91585122e6148c2d0d3230ba242c25b1cd911f675084951cd9106612682c287e7180c3038ccc874b080476243998a1e12fc990437d8a9656d21bcc3790c0618146424379993a181c640437782ee0bda088c007017e031451c40db82e2036c246811086df16bc242436ba0ae476a1a9ce091e850d3e0b89572869b47c47ad434b920e3092196d5d719190c7e51b807916590c06646862912110bde21982f685ff001c5e042e58e1e1c5a13ac2af066a4c120fbd09b1b7507ae37986f718cd061e0038bd881d3001c5f0408188660c7a039d1a32646223202dc00717b900d60038bde8043001c5ed401797c6001e830805b0042153441a87e5002e001c01a957506923e6c544833b296e536c39a8aa880b700842a6882b000e00d45448aad12a62a8a010c007099d005e0038017069e55d200bc00706e20dbc02d81c103d607dc010833b1d31001e0398007010203a4aba854d106a1f94a5b8ad3030e55d41a482930a9a20b487580171af6453c48883f30d45061e2a6882b1af62f3c4a98bc481d3001c01a8d7b16c90206003957522a234ba003c54d106a1f94416800702fe0204aba837d0692061c38591e5112209d439a80e884eb0a2413a8ed881d3061c3858007010255d41a4817f1122153441a87e506fa0a24074882d21d6206c41593cd20a216bc0388e87162a254c5844187810205fc2a69575069220b48758d25006a005c0c3870506760cb49478e91059b453c35141878a9a20ac8a88c2112a62ff2040c17f0a9a20b4875881b006a001c04083650e1622449e69051030e01c42d78289041a3a1c5804081861e00d43e28b7880e701cc0404265a2462fd2040c05b179224bc4998007097a005c1d28a4b11c61bd4351815118261f0c5f4407380e61cbc6928035000e12f402d801702fe1c2c0408c13069a0ceca2c8979232e4a3c0ab8e910d45020602d807304ca05fc1b2870b112200d400380810512548c13a878b10fe567c5fa427582fe12f440d90eb2342431c2d78e868103016c1be87dd12a62fd2039c08100b601ca040c30f000e016c60a83530101099601a8b7083ef016c57a90e3157107aea28859b15e901ce5e490e3182900d60398d7b006a1c440398007097a1b2caf690fd06961b843ed87df222e206c87582ff060646841669050806b01cc00384bd00b6) (ReplayFast.packedGroup 6 0x23bc2b28595039209ac1778f2d0e4a3de42f1953d16b62104adc42a19e863dd4126964104be034670092551e3d01767ba8f430cba0f4201bc02b10c23da2014c1cd1e22000c7a18f75006e00a46d0805d1622197c3298f690de23dda02ec0291b423dd47a183db000600dc5808eef050e01747b483df025e1f3a02ec3db00ba0f643ed8f6080bb197c59f402980063d0c01b8f7507b6001c02e80291ed2017c7bb88f507a63d840688e01020e242476e803281a300a47b4800707b600dc02f8f77160209ac79685e3011e38dc210811d08c5023e0808f0e8053015401b83db000e197c0868b53111e0a9c7bb87bf11ea1d84401807b0052443c5c8405d9eea3d0c1ed803700ba2c0202fc653111d017602a8f431eea3bbc13f802b09aa1e7c3d290090ec6537403d892d1eee043471b859d0da63da201bc1fb04023bbc6d082ef05da0b647bc8e5f1ea61a2402e86db00be0f6401b8f6080bb397c7bc85db07b20f847b084870901000e7a18f750c9a000c36d805d1ede1a1c34085950aca080c6a585b71c6e210c80487b3011e1d4c76680d11e5a5814700408f9066368202ecf431eea001c2e583db00be2c042018da108ee19c47b485f9050e380401f8407054238dc02e808e8bf33da47a18f750bf238dc39c82a08807172c02f83db0c9a223c7bb86711ed2043415387bf0f461fac26a85ad0dea3bba02fcd491a8a07ec1008eef1b4200fc37686e9011e017c03140038c9a3d0c7ba80031ede1a1c34085950406100c3a980d11c02097c58082831d9a2a5471b47539e86080c7ba80071dde0974580827f1d9a38dc301d00313a9100e32680031ede16547a1820307a236847ba8565080617667008107004e1aa2201cf431ede080c7ba85650b2a19342dc8311104e3cb4b2088e687a336847ba85651e863bbc12e93090c19000e7a18f75000e0f441ed80031b4211dc2ce86712a923da47b08403054238dc3f78f751e860f6c3388f690b3a55247b085d9007e50722eccf750fb63bba23bcf751e860f6c580864d000e1a0c7bb83df2aa238dc09185f9007e0a1a001c3db1602193402a888f1eee19c47b4810d054e1efc3dd87a30ec21ecc26a8eef113e200c03d8e01000609ac23b8f2c87b7093412f825d1c024e0c77743d19e8607ec1008eef1b420bb401f857f05de397c7bc83d118fa55242ec8f6107c211e424386a287a335246a283df0bb21e741ed957f257907fe801883283fb1ba4376957f07a202420e6c1ff1eea07f40e6890f0ece1cd41578b0127861d4c3018b148ea738041578b01018a2d12131c0f900aa01ea0e6c1fd000e07fc7008f111eea243c48888011c122ccc1318da1039a04ec3a98f6e84c7009c07c800716662cc4484875d0ebe1da43f480331ec23fbc12682631e5a026442580c71c6e10f40948f68922307f40ff8e011e223dd4777956b0f4a1d8c3b380f91226242602a889a8ecf243c4004735800e2c120fecf751e2207fc7008735121207f410280271dde3dbc2bf8ea5122203e409e81251ed238dc203809700b23ddc4038f2d04b21d9a42bc39105891cd642b81ff1e22247c6d08735060e20ba48fce011eea08147b7867d0ce63da47bb80591c6e3a941c88125038924266d087351211215e0ff8e011e223dd4487891110ae244e39a8da090af07f41028eef1ede215c7bb8ea5027a04947b480591c6d07362bf81cd10ae176cb038f691eee0f64796865109c63d82488ce090589243e00381ff1c02242415982bb16ce03145ea48eb98fe015a34fd28f0c8e412c8fa88ea83ff07fc34f87b704ce3dd47bb890f023604d471b8f69251e105c32884291805243e13382c08d3f07fc484811b026a04b47ba8f111e5a38dc7b48da1121e0abc34f8eef12c23dbc2b282050cb6570a34fc2570d3d243e7888007025a36847ba890f1dde09c4a0c8b670e4a0de2487c1fd160924263ff882f838a3a920ffc1ff0f6e099c7bb8007105e046c09a82bb1c6e3da4947841708522f5a417c26701a507fe0ff89611ede001c4848135025a0aec33f8da1105e2c12484c27101a507fe7048f751e223cb4777800704ae2c145ed8b6703fe0acc7b78a150cfa3da421f8bd491eb15fc43248dd8b3a191c32188dd0be647bc43248eb8b4e109a473c5e32a79238e8808a16919f233c7b548cb91963d92468ce351b6a0984710485b8d1a216c3a148cf9dce095c79348cd97e2286421c8bf491973c9412b8ee4918f04cc27485348d3712fc34d48c5820638a245dc451137911ce0e790e90d5e0b6423948ad8026002c047451d929e0c9428e4893915a224a42bc57f10ad22e68e781b2916f18ec01186370c66422471f8706915b04340838df6913f16742bf85d890c7218c6ce81051ac1221e4438e1a913b00fc9c8489b804e01ea44ac58b07a63f6a449cd57021636aa447d00329b9221e0808d728e1f168c376870e90ff21fc6bf820d1dcd21fe10482071b3d21ee00180de90e3287c21f8c0e90db15c47f684d490c704340808e3090c3043442948478202214a41dc8470b7120d613182c08b4b1d3c41944cd8cea133436995830b4a4872417c20513a63c4240ec9991ec1201e13185f5114d200e3f58761006614bc7b083d31ed1200616287ff87223d8a3dbc5f50f6d1fde029810301bd1ede13392a483bf00ac2b890351c6e40dc3db87a303bd))) (q (q (ReplayFast.packedGroup 6 0x6545d88d58806f07e47ba8f4304ba15c4003864d006e1a1c0ca8e37011e029c01d812f019d027e02880071eea3d0c7bb865317ba3dd40288f431eee194c03081f91dde097400380010d0208846d0902109a901867778f7500a23d0c12e8001013e2c0414380611e864e2c7bb8653162101867ba8f430ae209749c58f770ca6001c030408f811e368204fceef01423d0a047c02b108d018634086831676112c0308e371ec236840808de480a33bbc0288f75000a027c3db8e01000208646d081f9011d027e000821b1ede3dd47bb85df0c9e077c0ff82a9056a027a0efc00104363dbc7ba8f770c9e07e400281df04661ee470042339eee193c003826701a64a3c08d81351c6e3da421484171915077e00382b9055a034c0468b6680a33824028409f81a602361308e0080a3001c58280011a7a4dfc35240059eea0004046800500a23d0c32e8f6f042a34f2028c005011a19347ba8001041e34f47b7865b1ed238241078f0d058900160468f2d1eea00047778257000a3d0c13f865d1ede087c58082071a623682002ceef011a3dd4000805103f2086c10c8f6f1b42193c7bb800505520ad40698e01011f100c11940059dde000402882191e5a3dd412b800716ce0a14155800517b501467048f2d1eea3bbc12b808d0c9a001c0008b67050a027c598808f1eee4ddc162813500a23da2047c257011d027e0038f2d1eea3bbc12b8b67050a000404f8f7726ee34f4352409f9e5a3dd47778257011a0004047c64f0ca23dbc7b4806103be3682046c001013e084404f81f9011a3dd479685e3000e000477782570ae207fc7a1821d011e3dda10ec29f0f7e1eec3d187b30b1d023e10e81f91b42023c119c1951c6d00de0fc8007044219c401b8da084271efc3d190d283ff07e410c82a9056a0adc6d08a0b215e21b204fcf2d000e3dd400081ff013e3d0cb2082130506091c88a8e37131e08cc3d98f6f0f760a7c151820d01f2441c6d04247813e00047ba8f2d03fe3d0cb2082130506001c7bb82331ede15942c88247053e20ec3df42479e8608346d080010e662272119cd3d0001084e7f78b011ec2084c9c18f1f1ede151c10693811b41084e2718e0083ff3dd479680011dde095c04f8f4304fe2c04050c207041236846988f6e813f3824046c007000202340fc809f041e08541098f432c8236845b3808f050638dc05089c10d0e3da40868737147d0286340805a813f02347ba8f2d000e0004777825716ce0a1413f8219055a0aac0028c98811b3cb40038f75000207fc1198f432c822d9c141809f222a38dc4c787b30f760a7c1518101020a36840468f68813f07fc11980072c822d9c7a18f2d1eea350c6a380011eee0bbc3928f79048e326464e85010e2620bc07c82a30f761ecc9b980a1013e1f644148b90848f0a0c6a48d450d021a0c2d1857f1a661c3c20f81b0846700049c581ff1e5a016c0038f750466380412c8b67056620ba119c96104e219fc09a82bc83ff001c0008bdd000e3cb47ba8eef04ae2d9c13f8285056606c40f741cda716501c42641c790fe3b446c8820b1e79017e43183d91b2100a61268246800300a418280008053001c7888f75000207e402f8f6f00523d0c32e81c71c02097c5b382870452001c6d08107054e16943df41c780be3dbc7ba80291e8619740038f11000207e40e381cd03fe09aca7d85ff01f2093c71b41ff9eea3d0c32e85651e5a590415041cd838e017c7b78f7500523d0c32e80071e2200040fc8eef04ba180c71b8117105d071e02f8f6f00523c4400081f91b4208dc1888f751e861974003964103fd00a6000822f0002368411180291c02017c7b780071e223dd400081f91dde0984ab58b670f4e0ab415582850eb2209c20186a11c6e3da40e68f770c9e1aec06080028053017c0038f75000200a4096822500763f447778f2d04ae08cc5b340299ede159478881f9005209c4022903f1c6e071c32d954b1ed1071e2ca95c30b723cb442187b720124d847bb40299b423dbc78881f91dde071c327865b1eee3da43db86ad1e5a00a471b41c780b60ae415680d2811f3d0c0038f751e5a59042f1808e80bf001c2318f431eea017c700825f00022d9c115828680bf118c7a18f750002017c32f8f690456112c7b08f43000e3dd400081f91dde09740e387a10f7a0a74091cea501f2071202fc22b1eea3c447a184771c6e001c0fc8eef04ba2d9c13f805f046a368202fc57104ba001c015805f10a63ddc0868f690ce2048a23bc00703f211dc777822d1b421ed40808f2d054a1efc3a794dd0fba3dda23bc00704ba15c414f87bf0f4643040e38da111c23d82231c2310001100eab583f98f4a0f863b1951c8053095c01443dfa01e53721ecc8c51e750f464438e8c839b133494e41c989aa4c1c35041238b3a1b4a02ec007142900a6425879f09a9000e0038a3e800307347ba8f111e86000c0148f6f0cba080c02e8001007e072458083d11c020a0c1ec87ed1c6e3b340918f770e320fe21eccf43040638047ba865d1ed2042c78389fb0fde38da1e8cf431ede080c5808f750cba00042b2826b1e5a0a862f186fa83930734788800300523dbc02e8f431eea000401f824d2c82097c0f492551c0100067a182031eea1974777825d000101767a182031eea19742b285951b42017415085d904062c0402a8f750cba) (ReplayFast.packedGroup 6 0x3cb42dd8f0f053a150410940a380023d0c00380a31f66498c20a8e011be60a9a051ceef1e86001cabb85bb08960a747b095d30f7d019e0008f431b4238dc080805303f2019c06b80a30b3a00042f48f43000e3cb406f824d0b76186c0e781cc81bf07b42a18f0e80cf3d0c00085e91b42040402981f907b2019c051d041011f001c000824d04de09b40f6829d1c023bbc29f94cf0f7d019e0fc83db01a10066704801880a3040c07d8f690fc2380201bc037000100b600087e11c0209541fc8f568033368400380011e8600643268067005a081c1068eef1ede255433586771c023ddc7b48051011e38dc12b8f2d0dc6179c9be8ece811f19340038053012e105c06f87730eda20243dd82a3018a111a016c067005a023c03380190c9a3d0c6d08007000204040518f7704760a943df876101e23dbc22f84c904da3fba078c053000219dc1ef8f6881470404029864d000e00043368f6909020f7a033c0190c9a3d0c6d08007000207e423b81951eee019c07c8107021a38047b4863501a619dc7b0824d04de09e47b785691e5a08747774067832a3ddc016847700ce07e400c864d1e863684003800108063dbc342859108de001c2f38d15054a38043dd80a3023a209431880f0832b11dc0ca802c88ef07e400c864d1e8600b46d080071c6e040423b44c99dde00ac49644818ec61f041524477854a1efc3b0892d005608447774019805a0c149c283051e86368400c8f6f041a00b400380011c6e04049c58f770cae117c15285830f7e1e8c11d84218842000211dcf4300023cb411d8d1512aa3802237cf2d08c7450c12b824d02be3bba210c5ef113218743a68eee883f380412682a7812e16fc80b40d19e86001c0008f2d013a037c3b687bb053a4fe42dd4019805a35246a280010b4615e400c81f90e1e175200cc02d0b46368400c80d1054e3fc4201c21f00590a9e7a18f771ed2196400085790b4638dc20b821f169a3edc2eb40d18b46034471b821f1fe1034600c8f77000215e42d18f43000e040410f85d704b61d8c3e0829d049a03444aa861d0bde08ee7a180071e5a16ec9aa40198002087c00c402d9b420004788802d08060aec337867b056e19e47bb8f691ede081420f8e3721063cb411d82a71c01107e08189f0880700b43268f111b42001c7a18201083e100c7bb868529ba223c804824d0f760a94083872f1c01100e7888da1005a3d0c20f8f6f0b2a08043268055000e00043368f69021a093c71b840303d9107e1008007000219ac33b8f77073e3da211dc20500021b84726823b1dde09340628fef1039102600087e11c02368407d8e6087c3037c1edc41508b900b6704802c854f000408d87de853f00043f08e0126ba0f843d7402d860a3c446d080071e8608041ed829f1eee1664a6e839f0f561ebc3d88f690f421d8c413802d1ede195c44782a70ac64d9a016cf430402015400380010af20a9c0f680f900590a9e1268bb901a30344000429f9e220c141ed8da11e86080402a800700020a7c7b78595080610247b4810d0cc20a9c92683de8813080402a800703da03e497841eda02607b2201c24d23ea16ec01c86e2853f3d0c1008055000e00042bc829f1ed2043415489c707bf0004297807b1c0200ac4aa8eee87b736847a18201000e000471b810107be3dbc2bc83db1eee53741cf87af20123da43b187bb04b60a742eb83fd849a34a2068c72901a237ca1efcf431b4204041008007000227543d790090ec61eec14e86f91b42547470043db800217a471b8f431b4215e49b7901d0b3a0f6432280d7099217a41e08427247a3ad41f284fd04661ac49cd943087b3040410080070002096c3b187c1053a0e861269040873f043413342a980020a86126923c805b000423283d31ec200b403d81071d4a3804931960f1e5a09e48858eee853f17a42109234806f00dc30f426b8af2572a133c65907bd096e1e9892d005a3d8212bc26d2285091e0bb964483eb3e8c06940199a6600642d190450af2175c26481d10bd211bc9ad90e903e908ce83684fc844317bc1368585114d086671382551c4107362c281cd0ac107fe0038c9a83bf32a465e41cda90e0ff20c4cca50b3505ee048941d099201041f1415f8ad600ac429414b82be05ea06bc39f07421d5a04fc5ef013e213a068c26d0bde229a050cd2b1a72096c68b409f8e0a3c4a030cdbd1bea11e46ff4051912636446f381091e7500de5a8803709ce13c406b40378c3a17b45a840059e42371a000c001006e0844000938b000200dc0028ff51e863dd47bb865300c22c440008051011f4e1471b4051806e001400080511e2e3dd40008005006e3fd47a18f770ca6001c028808f049a09ac70080fd05461ef441c87bb0eda1efc3e3809700c207347ad82ef05da0b647bc8e5f1ea615b40c4814b2a7e0d641ab840719fa037403a8528811f3fd47a18007127e3fbc71b8f6101a215bc329825f01fa277480582a280c33dd47fa8f431eee194c00386810d062cec1ed8d311c6e368408082a30f7e1ef43a788390fc60c443cd960880a34e2c7fa8f43000e3dd47bb865317ba3dd47fa8f431eee194c00386810d062cec1ed8e3716ce09ac70080fd05461efc3de874f107234c46d084090fc500de030830500c23bbc7ba80511e860974002800700022d9c14380a7013e16a432480372096)) (q (ReplayFast.packedGroup 6 0x3aea109c195031a015c0cd8467032a0d04199833f1a12336c1098c6516d6164c0dc86fd02ee1e1c66183750bee339a0c6c25701821a8c0ca80f9067e063212bc19506822fcc12b92b919bd095e5f9819504ae065c19992b905e9095e5f981950666095c55a881315c1095e19f81b901f2034c8118b6a832b001c12b8ca1032a30b437e8c8302ee466c3c3878b0f1a1e44407877718ea142c28d82790d463f6c217845508920c040ff42798182142c23385c709c20dd41d183fb191a3ee4908947084af095c1a28278831b034c0c64279800e0a2c2d980f901a62d9c06186a3031b055c0c6425785160654003825717c209e47ed8bc1054a14244838c72854b113c1708c6c84af2f8412b82791fb611542248e3905c2322a12bc257257230acae886a28517001c5ea4195800e065419d83391942327c3798c8305162d9a0d1cb67190603044c1898501f2147c0ab818b18ea1e2c3c684c522224b5440787fd09ca139c27484eb037a171c1528fb5074656b41e083f52072068c0d391f5095e53e434583308517181c06092cd09b6220c217878f1fb6062c0ab86a2832b0ce40038b67032a2f5430384db051610bc7ed4195800e065207ac0f51dad0f6e0038c9e87b3001c56743d785d626021cfc0df04790d2e0038c7684cf05c413342c7800e31ca154c4f12ba90a9e2d986a2854b320c2308c8c853f468c643425bac6e3f8c12d429d8dfa0c52145c6db04f34ae43514269944e030461240f18d3203c20b3c4b702ae059a133c4b71f3a055caf8425b887641c212bc0070a1a0d2a127c007158d08f60038a268477001c4f14233800e2b0210fc007146d010e0ab80431c9108764098b86842b2b6c54b8c3a842731941ad8afc84170cfc5b540438086372a0f6cad1091a2ac20e6c4b702ae57c472d419586762f820c9c5492629057e6b88e8f041639aa091c35d159d0476930897481e34ee442e40df82ae58ca06ec1570cc5035e28680d1120e321c61291a3111a426c8759217229e124a068ca45147222a451340c78d960c0a051c3a3013b1fe484594a6811f180426b4067a5a62f82028c1050216354201bc1091b6500b60ab8192804f01e4527400180ce000401380190f8a0b12000c02700ce006415f8da1006e3da40288f6f00ce38dc0168053004e000412682731dde1a943068d2d07bd01460478f771b42019c0138019057e000413b80511c01023e01b8f691b42019c71b802d004e006400380f10b3a000480e936f0bd215e406b800711ba191436893e1274a246411940379b42019c0008e37005a009c00c8007006e3c340334051800209a41398f2d1a7a1c5c7774037858e27d413983d6804f019c00c8da1000e009c07c802d1c6e023c01b8f6918e204241f393451c0100de0338001004e006400387e11c0203045ea402d80a20002013c0670032000401690831e5a009c1078eef013a0172013cf11006e3da46d08055005a07e40338019000e00043e28a3f147a0b0c21e824d04ee38043708027018e51ac44d409d800e0aac08d854b16cd00de6d0805500ce000401690831e5a1f840948e01006e39847b74037800e006400087e11c0207e46d082271dde28dc12a83d32a563d82016c0670032001c71b80a31e22086c7b7809d1eee00b47b48655082e31cc7db8c8a805b027403380a31e22086c7b7820f1dde15ac71b8001005a3cb41348f0d006d027603380a31e22083c7778da1005638dc02981f9000217a42d48645082a0344796809d00f634643ae40d184d220fa016c06703f200b46d040a39b4238dc02981f900ce023c7b780a31eee4d8414f87af1ed21d8c3b8841710f601ea051ce3700ce00646d080010146034479682690f6e3b2434f82c302822ec40e040d18b2a014c0008fe50f521ebc700828b0ec63bbc015807a814738dc2048066811f08c4033c0671e8600646d08007011e3dbc1068b04811f019c69e8da11e863c441008019000e2c14033c0190246019c0fc8f431b42001c00080a31ed2023c7b7866108c603440518f691e86023c7b7866103f2368400382111dde16ec0af40d18002023c0518f691e863dbc3308019000e368463983e70b0607e47888237073e3ddc1548b6701a209b4796408f843e00042bc80a31ed207e47a180191b42001c7888055073e3ddc1548b6701a2023c79640d180aa001c000829d03da1efc3dd853f0a861e8c3d990d327a23bbc13c8e008147019c00c86e700b9019e0338f6f1e86368471b810100a607e400c80070002028c7bb865708be164464c82a50b061efc3dd87a30f661db441284211e5a179c04e823d0c5e42a406e40a381463d0c6d08e370202014c0fc8007000203447d99263107e105420f40d18b5200042f48f430202014c0fc87e501a1028e0338f6f1e86368471b810100a607e400380011e22344c12785950cae07b41508f7680cf38dc0fc8f430032368400380671eee028c10a80df1ed219645ee40df8002037c2f78579023a09bc30e411d9e86040402980071c0237cc80b82a70f7e10543b0825b08b9028e7a18e371eee00042bc8da10202014c0038f1126c2099c2cc87af1ed207b43b18771049a096c05185ef0c39028e796809d07c1019e7a18da11c6e040402981f90032001c00080671e2208540518f6901be498c0a180f1947e28f421e8a3881bf3bbc7a18101000e) (q (ReplayFast.packedGroup 6 0x3760db81ec8007023c06880170006065c0b881bd264e03745f981af143653648cd83492be903760cb81bd022203d40cb81bd034617dc06e4111800e320c07ad2e706925362001c00301e3001c2d98bd881bb001c63a400381e2023c0038017000629044f19591073d000e00180dd01e2125448340f181ba023c003801707b20f6c5219591047a30ba06ec08f000e005c5618c83190a16ccac88bf301be3092001c08f01a2001c00b81ff19022b2c00185b32b22324c11e8c2a811f034436d80dd220a1b6c068808f01bb16cc0d7408f800e037404780d1159603c42888491158103c600383d907e603c2047d539011d037628380d1000e03745658ac3047603d4288833b068a2ac45b58f950f1a1ff4a30823307de087207ac0071586141c48383d881bb0374003816516ce0ce408886db01e905960688017049a0d1c069861f2a420b0c16f862a8223001c0b28699190a03761a28b6b02220372091ca8f172e4a0450340d181a2082c00b800702460f5c12385cb12d5048e0038bdf0246065c8c991050d45048e15384670516001c0688b67068a125419c8017295a048c1ec8ac51562217428c83ef00ce202a091c157096a001c0688b67068a048c22d81b7056654e41a5885d102a1cb45bd816b0b5e01c4343827b0291048e00380d116ce0ce41a280f588ea001c0b2848b0d3205dc7a58a4281a303d40f58057220a03d4183812301ea005c97080d115b1048e07a81eb00ae0d040c3801701a2048c0b8912117d907ae07a8341066607dc00b4123a5c203140168ada81eb093400b800701ea048c1a391af125231d20d1c007065a2902091c007002e09a409186a312ee091a091c017067603d41268007024644140d141239042048a0d1c0071182091c5664123ab220f6c0d18a4081eb1b6c0c3824d000e005c09183470dfe46bc0f580f521fe1a8c51b8007184608f60bb8f4a82471b6c0c3801704d2048c3514187802e0a2c970827900ae08f48828017295a008c56f88c9030d08f611e828b04f24ae402b427985160ccc00b823d0e2207de1268fdb264e12fc28782f32c1e0e3c1c181f684d3143c6d69192848f005ca568023030f061c1eb423d85160d045fd421da9022b1210ac34316d5084e764885a83ef07dc3a1885b1b621c24310891483ef19b4764891483db478422892db002e0f5c3688fd309d21cfc33889be83d714442f29194832b0f5c92386b320821c8a07ac4bf0d7e03d20c3d07305d60b5c84f40d782e20daa068c38d25a9019e37b81770fb100c635a8fff1b99005e033830700ce001c00b93c90062034422b8c7881a3001c01880d115a2321c00b8511148a575c647948118f103460038031190e019c00b8f3f148a03042d980dd192d00c600b80d70062001c1a285b316ce03445608171298648143c340d181a22fca06bc031002e144424840318062023e0038bd28063019c00b8511290246bc79f93c9085e001c8c883450b662d9c0cd8111006203746498a1b191230a430283ef048d00c60038a39190231ec61286290dfa0d647ca86cd2bf61e1a00bc017011e001c01885b3049e2eac64a403180ce023c018800701a2035c0bdc33916ce048e06280dc81af035c003937925ce07b2018d193006206540038c6f1f6208ca06bc00707b2048c97340d1800e3ec45614031a32606f496a8031049e286caf38bf2811f05ec0688da92a72035c0038c770de60b1c047887903ee31b206bc00718d5034624a800701a216cc5f98c951436241c64940d181ae0374003811101822d9c52180030672034206bc157000e28e46408c850de635345b3833901ad05ee033817b0b6657e40c38031892a0bac0ab80070612024418f82e905ae0b9c6b48d631ad61a242ba803082cb11fc40a879102ae001c38e818b02ee04445b3833904d100c63c4816502e605dc3be82cf20ce1e140c5879f022200c20bdc0670b6657e426384550b960c241758eaf22b612a41f183eb0082250c0bd83bb0cfe3ee47634195898e57e48c9845b27f6172c75784a907c64b7c4a18137294506360de91e080cf06541a08195031a07ac0c2819b0e8e019c199833f030a015c0ab8cc3172630e4a0080c502ee44aa0f5c06717f106360ca834100ce06345388067031a29cc3798a59032a0ccc19f8a31091e28320cac03500cf001c0c68067068214440ca8a452a6a31e20cac06706760d040c6819505160a9c288953503d6142c0038c73184605dc54b82f7046636a463641eb800e43fc119835b18450656363834516d60cec1a08007147208f4088850b0dfa087c28891af2902000c5c18a3a80cf065403381eb06660cfc0c280570426085410e860701e108560c280571026311a109c747198d07ae033800717fa328c2d98c97000e03c44098607139e30c2033c19500ce061402b92d3032a019c199818503361d1c0f58bfb042636a410a4213987633041bb8cb483d71d1c22d91b309d608540dd85fc80cf019c96982a680cf06540038067192a3f6c22b8c7680cf001c0334195831a0654199833f03d629d451a8a11153629720f5c18d03d616cc50d41eba5a606345114195800e28540c6c195073206540c680f906660cfc0698279018237341098195031a0ccc19f827906e21e0c0f581b906d2448a13cc0f901a6015c66e8c43173a0d6c6e18adf0372373212bce4f2b76) (ReplayFast.packedGroup 6 0x644017882d21d6206c3e991170f9a1a5c34886f7006204441a481cb1f560c5416585e30132031e9e690511f02031a091c39b08d2019a088c6db29961a8c0bb87cd0d1e005c0018111038a52c4415906709fe04fc09181ac827f2c340b7411189fe05dca58882b105a43ac40d86f7006217ec3e6868f0db6005c06b8b6706724f3482885af00e204441864123893e12b46e787408223419c0c880b503c20aac11b8281022222442f8849f0b6206ca088c4f502fa05bc324941281eb3fac72d40f1a54e46e206bc00701ae005c5f040d7800e005c06b8bde81b720ac4a9828a81af035c25c8017000e542c41580d992a62f5206bc007002e000c5ed40d3832e56a2068c4b92522542a01ac15b005b13044954017867e00b45bb8017066600d40688b91105a034c5c28a8b257206d406d805681a70cfc0688b911056422c83388290a2e14340bb86f71cb6360c8dc88850e360544347805701ae143468f80d300ce100454740d7867e06d454440d1867e0ccc0018baf17022a4c40981b52452435ca5e8056806b0cfc0018197215500c69a794b0805b005c016838d006a035c0188333006a0aec19f821301a20bac17480d3155900d61998bcf02e2490c3ca906729862fea018c031071a00d406bc3631559034617582e905ce035a018c38d00624cbc01ac33f0666084c1c58034817356f475b4035867e0b9c30f8dec805b005c1998035005a02e45e68017006a00b41c6837f066602e415d833f04260bac17482e701ae03440698aaa81af37b433380572736390a068cbf922b2164a05cc0b906fe0aec74a833f0666084c1739402805b03441998bcd005a305a068c38b0172034495c8057296220b419980d901ae036e91490d7264502e60688333036a02e406b40d9a96220b4875882b20ce12ec286817123b2064406c80b5218e04fa06bd4b11056254c55a40b9a96220b4875881b1056254c8338829222e12ec286833302e247645da819102aa02e44a6894b0ea1034e91490d7219102f64988706806b010c54d80d6802f0cfc199801701a600d45bb850b017a145c25d8b91105220ac833908b01b6280c0bb86f71b061c6c20084d90fb1036e45f8b64817b000c50480c1071a373201ac0170666000c01a80bd14e233fc2688c64817b28840628003182210fc7c9882b20ce1fe48cd84dd11e100d600b8333000612f401a80bd01b6299c4598a33116205dc2c9841d0f162984875863b14a2453c99481db07ea015c0a88381261e1b0406e40db80062a6c51694b112a620aa05ec333017a036c21f8799179d036e01880bd8c0e2a6c021843f09b5010e0018333179100d60018035097a005c199804314ce28cc53693471f7e164a01ac33f002e187c06280d30666010c01a843f0f32318470840358c3e000c67d81990069010e19f80170c3e03140698607071a372a00bc33f01b6281c19f80db16ee143400b864d0666000c5ce890311fe2e645be8043097a52c428b81770f9a1bdc02b8829105620b434786970d22419c8458d831cb61c6c05b80bd02a2054c0788d1f0bc21eb430486c9077a2142078c901120a0e0c3838b8901bb13041d640db867e0ccc06d800312e6296452d8a2b14aa52c40bb86f7105220ac3e990672116360c38d825904be0c541a48213148e0e3c78e40db867e034c81180d7002e0ccc1c780dd01b6310c4d0899f0f3210e466481db1955037662289a3134a1e6421c8ccb03b632b206dc501296220ac8338f951789035e0018bf481a3216428681770dee20ac833908b03221c6c047c25f0d6900c60018c12805b4f645c84017867e0ccc00b8057071a000c016861f01a6023c5ce8a0717322e6c5be94b108861f344158ead0d1e419c2328e5b0982054424383d50061023e6c7902314ad00b60168b76802f0cfc30f83330006010c0168017071a363a021cb77173a204c5be402d99a2296c66b95f31889005e6668cd529963102001c003060e000c1a08003002e061402b81bb01a20cfc01680d716d6023c5b5861f018a010a06bc0d10006005c19f802d0c3e061402b874716d6035c95c8cc081af06ec209402d97f2000c00b818500ae4ae45fd4017802e000c28f802d0a221bfc19b8343071a3c6410a85390a06125c19495b6811f181c3028d02805b000c1cc802c806b3624a1b402d811e00d4001833f01a6034430f833300ae005c97080d7005a2dac0629482805b034400b800325c2015c19980d7006a0cfc069861f000e0e3c3c19437018a27b401689ea81af2bdc57c88131575023e001910500ad00d60018057002e4b8401a817104ce3e74038878b101e171c1d1808f28e22f92047c00300ae0cfc068801725c2023c01a81711f3a1e2c40785c707461e1c7f0826700e2066c0ab80d70246036c2178a4902060f9c52c8a5b0b5e2dea06dc1711f3a1e2c40780db14b2217452d40db82e2036c05f8ccb1f8e3322047ccd72572335201acadf25722b82001c003006a0d1400b86ff0a220652001c00301e100d6047803480074414001808f01a203d408885b301ba093a088c007159a208c0d740f58006023c0038bdf01ea037456040f5802e001c047800317be0f5c23380f5092a54e42e485c1118623041ec8ae9252a055c1a48111156205dc37b8e5b0fae1c743c382c90d1e0dd484f926f15890446003817a81eb023c0038ac31906))))) (q (q (q (ReplayFast.packedGroup 6 0x1c9598bd883d7001c0d18b6701b7001c5f080db1721010e00381a316ce001c5e08b911056419c003804283bf1bfc0b541dba73e328a0e5c0170a92079c30993b283831f1c3a788888367005c1af94db0e1617344bc907d0d1a0b7416d823f093a22dc243861301ba2c7204ed051279a02741028f028347005c0d141af86c606d4af241a38a4e0064038819b89761d6c5c8419996362c9c8a7932929e62c82017c527005d019e2868066806313fc0184197a8722a620c4c18903bd0656287869a832308341ee418f8aca085a0c3c8951ff505f602b824e82f7005c899416f800622ba0b5c0172055059600b82fa82c7000c862413f802e3522091c5f51c7d035e10286a881a70cdc29540b798ce4f54595409b82a21f0c02b402f813600bc25d830717220c1460b882d1622206c875809d893205b204dc02f0a02034c04e8501060a0c1c04d80b681a70a2400b920a81372e4441690eb0a02005ca818b130136414205bca21060a1b1c6f089f0813b28941829503162d026e038800081334e140f7816123f1023e00b8392805f0d4c00bc003005e005c1a08020805f001c01740438b262f52017c01706820cec5e081770a02005c1a08345172220ac833818f02a22d9c2c981650f862f4a00bc02f0006304c00b8043005e3082021c007005e2f8404d802f805e000c00b8c15011e00bc19f8b71008605dc379800304c902560bb850d06b21bcc8d1888b20ce1f54845919b1b060a7442f871b016e2a32047c0d7005f001c00b808f066600bc04a408f824600be003808f06720ccc5b38099005e2e44415906712a62b0c1e58a38811f023c04e813f17810276047802f01322e44415906712a62ad41e58a12813300bc27f8003013a026419c833316ce12eca55882b211638ac3038ac301a6320a04cc09d005e023c0018099027e0704267413f867e2d9204cc08f005e09345c8882b20ce254c55a81710d2500be003813f066600bc04c413f805e048e047801717a100be872802f06660ce45b386f309fe048c018860717a9048e0178333013a2f7a017c08f1782023c19f809d005e13fc5c888291056426c8458e2b179a47ac8fe95ef0c4a0d242fd8b91105a206c091838f0d0216bc9e6409d813a0ccc19c8b67172220ac4a9809d06662f5204ec08f060e2f02047c007002e02745f1808f273e0cfc00b8b78811f023c09f4155a4862b8a047c4ff0dee12eca55882b2116023c38d4153aab22f8a09fc24d22e1048e126901e813b12ec84e94aa805f000c0178c13013a005c001802f182903660038ac881af000c010409d800600bc010802f0006303c0178043067e00bc5b8837b234a21e2017c02f01d2005c183802f067e2ddc199809b1a1231a442c882b20ce164c66f409b86664e7c5e7408f811e4ac204cc01717c500be0038017005e026419f833301362f2c19f8333013a2d9204cc017005e2f8c02d8099013a2d9a05dcbab157902765c88fbd06f5026e5c38b911056254c623409597220ce44158b6712a6321a03ac5b51c3100be00b802f097652ac414882b2136422c8d19233183500be00b802f097652ac414909b16d900be19f84bb295620a484d91a317c5005e003802f060e005a017c00317b601d401783d91722460c415835720ce30bc06b89ce805f000c03a81c1005e025468f809d097652ac415809b027e0ce45b3895325662fca04ec6d10d72130c0b18ef105d20b5c0b7409b897652ac415908b20ce20a427f85170da20c3c37b8d831cb642c403394890e360544347840109d220140b2409580ea12eca55882b005e025404e833901b22d9a04ac4bb295620ac84588291fc213fc37b871b012a490c56540959b820fca03ac095013600bc368959100ea04fa04ecc2b172204fc83a882b0d72130c0a88487184a0e8c21e86010139025604d802f0da23abc0bd80758d72130c377402588ea1bdc27f84bb0a2e2e449588829105620b40919067211643ac72d90b10e3605540a9856d004a376420380bb08022ccc4bf852900ce01d42358ffc804b121c1ce846d097625c4597896f2bc605b403a8c6b10aa00b401280950ed504fe9598c288137026c01786d10dda0ba416b82eb243a25146178947172241d48b6882b02ae30ac3fc908b1852121c61283a3087a1804a5340b389762e444159067027e05aa04dc02f05d60b5c04d82e905ce1bb43688523016626244c38b3522da41d40ab8c9508da4324243870f09d215f447090770e82175ca7381a51f9d02ce16b82e9029e0bac37680b30b86172c0b7817b972220ac833813f18dd05be243839d076e003c8b640b385d21bb406386d10a4611b4864848709ce13a41ce857d20ee3aac3a085d71f9e0f4c42a802d079e06a42138fcd0c8a156c01280b3016a4ac20b5c1651bb2324a0b2c13f17e500be0178bde81370c1404d413f82ee2212088c29321a1035e0b894c31909026e04d8b670612035a04dc02f0135031e0bb8b911056419c7ce8bd881370cfc1848bde805f001c00186db002e2f6c00386db002e2f84003802f0db6005c06b8b670672000c0e094b1105a43ac40d882b2116419c41487d3222e13fc28b899d06ce34745e086f702ee1f340918e5b1b06019c0e585e10d221a5c0a981550136031a017c02f0db6005c06b8b6701330ce45e0402f8a2e13fca588829024620ac8338e5b02ee) (ReplayFast.packedGroup 6 0xa4c0c040db9f9a191419385e90c8102eea6d853511ae139c2759127263e0b9416c8fcd084e510449d883c816703b47c88354813b4b9c53b408993de27b440689ea80c7027441e8d272afe018c04440ad840e083477a4023860e02cc60987ff060a02cc58780ad004602cc366830506be026419a94db0526304489c8057017606d447d81e52a8902ee14994db02fe287403c8be9209247cc26085af0d1e07b441e80352a82507445c40238166008c60a40b3804a02b601181a3154e0d3c60a409da6fe1d2a011c305066a0d84385907f0046004c04e817f0b9a03bc0b0827511220b7416d82d9015a06cc05d80b2813b0d8490d86d709521274385874300460cd483f8305289e02b40f582af0726036c05d81ed03ee20f45aa8a8316be027458341f7823e04ac09c827d1f9a109c273891c83db0bb417782d9224e43220f5c1bf103105860128b54815b008c83f801f818e3042009c01f0026002c00d80d080470d843858523004605840bf874324362ec425180ac83b739040e8c15f0412081c6bb41a18b6a303a0b0c02300ae0d8418280db021e486c3628161018e303a0b0c1612572304a0b0c4fb1bc1043e0638b0e80470cd41b0870b034217340b682dd05b60b6401180ef2436127424381b312f208fc09340ef8722234a059c335107a2c642608127090d008e19a897904820d84a6d81b5035e0abc07790f7021e008c32281610a8e3d5405941a1860a036c0e881a1060a1b2c0d18b0f063228720e8c30501b60c141b0870b289e068418282af0176068c58785b51e9a41241008f1483830abc19a8392817741fc1b080bb0bb506860d18c0e82a748ec9944133a9662472093c1270762011c0594127819e01c42c180b281bb22f44b240db8562005c1b0870b085a513c90d940729b605b41c984ad09521b5c36a8545037e4ffc0f38287023204ac62940d1a9b6502a05dc4c1060e0c1400b8f890a8e15ec46a80ba813b0db4063846d060a1304a1e82af060e005c01894c902a20e4c04e921b280e12a436b80bb229a0fac3228fcd026617a414140bb9f12410c06e409d8a024c3441690eb103605c485384bb004a309c04e81a0816709f414382410c31028e4b28127016500c60188153014603440518031060e0702051cbcf006302ec05181d1002e52c441590671b06145c41486f70062036c0ed41d1814607aa05dc025153a028e6e080bb060e028c5e284bb004a149c5c88bcd230620ac416834912a6206c875830502f24f4c0f68b650562072c38381d1013907b64a488a281472e445e281ff179620ac012882d1036149c0f68601087a031c9429075014607da0ffc3071799028e34784c1014502ee00b854d060e009428080ba816f02dc63140a382a2028c24341db804a2a8a0e0c02503b502ee05d84b9038107de01285010a4e30dc9ea81ed860a05e20f5c025060e2aaa0edc3570a29005600a8d86817702ec63341c1a5462f420d0d3d7183d05b600b8e8882a7009455640c7a566015a059c5550ab2190c2a840b1802e3da2038c41b050d010e4fb8a4e805b16ec1248df2804b00940168b91105a43ac02193c50599010e012802d034602c2016c0250346005c293802d12f201c402181c50489010e293802d034600940388cb72b22010c385829680e3009401681a30a4e31540218025063a00b629381a303b602cc0d1802d004a0c3c02180170566093432680f9172220b4875881b1052445c0038bdf0d96418c9e6932920a207043df82a31e8500b602180b3004a068c0f68007172220b487586b9098612ec00b891917c62f8497f9075069205440b690c900e22f4c893931f08b2172c01682d1047e0682059cb911052068c84d800717c62f845ee86f30d9a36ec90a8bd717a6189414a40258346001c5e080250086068c00b852702ee02cc5c8882d21d6054c06381c503d64ca48a7906302a21a8c34787c31e0238f42328e9c83d71bfc5c8882b0ff212ec00b80071306261452092b30d461afc0bd90df0bf6326c6418443121603040a8833d081d031e0a98b91105a43ac40d8829222e009402181a3018e4acc35186bf0a264ca436593cd20a205442d7807129e2059418682c9055649f411b40c78166054c37f84bb02ee009402181a3002e14940038983130a07ac23686bf0a26437c0bd8c9b190610f4063830d03c20aac26941eba5661a8a0a9c1a30a4e054c0edc1c503b3005c7524153804a068c021800717c22e44415908b0a021bdc95880b50e3617ec18680172951031e05a8877282902ce05981a3004a2e4441690eb000e4e7c650914f265231e4a7986a28167068c063939f02a500960d180b30049053e7fd839481671fd40f640258346001c0128bc10086068c05940c7800e076a059c00701661ae4063939f19463bc463b40c789861ae45c8882b211620a425d80170a02001c37b92b10fce1c6c0a8848717aa17ec05a85270a2e101c20080671a3635040e2813d08b251da059c007018d009601281a305fd00960d180e902ee2e44415908b10521f4c021824d0346005c28086f725621c6c05a85fb03b21b4401282c9062e08e416c8284804b001c05984bb0fce05442618b911056422c8dc868f0db6053c184802483b3426c28b8007053e036e6a1840100cd010e0f58043000e068c5b380db256607620f5c043034607ac058c0b103db)) (q (ReplayFast.packedGroup 6 0x96c31295ad19cd02f699380571e96336a049c093184101fe03f91a2817729d45388a331c322a5c2da89ed14da29440dc92d4812b0d648d18e19012a3cda059c9eb00ea27a2056c0990026002405680b30f26000c1c981b902ee143400181f9014601e43c480df02a2015c81784bf0a1e3f6c17886c1032e366c1ac8aae81671e4c0018393037201e45e88bcd177e2a72056ca130f26000c0598f37015a037c02b40b386b22892051c35724863cdc3ca90670faa360c5fb810701fa07946cd89911c5d0266009800901322f3c9708aad06ae288c934879721d64f4c60e409980264b840018009013252b421681cb01e602743838349070e4c9c96a805716320f4497389e4813b007400780cf2861026604c809d070e02cc0bb850d25c2000c28f81f913be028c02b846d097e3f6c178943d00f21e240a8902f05de444c1ea83d3038d02ce00183571e6e02b49738056815b000c69f851f03f212fc7ed82f1287a3c241008d9b07aa2c6204ed2e100064c9c1c9805706924b9c04e80a380f2073204ec9e913d616d45bd409994262f34a148bca812b223410184a680271ffc009406f80de316a049d1a3097a01fe4dd888c80df50a462c402386b20d32009c01723e200240118013049a072c326806f1792304c50e8095182901be14980bc8047002401840138012004c018803d0d69007e74781a11821004e0048031007a0d4a004c0130012008c382956d060a0cd435f82dd00ae4c0c613809c80270c1c0048023002600441578705060a0cd41b682ef003e14440dd85dd25c655541c991ab0a76176c30784970a3a09f4097806e803f008c009830500120b7417786ab055e007c00882af0e0a55b419a8393224e26e40b680a3063601fc00c406f82be07446b7820d1ce5002601183350012438428985110e4a0e1c0098305021e01bc16c826d01a501be02b82af00de4dfc69e81ef01ee23e49cd81da80df0abc4374009860e0cd4011806f0e4a438498f826d224e144c27e8013002255b405181bb29b61c14182816d05a60b6c7d1810f00ae028c0dd82af066a002403fd37f0272047c03f85db0d860f1c0c4400981de34f40f7800927321b6405680da80ff020c03f80d080df0704009c023066a004c1c282b101760b7435e832727525852009c0230e0a004c0b5851121c201ae3478063a252015a009c01300461c14182816b021d007e1c3886f26fe5282009c01300461afc347830700ae2c9400f4013860e0db40118705060a0cd467990e109fa1c940b584e500264e2c9bf8d3d03de4e14a1e800916a23ebc26540138046004c19a8725070e018c16c886e8027008c38288ab00461c1419a801302fe0cac16c82db060a026402b8cf30e4a049c0d1803d943a0a646074013866a008c382801329b60c1c1b6956d060a06fc795803d02f6037405989b9064e09b41378165226a01bc0f8938b26fe34f49c2806b0b564fdc5a881d108460624738406f88da444c26083c52c2604cca20806f012504ce88981bf02660d541ea88e11cfe109c466844110e104ce5108a1d144a48644ef40b38a260b6c16c87c3091250548898373029d00f602b8335037e008c01e872b224e0b6c16c828700e2011c63f403d80460cd43828013060a185c01e832709060b64099403d8046185c0df870502da0cd4009830504da04cc0ae88f9007a02cc0638a1c8267015c0df813326fe34f40f78e6503b504ce0df954481df04cc077952f0749049e07789430db102ee19a90e1284a1c92037c19d1079018e069826d10dd008e031802303720cd41af8f630725018e183802300c6061402b8335055e06ec7c5806f18423ec45564089898a4f9a037c06f1f624b4c555406fa572307a031c307004620641c88387060a0cd4037808900c6309c04e8057097e143c17881ed22220c4c048873b01763d146d281071c0502ee4fe89ff0e92276a031c089004620641828391070e147c19a806300ae11b425f850f1fb607b4a1e91110626024433b883c80c702240118819060a0e1c19a847500c60bb417782d90b16449c8888091017601e406dcdaf1b4e11e46b64063804620641c8806f011211d41828387024e02ec03c813303e24e2c69e81ef0b561a1406d80090a66018a099c0ef1b0a07ec6c640bb8266338c22a80bb292d04ce52892b91441049e1c88387060a0cd458c954128824bbc22a84c501763ee413e82870d0a09044a1864a81df365ca978eda81770cd4a6d9111081616f42e284eb224e0b4c172408980de206418280bb00ae0224613815725ce2a04541408990320c1405d805700de0e44044807902ae03bc6cb829b1cad03be14c8aa911ee3e3a06dc9d91a1d02ee1c883870046147c19a84bf0a1e0bc40f681270626060c3bc408982ae12dc04481690ef63f848ba8a24811302244f4406f804620641828335070e536c1c8870b2436513c009816d0dae1b54037842d0e0e4ffc0f38287062602d4a6992ef00ae02ec7c78a8325722a1205dc8310176055c03c8d631ace07ec6b240bb9f1e27b45bd89ea80df20641c3921b0dae1b1424e83350e16004c3a18023060a0e4406d806f13e202ec02b850f026651fc0ca40bb81762a0c89c8a84817705c47a58b4722722d22037d21b093a1c2c3a186d701b61b5425484ad02da004ca2794db0176447422480910bb601bc41e82d903ca) (q (ReplayFast.packedGroup 6 0x45b20afc29329f105561499506829f0a4ca2f4139852649ba099c29311f9049e14986ae823b0a4c839411585263f02087c2930ac102660dd809881fb14149e040f780124a9207ac0091be601ca079c0091f4e01ca078cfe900f103be0038ac281a31b64068825101bb385446c8e0481a33ccc72984791e5d033675382fd1d2d031e12b8056817b086c69e40bb800642ca05bc61500e502ce33d8078815b033c03c40a383a6073ca1892c100e5026e13f8ecb00e502562a39332812700243948072811b5584039407f84a60a0c0394079850a225c039c00716ce0c1c0398b6b000e42ac5b3407580063e2a039c02516e101be21b843d17e101ae0e9918c80c7075c6d54043ac1a37fa01ecfef086100c67ba808d1ddd00be73c8eb704c23732013cfc920ce565c1ff85c6804705c491c9268802728941ae89de80130c140098ae50011007e283885d0d321bdc9174009860e009c58780271822009c009801f0022002401786cb036a0abc0118075138a270c1ac8e19234622343e883031e2e237c0f288fa8047009c0118c148013009c0118013003e00440048031007a2bd403a8af0807b004c0088009006250bc54b8cfd097a0474920403198ba316455c86c70b6a12f405686e4805f0344013c023001200941838027005e2c9ca968a82805f008c00f8025060e009c004885910523f8484d802f2486468c543402f90b220b48758198804f031c011801f004a0024013802f00624e7c57f4031a1524354a798cc4805f319ca808abc804f004c00f80230022009400480270a02199443a93a115f5009e28080b726a21b1c4148de11fc245d455d40238046031c02b801f019a0d24a9992e7154d008e0ef801f801200c4587801f001200c400982af002e0c1c5e48c1518221e4c04a401f801200c400982af004623a45ab88ed02f2266c00580cb002e079400f4023801200c46098307001200c460880270026008c0048031002e06bc25e8c0f12ea21ac84592d717e9009e0098017004606d40048031055e255c4ac899b03ca032c13e884d2a89008e0048031002e2f241a68357154d007ea0f88f280270c1400f8013004614440138307007a010c25f94e12b2605440318359005e01cc541402f82ee49049728795097a419c4fe802f168d018e5b08a87097a0d5c9724043804e05dc5dd8056807b007c01186ff02c605ac03540278012004c5814023803e004c013803d060e018c02b84bf0a1e008c5af807316c5008e0018023060e2d8402180f480c7037c5b191a7229d00f6013801f00264b84183803d150a2a0c06f80f500ae010e0a8902f0d1e03c201ec307004e007c001801306ae4b9c02b9327070e0e4401e8b5f014627f201ec01f004e0d5c9738057264e0e4400992430f2e43ac3ca87d520ce000c9948151205e0bbc5fb8b14804f007c00980091652009c5958307164e4ae402b84bf0a1e4c8c4468f712399009e18380090026007c9708a7902e227cc59392b900ae143c25f932316361e5ca409281163d007e009801f060a2c3a00fc0090062007c1a18fdd018d007e182801f00260024183802716462d5459e803d14fe54cc5ac91a3111a43ac994914f013500f654b835716b24b9c37f816b00ad009e01280c70a0212ec83a852d02a220a43e18fe11636490c53d401f80260024018830513f22c8c5ab8b531c722d0a009c00900260d0c00f806f0086009c009801f017601e42888307001201fc0318af718be06e41ac803c80c7004c00f80bb004e01e403f80430a2207e4004829901de0c1c55e83590126176c58c8fd500c5024e8ae838707222b7c6c980c12a824bbc6f4407f86ba45d4973879700ae43ac5de94e08087004c00f80bb004e01e42888009177e50a45e58359155206e401ecf1722ba2c646ba402fa2623d2c03f40278176004c00f8511060e07e4004802f146229ac1ac809313d606e4ac9896322ba077458c8027008600f2049ca310dfa14440cf862914be5204527402f8012004c00f80bb017a0c1c25e802f0a22024c05981b922ba01d452640bd8012284a05dc013003e00bc2888307001202ec03c80bd1a0a319c14c80dd15fe06e48ae8cc481bb096c6749481198902f60048013003e00bc05d80bd00f2144406e80ef8372457458c8d7881bb01e4828877b1fc2490c3c0877715f60a6408a8154817b01e4631829920a21e043bb8115188d02ee0178511060e29cc25e809313de06e48ae8a5281274e5c97292e700ff0544a70805680df0ac430a816f1e021c0c7fc40639b460e146ca403d9e2e368a017c511060e07e406695db2bc2058c1c2915d05de444a00fc013003e3c0434786bf00c5007e18380130686002400f803d005e01bc03c807f234612c4675888d0a261afc8758bbd219101be0378a6500ea298a037c025215202ca017c02f00de01e40cd402f817a024c0178a2c807b004c1a1801f060e00f403c819b1a02509c67e403d94d202ec539401f860e07e406686ff2bb646a41c2816b018e00f400f40d180122f2205ecc6718be28c462d8443004a1404a828abc8177199453740ada40a21a2049ca2d146a48644f040138026024c1c8809980063a92049c307015a0264009800901762f3c0bb8c2101260d640688d03017a06e457e92e700ae143c8888cc281a301e41ac86fd02ee0a6405e83870372364c57e8b19033e) (ReplayFast.packedGroup 6 0x6cc05780cd252d00160578004819b034c15a8a471b9900e601c85ba815f498c00480af2b620aec01c80c5802e16ea057c0af001200e400b8eec815f00241fe81fb036656c400b8237070a0e4415a926303e602bc193931f05ba4382057c00904760b540664075ab620022032c0d31319010e10c8db4807b161402481cc806f00c41099556805b06cc2f684fd0b025532009c09901ee086c9938057015e0c1496a8009000656c40098393069200b401b807514a21a6422981ed1e5100b60098009015e0c14001851121c2034c0164037801256c402b8a510d32421c021401384364c9c062800900060e1401e867b0a764c7c1228c4b0cde501c96a830500ca02bc01b80f70026015a062c00304364c9c96a830500ca00f40578385006e03dc02b80c505da0b64893942b0027004c72c40c584360024ad8800308f9019600481e5076652341da854903a201860058028807b086c057803d0006258c33d8724807b0e1400495b1006e03dc10d932700ae02bc96a800314a21a647ac8dff23a203141ab89e6806f086c05786db0012000c04c95b1007a0e1401b8061093e239473440618436026436d80af001256c401e8385006e000c0d684eb0a7619ec7344037806e019201ec003072601841af803d01e503de10d92d501f20c1404880092b62440405f8d52815f086c99382ef0db6002400180af283601cc0e880f708f90746004807901360aecad8407380e65022057c0090006446c4b195b1015e02ce05980a2815f46ac4b68511000607f44a781d103ae1c7c05789248437002400181bb2b620e4410d82ef1be5086e36d81bb001256c41c88061000637cc01ec009000600f4351858b060a034c1768195042b17bc2c281ae807b002425f850f060a00f2030c003014601fc2c282ef00c2143c8888ed680c3028c00486a30b160bb403041fd8a220024001851f043626dc238809e83af17bc0ce406580124b2410a90f700ca3ac2079c00903fe03ca0e8c009136e08740d141b98abe09ea0d3c90d01350676014800882f308d40fe40a38e520672046c4c7000620dc359808d02f21c94ad8867b014505e6263800301761c948ad870102f1068e4e881a2833f13a419741898a9e073c2ad81af1d95060e0038c6c829b000c6d0410d81f2001c18f4105a222087a01bc44f001206e410080372bfd01a6212842b034e26e201bc49b042d00560038037037a113c00a80690c5a14f4076c4e729d901a6055944127e62f4a028c49b0a7900de00a844f00060024100821709360f24aff88370dba10a42fa83912b621a1c0d785851be5005622780150012080410b849b079220dc36e84290bea19cc01b857f060a090200ac44f002a19cc139862d0156139c7374015829a113ca568003002a00dc02880ab27ea01c46e8827e80a3113c028827d084d014600394ad17c6001c54f8007029a0f04086862518ee1bcc0cf403784ea09da00ac007089e53ec00a820103e2085c1e483c10dba00dc51b401580d2113c0e981d101da00fc02880151f72227a00acfb7002a1b3a076d4fb000e113c01b8a1480a306f476a4037806e36ac028810480d308ac22780ab01da01a4901951527ea51040eb857f03a60a040c181890d05060e2bf85530e1a060c1214281898a4f9c0de862284ff39bc13ec4e70c5909ee093860a820b04146af410d889e09ca01bc10d006d09e674684851b8d09de00195b113a109d62f78579035d09ce215842909364aaa028c05116e636aa138d24b1bb909be6e68eb704be3a52028cb7300a106262ce818884db08340a1426b97e6286c21f843519c1041608280ff1aa90436081826a806f36dc086803684d72dcc6db80fb1bd5082600082091e8509a600b8f7684cf005c6a24265860a034a12dc0172c81096600b8728849b53540d740f1849a03c212bc24d1c8901ce126837c807b093401e406b80d601ca04ec09d00e501c6038807280130024039402d849a00b2129c24d04d50946126916e849f093434f4249849a32fa04fc24d013d091e1268d34848b09343e44241849a229a11fc24d205108f612691e2847709347c64239849a35f211bc24d10cd08761268248843709347d64217849a2b5210ac24d07d1084e126938c82f705ec039420d849a450a105c24d2b9508261269298840f0934ae44203849a3d9a100c24d251d07fe126884e83f7093496841f7849a50fa0fac24d24f107c61268d3a83df09349c141ed849a4e3a0f5c24d23e907a61268fe883cf093491541e5849a3fba08ac24d02290786139807283bf079403941dd84e201ca0edc27700e5075e136807283a3078403941cd849a07a20e5c24d0579071e12682be8383093416041bf856601ca0dac2ad00e506ce126861e835f093431040d5849a03520d1c28700e506863098072833b09f4039419b855601ca064c0c900e5032e06580728333001c6494197aae20e5a069c00908f60024177801700161c943e4819705b20bbc069419780120bb47f782ef1bbe005c039819700160114392943300ae01841c88c7e80c33ca472a806104a2394423c8f22832f002423d41959caa018412f8e5d1ebe11e47b941898bea043a035c29300d503ae14980ea830b0a4c0fa4183852611ca0c0c29315d1048e149812282f70a4c9ff4179852646c20b7c293252905b6149948682d30a4caad41618526)))) (q (q (ReplayFast.packedGroup 6 0x38dc7b78f770322368209cc0171d3d049ead880308247005c392411d802e555a088c0171b4100c600b8030821f005c2d0410d802e03ca082d54104a102e609e80b881bb04ac05c40db8db2036c08380dc8127024c0f040f7893a496a07ac457076d03ce0558f4281df074c0c440df8452091a06cc1310171033e0128bda8187036421e80ee815702ac056c0171c0102ae12f809d802e3dd204ac8110b8d0236003837880d701140f3405f9c3e03fc6e640239df23cc412a8e12803b211442487e90ec656040618908801f029c06a400d808a03ca001c08d003a000c006800906160702006c01d000602344bd4003803a008c007808d098e000c02f806b09ca13a475586a70d6e04e417786d10a46068c04d80ab034e029c0d88fcd2b22033c2d3800d274d01ae02f8023001e000c133806b012a02ac04d85230d4e1adc09c81a7064a569204ac05f000601ac04d81a3014e1b44a878eab0e12092a033c00300cd01ae177802280bf131c011808d0d662dfa00ec7550132131c046801d16fe017c011800300d656440db8fd309d23aac17780ab034d01ae2638023001e01ac228853509d23aac31f863d024d01ae00384c7011a00745bf805f00461a3c001806b01de2b2c562817d07e608cc1f7843302ae12dc95784571cc602d417c81a280d7001c035834901ed01ae263808d003a2dfc02f80230006455cad2870905de069a02fc4c7011a017c5bf907b027a4f2202fc00300be019e28883f080bf008c04684c700ce478429a81bb026e049409881b709ce13a48ab8eab00be4f842ab809500061bac177830925be0d9c03c81c7078601aa02fc4c700ce14d42748eab0046003c02f82ef0139017e7ed84c70a6a13a4755915723c206ec31f805e813b000c8f0813100f217d4093406788a204f499394d908ae0e1402fc349000e31ac011868f01ee08ccac88bd903060fbc28c846708fe202c1a580671845008e04684c71302017c18480ad09d23aac83b80230a7a4b6c45d4023815a13a4755802322ae0e141a4898120ee143c273800300be131c046816316fe1b4409e8125026206dc07a85c9013a4f8403c858b05da001c06f810517e64b9c077410581ee05f456283f308663df207bd2e717b103d60038c6f25ce08ca056c02300be131c49a8fd28047003c4c0805f02c61b44011950f1d5613a40aa95a32b42001c05640df95964b9c0cc40ad8696308c06f8c6e8047000c007898100be131c046816316fe0c24011809b11ea15fc18395392a6a05bc16c819f06cd008e4c0859d001e023418486d1004623d42bf8155013a05ba011c4c7011a058c02f8b7f0006068c01194d9118e455a011c981001e000c263808d02c6017c5bf81a3014e02b42e480b5013217d4184859d06921cf4a5a80f70c8a0d94228853502ca13e40a88023046502b62ce86d102de0444091405f8612017a055c5f50bd2026a02fc0ab00be26040468003015a455c75580f7203a23d40d1809b014e0c847c88164815b02ac02f8981011a000c3858709015a131c2748fd30e121c2c27780ab1302058c007808d00061cf41c38b7f01ea0d9a07bc08d00063aac432901d11ea15240d340f58a4606940d392bd0afe0602056c745203a23d40d340ab9302023411880ab09d2215c7e940aba04e455a02fc981001e02342e485d102de409c368808d130217242e0800f02aa05bc0c0809d098e058c5bf80030a46026c03f804504ce0c1c02f81790bee48041e8805c813b3f3409180ab209d017e0468981001e05542e885c902de0e1c16285c10302131c0b18b7f0da2000c291809d0136061c022826705b205e484f9471021e40342f992c309ee14c402f805c813b029c091400f811a131c00181cf03a6027400e8b7f00f2026c007813125b500763598162801f074c0e7800f003a2dfc056409d860e001c4b5408d898e000c07a81d503a60234082809d033e465204ec00301ea041404680f702c60272082c1d3039e00140e840f78d6603d4046809d81ee0272046c08d25c257e400388a481eb0234368830701ea03dc08686a70d6e053c2748104821b03d42638003130205840b48c350ce60b6431981a681eb1b4433486370c66049c0dc80f481ef1b4422d95f927e2477207ac11d1301023607b808d25c203e4184810d01220532046c08d0e2203e4183809d898e027475584e92329027631b8633013a03d4338818c81eb000c07a8980813b18cc31b86d1098e000c335866f1b3206bc4c0809d0d4e05ea046c0f701f20234183834a81ef3bc4888909309d2455c75583870c6e18cc0038919024d03d61778127003a003c0e980ac819b06ec00c4093844e071a00dc67711310016002838d003602bc0498005071a03342f780090b0a09940d740cd800a0e4401ac0af01e9006e1c880048023002c1224005802e00142f78009002206bc2c280af1c1209e2008c011002e002400285ef2a9a160c2c081ff048a4f14005801b00ae057463f4011800a17bc0ce8017060a0044aa0803503fa006201ac0050bde0674005861101e6005c05782790011001600b8009000a161418280f303ca00f417780cd006a23aa066c009002e033405780f70cf61ca207bc00500120c142c28247019a02bc07b82bb029103de0048a4711c6354a002c009002e0012079c009060a0732066c009002e02bc3948009002e) (ReplayFast.packedGroup 6 0xa6014810c81b3144400040d78aba06ba053c4e90bd604cc126402984b200a444c81548053029c014808b028607ac34240bfaa6a0002053c5790bde00a410681430cee5532014c05d005202fc0d3406b80ba05e40888049020201ac079402b805602460c18111040a0412015c0d10c9a024407c81bf057207940c181b9022200ac0824091814e05b402e8183022204140588109015a077404881b903920272053c0d1036a029c0b780d8802300449cc40a780ba0444058810301e500ae2b5802b01ad026e09281d8812305b40ed408b88b20192044c14b032d0216311858a80d3131403240519362014407f810b1c5901460898e3a807f001c08a4015889e022c01f801500d2057402881bf01da068a038c3c100c90146227806902ba022c01f801500e2092410081a3042e04dc0284071813604b403c406980ca03e400a803f011601a4aa092ef034601c433995ac80e3022c01f8015290a019426283c1089e0f8c5d08587012101a603280f9002a00fc0458085024e06d4038401580ca0054a42803f0116113c1e084c528e24f9c74180470345005604481d3089e029c00a81a100ca0fd41e084c5211a451c9ee815f2a2a0b4c03440a7814e068627395df00c9029e045844f011200fc0d08201014d06862128429093614dc0928119034502262278fdb007e022c03c844f0342493c02383c101110686a388064807f0194050850f0b16139c22783c1098a489ca3883e3007e08b44c8853c800b00140e240c3800a030a049c00501250236002808c81d30014074419d800a12520cac0050385062e002891a830f001448b417b800a24620b6c005039504ae00281bc822b00145ea4107800a2a7a071c0050619028e0028be281434444032408b811619acad680648117022c9f9806481170284045803b089e0684ad8812b0a7a035424d80e28143113c05081a11fb605ea050c44f030e02840e787cb0d0a17a431c811502da06ba050c187031619bc2f480a30142041a0c5c44f0315061e2278585030e062e1398685210606020c3c5850cde05f20b6c1cf0e0214440b681e6820f041c0d7417b97420192083c51f016e144404f408b889e022c076c117025614f4076853a8117113c7ed8ba1011502462278fdb0d0e19fc083858d1742024403c812d2b6206d43e7409182f6049c0da809082f706fc15c88ad03d1041e2278fdb23ce01042fb88a11f71036608880ad020a060c05881091cc101b6255806c81a700145eb4017802e0862068c3e700c9033e27382a88133001c04c40c7818e265c99840c79d2a3ab409a8dcc8167496403240af800a0eaa053c1bf0d0502660028bde811f001417f405d800a017203ac60101390196003800517a5016e002841880af055c3c3818a806f001439a4035800a033a014c179020e02b2010c0050475006600281c6801b04c40ec400b800a0082004c05b000b0034004800500160e14086400b806a002418281e500ae0b6400c820900160bb417794f1018d002e00580b3060a001402b8035001a0b6400c808f05de0902006c035001200dc05380290a92003201bc00b001202bc06c80af006d00d63ff803480af02640054035806a00e4004404982fa00e2005c1d90722002c004807502a900e60bc80390371002e183800a802707bc086400b80ea0194004830503ca58ec02b801301a6002c0bd81e500fe00f410180d080170194004830503ca58ec00980d3042a070402b800903ca002c0ca8049189607342a4819c8017034c004858928360734005819c80cb004c0ec824305b2061c1828065001220d4086418780320024122818684870c14004895529f6096c0bdc009060a0704009c01300120c14121858502f509161c48258848700243ff825b29f60432120c00903ca0e1c1768209032a122402b40138012004c6e195b1015906760ce807e82f7091c0bd40cd817e02b2055c0ab1bdd02ce09b80cc802f005c05940ef802e03ba11dc0171ab1010e00b8042819b005c06640a1802e028211ac01711a101a600b80688467005c467422b802e232a016c0170059087600b821c832b005c0ca40f1802e03c2038c01700e101fe00b807e843f005c77441a3802e068a10dc01712b9086600b93528427005c79440a3802e028a104c017224d07fe00b8dda83fb005c75f41ed802e37e20f3c0170e4d078e00b8df483c3005c7b041d7802e3c8a0eac0171eb9074600b8f0a8377005c6fe41b9802e3bba0d8c0171dd506b600b8ee280f3005c03c409b802e026a0d3c0171aad069600b8dc6833f005c7124199802e39f20c8c0171c65063600b8e208313005c6da4187802e0c9a0c1c0171edd041600b8f1081e7005c71b403984ba027201bc0172c82002200cc0170072002400c9641042603ca00cc039006e060c00b8009021e006409682250209060e00b803700120a240f681e3056e082201bc017007200dc00440398ffe00240ff8017001200e43944181802e4a5a000c017000105f600b8efa806b005c01a415d82ba05f48d7821e82bb004c0ae417d82fa01740048005060e005cad88a5914e2370cab1417d800e004c50a415d802e00241838dc302b905ee00b801882f3005c7a1416f808e079a0b4c4170fed0596202951f2a390586600843317e90576ad88e0082ab005c6f9414f827e3a420a6c0170cda19dc0978f611e86)) (q (ReplayFast.packedGroup 6 0x264103800f03560f92009c00d001201bc0738019001e475404c400589ce144400d842f00660014006800900de01949f090cb07820494090800f0032565404c400580ca006c0188013000200cc2738511000a09bc08f842f27c201bc3438008800b00c4002800100660c4406e401380ca00140f880330062144c2c5801b085e1444273801325964164004809900de49649f090cb03d600bc0074013800a00c400940338062144c002858b003610bcad88065021a05b411280348063144c002858b003610bc28884e70e4200c4ad88065006605b43e58035844e0f9a019c05d0b1610bc12c889900661a14aef81f10b9e00f406d826a806709640f580508063001400d851109ce00c401a82290b0a00cc12c842f04d900d628880050062139c00d85850066088412c4033885e00341058009016601ba018c00512aa08a400040058036144427380330062001401a813102f900d60c0815521060034004806f27c20192018c01b0a22139c01880388067012400d842f0a22139c0198035001a0024037806524b24f8410583a10242086c1f3403580ba56c40c0908300bd00ce00d851109ce00c6093842f001a0024037806524b24f84226811b01e1006e00d80b5006600c40588035000204ec112816c806b006c01980b5021900ce058801b016a0004019858501bd00ce0aa867b0276016a00dc01b2b62000409780b08037144400d8033032a3732019c0430a2200d200dc0330156006c705825902aa022c44c401b80ba37bc705810d04b2055414687210036226401b8e151c1a19b42b38e13045208446ad8ddd00aa4cac8c593668087010c02e95b1051e37bc02195b1009a011c705404d808656c4018804302da01161128000808702b4021800d00920114188872104b5011600685130092048c2c58045047a00340a680b08087002414880c680670a24063402f823201fa014c0c1012a3eea011c44900c900761148954801f002405780c2801b06fc0ec8137000300a4000800f001a034409a95b0801b00a4006823102d90036000800d0051004600380d28003003c088801112fa00740178033009a010c0d6818d0002014c06882190af20a840118405012e03ec20b81690ede1dcc3f5880907520e9c22285730965014e0218011000200cc088804d031a03ec02e80530051010e0218001805e00740004043803a00a4033803302220134008804301f6017412a800f03ae15dc4be802902ca0864029c13d2b6501360178029210600cc00e801100b60494ad94033805200cc0c4801d00b604940d24033803a00a401980f900b500ce014805d00b20444008800f005e00744be802901a2014c00c80bd03f207fc03d82530eba4dec0dd402f803a0444007801112fa00a404e8033005e034419185ad0fe21d94030806b009a08d4029806700f501ae81a801900b607fc0fc826280c302742d687f10eca09840848061046a40d400c81fd03f22422030c56f00ce0592017c011003a00a4017805a80b304f40d2403383c609840d6401d802200c4007803300510046007802900220074019c67b0cf2034200ec0ad005204440308011003a024c007802901a2016c07c8129032239840cf401d82220184007802901f6017400e80d1027a066407d8e61027100760088093005100460888061001e0044014809d01a2007401981e303a2075402d80f91cc100ce02d80f90252016401987f10eca01ac0c8819f040a2422035c0330fe21d94a8e806783f2006202cc27103d90076007801101a200a433a809d00c2044404881e1030602b40828269003a063a008c10f013a0184014857f044e05b440380110cfa02b408282690162016404d80f28023004401440618052083c7fa816d00c202e4014800f03ea0342030c029041e003c00c81f50cf60342000c029000206cc3bf82570175011e33d805a8023089c00c400f808e00a4007816d0022088c018404d820604240c44047ab62003e0088029009a0ae40f28061008e003c08e40618052013415c81e5002200c2026c011005200240268047026a04c40008623010a4f9404e821f0f6e08ac32d8232809b004402681230022023404e404d80220274046858700c2013435f88db017e0ee2030c01100c2019c000402f827a00ba030c01100f2161c00480010d6601843238451049d018603c809d00da0184191865100d5018622b80f503260182036c10b043d01ae0dd8261036100ae1d780648023019400881b301b202fc02d8028802301ac014867b0cf2128401580110b160602015c67b0cf200ac056813f01620444084806500ba03dc26082b900da0faa035c0290e7601ac052867b0cf21dd2052c1b307fa07ec0fb80d9017e0612035d39b08da1cec0238583005212941e283c3079e0f041e6806b036607dc06c8133047d01ae725802b03e603cc05881110572040c02e4029805203b407f80470e76160c9cd84c10472035405280a9022601ac08084a507860f3c0538e9101ad044e0d983fd0266053a080c02901da03fcad8873b2736130403588b50eea07bc0be406b805203b407f873b08b201aa07fc0ff02020002037c06f02c1040607f80ed036603fc07683fd02264f2407680ff01b2034408095350ba5044e080810b88ae019207fc1010052019422c80ff00910406ad8802881ff034496581ee81db00a4024831104b5) (q (ReplayFast.packedGroup 5 0x147c220801301d2180471c808f02fe005c287802b0ef200940ac802709e2002c003801d01460204008802300e203ac21340278016143c236817f0c020304220851f000e13dc05180810022008c1fb8026804b002c287846d01d20304285851f10fa40bc1d1868f081e38443fe936311021c546eb40138036002c003801302a20092009c0150882006c00580130746591c00d80168027001c40f80c10016483c435877d003a012c009800a805b006c005801500061a8c01f802d01d21afc0b1402d805a38e4047402d85c6002a013d3631c0d006e01f850708ea00540038441018212dc00d8187005a028c366802701d23d2c366800b09ba137c0bb808f23220264166877b0efa1cb484d87f910e61cc42cf8410804f146c25b81570182141c23386010de64e8c34a869d004e13740b9817500ae42e484d88170ff648542cb90eb0c4e01dc0b340278de6146c25b850708ce565c01387870efa222c3f987d902ce0efc90a402d88ea002c001800f0053026495c80e8802f001c40f40158016002400a8007002e0264014802d205e4efc0a883a3022a004421a8152805b00b40ce868f0016143c25f8015000e0454008843501820fbc3659323225e1fec206402d8d7e00ca014c0990d4644a495c868f006603a200bc0090062002c00b850f0141005e0058015000e004408a881f00520e8c00b802d01a100c600580090006131c00a80a1002e00b4287804f171e456c018804112860eec763867e809f002c050850f000e1a3c894881e804b538440f402180c2258a005c00b004a008201ac035013900ae989815b20624cdc015804e80db01848f0406b81f204aa02ec14900b9019e0a2805c80cb051c02e402f805e0172030c45b00b9017e0db805c80b7066c02e405980fa017202ac11700b9014e072805c80a3039c02e404d81c20172024c0c900b9011e065805c808b048402e400d801a0172014c50b0051010e002808c807b001403940338066048a01cc00501dd00d600281b28067001405b403187c60192017c08300c900b62e58064803b001c0bd401b800e062a00cc06508ae017200bc45500c9004e04c82cd236a39dc994400f82c6000c1a84005801e005c00295d50e0a004c10e825a8027004c00bc13f002e498c00c80008027003c002801300fd006600e800f0189005e007800504ce027c12c400f803200340b68045003200340078005002e095caea867b0161005ead880168033000411780188027095caea400f80ca003cad880cd00b9003e0029535001a0024002806f001e04949f0802d019d003e00680130032002403793e109e613c427683c10a4210bc04391d50282) (ReplayFast.packedGroup 4 0x3000201ac0ec4003801600647ed80030d4602640008007020e05c40048005224203a2004c0030d46001c00081071f62028a001c00b003200040038003279203a4083881f01460d74a7e40058dfe05ac007800a8003004c00080110016017c0038005001204544b1800c800b0014005805f00da0084014401180260064005400d80ea03a2000c00b00260064009800b00be0014000896301d10016005805f0c46005a000c0130016017c00091e10131000600987110002002c02f80070db6001497e93db00a2014c026801d022a00441cb804703be0034017805c801b003402d804507da002401b94210866018a002c6990bf6004c0008007069203f4002800d00b6002401b80a30b6a0d9436f808e800b17ec1a480fd096a1a64009850d0016017c3118007000a019402e81a92736028c87d86cb011e034437b836e800b17ec1a480fd0026002c02f8007000a019c0d480a321f6007c04740058db6002c009805f00aa052c00080470092001400e8396800b016407140018016017c000801500c2003401c800500ce08dc01d8089093e14f2002c00b00be001400a80610c4601b40068099003600f40748001000e0154106881f0d32084a00dc00501d2001c04e86070229005602180348027001c08a8015005a006c00580690c9a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33217 : (runProg 6 (evenMask 217) (s33217,get4 s33217 0) p33217).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1.H3 := by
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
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
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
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
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4385 := (m.poolC true [22, 35] [16] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4397 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6291 := (m.poolC false [15, 63] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h27 h30 h36 h64 h78 h87 h90 h92 h102 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u11 := (R u43 (R u27 (R u12 Z522 12) 27) 43)
  have good : Claims4 f s33217 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3680,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,(R (R Z4799 u23 23) u87 87),Z995,Z995⟩,⟨Z1953,(R (R Z5567 u23 23) u87 87),Z1953,Z1953⟩,⟨Z2748,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z179,Z3877,Z179,Z179⟩,⟨Z1144,Z5204,Z1144,Z1144⟩,⟨Z2202,(R Z5764 u102 102),Z2202,Z2202⟩,⟨(R Z2888 u128 128),(R Z7315 u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z359,(R Z4338 u102 102),Z359,Z359⟩,⟨(R (R u27 (R Z1384 u11 11) 27) u28 28),(R (R Z5313 u23 23) u87 87),(R (R u27 (R Z1384 u11 11) 27) u28 28),(R (R u27 (R Z1384 u11 11) 27) u28 28)⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5867,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u109 Z3137 109),Z7507,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4576,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1653,Z5459,Z1653,Z1653⟩,⟨(R u113 Z2553 113),Z6786,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3436,(R (R Z7829 u64 64) u128 128),Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3735,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1025,(R (R Z4823 u23 23) u87 87),Z1025,Z1025⟩,⟨Z2032,(R (R Z5586 u23 23) u87 87),Z2032,Z2032⟩,⟨(R Z2785 u102 102),(R Z7073 u30 30),(R Z2785 u102 102),(R Z2785 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z3996 u23 23) u87 87),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1224 u23 23),(R (R (R Z5226 u23 23) u36 36) u87 87),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨(R u107 Z2232 107),Z5787,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2970 u26 26),(R (R Z7366 u16 16) u30 30),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z385,(R (R (R Z4387 u23 23) u36 36) u87 87),Z385,Z385⟩,⟨Z1503,Z5367,Z1503,Z1503⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6290 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3201,Z7584,Z3201,Z3201⟩⟩,⟨⟨Z753,(R Z4640 u102 102),Z753,Z753⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5487 u102 102),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2604 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3774,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1077,Z4865,Z1077,Z1077⟩,⟨Z2065,(R Z5728 u102 102),Z2065,Z2065⟩,⟨Z2834,(R Z7173 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R u14 Z262 14),Z4214,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨(R Z1250 u87 87),(R Z5268 u36 36),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u107 Z2270 107),(R Z5812 u36 36),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u90 Z2992 90),Z7405,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨Z401,(R (R Z4416 u23 23) u87 87),Z401,Z401⟩,⟨(R u90 Z1558 90),(R Z5389 u36 36),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u49 Z2491 49),(R Z6577 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3260 u128 128),(R Z7658 u30 30),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4692,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u107 Z1815 107),(R (R Z5532 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2662,(R Z6917 u16 16),Z2662,Z2662⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3831,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1114,Z4887,Z1114,Z1114⟩,⟨(R Z2098 u102 102),Z5748,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2859,(R (R Z7271 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z328,(R Z4278 u36 36),Z328,Z328⟩,⟨(R u90 Z1339 90),(R Z5290 u102 102),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u45 Z2312 45),Z5838,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R (R Z3075 u28 28) u64 64),(R (R Z7443 u64 64) u128 128),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z556 107),Z4540,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1602,Z5416,Z1602,Z1602⟩,⟨(R u113 Z2521 113),(R Z6739 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3353,(R (R (R Z7781 u30 30) u64 64) u128 128),Z3353,Z3353⟩⟩,⟨⟨(R u90 Z920 90),Z4773,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1883,(R (R Z5549 u23 23) u87 87),Z1883,Z1883⟩,⟨(R u49 Z2687 49),Z6960,(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3696,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,Z4808,Z1002,Z1002⟩,⟨Z1962,(R (R Z5574 u23 23) u87 87),Z1962,Z1962⟩,⟨Z2757,Z7024,Z2757,Z2757⟩⟩,⟨⟨(R Z188 u76 76),Z3881,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1201,(R (R Z5208 u23 23) u87 87),Z1201,Z1201⟩,⟨Z2206,Z5768,Z2206,Z2206⟩,⟨(R u49 Z2902 49),(R Z7328 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z366,Z4348,Z366,Z366⟩,⟨(R u92 (R u90 Z1454 90) 92),(R (R (R Z5332 u23 23) u87 87) u102 102),(R u92 (R u90 Z1454 90) 92),(R u92 (R u90 Z1454 90) 92)⟩,⟨(R u45 Z2337 45),Z5872,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3145 109),(R Z7531 u30 30),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u14 Z689 14),Z4584,(R u14 Z689 14),(R u14 Z689 14)⟩,⟨Z1659,(R (R Z5473 u36 36) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2557 113),Z6795,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3452,(R (R Z7841 u64 64) u128 128),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3758,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 Z1029 92),(R Z4850 u36 36),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z2046,Z5711,Z2046,Z2046⟩,⟨Z2795,(R Z7109 u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u65 Z227 65),(R Z4016 u36 36),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1238,(R (R Z5231 u23 23) u87 87),Z1238,Z1238⟩,⟨(R u107 Z2238 107),(R (R Z5792 u36 36) u102 102),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2978,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z389,(R (R Z4397 u23 23) u87 87),Z389,Z389⟩,⟨Z1514,Z5371,Z1514,Z1514⟩,⟨(R Z2456 u64 64),Z6304,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3208 u128 128),(R Z7601 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z767,(R Z4648 u102 102),Z767,Z767⟩,⟨(R Z1754 u36 36),Z5496,(R Z1754 u36 36),(R Z1754 u36 36)⟩,⟨(R u113 Z2614 113),Z6869,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3799,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1093,(R Z4869 u36 36),Z1093,Z1093⟩,⟨Z2080,Z5732,Z2080,Z2080⟩,⟨(R Z2838 u87 87),(R Z7184 u16 16),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z276,(R Z4222 u102 102),Z276,Z276⟩,⟨Z1254,Z5272,Z1254,Z1254⟩,⟨(R u107 Z2276 107),(R Z5820 u102 102),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 Z3007 43),Z7412,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨Z405,(R Z4520 u36 36),Z405,Z405⟩,⟨Z1572,(R Z5395 u102 102),Z1572,Z1572⟩,⟨(R u113 Z2507 113),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3317,Z7673,Z3317,Z3317⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4701,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u107 Z1828 107),(R (R Z5537 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2668,(R Z6926 u16 16),Z2668,Z2668⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1125,Z4897,Z1125,Z1125⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5752,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2865 u64 64),(R Z7294 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z341,Z4294,Z341,Z341⟩,⟨(R u92 (R u90 Z1345 90) 92),Z5299,(R u92 (R u90 Z1345 90) 92),(R u92 (R u90 Z1345 90) 92)⟩,⟨(R u109 Z2316 109),Z5851,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u92 Z3087 92),(R Z7457 u30 30),(R u92 Z3087 92),(R u92 Z3087 92)⟩⟩,⟨⟨(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),Z4552,(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z588 u11 11) 12) u16 16) u28 28)⟩,⟨(R (R Z1620 u87 87) u91 91),(R (R (R Z5422 u23 23) u36 36) u87 87),(R (R Z1620 u87 87) u91 91),(R (R Z1620 u87 87) u91 91)⟩,⟨(R u49 Z2525 49),Z6753,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3373,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3373,Z3373⟩⟩,⟨⟨Z932,Z4780,Z932,Z932⟩,⟨Z1887,(R (R (R Z5554 u23 23) u36 36) u87 87),Z1887,Z1887⟩,⟨(R u113 Z2708 113),Z6974,(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3712,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1017 92),Z4812,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1967,(R (R Z5578 u23 23) u87 87),Z1967,Z1967⟩,⟨Z2771,(R (R Z7033 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R Z192 u76 76),Z3885,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1216,Z5215,Z1216,Z1216⟩,⟨(R u43 Z2216 43),Z5774,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2947,(R Z7339 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4378 u23 23) u87 87),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1477,(R (R Z5336 u23 23) u87 87),Z1477,Z1477⟩,⟨(R u109 Z2358 109),Z5984,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3158,(R (R (R Z7538 u30 30) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),(R Z4600 u36 36),(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R u92 Z1668 92),(R Z5477 u36 36),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨(R u49 Z2576 49),(R Z6820 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3762,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1033 92),Z4856,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨Z2051,Z5716,Z2051,Z2051⟩,⟨(R Z2810 u23 23),(R Z7139 u30 30),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z239 65),Z4042,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1242,Z5258,Z1242,Z1242⟩,⟨Z2242,(R Z5797 u36 36),Z2242,Z2242⟩,⟨Z2984,(R Z7389 u16 16),Z2984,Z2984⟩⟩,⟨⟨Z393,(R (R Z4402 u23 23) u87 87),Z393,Z393⟩,⟨Z1518,Z5377,Z1518,Z1518⟩,⟨Z2476,Z6332,Z2476,Z2476⟩,⟨(R Z3232 u64 64),(R (R Z7631 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z775,Z4677,Z775,Z775⟩,⟨Z1777,Z5501,Z1777,Z1777⟩,⟨Z2633,(R Z6885 u16 16),Z2633,Z2633⟩,Z3506⟩⟩,⟨⟨⟨Z88,Z3813,Z88,Z88⟩,⟨Z1098,(R Z4874 u36 36),Z1098,Z1098⟩,⟨Z2084,Z5739,Z2084,Z2084⟩,⟨Z2843,(R Z7218 u30 30),Z2843,Z2843⟩⟩,⟨⟨(R Z296 u102 102),Z4236,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u90 Z1286 90),Z5276,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2301 45),(R Z5830 u102 102),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3031 107),(R Z7425 u30 30),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z459,Z4529,Z459,Z459⟩,⟨(R u27 Z1578 27),Z5406,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2511 113),Z6713,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3323,(R Z7700 u30 30),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4712,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1873,(R (R Z5541 u23 23) u87 87),Z1873,Z1873⟩,⟨Z2674,Z6934,Z2674,Z2674⟩,Z3575⟩⟩,⟨⟨⟨Z141,Z3863,Z141,Z141⟩,⟨Z1133,Z4901,Z1133,Z1133⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5756 u36 36),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2872,(R Z7301 u16 16),Z2872,Z2872⟩⟩,⟨⟨(R Z349 u87 87),Z4308,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u92 (R u90 Z1349 90) 92),Z5303,(R u92 (R u90 Z1349 90) 92),(R u92 (R u90 Z1349 90) 92)⟩,⟨(R u109 Z2325 109),Z5857,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3105,Z7474,Z3105,Z3105⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z4558 u102 102),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1625,(R (R Z5426 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u49 Z2529 49),(R Z6767 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3388,(R Z7791 u30 30),Z3388,Z3388⟩⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z4785 u23 23) u87 87),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u45 Z1898 45),(R (R (R Z5559 u23 23) u87 87) u102 102),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2718 113),(R Z6983 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1021,(R (R (R Z4818 u23 23) u87 87) u102 102),Z1021,Z1021⟩,⟨Z2017,(R (R Z5582 u23 23) u87 87),Z2017,Z2017⟩,⟨(R Z2781 u102 102),(R Z7056 u16 16),(R Z2781 u102 102),(R Z2781 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3992,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1220,Z5220,Z1220,Z1220⟩,⟨(R u107 Z2227 107),Z5779,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2958,(R (R Z7362 u16 16) u30 30),Z2958,Z2958⟩⟩,⟨⟨Z381,(R (R Z4382 u23 23) u87 87),Z381,Z381⟩,⟨Z1492,Z5363,Z1492,Z1492⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6204,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7569 u30 30),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z746 u11 11) u16 16),(R Z4628 u102 102),(R (R Z746 u11 11) u16 16),(R (R Z746 u11 11) u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5483 u102 102),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u49 Z2588 49),Z6834,(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3767,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1042,(R Z4860 u102 102),Z1042,Z1042⟩,⟨Z2058,(R Z5722 u36 36),Z2058,Z2058⟩,⟨Z2819,Z7159,Z2819,Z2819⟩⟩,⟨⟨(R u14 Z255 14),(R (R Z4197 u23 23) u87 87),(R u14 Z255 14),(R u14 Z255 14)⟩,⟨Z1246,Z5263,Z1246,Z1246⟩,⟨(R u43 Z2248 43),(R Z5805 u36 36),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2988 90),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z397,(R (R Z4407 u23 23) u87 87),Z397,Z397⟩,⟨(R u90 Z1550 90),(R Z5383 u36 36),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R Z2484 u128 128),(R Z6458 u30 30),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3237,(R Z7653 u30 30),Z3237,Z3237⟩⟩,⟨⟨Z813,Z4686,Z813,Z813⟩,⟨Z1781,Z5505,Z1781,Z1781⟩,⟨(R Z2651 u36 36),(R (R Z6900 u64 64) u128 128),(R Z2651 u36 36),(R Z2651 u36 36)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3825,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1105,(R Z4880 u102 102),Z1105,Z1105⟩,⟨Z2094,Z5743,Z2094,Z2094⟩,⟨Z2850,(R Z7257 u30 30),Z2850,Z2850⟩⟩,⟨⟨Z300,Z4252,Z300,Z300⟩,⟨(R u92 (R u90 Z1335 90) 92),(R Z5282 u36 36),(R u92 (R u90 Z1335 90) 92),(R u92 (R u90 Z1335 90) 92)⟩,⟨(R u45 Z2308 45),(R Z5834 u102 102),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3047 u91 91),Z7430,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R u90 Z495 90),Z4536,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u27 Z1585 27),Z5411,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u113 Z2516 113),Z6724,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,(R Z7774 u30 30),Z3328,Z3328⟩⟩,⟨⟨(R Z904 u26 26),Z4732,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1879,(R (R Z5545 u23 23) u87 87),Z1879,Z1879⟩,⟨Z2678,Z6942,Z2678,Z2678⟩,Z3613⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3873,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1140,Z5197,Z1140,Z1140⟩,⟨Z2175,(R Z5760 u36 36),Z2175,Z2175⟩,⟨Z2879,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z353,Z4328,Z353,Z353⟩,⟨(R u90 Z1353 90),Z5308,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2329,Z5862,Z2329,Z2329⟩,⟨(R u45 Z3117 45),(R (R Z7487 u64 64) u128 128),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R u45 Z634 45),Z4567,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5430 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2549 113),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3399,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3399,Z3399⟩⟩,⟨⟨Z989,Z4794,Z989,Z989⟩,⟨(R Z1939 u102 102),(R (R (R Z5563 u23 23) u87 87) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R u113 Z2726 113),(R Z7004 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3682,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z996,Z4802,Z996,Z996⟩,⟨Z1955,(R (R Z5568 u23 23) u87 87),Z1955,Z1955⟩,⟨Z2749,(R (R Z7015 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z180,Z3878,Z180,Z180⟩,⟨Z1145,Z5205,Z1145,Z1145⟩,⟨Z2203,(R Z5765 u102 102),Z2203,Z2203⟩,⟨(R Z2890 u128 128),(R (R (R Z7319 u16 16) u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z360,(R Z4339 u102 102),Z360,Z360⟩,⟨(R (R u27 (R Z1385 u11 11) 27) u28 28),(R (R Z5329 u23 23) u87 87),(R (R u27 (R Z1385 u11 11) 27) u28 28),(R (R u27 (R Z1385 u11 11) 27) u28 28)⟩,⟨(R u45 Z2334 45),Z5869,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3139 109),(R (R Z7511 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4578,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1654,Z5460,Z1654,Z1654⟩,⟨(R u113 Z2554 113),Z6788,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3437,(R (R Z7831 u64 64) u128 128),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3737,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u92 Z1026 92),(R (R Z4824 u23 23) u87 87),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨Z2038,(R Z5708 u36 36),Z2038,Z2038⟩,⟨(R Z2786 u102 102),(R (R Z7081 u64 64) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z4008,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1225 u23 23),(R (R (R Z5227 u23 23) u87 87) u102 102),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u107 Z2233 107),Z5788,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z2971 u26 26),(R (R Z7368 u16 16) u30 30),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z386,(R (R (R Z4388 u23 23) u36 36) u87 87),Z386,Z386⟩,⟨Z1506,Z5368,Z1506,Z1506⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z6291 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3205 u128 128),(R Z7598 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z755,(R Z4642 u102 102),Z755,Z755⟩,⟨Z1731,Z5488,Z1731,Z1731⟩,⟨(R u113 Z2605 113),Z6858,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3793,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1089 u87 87),Z4866,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z2069,(R Z5729 u102 102),Z2069,Z2069⟩,⟨(R Z2835 u87 87),(R Z7175 u16 16),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z263,Z4216,Z263,Z263⟩,⟨(R Z1251 u87 87),(R Z5269 u102 102),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u107 Z2271 107),(R Z5814 u36 36),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z2993,Z7406,Z2993,Z2993⟩⟩,⟨⟨Z402,(R (R Z4420 u23 23) u87 87),Z402,Z402⟩,⟨Z1560,(R Z5392 u102 102),Z1560,Z1560⟩,⟨(R u49 Z2495 49),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3261 u128 128),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R Z827 u78 78),Z4694,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u107 Z1818 107),(R (R (R Z5533 u23 23) u36 36) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2665,(R Z6919 u16 16),Z2665,Z2665⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3842,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1122,Z4894,Z1122,Z1122⟩,⟨(R Z2099 u102 102),Z5749,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨(R Z2861 u64 64),Z7279,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z330,(R Z4280 u36 36),Z330,Z330⟩,⟨(R u90 Z1340 90),(R Z5291 u102 102),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 Z2313 109),Z5839,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3076 u28 28),(R Z7454 u30 30),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4544,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1608,Z5417,Z1608,Z1608⟩,⟨Z2522,Z6749,Z2522,Z2522⟩,⟨Z3357,(R Z7782 u30 30),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z924 90),Z4774,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1884,(R (R Z5550 u23 23) u87 87),Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R Z6962 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3707,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,Z4809,Z1005,Z1005⟩,⟨Z1964,(R (R Z5575 u23 23) u87 87),Z1964,Z1964⟩,⟨Z2762,(R (R Z7026 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R Z189 u76 76),Z3882,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1212,Z5211,Z1212,Z1212⟩,⟨(R u43 Z2210 43),Z5770,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2934 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z369,Z4350,Z369,Z369⟩,⟨(R u92 Z1457 92),(R (R Z5333 u23 23) u87 87),(R u92 Z1457 92),(R u92 Z1457 92)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5970,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u109 Z3147 109),(R Z7532 u30 30),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z4588,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨(R u92 Z1662 92),(R Z5474 u36 36),(R u92 Z1662 92),(R u92 Z1662 92)⟩,⟨(R u113 Z2558 113),Z6801,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3454,(R (R Z7850 u64 64) u128 128),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3759,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u92 Z1030 92),(R Z4851 u102 102),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z2047,Z5713,Z2047,Z2047⟩,⟨Z2801,Z7112,Z2801,Z2801⟩⟩,⟨⟨(R u65 Z232 65),(R Z4020 u102 102),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1239,(R (R Z5232 u23 23) u87 87),Z1239,Z1239⟩,⟨(R u107 Z2239 107),(R (R Z5793 u36 36) u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u90 Z2979 90),(R Z7383 u16 16),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z390,(R (R Z4399 u23 23) u87 87),Z390,Z390⟩,⟨Z1515,Z5372,Z1515,Z1515⟩,⟨(R Z2457 u16 16),(R Z6314 u30 30),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3209,(R Z7603 u30 30),Z3209,Z3209⟩⟩,⟨⟨Z772,Z4673,Z772,Z772⟩,⟨(R Z1755 u36 36),Z5498,(R Z1755 u36 36),(R Z1755 u36 36)⟩,⟨(R u113 Z2616 113),(R (R Z6873 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3800,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1094 u87 87),(R Z4870 u36 36),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z2081,Z5734,Z2081,Z2081⟩,⟨(R Z2839 u87 87),(R Z7185 u16 16),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z285,(R Z4224 u102 102),Z285,Z285⟩,⟨(R u27 Z1266 27),Z5273,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨(R Z2294 u76 76),(R Z5821 u102 102),(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨(R u43 (R u27 Z3009 27) 43),(R Z7414 u30 30),(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4521 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u27 Z1573 27),(R Z5396 u102 102),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u113 Z2508 113),Z6624,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3318,(R (R Z7677 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4703,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1833,(R (R Z5538 u23 23) u87 87),Z1833,Z1833⟩,⟨Z2671,(R Z6928 u16 16),Z2671,Z2671⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1127,Z4898,Z1127,Z1127⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5753 u36 36) u102 102),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2867,(R Z7295 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z344,Z4295,Z344,Z344⟩,⟨(R u92 (R u90 Z1346 90) 92),Z5300,(R u92 (R u90 Z1346 90) 92),(R u92 (R u90 Z1346 90) 92)⟩,⟨(R u109 Z2317 109),Z5854,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u92 Z3093 92),(R Z7458 u30 30),(R u92 Z3093 92),(R u92 Z3093 92)⟩⟩,⟨⟨(R (R u12 (R Z589 u11 11) 12) u28 28),(R Z4554 u36 36),(R (R u12 (R Z589 u11 11) 12) u28 28),(R (R u12 (R Z589 u11 11) 12) u28 28)⟩,⟨(R Z1621 u91 91),(R (R (R Z5423 u23 23) u87 87) u102 102),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2526 49),Z6762,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3375,(R Z7787 u30 30),Z3375,Z3375⟩⟩,⟨⟨Z936,Z4781,Z936,Z936⟩,⟨Z1888,(R (R (R Z5556 u23 23) u36 36) u87 87),Z1888,Z1888⟩,⟨(R u113 Z2712 113),Z6976,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3713,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1018,(R (R Z4815 u23 23) u87 87),Z1018,Z1018⟩,⟨Z1969,(R (R Z5579 u23 23) u87 87),Z1969,Z1969⟩,⟨Z2773,(R (R Z7035 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z193 u76 76),Z3886,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1217,Z5217,Z1217,Z1217⟩,⟨(R u43 Z2222 43),Z5775,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2949,(R Z7340 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4379 u23 23) u87 87),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1489 u30 30),(R (R Z5337 u23 23) u87 87),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2361 109),Z6010,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3163,Z7552,Z3163,Z3163⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z4608 u36 36),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R Z1675 u128 128),(R Z5478 u36 36),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u49 Z2578 49),Z6821,(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3763,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1034,Z4857,Z1034,Z1034⟩,⟨Z2052,(R (R Z5717 u36 36) u102 102),Z2052,Z2052⟩,⟨Z2815,(R Z7140 u30 30),Z2815,Z2815⟩⟩,⟨⟨Z244,Z4044,Z244,Z244⟩,⟨Z1243,(R Z5259 u36 36),Z1243,Z1243⟩,⟨(R u43 Z2243 43),(R Z5798 u36 36),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2985 90),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z394,(R (R Z4403 u23 23) u87 87),Z394,Z394⟩,⟨(R u90 Z1546 90),Z5378,(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨Z2479,Z6356,Z2479,Z2479⟩,⟨(R Z3234 u64 64),(R (R Z7632 u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z776,Z4679,Z776,Z776⟩,⟨(R Z1778 u102 102),Z5502,(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2639,Z6889,Z2639,Z2639⟩,Z3517⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3817,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1099,(R Z4875 u36 36),Z1099,Z1099⟩,⟨Z2085,Z5740,Z2085,Z2085⟩,⟨Z2844,(R (R Z7226 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4240,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨(R u90 Z1287 90),(R Z5279 u36 36),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 Z2303 45),(R Z5831 u102 102),(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3033 107),Z7426,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4531,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨(R u27 Z1579 27),Z5408,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2512 113),(R Z6715 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3324,(R (R (R Z7704 u30 30) u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4716,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,(R (R (R Z5542 u23 23) u36 36) u87 87),Z1875,Z1875⟩,⟨Z2675,Z6935,Z2675,Z2675⟩,Z3589⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3864,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1134,Z4902,Z1134,Z1134⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5757 u36 36),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2873,(R Z7302 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R Z350 u87 87),(R (R Z4314 u23 23) u87 87),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u90 Z1350 90),Z5305,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u109 Z2326 109),Z5858,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3108 45),(R (R Z7478 u64 64) u128 128),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R Z4560 u102 102),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R Z5427 u23 23) u87 87),(R (R (R Z1646 u16 16) u28 28) u30 30),(R (R (R Z1646 u16 16) u28 28) u30 30)⟩,⟨(R u49 Z2530 49),(R (R Z6770 u16 16) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3390,(R Z7792 u30 30),Z3390,Z3390⟩⟩,⟨⟨(R Z985 u87 87),Z4788,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u45 Z1899 45),(R (R (R Z5560 u23 23) u87 87) u102 102),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2719 113),Z6988,(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3649⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1022,(R (R Z4820 u23 23) u87 87),Z1022,Z1022⟩,⟨Z2018,(R (R Z5583 u23 23) u87 87),Z2018,Z2018⟩,⟨Z2782,(R (R Z7059 u16 16) u30 30),Z2782,Z2782⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z3993 u23 23) u87 87),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1221,Z5221,Z1221,Z1221⟩,⟨(R u107 Z2228 107),Z5783,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2960,(R (R Z7363 u16 16) u30 30),Z2960,Z2960⟩⟩,⟨⟨Z382,(R (R Z4383 u23 23) u87 87),Z382,Z382⟩,⟨Z1495,(R Z5364 u36 36),Z1495,Z1495⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6257 u16 16) u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R (R Z3182 u30 30) u64 64),Z7574,(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z747 u11 11) u16 16),(R Z4632 u102 102),(R (R Z747 u11 11) u16 16),(R (R Z747 u11 11) u16 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5484 u102 102),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2591 49),(R Z6848 u30 30),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3769,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1065 u23 23),Z4861,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2059,(R Z5723 u36 36),Z2059,Z2059⟩,⟨Z2821,(R (R Z7162 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u14 Z256 14),(R (R Z4199 u23 23) u87 87),(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1247,Z5264,Z1247,Z1247⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z5806 u36 36),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2989,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2989,Z2989⟩⟩,⟨⟨Z398,(R (R Z4408 u23 23) u87 87),Z398,Z398⟩,⟨(R u90 Z1552 90),(R Z5384 u36 36),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R Z2485 u128 128),Z6476,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3250,(R Z7654 u30 30),Z3250,Z3250⟩⟩,⟨⟨Z823,Z4688,Z823,Z823⟩,⟨(R Z1782 u102 102),Z5506,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2659,(R Z6901 u16 16),Z2659,Z2659⟩,Z3545⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3826,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1107,(R Z4881 u102 102),Z1107,Z1107⟩,⟨Z2095,Z5744,Z2095,Z2095⟩,⟨Z2852,(R Z7260 u30 30),Z2852,Z2852⟩⟩,⟨⟨Z309,(R (R Z4258 u23 23) u87 87),Z309,Z309⟩,⟨(R u92 (R u90 Z1336 90) 92),(R Z5283 u36 36),(R u92 (R u90 Z1336 90) 92),(R u92 (R u90 Z1336 90) 92)⟩,⟨(R u45 Z2309 45),(R Z5835 u102 102),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3052,(R (R Z7433 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u90 Z505 90),Z4537,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1588,Z5413,Z1588,Z1588⟩,⟨(R u113 Z2517 113),(R (R Z6730 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3339,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3339,Z3339⟩⟩,⟨⟨Z906,Z4768,Z906,Z906⟩,⟨Z1880,(R (R Z5546 u23 23) u87 87),Z1880,Z1880⟩,⟨Z2679,(R Z6950 u30 30),Z2679,Z2679⟩,Z3614⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3874,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1141,(R Z5199 u36 36),Z1141,Z1141⟩,⟨Z2176,(R Z5761 u102 102),Z2176,Z2176⟩,⟨Z2882,(R Z7308 u16 16),Z2882,Z2882⟩⟩,⟨⟨Z354,(R Z4334 u36 36),Z354,Z354⟩,⟨(R u90 Z1358 90),Z5309,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 Z2330 45),Z5864,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3119 45),(R Z7492 u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R u109 Z657 109),Z4568,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5455 u36 36),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u113 Z2550 113),Z6779,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3432,(R (R Z7816 u64 64) u128 128),Z3432,Z3432⟩⟩,⟨⟨Z990,Z4795,Z990,Z990⟩,⟨Z1944,(R (R (R Z5564 u23 23) u87 87) u102 102),Z1944,Z1944⟩,⟨Z2734,(R Z7005 u30 30),Z2734,Z2734⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3684,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z999,(R Z4804 u36 36),Z999,Z999⟩,⟨Z1956,(R (R Z5572 u23 23) u87 87),Z1956,Z1956⟩,⟨Z2750,(R (R Z7021 u64 64) u128 128),Z2750,Z2750⟩⟩,⟨⟨Z183,Z3879,Z183,Z183⟩,⟨Z1146,Z5206,Z1146,Z1146⟩,⟨Z2204,(R Z5766 u102 102),Z2204,Z2204⟩,⟨(R Z2891 u128 128),(R Z7320 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z363,(R Z4340 u102 102),Z363,Z363⟩,⟨(R u92 (R u90 Z1450 90) 92),(R (R Z5330 u23 23) u87 87),(R u92 (R u90 Z1450 90) 92),(R u92 (R u90 Z1450 90) 92)⟩,⟨(R u45 Z2335 45),Z5870,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3141 109),(R Z7513 u30 30),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R Z665 u78 78),Z4580,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u92 Z1656 92),Z5461,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u113 Z2555 113),(R (R Z6792 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3439,Z7838,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1027,(R (R Z4825 u23 23) u87 87),Z1027,Z1027⟩,⟨Z2043,(R Z5709 u102 102),Z2043,Z2043⟩,⟨Z2787,(R Z7086 u30 30),Z2787,Z2787⟩⟩,⟨⟨(R u65 Z225 65),Z4010,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1226 u23 23),(R (R Z5229 u23 23) u87 87),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2235 107),(R (R Z5789 u36 36) u102 102),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2973,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z387,(R (R (R Z4392 u23 23) u87 87) u102 102),Z387,Z387⟩,⟨Z1507,Z5369,Z1507,Z1507⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3206 u128 128),(R Z7599 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z756,(R Z4644 u102 102),Z756,Z756⟩,⟨Z1749,Z5494,Z1749,Z1749⟩,⟨(R u113 Z2612 113),(R (R Z6862 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3794,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1090 u87 87),Z4867,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R Z2071 u36 36),(R Z5730 u102 102),(R Z2071 u36 36),(R Z2071 u36 36)⟩,⟨(R Z2836 u87 87),(R Z7176 u16 16),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u14 Z267 14),(R Z4218 u36 36),(R u14 Z267 14),(R u14 Z267 14)⟩,⟨(R Z1252 u87 87),Z5270,(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u107 Z2273 107),(R Z5815 u36 36),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2999,(R (R Z7410 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨Z403,Z4514,Z403,Z403⟩,⟨(R u90 Z1563 90),(R Z5393 u102 102),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2505 49),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3262 u128 128),(R (R Z7666 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4696,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u107 Z1819 107),(R (R (R Z5534 u23 23) u87 87) u102 102),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2666,(R Z6920 u16 16),Z2666,Z2666⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3847,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1123,Z4895,Z1123,Z1123⟩,⟨(R Z2101 u102 102),Z5750,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2863,(R (R Z7291 u64 64) u128 128),Z2863,Z2863⟩⟩,⟨⟨Z331,Z4292,Z331,Z331⟩,⟨(R u90 Z1342 90),Z5292,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2314 109),Z5841,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7455 u30 30),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩,⟨⟨(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),Z4548,(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z586 u11 11) 12) u16 16) u28 28)⟩,⟨Z1614,(R (R Z5420 u23 23) u87 87),Z1614,Z1614⟩,⟨(R u49 Z2523 49),Z6750,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3359,(R Z7783 u30 30),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z926 90),(R Z4775 u36 36),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1885,(R (R (R (R Z5551 u23 23) u36 36) u87 87) u102 102),Z1885,Z1885⟩,⟨(R u49 Z2693 49),Z6967,(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,Z4810,Z1008,Z1008⟩,⟨Z1965,(R (R Z5576 u23 23) u87 87),Z1965,Z1965⟩,⟨Z2764,(R (R Z7030 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨Z190,Z3883,Z190,Z190⟩,⟨Z1213,(R Z5213 u36 36),Z1213,Z1213⟩,⟨(R u43 Z2212 43),Z5771,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2942,(R (R Z7334 u16 16) u30 30),Z2942,Z2942⟩⟩,⟨⟨Z372,Z4352,Z372,Z372⟩,⟨(R u92 (R (R Z1464 u76 76) u91 91) 92),(R (R Z5334 u23 23) u87 87),(R u92 (R (R Z1464 u76 76) u91 91) 92),(R u92 (R (R Z1464 u76 76) u91 91) 92)⟩,⟨(R u45 (R u14 Z2339 14) 45),Z5972,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u109 Z3150 109),(R Z7534 u30 30),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),(R (R Z4592 u36 36) u102 102),(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u92 Z1663 92),(R Z5475 u36 36),(R u92 Z1663 92),(R u92 Z1663 92)⟩,⟨Z2574,(R (R Z6805 u64 64) u128 128),Z2574,Z2574⟩,⟨Z3455,(R (R Z7851 u64 64) u128 128),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3760,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,Z4854,Z1031,Z1031⟩,⟨Z2048,Z5714,Z2048,Z2048⟩,⟨Z2804,(R (R Z7117 u64 64) u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u65 Z233 65),Z4032,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1240,(R (R Z5233 u23 23) u87 87),Z1240,Z1240⟩,⟨(R u107 Z2240 107),(R (R Z5794 u36 36) u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u90 Z2982 90),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z391,(R (R Z4400 u23 23) u87 87),Z391,Z391⟩,⟨Z1516,(R Z5373 u36 36),Z1516,Z1516⟩,⟨(R (R Z2458 u16 16) u64 64),Z6320,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3210 u128 128),(R (R (R Z7604 u30 30) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z773,Z4675,Z773,Z773⟩,⟨Z1771,Z5499,Z1771,Z1771⟩,⟨(R u113 Z2617 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3810,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1095,(R Z4872 u36 36),Z1095,Z1095⟩,⟨Z2082,Z5737,Z2082,Z2082⟩,⟨Z2840,(R Z7186 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R Z294 u78 78),Z4232,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u27 Z1267 27),Z5274,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u45 Z2299 45),(R Z5828 u102 102),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7419,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4523 u102 102),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1575,Z5399,Z1575,Z1575⟩,⟨(R u113 Z2509 113),(R (R Z6649 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3321,(R (R Z7681 u64 64) u128 128),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4704,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1864,(R (R Z5539 u23 23) u87 87),Z1864,Z1864⟩,⟨Z2672,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2672,Z2672⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3860,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1128,Z4899,Z1128,Z1128⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5754 u36 36),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2869,(R (R Z7298 u16 16) u30 30),Z2869,Z2869⟩⟩,⟨⟨(R Z347 u87 87),Z4296,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u92 (R u90 Z1347 90) 92),Z5301,(R u92 (R u90 Z1347 90) 92),(R u92 (R u90 Z1347 90) 92)⟩,⟨(R u109 Z2322 109),Z5855,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u92 Z3098 92),(R Z7459 u30 30),(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩,⟨⟨(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R Z4556 u36 36),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28),(R (R (R u12 (R Z590 u11 11) 12) u16 16) u28 28)⟩,⟨(R Z1622 u87 87),(R (R Z5424 u23 23) u87 87),(R Z1622 u87 87),(R Z1622 u87 87)⟩,⟨(R u49 Z2527 49),(R (R Z6763 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3382,(R Z7788 u30 30),Z3382,Z3382⟩⟩,⟨⟨(R Z959 u23 23),Z4782,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1889,(R (R (R Z5557 u23 23) u36 36) u87 87),Z1889,Z1889⟩,⟨(R u113 Z2713 113),Z6978,(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3715,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1019,(R (R Z4816 u23 23) u87 87),Z1019,Z1019⟩,⟨Z1996,(R (R Z5580 u23 23) u87 87),Z1996,Z1996⟩,⟨Z2775,(R (R Z7036 u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z194,(R (R Z3918 u23 23) u87 87),Z194,Z194⟩,⟨Z1218,Z5218,Z1218,Z1218⟩,⟨(R u43 (R Z2225 u11 11) 43),Z5777,(R u43 (R Z2225 u11 11) 43),(R u43 (R Z2225 u11 11) 43)⟩,⟨Z2952,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2952,Z2952⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4380 u23 23) u87 87),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1490 u30 30),(R (R Z5338 u23 23) u87 87),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R (R Z2381 u78 78) u102 102),Z6012,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,⟨(R Z3179 u64 64),(R (R Z7560 u64 64) u128 128),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4616 u36 36),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1678,(R Z5480 u36 36),Z1678,Z1678⟩,⟨(R u49 Z2579 49),Z6824,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3764,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u92 Z1035 92),Z4858,(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z2053,(R Z5719 u36 36),Z2053,Z2053⟩,⟨Z2816,(R Z7141 u30 30),Z2816,Z2816⟩⟩,⟨⟨Z247,Z4048,Z247,Z247⟩,⟨Z1244,(R Z5260 u102 102),Z1244,Z1244⟩,⟨(R u43 Z2245 43),(R Z5800 u36 36),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2986,(R Z7392 u16 16),Z2986,Z2986⟩⟩,⟨⟨Z395,(R (R Z4404 u23 23) u87 87),Z395,Z395⟩,⟨Z1547,Z5380,Z1547,Z1547⟩,⟨(R Z2482 u128 128),Z6384,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3235 u64 64),Z7639,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z811,Z4680,Z811,Z811⟩,⟨(R Z1779 u102 102),Z5503,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2646,(R Z6892 u30 30),Z2646,Z2646⟩,Z3519⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3818,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R Z4878 u102 102),Z1101,Z1101⟩,⟨Z2092,Z5741,Z2092,Z2092⟩,⟨Z2846,(R Z7229 u30 30),Z2846,Z2846⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4246,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R Z1306 u91 91),(R Z5280 u36 36),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2306 45),(R Z5832 u102 102),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3037 107),Z7428,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4532,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1582,Z5409,Z1582,Z1582⟩,⟨(R u113 Z2513 113),Z6719,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3325,(R Z7769 u30 30),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4720,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,(R (R (R Z5543 u23 23) u87 87) u102 102),Z1876,Z1876⟩,⟨Z2676,(R Z6937 u30 30),Z2676,Z2676⟩,Z3591⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3866,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1135,Z4903,Z1135,Z1135⟩,⟨Z2155,(R Z5758 u36 36),Z2155,Z2155⟩,⟨Z2876,(R Z7303 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R Z351 u87 87),(R (R Z4316 u23 23) u87 87),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u90 Z1351 90),Z5306,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 Z2327 109),Z5859,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3113 45),(R (R Z7482 u64 64) u128 128),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z4565,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R Z5428 u23 23) u87 87),(R (R (R Z1647 u28 28) u30 30) u64 64),(R (R (R Z1647 u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2531 49),(R Z6771 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3392,(R (R (R Z7793 u30 30) u64 64) u128 128),Z3392,Z3392⟩⟩,⟨⟨(R Z986 u91 91),Z4789,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u109 Z1930 109),(R (R (R Z5561 u23 23) u87 87) u102 102),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2720 113),(R Z7002 u30 30),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3724,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 Z1023 92),(R (R Z4821 u23 23) u87 87),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z2020,(R (R Z5584 u23 23) u87 87),Z2020,Z2020⟩,⟨(R Z2783 u102 102),(R Z7065 u16 16),(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z3994 u23 23) u87 87),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1222 u23 23),(R (R Z5224 u23 23) u87 87),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u107 Z2229 107),Z5784,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2963,(R (R Z7364 u16 16) u30 30),Z2963,Z2963⟩⟩,⟨⟨Z383,(R (R Z4384 u23 23) u87 87),Z383,Z383⟩,⟨Z1500,(R Z5365 u102 102),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6261 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R Z7577 u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4636 u102 102),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5485 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2602 113),(R Z6850 u30 30),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3771,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1068 u23 23),Z4863,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z2063,(R Z5724 u36 36),Z2063,Z2063⟩,⟨Z2827,(R (R Z7171 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u14 Z258 14),(R (R Z4200 u23 23) u87 87),(R u14 Z258 14),(R u14 Z258 14)⟩,⟨(R Z1248 u87 87),Z5265,(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z5807 u36 36),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨(R u90 Z2990 90),Z7399,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z399,(R (R Z4412 u23 23) u87 87),Z399,Z399⟩,⟨Z1554,(R Z5385 u36 36),Z1554,Z1554⟩,⟨(R Z2486 u128 128),Z6504,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3252,(R Z7655 u30 30),Z3252,Z3252⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4689,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨(R u43 Z1804 43),Z5507,(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨Z2660,(R Z6908 u30 30),Z2660,Z2660⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3829,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1108,(R Z4882 u102 102),Z1108,Z1108⟩,⟨(R Z2096 u102 102),Z5746,(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2853,(R Z7261 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R Z321 u23 23),(R (R Z4260 u23 23) u87 87),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u92 (R u90 Z1337 90) 92),(R Z5284 u36 36),(R u92 (R u90 Z1337 90) 92),(R u92 (R u90 Z1337 90) 92)⟩,⟨(R u45 Z2310 45),(R Z5836 u102 102),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3073 u64 64),(R Z7435 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),Z4538,(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨(R u27 Z1591 27),Z5414,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u113 Z2518 113),(R Z6732 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3351,(R Z7777 u30 30),Z3351,Z3351⟩⟩,⟨⟨(R Z907 u26 26),Z4769,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1881,(R (R Z5547 u23 23) u87 87),Z1881,Z1881⟩,⟨Z2680,(R (R Z6958 u64 64) u128 128),Z2680,Z2680⟩,Z3615⟩⟩,⟨⟨⟨Z173,Z3875,Z173,Z173⟩,⟨Z1142,Z5202,Z1142,Z1142⟩,⟨Z2177,(R Z5762 u102 102),Z2177,Z2177⟩,⟨Z2885,(R (R Z7311 u16 16) u30 30),Z2885,Z2885⟩⟩,⟨⟨Z356,(R Z4336 u36 36),Z356,Z356⟩,⟨(R u27 Z1371 27),Z5310,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2331 45),Z5865,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3121 45),(R Z7503 u30 30),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u109 Z659 109),Z4572,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R Z5456 u102 102),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1651 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),Z6781,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3433,Z7819,Z3433,Z3433⟩⟩,⟨⟨Z992,Z4796,Z992,Z992⟩,⟨Z1947,(R (R (R Z5565 u23 23) u87 87) u102 102),Z1947,Z1947⟩,⟨Z2742,(R Z7006 u30 30),Z2742,Z2742⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3688,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R Z4805 u102 102),Z1001,Z1001⟩,⟨Z1959,(R (R Z5573 u23 23) u87 87),Z1959,Z1959⟩,⟨Z2754,Z7023,Z2754,Z2754⟩⟩,⟨⟨Z186,Z3880,Z186,Z186⟩,⟨Z1147,Z5207,Z1147,Z1147⟩,⟨Z2205,(R Z5767 u102 102),Z2205,Z2205⟩,⟨(R Z2892 u128 128),(R (R Z7323 u16 16) u30 30),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z365,Z4346,Z365,Z365⟩,⟨(R u92 (R u90 Z1452 90) 92),(R (R (R Z5331 u23 23) u36 36) u87 87),(R u92 (R u90 Z1452 90) 92),(R u92 (R u90 Z1452 90) 92)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5871,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨(R u109 Z3143 109),Z7517,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u14 Z676 14),Z4582,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u92 Z1657 92),Z5463,(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨(R u113 Z2556 113),Z6794,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3451,(R (R Z7839 u64 64) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1028,Z4849,Z1028,Z1028⟩,⟨Z2044,Z5710,Z2044,Z2044⟩,⟨Z2789,(R Z7098 u30 30),Z2789,Z2789⟩⟩,⟨⟨(R u65 Z226 65),Z4012,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1227,(R (R Z5230 u23 23) u87 87),Z1227,Z1227⟩,⟨(R u107 Z2236 107),(R (R Z5791 u36 36) u102 102),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u90 Z2976 90),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨Z388,(R (R Z4396 u23 23) u87 87),Z388,Z388⟩,⟨Z1513,Z5370,Z1513,Z1513⟩,⟨Z2435,Z6296,Z2435,Z2435⟩,⟨(R Z3207 u128 128),(R Z7600 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z758,(R Z4646 u102 102),Z758,Z758⟩,⟨(R Z1753 u36 36),Z5495,(R Z1753 u36 36),(R Z1753 u36 36)⟩,⟨(R u113 Z2613 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3795,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1091 u87 87),(R (R Z4868 u36 36) u102 102),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2072 u36 36),(R Z5731 u102 102),(R Z2072 u36 36),(R Z2072 u36 36)⟩,⟨(R Z2837 u87 87),(R (R Z7179 u16 16) u30 30),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z270,(R Z4220 u36 36),Z270,Z270⟩,⟨Z1253,Z5271,Z1253,Z1253⟩,⟨(R u107 Z2274 107),(R Z5816 u36 36),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u43 Z3005 43),Z7411,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z404,Z4516,Z404,Z404⟩,⟨(R Z1569 u78 78),(R Z5394 u102 102),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u113 Z2506 113),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3263,(R (R Z7672 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4700,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u107 Z1827 107),(R (R Z5536 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2667,(R (R Z6923 u16 16) u30 30),Z2667,Z2667⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1124,Z4896,Z1124,Z1124⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5751,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R Z2864 u64 64),(R (R Z7292 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z335,Z4293,Z335,Z335⟩,⟨(R u92 (R u90 Z1344 90) 92),Z5298,(R u92 (R u90 Z1344 90) 92),(R u92 (R u90 Z1344 90) 92)⟩,⟨(R u109 Z2315 109),Z5850,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R (R Z3078 u28 28) u64 64),(R Z7456 u30 30),(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩,⟨⟨(R (R u12 (R Z587 u11 11) 12) u16 16),Z4550,(R (R u12 (R Z587 u11 11) 12) u16 16),(R (R u12 (R Z587 u11 11) 12) u16 16)⟩,⟨(R (R Z1619 u87 87) u91 91),(R (R Z5421 u23 23) u87 87),(R (R Z1619 u87 87) u91 91),(R (R Z1619 u87 87) u91 91)⟩,⟨(R u49 Z2524 49),Z6752,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3372,(R Z7784 u30 30),Z3372,Z3372⟩⟩,⟨⟨(R u90 Z927 90),(R Z4776 u102 102),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1886,(R (R (R Z5553 u23 23) u36 36) u87 87),Z1886,Z1886⟩,⟨(R u49 Z2694 49),(R Z6973 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3710,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1016,Z4811,Z1016,Z1016⟩,⟨Z1966,(R (R Z5577 u23 23) u87 87),Z1966,Z1966⟩,⟨Z2769,Z7031,Z2769,Z2769⟩⟩,⟨⟨(R Z191 u76 76),Z3884,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1215,(R Z5214 u102 102),Z1215,Z1215⟩,⟨(R u43 Z2213 43),Z5773,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2946,(R Z7338 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z375 u16 16),Z4368,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1466,(R (R Z5335 u23 23) u87 87),Z1466,Z1466⟩,⟨(R u109 Z2356 109),Z5982,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u109 Z3151 109),(R Z7535 u30 30),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),(R Z4596 u36 36),(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1665,(R Z5476 u36 36),Z1665,Z1665⟩,⟨Z2575,(R Z6809 u30 30),Z2575,Z2575⟩,⟨Z3456,(R (R Z7852 u64 64) u128 128),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3761,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1032 92),Z4855,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨Z2049,Z5715,Z2049,Z2049⟩,⟨(R Z2809 u23 23),(R Z7137 u30 30),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u65 Z237 65),Z4036,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1241,(R (R Z5234 u23 23) u87 87),Z1241,Z1241⟩,⟨(R u107 Z2241 107),(R (R Z5795 u36 36) u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2983,(R Z7388 u16 16),Z2983,Z2983⟩⟩,⟨⟨Z392,(R (R Z4401 u23 23) u87 87),Z392,Z392⟩,⟨Z1517,(R Z5374 u102 102),Z1517,Z1517⟩,⟨(R (R Z2460 u16 16) u64 64),Z6330,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3211,(R (R Z7617 u64 64) u128 128),Z3211,Z3211⟩⟩,⟨⟨Z774,Z4676,Z774,Z774⟩,⟨Z1772,Z5500,Z1772,Z1772⟩,⟨Z2628,(R (R Z6883 u64 64) u128 128),Z2628,Z2628⟩,Z3505⟩⟩,⟨⟨⟨Z87,Z3811,Z87,Z87⟩,⟨Z1096,(R Z4873 u36 36),Z1096,Z1096⟩,⟨Z2083,Z5738,Z2083,Z2083⟩,⟨Z2841,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4234,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨(R Z1279 u26 26),Z5275,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R u45 Z2300 45),(R Z5829 u102 102),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3028 107),Z7423,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z455,(R Z4524 u102 102),Z455,Z455⟩,⟨Z1576,Z5403,Z1576,Z1576⟩,⟨(R u113 Z2510 113),(R (R Z6705 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3322,(R (R Z7687 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4708,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1866,(R (R Z5540 u23 23) u87 87),Z1866,Z1866⟩,⟨Z2673,Z6933,Z2673,Z2673⟩,Z3574⟩⟩,⟨⟨⟨Z139,Z3861,Z139,Z139⟩,⟨Z1131,Z4900,Z1131,Z1131⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5755 u36 36),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2870,(R Z7300 u16 16),Z2870,Z2870⟩⟩,⟨⟨Z348,Z4299,Z348,Z348⟩,⟨(R u92 (R u90 Z1348 90) 92),Z5302,(R u92 (R u90 Z1348 90) 92),(R u92 (R u90 Z1348 90) 92)⟩,⟨(R u109 Z2323 109),Z5856,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3099 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z618,(R Z4557 u102 102),Z618,Z618⟩,⟨(R (R Z1623 u87 87) u91 91),(R (R Z5425 u23 23) u87 87),(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u49 Z2528 49),(R Z6764 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3385,(R (R (R Z7790 u30 30) u64 64) u128 128),Z3385,Z3385⟩⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4783,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u45 Z1892 45),(R (R (R Z5558 u23 23) u36 36) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3716,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u92 Z1020 92),(R (R (R Z4817 u23 23) u36 36) u87 87),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z2006,(R (R Z5581 u23 23) u87 87),Z2006,Z2006⟩,⟨Z2778,(R (R Z7052 u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u1 Z195 1),Z3990,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1219,Z5219,Z1219,Z1219⟩,⟨(R u107 Z2226 107),Z5778,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2957,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨Z380,(R (R Z4381 u23 23) u87 87),Z380,Z380⟩,⟨(R Z1491 u30 30),(R (R Z5339 u23 23) u87 87),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6066 u30 30),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R (R Z3180 u30 30) u64 64),Z7567,(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z724,(R Z4620 u36 36),Z724,Z724⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5481 u102 102),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2587 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3765,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1038,(R Z4859 u36 36),Z1038,Z1038⟩,⟨Z2057,(R Z5721 u36 36),Z2057,Z2057⟩,⟨Z2818,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u14 Z249 14),Z4190,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1245,Z5262,Z1245,Z1245⟩,⟨(R u43 (R u12 Z2246 12) 43),(R Z5802 u36 36),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨(R u90 Z2987 90),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z396,(R (R Z4405 u23 23) u87 87),Z396,Z396⟩,⟨Z1549,(R (R Z5382 u36 36) u102 102),Z1549,Z1549⟩,⟨Z2483,(R Z6457 u30 30),Z2483,Z2483⟩,⟨(R Z3236 u64 64),(R Z7652 u30 30),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨Z812,Z4684,Z812,Z812⟩,⟨(R Z1780 u102 102),Z5504,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2650,Z6895,Z2650,Z2650⟩,Z3521⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3823,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1102,(R Z4879 u102 102),Z1102,Z1102⟩,⟨Z2093,Z5742,Z2093,Z2093⟩,⟨Z2847,(R (R Z7237 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4248,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u92 (R u90 Z1334 90) 92),(R Z5281 u36 36),(R u92 (R u90 Z1334 90) 92),(R u92 (R u90 Z1334 90) 92)⟩,⟨(R u45 Z2307 45),(R Z5833 u102 102),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u107 Z3042 107),Z7429,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z4534,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u27 Z1584 27),Z5410,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u113 Z2515 113),(R Z6722 u30 30),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3327,(R Z7771 u30 30),Z3327,Z3327⟩⟩,⟨⟨Z883,Z4724,Z883,Z883⟩,⟨Z1877,(R (R Z5544 u23 23) u87 87),Z1877,Z1877⟩,⟨Z2677,Z6939,Z2677,Z2677⟩,Z3595⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3868,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1137,(R (R Z5194 u23 23) u87 87),Z1137,Z1137⟩,⟨Z2171,(R Z5759 u36 36),Z2171,Z2171⟩,⟨Z2878,(R Z7305 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R Z352 u87 87),Z4326,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1352 90),Z5307,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2328 109),Z5860,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3115 45),(R (R Z7485 u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z4566,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R Z5429 u23 23) u87 87),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1648 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R u49 Z2532 49),(R Z6774 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3395,(R (R (R Z7795 u30 30) u64 64) u128 128),Z3395,Z3395⟩⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R Z4790 u36 36),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u109 Z1931 109),(R (R (R Z5562 u23 23) u87 87) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2725 113),(R Z7003 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3733,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 Z1024 92),(R (R Z4822 u23 23) u87 87),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z2021,(R (R Z5585 u23 23) u87 87),Z2021,Z2021⟩,⟨(R Z2784 u102 102),(R (R (R Z7067 u16 16) u64 64) u128 128),(R Z2784 u102 102),(R Z2784 u102 102)⟩⟩,⟨⟨(R u1 Z211 1),(R (R Z3995 u23 23) u87 87),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1223 u23 23),(R (R Z5225 u23 23) u87 87),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2230 107),Z5786,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z2968 u26 26),(R (R Z7365 u16 16) u30 30),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z384,(R (R (R Z4385 u23 23) u36 36) u87 87),Z384,Z384⟩,⟨Z1501,Z5366,Z1501,Z1501⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3189,(R Z7579 u30 30),Z3189,Z3189⟩⟩,⟨⟨(R (R Z749 u11 11) u16 16),(R Z4638 u102 102),(R (R Z749 u11 11) u16 16),(R (R Z749 u11 11) u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5486 u102 102),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2603 113),(R Z6851 u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3773,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,Z4864,Z1076,Z1076⟩,⟨Z2064,(R Z5727 u102 102),Z2064,Z2064⟩,⟨Z2830,(R (R Z7172 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u14 Z261 14),Z4212,(R u14 Z261 14),(R u14 Z261 14)⟩,⟨(R Z1249 u87 87),Z5267,(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨(R u107 Z2269 107),(R Z5808 u36 36),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u90 Z2991 90),(R Z7402 u30 30),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z400,(R (R Z4414 u23 23) u87 87),Z400,Z400⟩,⟨(R u90 Z1556 90),(R Z5386 u36 36),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u49 Z2490 49),(R Z6570 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3258 u128 128),(R Z7656 u30 30),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4691,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨(R Z1807 u36 36),Z5508,(R Z1807 u36 36),(R Z1807 u36 36)⟩,⟨Z2661,(R (R Z6916 u64 64) u128 128),Z2661,Z2661⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3830,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1111,Z4886,Z1111,Z1111⟩,⟨(R Z2097 u102 102),Z5747,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2856,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2856,Z2856⟩⟩,⟨⟨(R Z323 u23 23),Z4272,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1338 90),(R Z5289 u102 102),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u45 Z2311 45),(R Z5837 u102 102),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R (R Z3074 u28 28) u64 64),Z7440,(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩,⟨⟨(R u107 Z551 107),Z4539,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1601,Z5415,Z1601,Z1601⟩,⟨(R u113 Z2519 113),Z6736,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3352,(R Z7778 u30 30),Z3352,Z3352⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4770 u23 23) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1882,(R (R Z5548 u23 23) u87 87),Z1882,Z1882⟩,⟨(R u49 Z2682 49),Z6959,(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3616⟩⟩,⟨⟨⟨Z174,Z3876,Z174,Z174⟩,⟨Z1143,Z5203,Z1143,Z1143⟩,⟨Z2178,(R Z5763 u102 102),Z2178,Z2178⟩,⟨(R Z2887 u128 128),(R Z7314 u16 16),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z357,(R Z4337 u102 102),Z357,Z357⟩,⟨(R (R u27 (R Z1383 u11 11) 27) u28 28),Z5311,(R (R u27 (R Z1383 u11 11) 27) u28 28),(R (R u27 (R Z1383 u11 11) 27) u28 28)⟩,⟨(R u45 Z2332 45),Z5866,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3134 109),Z7506,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4573,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u92 Z1652 92),Z5458,(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u113 Z2552 113),(R Z6784 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3434,(R (R Z7822 u64 64) u128 128),Z3434,Z3434⟩⟩,⟨⟨Z993,Z4798,Z993,Z993⟩,⟨Z1950,(R (R Z5566 u23 23) u87 87),Z1950,Z1950⟩,⟨Z2745,(R Z7007 u30 30),Z2745,Z2745⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33217 ok33217)
