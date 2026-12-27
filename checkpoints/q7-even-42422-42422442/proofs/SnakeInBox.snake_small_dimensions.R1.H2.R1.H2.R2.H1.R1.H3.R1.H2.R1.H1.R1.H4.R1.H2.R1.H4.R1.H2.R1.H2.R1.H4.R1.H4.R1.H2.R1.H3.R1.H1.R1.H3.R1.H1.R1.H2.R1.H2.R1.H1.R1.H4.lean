import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s25683 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211631) (lf 57349) (lf 57349)) (node (lf 88253503491431971867082756) (lf 900806791724777500) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100949364644900102929465358) (lf 116555749425216) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 130307900154029)) (node (node (lf 79791760605869320014209030) (lf 107212987154460) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1941677) (lf 9371756724247253647390) (lf 1941677) (lf 1941677)) (node (lf 9002984002601856041108) (lf 1044923083876270092) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 8523800679)) (node (node (lf 113810124955787) (lf 1597560) (lf 113810124955787) (lf 113810124955787)) (node (lf 11585104751532957843482) (lf 98967589650476) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369933) (lf 1044932980823097394) (lf 8389369933) (lf 8389369933)) (lf 3227913)) (node (node (lf 10671546503) (lf 900799095143661584) (lf 10671546503) (lf 10671546503)) (node (lf 44535120437257) (lf 917568) (lf 44535120437257) (lf 44535120437257)) (lf 15906709733) (lf 3375425))) (node (node (node (lf 1597575) (lf 3408249) (lf 1597575) (lf 1597575)) (node (lf 11342766215) (lf 12482723868) (lf 11342766215) (lf 11342766215)) (node (lf 44535523123217) (lf 1144027563506466894) (lf 44535523123217) (lf 44535523123217)) (lf 13503584177088541573222)) (node (node (lf 7379454317793767399558) (lf 13087522846) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1417385) (lf 918821190502973470) (lf 1417385) (lf 1417385)) (node (lf 1777815) (lf 738678309348737038) (lf 1777815) (lf 1777815)) (lf 16846315707)) (node (node (lf 79724190736521) (lf 109964249923656) (lf 79724190736521) (lf 79724190736521)) (node (lf 138550948823212) (lf 94566053969964) (lf 138550948823212) (lf 138550948823212)) (node (lf 1826975) (lf 1099005863165591656) (lf 1826975) (lf 1826975)) (lf 3227925)) (node (node (lf 1269787) (lf 711652308303462424) (lf 1269787) (lf 1269787)) (node (lf 128107132035209) (lf 116562057658446) (lf 128107132035209) (lf 128107132035209)) (lf 15638257831) (lf 3490121))) (node (node (node (lf 4630814725) (lf 3408255) (lf 4630814725) (lf 4630814725)) (node (lf 128104447402121) (lf 102262098051100) (lf 128104447402121) (lf 128104447402121)) (node (lf 123709085573325) (lf 720654014831771656) (lf 123709085573325) (lf 123709085573325)) (lf 7852679219)) (node (node (lf 13624500363) (lf 98960341893155) (lf 13624500363) (lf 13624500363)) (node (lf 3557187605) (lf 774711499179786280) (lf 3557187605) (lf 3557187605)) (node (lf 5973286937) (lf 936836693356052500) (lf 5973286937) (lf 5973286937)) (lf 2089087)) (node (node (lf 12013756563) (lf 83572547584016) (lf 12013756563) (lf 12013756563)) (node (lf 21475369022) (lf 954862082686713908) (lf 21475369022) (lf 21475369022)) (lf 876647) (lf 3522847)) (node (node (lf 10478164980977407000588) (lf 102264782405656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8634004080183119200394) (lf 16912449648) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 128108608430249) (lf 3473749))) (node (node (node (lf 2617368583) (lf 107212584484888) (lf 2617368583) (lf 2617368583)) (node (lf 8633913990596238000266) (lf 1144026463994478620) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1745107) (lf 7674647250169005228040) (lf 1745107) (lf 1745107)) (lf 112434676557187077582389300)) (node (node (lf 918828891648401546) (lf 13691805772) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16443154581) (lf 138549740404776) (lf 16443154581) (lf 16443154581)) (node (lf 104576584825608356753915930) (lf 801732003874881574) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3162371)) (node (node (lf 117110136316053) (lf 98965710602256) (lf 117110136316053) (lf 117110136316053)) (node (lf 125907571875973) (lf 1144013269855240244) (lf 125907571875973) (lf 125907571875973)) (lf 1925315) (lf 3260715)) (node (node (lf 123705863905425) (lf 837753101628162072) (lf 123705863905425) (lf 123705863905425)) (node (lf 130306155323589) (lf 927851479636181056) (lf 130306155323589) (lf 130306155323589)) (lf 15906726059) (lf 3162467)))) (node (node (node (node (lf 90119) (lf 3408241) (lf 90119) (lf 90119)) (node (lf 88255274414894044026257412) (lf 86869471903772) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8781650092566125297862) (lf 138546787516480) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 139104127393965)) (node (node (lf 110511187370119) (lf 13086752796) (lf 110511187370119) (lf 110511187370119)) (node (lf 1564843) (lf 112160789856286) (lf 1564843) (lf 1564843)) (node (lf 974937) (lf 7674584201973245181964) (lf 974937) (lf 974937)) (lf 8121131113)) (node (node (lf 13892706439) (lf 102265520652346) (lf 13892706439) (lf 13892706439)) (node (lf 12550824107) (lf 109962706092076) (lf 12550824107) (lf 12550824107)) (node (lf 15101305037) (lf 1062953976402378814) (lf 15101305037) (lf 15101305037)) (lf 3293453)) (node (node (lf 10330573011789929414664) (lf 79172353916944) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 99135164195684672269221896) (lf 113263120072776) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 16443613413) (lf 3522881))) (node (node (node (lf 1597587) (lf 3506553) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 13825064988) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750395977) (lf 1062965519932293132) (lf 53331750395977) (lf 53331750395977)) (lf 17114718439)) (node (node (lf 2885787659) (lf 954870333990141982) (lf 2885787659) (lf 2885787659)) (node (lf 11544101008) (lf 86869472182302) (lf 11544101008) (lf 11544101008)) (node (lf 1630359) (lf 882793497424855054) (lf 1630359) (lf 1630359)) (lf 1711436586065756268)) (node (node (lf 114909770817679) (lf 1135019269370642508) (lf 114909770817679) (lf 114909770817679)) (node (lf 16912908460) (lf 112162266251316) (lf 16912908460) (lf 16912908460)) (node (lf 1585320401457348696) (lf 8707718976887310499876) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3424537)) (node (node (lf 3959676955) (lf 92369177608216) (lf 3959676955) (lf 3959676955)) (node (lf 8560262138234951729288) (lf 138552290541646) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 66528037642343) (lf 3440973))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 15637749897) (lf 112155286831132) (lf 15637749897) (lf 15637749897)) (node (lf 123709085573265) (lf 738678308946083848) (lf 123709085573265) (lf 123709085573265)) (lf 16577880243)) (node (node (lf 24740957888523) (lf 107214464286772) (lf 24740957888523) (lf 24740957888523)) (node (lf 64324987412501) (lf 7600869298665473605672) (lf 64324987412501) (lf 64324987412501)) (node (lf 14564368537) (lf 8560226080294565445652) (lf 14564368537) (lf 14564368537)) (lf 14093884494345342271550)) (node (node (lf 29139004497941) (lf 837748699420655632) (lf 29139004497941) (lf 29139004497941)) (node (lf 1630403) (lf 7527172400960118521908) (lf 1630403) (lf 1630403)) (lf 942147) (lf 3260709)) (node (node (lf 10551960982613777399830) (lf 113259898847256) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535388872717) (lf 139654889193596) (lf 44535388872717) (lf 44535388872717)) (lf 1049465172316979368) (lf 3359067))) (node (node (node (lf 11208302727) (lf 10201096216) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964941) (lf 116556286296092) (lf 59926403964941) (lf 59926403964941)) (node (lf 1744981) (lf 8560226073697495678984) (lf 1744981) (lf 1744981)) (lf 139104664576213)) (node (node (lf 43431850270727) (lf 14228414548) (lf 43431850270727) (lf 43431850270727)) (node (lf 4362510361) (lf 900812289283194920) (lf 4362510361) (lf 4362510361)) (node (lf 1728715) (lf 1098969579281874982) (lf 1728715) (lf 1728715)) (lf 3227907)) (node (node (lf 954862087250813074) (lf 9664200720) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 7822338331541218279556) (lf 113262180548666) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 8929278100447367282850) (lf 3162419)) (node (node (lf 123156108083344) (lf 954846689523925016) (lf 123156108083344) (lf 123156108083344)) (node (lf 130305886822541) (lf 1135017065582231616) (lf 130305886822541) (lf 130305886822541)) (lf 15772246187) (lf 3342691)))) (node (node (node (node (lf 1106053) (lf 3506545) (lf 1106053) (lf 1106053)) (node (lf 8412490009117514285188) (lf 837761893560287260) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 8781650092016033906830) (lf 918844282663174216) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 1135037413527748780)) (node (node (lf 110511187370117) (lf 123158389325852) (lf 110511187370117) (lf 110511187370117)) (node (lf 1368207) (lf 10604183582) (lf 1368207) (lf 1368207)) (node (lf 679959) (lf 8707718963693170966540) (lf 679959) (lf 679959)) (lf 8389615675)) (node (node (lf 44531361898509) (lf 109962102112320) (lf 44531361898509) (lf 44531361898509)) (node (lf 16845856939) (lf 123156845821996) (lf 16845856939) (lf 16845856939)) (node (lf 16980353229) (lf 1044942876427747396) (lf 16980353229) (lf 16980353229)) (lf 3293455)) (node (node (lf 119307280490633) (lf 9371864802941729341456) (lf 119307280490633) (lf 119307280490633)) (node (lf 128106595147973) (lf 13422755912) (lf 128106595147973) (lf 128106595147973)) (lf 16443547813) (lf 3227973))) (node (node (node (lf 1409359877) (lf 3391869) (lf 1409359877) (lf 1409359877)) (node (lf 57727112241161) (lf 983068) (lf 57727112241161) (lf 57727112241161)) (node (lf 53331750395921) (lf 122606956314666) (lf 53331750395921) (lf 53331750395921)) (lf 62129856946257)) (node (node (lf 9597722763) (lf 1144021518340046878) (lf 9597722763) (lf 9597722763)) (node (lf 11289920812058490978322) (lf 918821193455861790) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6510288981) (lf 1098966279539032078) (lf 6510288981) (lf 6510288981)) (lf 2072827)) (node (node (lf 10805715081) (lf 116561319690324) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956063) (lf 12080513076) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101304993) (lf 8781695128555888640080) (lf 15101304993) (lf 15101304993)) (lf 3473693)) (node (node (lf 12550627475) (lf 810731500105793560) (lf 12550627475) (lf 12550627475)) (node (lf 5302231115) (lf 14228062292) (lf 5302231115) (lf 5302231115)) (lf 62129453998121) (lf 3408207))) (node (node (node (lf 11074183301) (lf 9664225296) (lf 11074183301) (lf 11074183301)) (node (lf 10994520700901422022666) (lf 138546787123228) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 123709085524113) (lf 882793497022201864) (lf 123709085524113) (lf 123709085524113)) (lf 68727329415253)) (node (node (lf 42334217707533) (lf 12483584058) (lf 42334217707533) (lf 42334217707533)) (node (lf 64324987297813) (lf 11274813480) (lf 64324987297813) (lf 64324987297813)) (node (lf 761931) (lf 855774099891798052) (lf 761931) (lf 761931)) (lf 17114783935)) (node (node (lf 83417800140907063963435012) (lf 79172353622032) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 97926681115943860034904130) (lf 9371846808334429126708) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (lf 1990885) (lf 3211559)) (node (node (lf 8191075032088930599054) (lf 10201530392) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 100344827885064449117683724) (lf 102262098100282) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7449976939) (lf 3318163))) (node (node (node (lf 1122313) (lf 900803493190197272) (lf 1122313) (lf 1122313)) (node (lf 1417387) (lf 138546787581980) (lf 1417387) (lf 1417387)) (node (lf 102762974726248130400632852) (lf 720654015100207116) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 139104664330421)) (node (node (lf 9961376916589078724614) (lf 15033983072) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 4362412057) (lf 7600959370658021179432) (lf 4362412057) (lf 4362412057)) (node (lf 9224371956932425629850) (lf 936842191719497770) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3293443)) (node (node (lf 2080579607) (lf 116557896908816) (lf 2080579607) (lf 2080579607)) (node (lf 1630279) (lf 12483231802) (lf 1630279) (lf 1630279)) (lf 7047258181) (lf 3178809)) (node (node (lf 417827) (lf 1143997876692058136) (lf 417827) (lf 417827)) (node (lf 8707800064226900869260) (lf 1008918473160097856) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 68727060930605) (lf 3309929)))) (node (node (node (node (lf 1597573) (lf 3309941) (lf 1597573) (lf 1597573)) (node (lf 1324114368224616482) (lf 11543085084) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 62127843434573) (lf 954873079682203720) (lf 62127843434573) (lf 62127843434573)) (lf 69826572574823)) (node (node (lf 110512261243017) (lf 138549404860444) (lf 110512261243017) (lf 110512261243017)) (node (lf 1958031) (lf 7527109338470707314718) (lf 1958031) (lf 1958031)) (node (lf 103367511432038938879508502) (lf 9002947933666353479692) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980599027)) (node (node (lf 10035389073414974177288) (lf 139651063988288) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 16980074677) (lf 139649520484396) (lf 16980074677) (lf 16980074677)) (node (lf 778271) (lf 1062963872007028816) (lf 778271) (lf 778271)) (lf 3440913)) (node (node (lf 972865490711134356) (lf 83570400133144) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 114912455598217) (lf 13691125836) (lf 114912455598217) (lf 114912455598217)) (lf 7047274535) (lf 3375433))) (node (node (node (lf 2483134469) (lf 3506557) (lf 2483134469) (lf 2483134469)) (node (lf 7046766601) (lf 900822184887795740) (lf 7046766601) (lf 7046766601)) (node (lf 62127843385361) (lf 129756533358700) (lf 62127843385361) (lf 62127843385361)) (lf 1657386792662171728)) (node (node (lf 10403045515) (lf 13087637548) (lf 10403045515) (lf 10403045515)) (node (lf 8929061900174174208146) (lf 86869472575518) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 6510288969) (lf 747685509006147604) (lf 6510288969) (lf 6510288969)) (lf 2072813)) (node (node (lf 1204243) (lf 1144037463741677664) (lf 1204243) (lf 1204243)) (node (lf 17114325179) (lf 837768494790950964) (lf 17114325179) (lf 17114325179)) (lf 843877) (lf 3408159)) (node (node (lf 1279038238836817932) (lf 8264952076524132401176) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 15772262603) (lf 15033368672) (lf 15772262603) (lf 15772262603)) (lf 108807456308923179341512744) (lf 3342673))) (node (node (node (lf 1105927) (lf 900827137522073616) (lf 1105927) (lf 1105927)) (node (lf 10994736881380117200906) (lf 109959216431132) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1008921229322158224) (lf 1098966279136378888) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 66528305913909)) (node (node (lf 112709673787531) (lf 1597504) (lf 112709673787531) (lf 112709673787531)) (node (lf 134702322573477) (lf 116559507521576) (lf 134702322573477) (lf 134702322573477)) (node (lf 1007699) (lf 1062939682751217700) (lf 1007699) (lf 1007699)) (lf 2081020)) (node (node (lf 117108257235091) (lf 711647910256951312) (lf 117108257235091) (lf 117108257235091)) (node (lf 117111747322053) (lf 927840487338524724) (lf 117111747322053) (lf 117111747322053)) (lf 1990887) (lf 3326247)) (node (node (lf 8191210140077751713934) (lf 7379535382582227583000) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912724082885) (lf 927843785873408058) (lf 114912724082885) (lf 114912724082885)) (lf 7449960491) (lf 3473761))) (node (node (node (lf 79790579942186610048679940) (lf 107212585173016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15906218155) (lf 94568603549726) (lf 15906218155) (lf 15906218155)) (node (lf 134704470204565) (lf 765699906978791436) (lf 134704470204565) (lf 134704470204565)) (lf 1135041812513849524)) (node (node (lf 10671497359) (lf 1597552) (lf 10671497359) (lf 10671497359)) (node (lf 1405189057927249944) (lf 954855487496159272) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 6510321693) (lf 1098971778305130538) (lf 6510321693) (lf 6510321693)) (lf 3514795)) (node (node (lf 10268893331) (lf 138548129792016) (lf 10268893331) (lf 10268893331)) (node (lf 13893165191) (lf 13690830912) (lf 13893165191) (lf 13893165191)) (lf 7315693605) (lf 3522875)) (node (node (lf 1466531) (lf 9298113859841822457880) (lf 1466531) (lf 1466531)) (node (lf 1695823) (lf 1144026463994478656) (lf 1695823) (lf 1695823)) (lf 110016382146554406048989228) (lf 3244397))))) (node (node (node (node (node (lf 90117) (lf 3285391) (lf 90117) (lf 90117)) (node (lf 88255274414894044227608610) (lf 918821190502694940) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 100949364644900102929432590) (lf 116556286296128) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 139104127590605)) (node (node (lf 79791760605869320014209028) (lf 1335324) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 11611185293) (lf 102265185058846) (lf 11611185293) (lf 11611185293)) (node (lf 9003002017000365523092) (lf 1062937482385784844) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 17114783987)) (node (node (lf 13892706443) (lf 16912769148) (lf 13892706443) (lf 13892706443)) (node (lf 94905178124557991190806554) (lf 7527082324569524437036) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 6241755165) (lf 1062947379332612146) (lf 6241755165) (lf 6241755165)) (lf 3293449)) (node (node (lf 1253401) (lf 918813493921579024) (lf 1253401) (lf 1253401)) (node (lf 57729259970569) (lf 983104) (lf 57729259970569) (lf 57729259970569)) (lf 16443580645) (lf 3408193))) (node (node (node (lf 1204363) (lf 3424633) (lf 1204363) (lf 1204363)) (node (lf 1035920284480454790) (lf 524316) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 62128917192783) (lf 950373879711924232) (lf 62128917192783) (lf 62128917192783)) (lf 13503521126143666995278)) (node (node (lf 7379454317793767399556) (lf 89620801388574) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1417361) (lf 927828389891932190) (lf 1417361) (lf 1417361)) (node (lf 1728711) (lf 747685508603494414) (lf 1728711) (lf 1728711)) (lf 16846250171)) (node (node (lf 9731956877) (lf 109964249989192) (lf 9731956877) (lf 9731956877)) (node (lf 16912957620) (lf 102266661453876) (lf 16912957620) (lf 16912957620)) (node (lf 1843297) (lf 1099008062188847212) (lf 1843297) (lf 1843297)) (lf 3277077)) (node (node (lf 2080612379) (lf 711652312061558808) (lf 2080612379) (lf 2080612379)) (node (lf 8560262142083443769540) (lf 123159127523406) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 16577781927) (lf 3244363))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 102262634922012) (lf 11342749833) (lf 11342749833)) (node (lf 114912858316945) (lf 7674485120582419595272) (lf 114912858316945) (lf 114912858316945)) (lf 16577896691)) (node (node (lf 7453250302387237781643) (lf 98966985769012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 7852171315) (lf 774711502937882664) (lf 7852171315) (lf 7852171315)) (node (lf 8120901657) (lf 1044923084413141012) (lf 8120901657) (lf 8120901657)) (lf 14093884496544902529118)) (node (node (lf 7748434236364146507923) (lf 684626312492679184) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 565315) (lf 98963563216948) (lf 565315) (lf 565315)) (lf 942183) (lf 3178789)) (node (node (lf 1279072873654419468) (lf 10201071640) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 1679437) (lf 17046683760) (lf 1679437) (lf 1679437)) (lf 128108474212521) (lf 3490133))) (node (node (node (lf 79187223900077411688054791) (lf 878296495538143256) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 1417261) (lf 954876376337989660) (lf 1417261) (lf 1417261)) (node (lf 1728707) (lf 7674701293364533772296) (lf 1728707) (lf 1728707)) (lf 112434528969722038816768052)) (node (node (lf 918828891447050372) (lf 13825761358) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 134702322458773) (lf 139649252048936) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810643) (lf 882796797167697958) (lf 1810643) (lf 1810643)) (lf 3187075)) (node (node (lf 117110136283269) (lf 810727102059282448) (lf 117110136283269) (lf 117110136283269)) (node (lf 125908377247941) (lf 12482773050) (lf 125908377247941) (lf 125908377247941)) (lf 1925283) (lf 3309867)) (node (node (lf 88521290481808) (lf 900803493190172696) (lf 88521290481808) (lf 88521290481808)) (node (lf 114912724033677) (lf 954873077803057216) (lf 114912724033677) (lf 114912724033677)) (lf 16846282987) (lf 3195235)))) (node (node (node (node (lf 155655) (lf 3441009) (lf 155655) (lf 155655)) (node (lf 125906229436549) (lf 1134993975837704220) (lf 125906229436549) (lf 125906229436549)) (node (lf 8191291231262545068174) (lf 139646433361984) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1135037413930598604)) (node (node (lf 110512261111943) (lf 109962102112284) (lf 110512261111943) (lf 110512261111943)) (node (lf 1400975) (lf 116558836432926) (lf 1400975) (lf 1400975)) (node (lf 729111) (lf 8707601870102859120652) (lf 729111) (lf 729111)) (lf 13872496543863466164312)) (node (node (lf 13892837519) (lf 107214866481210) (lf 13892837519) (lf 13892837519)) (node (lf 12550824091) (lf 112161729380396) (lf 12550824091) (lf 12550824091)) (node (lf 16980386013) (lf 1071961175657136190) (lf 16980386013) (lf 16980386013)) (lf 3162383)) (node (node (lf 84122774184073) (lf 79172890787856) (lf 84122774184073) (lf 84122774184073)) (node (lf 99135754527523827993837576) (lf 116561655005256) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (lf 15906676933) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3187075) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 57727112241189) (lf 14227767324) (lf 57727112241189) (lf 57727112241189)) (node (lf 62127843418185) (lf 116009483894820) (lf 62127843418185) (lf 62127843418185)) (lf 17114718415)) (node (node (lf 5033271307) (lf 107212987826206) (lf 5033271307) (lf 5033271307)) (node (lf 1466419) (lf 1134993975837982750) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 936836692953399310) (lf 2023575) (lf 2023575)) (lf 1711436586065756252)) (node (node (lf 9731940489) (lf 1144026468625399884) (lf 9731940489) (lf 9731940489)) (node (lf 1564735) (lf 113261777895476) (lf 1564735) (lf 1564735)) (node (lf 1585320401457348688) (lf 8707718980185845383210) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375389)) (node (node (lf 10671579283) (lf 7822176175558769311768) (lf 10671579283) (lf 10671579283)) (node (lf 8560262142083443769480) (lf 139651802185806) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 66528037642341) (lf 3457357))) (node (node (node (lf 10000375941) (lf 107212047613968) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 113254932676636) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 123709085556937) (lf 747685508200841224) (lf 123709085556937) (lf 123709085556937)) (lf 16846315699)) (node (node (lf 15944059559941) (lf 1144013272338382900) (lf 15944059559941) (lf 15944059559941)) (node (lf 3557072917) (lf 810740299420041256) (lf 3557072917) (lf 3557072917)) (node (lf 15101272265) (lf 747687708834709540) (lf 15101272265) (lf 15101272265)) (lf 115457101795695841518534718)) (node (node (lf 46731190542357) (lf 79169132396560) (lf 46731190542357) (lf 46731190542357)) (node (lf 1663171) (lf 7600959377255090946100) (lf 1663171) (lf 1663171)) (lf 106994141370981130044981282) (lf 3309861)) (node (node (lf 10551960982613777399822) (lf 116558433779736) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 59928551661581) (lf 900822184887844922) (lf 59928551661581) (lf 59928551661581)) (lf 128108541313192) (lf 3391835))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (node (lf 59926403915789) (lf 1135023662652096540) (lf 59926403915789) (lf 59926403915789)) (node (lf 64327135043605) (lf 8707800026287440527368) (lf 64327135043605) (lf 64327135043605)) (lf 134706483601589)) (node (node (lf 43432789811215) (lf 14227767363) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120705077) (lf 92366493450280) (lf 8120705077) (lf 8120705077)) (node (lf 2056395) (lf 801734202898137130) (lf 2056395) (lf 2056395)) (lf 3252619)) (node (node (lf 954862087049461892) (lf 109960827043856) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8412634141899923931268) (lf 116560715481146) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1876069) (lf 3195187)) (node (node (lf 303139) (lf 83570400428056) (lf 303139) (lf 303139)) (node (lf 130306960629901) (lf 1144024264971190336) (lf 130306960629901) (lf 130306960629901)) (lf 9224444023324234301610) (lf 3178857)))) (node (node (node (node (lf 1138821) (lf 3178869) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 92363272028188) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1712209) (lf 7822347338732888768584) (lf 1712209) (lf 1712209)) (lf 1957999)) (node (node (lf 92919001391241) (lf 13087146012) (lf 92919001391241) (lf 92919001391241)) (node (lf 1958055) (lf 138549069316126) (lf 1958055) (lf 1958055)) (node (lf 974919) (lf 7674728317161321299980) (lf 974919) (lf 974919)) (lf 8523833459)) (node (node (lf 44531361898505) (lf 138549404860480) (lf 44531361898505) (lf 44531361898505)) (node (lf 105015911276715) (lf 11543642156) (lf 105015911276715) (lf 105015911276715)) (node (lf 794719) (lf 1062957274937262148) (lf 794719) (lf 794719)) (lf 3326223)) (node (node (lf 119307817394313) (lf 1143993478646005776) (lf 119307817394313) (lf 119307817394313)) (node (lf 110514274869385) (lf 138551887888456) (lf 110514274869385) (lf 110514274869385)) (lf 15369543845) (lf 3260741))) (node (node (node (lf 2483101701) (lf 3416479) (lf 2483101701) (lf 2483101701)) (node (lf 2751766537) (lf 16912449564) (lf 2751766537) (lf 2751766537)) (node (lf 62127843418129) (lf 116011228725310) (lf 62127843418129) (lf 62127843418129)) (lf 62129722695761)) (node (node (lf 10403029131) (lf 810740296400142376) (lf 10403029131) (lf 10403029131)) (node (lf 92487031319405306755432466) (lf 927828392710619166) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 5973385289) (lf 8560226076996030562318) (lf 5973385289) (lf 5973385289)) (lf 16980599029)) (node (node (lf 14026940553) (lf 1144030866671910996) (lf 14026940553) (lf 14026940553)) (node (lf 69823216705567) (lf 12080578612) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272225) (lf 9003056057440805912656) (lf 15101272225) (lf 15101272225)) (lf 3490077)) (node (node (lf 12550627467) (lf 7379508360984463310872) (lf 12550627467) (lf 12550627467)) (node (lf 7181295691) (lf 138552693194836) (lf 7181295691) (lf 7181295691)) (lf 66527500509225) (lf 3440975))) (node (node (node (lf 13221666949) (lf 13087408144) (lf 13221666949) (lf 13221666949)) (node (lf 10994736881380184383522) (lf 139646432968732) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 1008921229322191048) (lf 936836692550746120) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 68727597867109)) (node (node (lf 42334217805837) (lf 12482797626) (lf 42334217805837) (lf 42334217805837)) (node (lf 12148170917) (lf 109962437656616) (lf 12148170917) (lf 12148170917)) (node (lf 1007709) (lf 882795697656070180) (lf 1007709) (lf 1007709)) (lf 17114718399)) (node (node (lf 83418980840614172431630340) (lf 79172890492944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 97926681079912863791333380) (lf 918833287546896436) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1876163) (lf 3227943)) (node (node (lf 8191210140627843104918) (lf 138548666662936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 100344827939109294114947084) (lf 102262634971194) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 7315742795) (lf 3375457))) (node (node (node (lf 40133315338247) (lf 900827138058944536) (lf 40133315338247) (lf 40133315338247)) (node (lf 11611234445) (lf 139646433427484) (lf 11611234445) (lf 11611234445)) (node (lf 102762974708232082422267924) (lf 720657313635139596) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 134705544077493)) (node (node (lf 9961593089371192508422) (lf 917539) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8120705065) (lf 900812291967615016) (lf 8120705065) (lf 8120705065)) (node (lf 6510321749) (lf 1044928582776586282) (lf 6510321749) (lf 6510321749)) (lf 3318163)) (node (node (lf 1677910023) (lf 123154966773776) (lf 1677910023) (lf 1677910023)) (node (lf 5302198343) (lf 138550948364346) (lf 5302198343) (lf 5302198343)) (lf 7047258149) (lf 3211577)) (node (node (lf 1351843) (lf 7600959361861928157208) (lf 1351843) (lf 1351843)) (node (lf 8707854109071898132620) (lf 112157702848576) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 62129722466349) (lf 3342697)))) (node (node (node (node (lf 1138823) (lf 3342709) (lf 1138823) (lf 1138823)) (node (lf 10847144904496058220550) (lf 837764092583575580) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535523155985) (lf 1144024264971518024) (lf 44535523155985) (lf 44535523155985)) (lf 62129856897103)) (node (node (lf 6198790635083801870468) (lf 138551552344092) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 16040419471) (lf 837756400163045406) (lf 16040419471) (lf 16040419471)) (node (lf 1777875) (lf 8707908114877520871436) (lf 1777875) (lf 1777875)) (lf 16980599019)) (node (node (lf 1225023080250851340) (lf 918844288233209928) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 16980074669) (lf 7527109346167288709164) (lf 16980074669) (lf 16980074669)) (node (lf 1843423) (lf 1098992669026058320) (lf 1843423) (lf 1843423)) (lf 3457297)) (node (node (lf 972861642219094152) (lf 83570937004056) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 128107668906181) (lf 13691191372) (lf 128107668906181) (lf 128107668906181)) (lf 7449927719) (lf 3408201))) (node (node (node (lf 4630618117) (lf 3539325) (lf 4630618117) (lf 4630618117)) (node (lf 11342766245) (lf 918836583665713180) (lf 11342766245) (lf 11342766245)) (node (lf 62128917192721) (lf 1098994321514725456) (lf 62128917192721) (lf 62128917192721)) (lf 1657386792662138960)) (node (node (lf 11476787339) (lf 94566053412899) (lf 11476787339) (lf 11476787339)) (node (lf 1089973376418857106) (lf 1134993975838441502) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8120967257) (lf 765699907515662356) (lf 8120967257) (lf 8120967257)) (lf 2072797)) (node (node (lf 3422724115) (lf 13087211632) (lf 3422724115) (lf 3422724115)) (node (lf 140200551866527) (lf 900818886352961588) (lf 140200551866527) (lf 140200551866527)) (lf 876645) (lf 3440927)) (node (node (lf 10478164980977407000588) (lf 810731503327019032) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 13758980235) (lf 138553498501216) (lf 13758980235) (lf 13758980235)) (lf 108807751456828358694338600) (lf 3375445))) (node (node (node (lf 1006706695) (lf 107212048302096) (lf 1006706695) (lf 1006706695)) (node (lf 12550774955) (lf 1135017065582231580) (lf 12550774955) (lf 12550774955)) (node (lf 696403) (lf 7674584199774221926408) (lf 696403) (lf 696403)) (lf 68727329300565)) (node (node (lf 774698310208405636) (lf 13423108168) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 134702322573461) (lf 123156577386536) (lf 134702322573461) (lf 134702322573461)) (node (lf 1007691) (lf 1071946882005975076) (lf 1007691) (lf 1007691)) (lf 17047716064)) (node (node (lf 117110136283283) (lf 92368640737296) (lf 117110136283283) (lf 117110136283283)) (node (lf 125907840344261) (lf 9371873829932193398836) (lf 125907840344261) (lf 125907840344261)) (lf 1892547) (lf 3162411)) (node (node (lf 88521357598865) (lf 7527109335172172431384) (lf 88521357598865) (lf 88521357598865)) (node (lf 114912724082829) (lf 9371873833230728282170) (lf 114912724082829) (lf 114912724082829)) (lf 7181262891) (lf 3490145))) (node (node (node (lf 79791760533807327459983364) (lf 107212585238552) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1417381) (lf 98966650126366) (lf 1417381) (lf 1417381)) (node (lf 9003002018649834406084) (lf 801728703997820940) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 1135041811574325428)) (node (node (lf 113810124972175) (lf 983075) (lf 113810124972175) (lf 113810124972175)) (node (lf 1531963) (lf 954855488033030184) (lf 1531963) (lf 1531963)) (node (lf 6241820749) (lf 855781796473192498) (lf 6241820749) (lf 6241820749)) (lf 3457287)) (node (node (lf 10671562903) (lf 139647641436176) (lf 10671562903) (lf 10671562903)) (node (lf 8486430125394151096454) (lf 13825065024) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 7852564549) (lf 3244351)) (node (node (lf 1351717) (lf 10603446300) (lf 1351717) (lf 1351717)) (node (lf 61028331806735) (lf 113257214492736) (lf 61028331806735) (lf 61028331806735)) (lf 110016824868412175078228012) (lf 3309933))))) (node (node (node (node (node (lf 155653) (lf 3342703) (lf 155653) (lf 155653)) (node (lf 88255274378863047984037892) (lf 927828389891653660) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 100949364644899552838074382) (lf 1135023662652096576) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 139104127590573)) (node (node (lf 84122371432583) (lf 1597468) (lf 84122371432583) (lf 84122371432583)) (node (lf 15906218125) (lf 10603724830) (lf 15906218125) (lf 15906218125)) (node (lf 729171) (lf 1098966279404814348) (lf 729171) (lf 729171)) (lf 17114783975)) (node (node (lf 10671480967) (lf 16913031292) (lf 10671480967) (lf 10671480967)) (node (lf 12819325107) (lf 102266124582956) (lf 12819325107) (lf 12819325107)) (node (lf 8389369885) (lf 1098976176351641650) (lf 8389369885) (lf 8389369885)) (lf 3326217)) (node (node (lf 1677910025) (lf 927820693310537744) (lf 1677910025) (lf 1677910025)) (node (lf 57729796874249) (lf 16912449600) (lf 57729796874249) (lf 57729796874249)) (lf 15638241477) (lf 3440961))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 13422362652) (lf 1384489) (lf 1384489)) (node (lf 53331750412305) (lf 1004417075240370184) (lf 53331750412305) (lf 53331750412305)) (lf 17114718443)) (node (node (lf 1138699) (lf 107212987432990) (lf 1138699) (lf 1138699)) (node (lf 1384593) (lf 954849988058808350) (lf 1384593) (lf 1384593)) (node (lf 1728663) (lf 765699907113009166) (lf 1728663) (lf 1728663)) (lf 2072701)) (node (node (lf 88520417992841) (lf 1144024269602144328) (lf 88520417992841) (lf 88520417992841)) (node (lf 16912957612) (lf 12080119860) (lf 16912957612) (lf 16912957612)) (node (lf 12986944728738600517712) (lf 1099009161700474990) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3293461)) (node (node (lf 1946378259) (lf 6346436649659320827928) (lf 1946378259) (lf 1946378259)) (node (lf 7969930299079227113608) (lf 13825343566) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 15503777959) (lf 3375437))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 15637749925) (lf 1144016568389681180) (lf 15637749925) (lf 15637749925)) (node (lf 123709085573321) (lf 720657313366704136) (lf 123709085573321) (lf 123709085573321)) (lf 16846332147)) (node (node (lf 1155085) (lf 900818892459933748) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 98967321215016) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101272277) (lf 1062937482922655764) (lf 15101272277) (lf 15101272277)) (lf 14093884496544902398014)) (node (node (lf 1220629) (lf 711647907975233552) (lf 1220629) (lf 1220629)) (node (lf 614467) (lf 98964100087860) (lf 614467) (lf 614467)) (lf 942187) (lf 3195173)) (node (node (lf 1302559) (lf 109961363914776) (lf 1302559) (lf 1302559)) (node (lf 59928551710789) (lf 16912449656) (lf 59928551710789) (lf 59928551710789)) (lf 128108541542600) (lf 3539285))) (node (node (node (lf 9597689991) (lf 878300893584719896) (lf 9597689991) (lf 9597689991)) (node (lf 24741897609229) (lf 113257751363612) (lf 24741897609229) (lf 24741897609229)) (node (lf 1990867) (lf 7674728314962298044424) (lf 1990867) (lf 1990867)) (lf 112434676543674628493180980)) (node (node (lf 918828891648401540) (lf 13826023502) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098977826827436180) (lf 837761897184313384) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1810635) (lf 1044926383753330726) (lf 1810635) (lf 1810635)) (lf 3195139)) (node (node (lf 810731505810817156) (lf 7379508356586416799760) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 117111747289221) (lf 109963645616186) (lf 117111747289221) (lf 117111747289221)) (lf 1990851) (lf 3326251)) (node (node (lf 123156108132504) (lf 918817891968090136) (lf 123156108132504) (lf 123156108132504)) (node (lf 121510062301325) (lf 109958679560256) (lf 121510062301325) (lf 121510062301325)) (lf 16040943819) (lf 3228003)))) (node (node (node (node (lf 548883) (lf 3457393) (lf 548883) (lf 548883)) (node (lf 6641602578041397330052) (lf 1144001175226662940) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8781650092566125297806) (lf 138546787582016) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 1135037413930598572)) (node (node (lf 84122371432581) (lf 116559171977244) (lf 84122371432581) (lf 84122371432581)) (node (lf 1958059) (lf 123155906297886) (lf 1958059) (lf 1958059)) (node (lf 680007) (lf 7010528436916257636364) (lf 680007) (lf 680007)) (lf 8523849851)) (node (node (lf 7600770206283894702214) (lf 1008913531397734458) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16845856947) (lf 113261241024556) (lf 16845856947) (lf 16845856947)) (node (lf 14832804045) (lf 1098982773421408318) (lf 14832804045) (lf 14832804045)) (lf 3211535)) (node (node (lf 88520954929289) (lf 1134986279256588304) (lf 88520954929289) (lf 88520954929289)) (node (lf 99135754527527676485877768) (lf 123158724870216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 15906676901) (lf 3178821))) (node (node (node (lf 1089541) (lf 3219847) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 15033171996) (lf 2751782921) (lf 2751782921)) (node (lf 44535388905489) (lf 122606553661476) (lf 44535388905489) (lf 44535388905489)) (lf 1144045712696983758)) (node (node (lf 2885804043) (lf 86869471944734) (lf 2885804043) (lf 2885804043)) (node (lf 11289668610479358230546) (lf 1144001175226941470) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 9076798002143725928598) (lf 1044923084010487822) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 1711436586065690716)) (node (node (lf 10805715085) (lf 1008919579315667022) (lf 10805715085) (lf 10805715085)) (node (lf 35738356244511) (lf 116560312827956) (lf 35738356244511) (lf 35738356244511)) (node (lf 1585320401457315920) (lf 8560226106682844512324) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3391773)) (node (node (lf 10671579275) (lf 94568200896536) (lf 10671579275) (lf 10671579275)) (node (lf 8560262142083443753096) (lf 123159530176596) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 66528037642313) (lf 3490125))) (node (node (node (lf 11074117765) (lf 9663963152) (lf 11074117765) (lf 11074117765)) (node (lf 1400875) (lf 116553870213148) (lf 1400875) (lf 1400875)) (node (lf 114912724066449) (lf 765699906710355976) (lf 114912724066449) (lf 114912724066449)) (lf 2007157)) (node (node (lf 24740957921293) (lf 1144021519816441908) (lf 24740957921293) (lf 24740957921293)) (node (lf 7852171301) (lf 9371756729744811786280) (lf 7852171301) (lf 7852171301)) (node (lf 15101272217) (lf 765702107344224292) (lf 15101272217) (lf 15101272217)) (lf 17114816759)) (node (node (lf 46731190509573) (lf 900799095143366672) (lf 46731190509573) (lf 46731190509573)) (node (lf 1613893) (lf 7822320306140008218676) (lf 1613893) (lf 1613893)) (lf 1892581) (lf 3326245)) (node (node (lf 10551960982613777367054) (lf 123155503644696) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 100344827939109294114947140) (lf 918836583665762362) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 128108407095464) (lf 3490139))) (node (node (node (lf 11208417415) (lf 89620398735384) (lf 11208417415) (lf 11208417415)) (node (lf 1351139264859291660) (lf 1144030862041055260) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 102762974726248130400632900) (lf 8781587002582412951560) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 139104664461525)) (node (node (lf 43432789794827) (lf 14228676692) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120606761) (lf 92367030321192) (lf 8120606761) (lf 8120606761)) (node (lf 1663131) (lf 855777398426681386) (lf 1663131) (lf 1663131)) (lf 3260675)) (node (node (lf 954862087250813060) (lf 112159850332176) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 8412670170696942895236) (lf 123157785346106) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 7315726437) (lf 3227955)) (node (node (lf 319523) (lf 83570937298968) (lf 319523) (lf 319523)) (node (lf 8707854109071898132676) (lf 927853678659469376) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 1941613) (lf 3211625)))) (node (node (node (node (lf 1204357) (lf 3195253) (lf 1204357) (lf 1204357)) (node (lf 1368103) (lf 900812289282998300) (lf 1368103) (lf 1368103)) (node (lf 44535523156041) (lf 9371873840927309676616) (lf 44535523156041) (lf 44535523156041)) (lf 69826572574827)) (node (node (lf 110511187435657) (lf 10939727900) (lf 110511187435657) (lf 110511187435657)) (node (lf 1564815) (lf 139648580960286) (lf 1564815) (lf 1564815)) (node (lf 581655) (lf 8707745985290935238668) (lf 581655) (lf 581655)) (lf 8523833403)) (node (node (lf 1224988445433233416) (lf 138551552344128) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 9224227823600260169882) (lf 11543707692) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 778319) (lf 1098986071956291652) (lf 778319) (lf 778319)) (lf 3375377)) (node (node (lf 720660063086346376) (lf 711652306021744664) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 114912455614601) (lf 139651399532616) (lf 114912455614601) (lf 114912455614601)) (lf 1892455) (lf 3293509))) (node (node (node (lf 4630585349) (lf 3441021) (lf 4630585349) (lf 4630585349)) (node (lf 7046766629) (lf 17046683676) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192777) (lf 116011631378500) (lf 62128917192777) (lf 62128917192777)) (lf 13577312605488510992464)) (node (node (lf 11476770955) (lf 13087604776) (lf 11476770955) (lf 11476770955)) (node (lf 102816485367955) (lf 954849990474891294) (lf 102816485367955) (lf 102816485367955)) (node (lf 8120901717) (lf 9002947934765865107470) (lf 8120901717) (lf 8120901717)) (lf 16980549869)) (node (node (lf 14027071633) (lf 123158389456992) (lf 14027071633) (lf 14027071633)) (node (lf 1432213954964701214) (lf 138550545711156) (lf 1432213954964701214) (lf 1432213954964701214)) (lf 15101206689) (lf 3522845)) (node (node (lf 837756402512576650) (lf 7527082313574408159256) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 99740291179273090748661770) (lf 139652204838996) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 108807751488355205487820872) (lf 3457359))) (node (node (node (lf 13221798021) (lf 89619861864464) (lf 13221798021) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 954873077803057180) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 941365585509941392) (lf 1044923083607834632) (lf 941365585509941392) (lf 941365585509941392)) (lf 68727597867093)) (node (node (lf 81000834017446539126980612) (lf 13087752250) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148170901) (lf 112161460944936) (lf 12148170901) (lf 12148170901)) (node (lf 761883) (lf 936838893184614436) (lf 761883) (lf 761883)) (lf 9408965512754617893054)) (node (node (lf 83418980840616371454885892) (lf 1143993478645252112) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 97926681115941660810297348) (lf 918833288083767348) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1876131) (lf 3260711)) (node (node (lf 8191210140627843104910) (lf 139648178307096) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 100344827939107644646129676) (lf 1144016568389730362) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (lf 7315742763) (lf 3408225))) (node (node (node (lf 40133852274697) (lf 954870333587488792) (lf 40133852274697) (lf 40133852274697)) (node (lf 15906218155) (lf 92369580261406) (lf 15906218155) (lf 15906218155)) (node (lf 119311307415701) (lf 738678309214519308) (lf 119311307415701) (lf 119311307415701)) (lf 1135041812513980628)) (node (node (lf 87420906365067) (lf 1335408) (lf 87420906365067) (lf 87420906365067)) (node (lf 8120705049) (lf 9371846801737359360040) (lf 8120705049) (lf 8120705049)) (node (lf 6510321741) (lf 1062942981286101034) (lf 6510321741) (lf 6510321741)) (lf 3326211)) (node (node (lf 2080563219) (lf 9664593936) (lf 2080563219) (lf 2080563219)) (node (lf 13893181639) (lf 139650460008506) (lf 13893181639) (lf 13893181639)) (lf 7852630117) (lf 3359035)) (node (node (lf 1368227) (lf 7822320290746845429784) (lf 1368227) (lf 1368227)) (node (lf 8707854107422429315212) (lf 112158239719488) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 68726792233005) (lf 3178861)))) (node (node (node (node (lf 1204359) (lf 3252619) (lf 1204359) (lf 1204359)) (node (lf 10847144904496058220550) (lf 12080021532) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 53331750412361) (lf 954876378217087054) (lf 53331750412361) (lf 53331750412361)) (lf 69826572574799)) (node (node (lf 7379382255801213173892) (lf 139651063988252) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 16040583311) (lf 9371783745845017919518) (lf 16040583311) (lf 16040583311)) (node (lf 1777863) (lf 9003074034455920082956) (lf 1777863) (lf 1777863)) (lf 16980598971)) (node (node (lf 1225023080250851336) (lf 954873085252239432) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 16980025517) (lf 837764096744439852) (lf 16980025517) (lf 16980025517)) (node (lf 1827023) (lf 1062977066146562152) (lf 1827023) (lf 1827023)) (lf 3522833)) (node (node (lf 972865490711134344) (lf 1134990677302804504) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 119310502109321) (lf 138552156323916) (lf 119310502109321) (lf 119310502109321)) (lf 16040927463) (lf 3424585))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 11342766217) (lf 927843783054671900) (lf 11342766217) (lf 11342766217)) (node (lf 101553310987325458780586000) (lf 720652915320127496) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 1657386792527921232)) (node (node (lf 13624270987) (lf 12080930868) (lf 13624270987) (lf 13624270987)) (node (lf 1482805) (lf 1144001175227400222) (lf 1482805) (lf 1482805)) (node (lf 6510288921) (lf 801728704534691860) (lf 6510288921) (lf 6510288921)) (lf 16980549869)) (node (node (lf 10403094675) (lf 139648916504688) (lf 10403094675) (lf 10403094675)) (node (lf 17114325151) (lf 918833285130879028) (lf 17114325151) (lf 17114325151)) (lf 942181) (lf 3473695)) (node (node (lf 1279072873654468628) (lf 810731503863889944) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 15772278987) (lf 139653010145376) (lf 15772278987) (lf 15772278987)) (lf 108807751488355205487591464) (lf 3391829))) (node (node (node (lf 2617319431) (lf 1135014318145765392) (lf 2617319431) (lf 2617319431)) (node (lf 102815948431499) (lf 1144024264971190300) (lf 102815948431499) (lf 102815948431499)) (node (lf 942163) (lf 7674593206973476683784) (lf 942163) (lf 942163)) (lf 68727329169461)) (node (node (lf 918813498284261508) (lf 13423370312) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12148056213) (lf 11275206696) (lf 12148056213) (lf 12148056213)) (node (lf 614427) (lf 1098968479770247204) (lf 614427) (lf 614427)) (lf 2080992)) (node (node (lf 99516071190661) (lf 94567664025616) (lf 99516071190661) (lf 99516071190661)) (node (lf 112713432342661) (lf 954862085102796852) (lf 112713432342661) (lf 112713432342661)) (lf 1892515) (lf 3195179)) (node (node (lf 123705863954585) (lf 7600896311467144855576) (lf 123705863954585) (lf 123705863954585)) (node (lf 112713566560397) (lf 102262635364410) (lf 112713566560397) (lf 112713566560397)) (lf 16040960235) (lf 3514795))) (node (node (node (lf 79791760605864921497911300) (lf 1135014318682636312) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11611185293) (lf 810734798640676894) (lf 11611185293) (lf 11611185293)) (node (lf 8117540287063797563540) (lf 882793497290637324) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 2023543)) (node (node (lf 13892722831) (lf 1335416) (lf 13892722831) (lf 13892722831)) (node (lf 34638576115755) (lf 1008898683024703528) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369941) (lf 882803394237464626) (lf 8389369941) (lf 8389369941)) (lf 3178761)) (node (node (lf 10268893319) (lf 837748699823554576) (lf 10268893319) (lf 10268893319)) (node (lf 1646665) (lf 14227767360) (lf 1646665) (lf 1646665)) (lf 7852564517) (lf 3309887)) (node (node (lf 24741763391493) (lf 837756396002066460) (lf 24741763391493) (lf 24741763391493)) (node (lf 100949364644900102929465414) (lf 113257751363648) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 139104127639757) (lf 3342701))))) (node (node (node (node (node (lf 548869) (lf 3375473) (lf 548869) (lf 548869)) (node (lf 88255274414891845003001860) (lf 954849988058529820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 131405532717199) (lf 8053981248) (lf 131405532717199) (lf 131405532717199)) (lf 130307497500845)) (node (node (lf 92919001325703) (lf 10939269148) (lf 92919001325703) (lf 92919001325703)) (node (lf 1400999) (lf 109961766567966) (lf 1400999) (lf 1400999)) (node (lf 729159) (lf 7010501415318493364236) (lf 729159) (lf 729159)) (lf 139654554599654)) (node (node (lf 113810124955783) (lf 17046986878) (lf 113810124955783) (lf 113810124955783)) (node (lf 16845889723) (lf 11543248940) (lf 16845889723) (lf 16845889723)) (node (lf 15101305045) (lf 1044939577892864062) (lf 15101305045) (lf 15101305045)) (lf 3178765)) (node (node (lf 1677893641) (lf 954842291477413904) (lf 1677893641) (lf 1677893641)) (node (lf 99135754527527676485877828) (lf 17046683712) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 15638241445) (lf 3506497))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 13690830876) (lf 2751782949) (lf 2751782949)) (node (lf 62127843434513) (lf 1062926485121818636) (lf 62127843434513) (lf 62127843434513)) (lf 140203773452495)) (node (node (lf 1006739467) (lf 918823944785068062) (lf 1006739467) (lf 1006739467)) (node (lf 11611218065) (lf 86868935311390) (lf 11611218065) (lf 11611218065)) (node (lf 2023623) (lf 855771899660582926) (lf 2023623) (lf 2023623)) (lf 14020088513050675347548)) (node (node (lf 114908697059465) (lf 112163273179212) (lf 114908697059465) (lf 114908697059465)) (node (lf 138550948823212) (lf 109963242962996) (lf 138550948823212) (lf 138550948823212)) (node (lf 12986944728738600517712) (lf 7010528450110397169700) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3408153)) (node (node (lf 3959660571) (lf 6641584554839210524696) (lf 3959660571) (lf 3959660571)) (node (lf 8560226109437932765320) (lf 13825409102) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1908841) (lf 3391821))) (node (node (node (lf 11074084997) (lf 3506559) (lf 11074084997) (lf 11074084997)) (node (lf 128104447385737) (lf 109955995140124) (lf 128104447385737) (lf 128104447385737)) (node (lf 114912858284177) (lf 7674512142180183867400) (lf 114912858284177) (lf 114912858284177)) (lf 16443662515)) (node (node (lf 15944059559947) (lf 107214464221236) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412517) (lf 7379508369780556333096) (lf 64324987412517) (lf 64324987412517)) (node (lf 14564368585) (lf 1098966279941685268) (lf 14564368585) (lf 14564368585)) (lf 14093884496544365527102)) (node (node (lf 46731190509587) (lf 9663905808) (lf 46731190509587) (lf 46731190509587)) (node (lf 1614019) (lf 1135006070465888308) (lf 1614019) (lf 1614019)) (lf 876611) (lf 3227941)) (node (node (lf 10551960965571011592206) (lf 112160387203096) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 59928820162629) (lf 17046683768) (lf 59928820162629) (lf 59928820162629)) (lf 128108541542568) (lf 3424599))) (node (node (node (lf 10134560903) (lf 10939990040) (lf 10134560903) (lf 10134560903)) (node (lf 59926403964965) (lf 1144027563506122780) (lf 59926403964965) (lf 59926403964965)) (node (lf 1728659) (lf 9002893888271801679880) (lf 1728659) (lf 1728659)) (lf 112434676557187076642734132)) (node (node (lf 1171471) (lf 14227767331) (lf 1171471) (lf 1171471)) (node (lf 4362510377) (lf 9371783751342576058408) (lf 4362510377) (lf 4362510377)) (node (lf 1810587) (lf 1062940782262845478) (lf 1810587) (lf 1810587)) (lf 3219847)) (node (node (lf 954846693886673028) (lf 102264245534736) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 8412670172896167502018) (lf 112162668904506) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1990819) (lf 3457325)) (node (node (lf 123156108132496) (lf 927825091357048856) (lf 123156108132496) (lf 123156108132496)) (node (lf 121509793800333) (lf 109959216431168) (lf 121509793800333) (lf 121509793800333)) (lf 16040943787) (lf 3309923)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3482023) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8412526040113757855906) (lf 11274616860) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 8781650092566125265038) (lf 139646433427520) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 1135037413930401964)) (node (node (lf 92919001325701) (lf 116561319460892) (lf 92919001325701) (lf 92919001325701)) (node (lf 1564839) (lf 10604118046) (lf 1564839) (lf 1564839)) (node (lf 974931) (lf 8707664920497642422284) (lf 974931) (lf 974931)) (lf 8389615723)) (node (node (lf 1187857) (lf 102262634922019) (lf 1187857) (lf 1187857)) (node (lf 12550758555) (lf 116559775957036) (lf 12550758555) (lf 12550758555)) (node (lf 16980353237) (lf 936856485370658884) (lf 16980353237) (lf 16980353237)) (lf 3244303)) (node (node (lf 88520954912905) (lf 1143993478645547024) (lf 88520954912905) (lf 88520954912905)) (node (lf 99135754527527676485861384) (lf 13422690376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16443547845) (lf 3195205))) (node (node (node (lf 872488965) (lf 3375485) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 917532) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192781) (lf 116009886548010) (lf 62128917192781) (lf 62128917192781)) (lf 62129856946281)) (node (node (lf 5033287691) (lf 86869472206878) (lf 5033287691) (lf 5033287691)) (node (lf 11289920815357093109794) (lf 900806794946347038) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 1777753) (lf 1071944681774759950) (lf 1777753) (lf 1777753)) (lf 1711436585663037532)) (node (node (lf 14026940557) (lf 1008922877850550356) (lf 14026940557) (lf 14026940557)) (node (lf 69823350956091) (lf 123157382692916) (lf 69823350956091) (lf 69823350956091)) (node (lf 15101305041) (lf 8707908145663846449220) (lf 15101305041) (lf 15101305041)) (lf 3440925)) (node (node (lf 12550660251) (lf 98966247473176) (lf 12550660251) (lf 12550660251)) (node (lf 1663051) (lf 14227996756) (lf 1663051) (lf 1663051)) (lf 66528037642281) (lf 3359055))) (node (node (node (lf 13221601413) (lf 10939924496) (lf 13221601413) (lf 13221601413)) (node (lf 32438613270539) (lf 8053587996) (lf 32438613270539) (lf 32438613270539)) (node (lf 123709085556881) (lf 801728703729385480) (lf 123709085556881) (lf 123709085556881)) (lf 68727597867123)) (node (node (lf 42333143965709) (lf 12482723875) (lf 42333143965709) (lf 42333143965709)) (node (lf 7852171285) (lf 102265856147496) (lf 7852171285) (lf 7852171285)) (node (lf 14564270233) (lf 801730904363253796) (lf 14564270233) (lf 14564270233)) (lf 17114783983)) (node (node (lf 46732801187861) (lf 927820693310242832) (lf 46732801187861) (lf 46732801187861)) (node (lf 46734412161093) (lf 900818889037381684) (lf 46734412161093) (lf 46734412161093)) (lf 1925349) (lf 3162407)) (node (node (lf 105014166282395) (lf 10201464856) (lf 105014166282395) (lf 105014166282395)) (node (lf 100344237589254090412032012) (lf 927843783054721082) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 1925227) (lf 3539291))) (node (node (node (lf 7305658333200028598407) (lf 900803493189935128) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1351139264859242508) (lf 8053981212) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 102762089264516544363790356) (lf 9002947931467330224136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139104664461493)) (node (node (lf 43432789794823) (lf 15033720928) (lf 43432789794823) (lf 43432789794823)) (node (lf 8120606745) (lf 7527172394363048755240) (lf 8120606745) (lf 8120606745)) (node (lf 2056347) (lf 882798996190953514) (lf 2056347) (lf 2056347)) (lf 3285391)) (node (node (lf 1237015) (lf 113259361976336) (lf 1237015) (lf 1237015)) (node (lf 8412670172895966150788) (lf 12483166266) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 7852597349) (lf 3277107)) (node (node (lf 352291) (lf 1134990677303099416) (lf 352291) (lf 352291)) (node (lf 8117504253868195217548) (lf 954875276826345536) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 68727060930637) (lf 3228009)))) (node (node (node (node (lf 1335429) (lf 3277173) (lf 1335429) (lf 1335429)) (node (lf 1324080283297005574) (lf 954855485616750620) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 53331750412365) (lf 8265096218100487585864) (lf 53331750412365) (lf 53331750412365)) (lf 62129856929871)) (node (node (lf 110512261177481) (lf 13087211548) (lf 110512261177481) (lf 110512261177481)) (node (lf 1958079) (lf 837756396404949022) (lf 1958079) (lf 1958079)) (node (lf 974871) (lf 8707800028486463782924) (lf 974871) (lf 974871)) (lf 17114833147)) (node (node (lf 10035389073414974177288) (lf 139648916504640) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 12550840493) (lf 138550008840236) (lf 12550840493) (lf 12550840493)) (node (lf 1040479) (lf 1044949473497514064) (lf 1040479) (lf 1040479)) (lf 3408145)) (node (node (lf 7969714099905612644488) (lf 10200776728) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 128107132035269) (lf 116561923440716) (lf 128107132035269) (lf 128107132035269)) (lf 7449944167) (lf 3342661))) (node (node (node (lf 1409392645) (lf 3473789) (lf 1409392645) (lf 1409392645)) (node (lf 57727112224777) (lf 102258876825628) (lf 57727112224777) (lf 57727112224777)) (node (lf 53331750363153) (lf 122608701145156) (lf 53331750363153) (lf 53331750363153)) (lf 1657386792662171752)) (node (node (lf 13624254603) (lf 11544059948) (lf 13624254603) (lf 13624254603)) (node (lf 1089970077883973778) (lf 9298113863140357341214) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 5973385241) (lf 738678309751390228) (lf 5973385241) (lf 5973385241)) (lf 2072821)) (node (node (lf 7674566190327676371080) (lf 123158389522528) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 12819325087) (lf 139650057355316) (lf 12819325087) (lf 12819325087)) (lf 8302034753247350751392) (lf 3359007)) (node (node (lf 15944730714125) (lf 7822230218754297856024) (lf 15944730714125) (lf 15944730714125)) (node (lf 13893214411) (lf 15033303136) (lf 13893214411) (lf 13893214411)) (lf 108807751488355205487820840) (lf 3490127))) (node (node (node (lf 7231862348606289805445) (lf 107212047908880) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 90068884532266470469812234) (lf 109958679560220) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1008921229322190992) (lf 1062937482117349384) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 68727597867061)) (node (node (lf 81000834017453136196747268) (lf 1335360) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 16443154611) (lf 113260972589096) (lf 16443154611) (lf 16443154611)) (node (lf 680011) (lf 1044925284241702948) (lf 680011) (lf 680011)) (lf 17114833121)) (node (node (lf 99516071190675) (lf 86871082516496) (lf 99516071190675) (lf 99516071190675)) (node (lf 97926681115943859833552900) (lf 9371864822732938641460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 1925351) (lf 3309863)) (node (node (lf 8191210140627843072142) (lf 837753097870065688) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 100344827939109294114897932) (lf 918836586618650682) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449960523) (lf 3440993))) (node (node (node (lf 40134926016521) (lf 1008913529116033048) (lf 40134926016521) (lf 40134926016521)) (node (lf 11611234445) (lf 756691603112132638) (lf 11611234445) (lf 11611234445)) (node (lf 134705007206549) (lf 747685508469276684) (lf 134705007206549) (lf 134705007206549)) (lf 1135041812513980596)) (node (node (lf 87420906365063) (lf 917571) (lf 87420906365063) (lf 87420906365063)) (node (lf 8120508441) (lf 918826690477129768) (lf 8120508441) (lf 8120508441)) (node (lf 8389402717) (lf 1071950180540858410) (lf 8389402717) (lf 8389402717)) (lf 3350935)) (node (node (lf 2080563207) (lf 9664659472) (lf 2080563207) (lf 2080563207)) (node (lf 13490512007) (lf 13422362688) (lf 13490512007) (lf 13490512007)) (lf 7315693637) (lf 3391803)) (node (node (lf 1400995) (lf 954846691403137048) (lf 1400995) (lf 1400995)) (node (lf 8707854109071898083468) (lf 1135019264605519936) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 110016824881924623630630988) (lf 3195245)))) (node (node (node (node (lf 1335431) (lf 3375481) (lf 1335431) (lf 1335431)) (node (lf 1324114368157466630) (lf 98960341893148) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 62127843434569) (lf 1144027563506401358) (lf 62127843434569) (lf 62127843434569)) (lf 69826438324303)) (node (node (lf 7379454313395251101828) (lf 10940039198) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1071961176328683662) (lf 900806791725056030) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 2023641) (lf 720657313769357326) (lf 2023641) (lf 2023641)) (lf 17114816699)) (node (node (lf 1225023080250834952) (lf 1008916280780783688) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12483723436) (lf 927836089292013612) (lf 12483723436) (lf 12483723436)) (node (lf 2089183) (lf 1071984265401319528) (lf 2089183) (lf 2089183)) (lf 3178773)) (node (node (lf 972865490711117960) (lf 86871619387416) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 128106595131529) (lf 139651667968076) (lf 128106595131529) (lf 128106595131529)) (lf 15638257863) (lf 3457353))) (node (node (node (lf 4630683653) (lf 3383707) (lf 4630683653) (lf 4630683653)) (node (lf 15637749927) (lf 954865381221548060) (lf 15637749927) (lf 15637749927)) (node (lf 114912858317001) (lf 7674476113383164837896) (lf 114912858317001) (lf 114912858317001)) (lf 1990771)) (node (node (lf 11476885643) (lf 13087703092) (lf 11476885643) (lf 11476885643)) (node (lf 3557187621) (lf 94569274638376) (lf 3557187621) (lf 3557187621)) (node (lf 8120901705) (lf 882793497827508244) (lf 8120901705) (lf 8120901705)) (lf 16980549853)) (node (node (lf 12013707411) (lf 139651063988336) (lf 12013707411) (lf 12013707411)) (node (lf 139650796044446) (lf 927840484519837748) (lf 139650796044446) (lf 139650796044446)) (lf 827459) (lf 3490079)) (node (node (lf 1279072873654468620) (lf 9297969744653746339864) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13893197963) (lf 983152) (lf 13893197963) (lf 13893197963)) (lf 108807751488355205353373736) (lf 3424597))) (node (node (node (lf 4764803079) (lf 1144021517400522768) (lf 4764803079) (lf 4764803079)) (node (lf 15772115115) (lf 1135019264605519900) (lf 15772115115) (lf 15772115115)) (node (lf 679955) (lf 7674611221371986198536) (lf 679955) (lf 679955)) (lf 64328208916533)) (node (node (lf 7527046280383705464964) (lf 13691543628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16443154597) (lf 11275272232) (lf 16443154597) (lf 16443154597)) (node (lf 1007643) (lf 765703206855852070) (lf 1007643) (lf 1007643)) (lf 2064608)) (node (node (lf 117108257235077) (lf 6862963493724590800912) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111478853765) (lf 98964100481076) (lf 117111478853765) (lf 117111478853765)) (lf 1990891) (lf 3244331)) (node (node (lf 123705863954577) (lf 7822257240352062128152) (lf 123705863954577) (lf 123705863954577)) (node (lf 130305886871693) (lf 918844280247222336) (lf 130305886871693) (lf 130305886871693)) (lf 16846266603) (lf 3539297))) (node (node (node (lf 79791760605869319544422404) (lf 1144021517937393688) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1417357) (lf 810734802398773278) (lf 1417357) (lf 1417357)) (node (lf 9003002018649834406036) (lf 936836692819181580) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 8523817079)) (node (node (lf 10671480971) (lf 983107) (lf 10671480971) (lf 10671480971)) (node (lf 11585104751532957909018) (lf 1144006672785473576) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820701) (lf 936846589766008882) (lf 6241820701) (lf 6241820701)) (lf 3211529)) (node (node (lf 10671546515) (lf 7600896307069098344464) (lf 10671546515) (lf 10671546515)) (node (lf 57729796874309) (lf 15033172032) (lf 57729796874309) (lf 57729796874309)) (lf 6778560549) (lf 3350935)) (node (node (lf 55528894308389) (lf 86865713807388) (lf 55528894308389) (lf 55528894308389)) (node (lf 100948774286038799349235726) (lf 1144027563506122816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 139104127639725) (lf 3162479))))))
set_option maxRecDepth 524288 in
private def p25683 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x34dc0368649072217222ffc2bd02aa316c2b585790afa15fc6358c6f18ca191c1a385ff0ced36fe2d0815518b607ac10482010ad636f611285c69b771d0c0aa8c5b007207ac17e8dbb041214f41574dbb82aa0afc62d4db98e86055462d80390ae608d469a4db780a6179240dc6471a6d1bde37b881a8fdf20743f74db5836606c40154db38152175412a4db183de1d3c3ad821b001209526d7c75f1aea35c26d6c5d918d91b86370800e9b5707b41574da98dca003a14dc1ed0432085c2cd806118da0a6c6214da7902a20b43f6436f87d20dba6d2c3430af611ac1ab4d8983e601446c44da3898e11fa40cc71f0ed320ac3b446f38de620626d0c34706dd367e3c988179006205a371c13b0c8207c43c686e30ed20ac2141c1f3009a0a0c1064d9d8d7231aa6cdc6e30eb609523fec6f70ff93666415874e8bf715d41a1803b07960d5c32e85fa9b2f16742e34d778fea17e26bac6eb0ea51fa62a586f70fd135ce1848c5e9607175412943f783e62c0a0aac1f304f60fdc6238155057a0b041678c6118de2c0e32385910426005415b45e78ea2095e416875c82ab179c6ba85e71ae608ec12b8b0302a935ce0f786e6960708ec12b86e705fa35ca12bc27b1afe31940f9820f04ae08320aac3f7188e09ec2f3823b1afe31945818c6f08d615ec0f98155009a08442c38c690d120b4c63086411b2a198c3b4882b102535ce1698c6082ab30fc1fb827b0bce08ec6bf8c6516060b4c6238c6f08d615ec01f834318c204ec3208d950ed21b8c38f878d102605540a983570cc6034c17b82f515812c0e2f3823b04f607cc2c882df041d1b9e1438c5e8bcf0fdc623827b03e631740f68d7318de16445818c6305be083c1098225048a004c00a804d00aa31a461f85990bce08643a886e70eba1dac6c88c5f1b2a35dc6304d9582760ab26c8c0a904b2173c2ea8c6b16a71af430645e798ca30fc17d879118c20bf462f82610bc2179c63583f118da0f2c3178b529b17178430646ef8dde1dba581cd7318de3644635859104f607cc16f8213009a015461f8c6507e20f2c58182691b1536466b98c6f0b2231740f683f7188e09ec0f982df0d7a083c1908225048a0bec1828c6918c2166409d82ad0ed61b9c3a882189b1f1da441587708e0f36343834d8b8512317a6b9cc5d03da0fdc6238d8f044a0914634856f0d1216646c5846908d631941a380550b260db41be85bb1ae61faa6c5cc5d04f6362c63081f31b22319402a859305a6084a6c8c3f7188e00fc6c7824518d2166413d8689044a07b46b983430ade1e343f5881306ae16dc33383c30bde1a946cb4d8f87ee311c13d8d7f18ca0d0c2bd803f08d6363c63486890b3208bc6c886670d4a36543a786e30f1a1fac1ab85b7078617bc6cbc60f18d536561178d938b321c960f682188de71bcc3924d91845e16640f68d731025363e13d8d8b18c207cc2c382d3041d3636415875a9b1707b41fb8c4704f604ec32082b10ed21b8c3c688131b1635fc63283430af600fc235866306aa1a241be85cb18d1362e0f6864107ee311c09d82b10ed61b9c3a88225048a31a42cc821887ef09ec0f9805107ee31ac2c68d8985ba084a6c3c7511b0b20b43b543f785ba0fda6bac28f18c50eb60f8822f07590fde1fb8c3f00a209ec0f98213041a164c6ba4d838a1e0ca26c0c12d18a535d62f682a501b6039401180b702d614341f643f78bda014413d81f3018a0fdc62f82dd042635d42c98c6507e20f2c59443ad875a002c15843f784d20b7406285ed00a209ec0f982130aa2164c2c88c6518de0f2c1f88b03058634dc63043f187ee13941f847098fa21c223c8c6470571095e0288c47009a30fc0168015068607cc2a8856b0b0e16342c8820b18d231ac63783cb08d60d5c3c687910dc61bac3ad87e10ff2360462f81ef0baa02a413482570bf60bec35283269b030a341438c6d18ba17442cb81ed0a96190415b8c609aff07cc02a8593042135f640e87469af715e401e82089af317a406082609aef191c18482b89aeb35d462382c1059e318463783090b22191c15c8015042535d602882130aa2164463782c318c20c2409f82b89ae71b8c3a782188fcb1bac3f2854a8c23141c26285368c1f183c2a786109ae307bc030821a9adf20fc39b4d6d85e60bd44d44d6b85ee270a6b4c05d0759319e1a1804106ae0d4c633837f08d6311a633cc6f06fe319a3cfc80f0f3d173628d84cb08a214da2e5c5cd0a9a172a6b3c51b08c21314256439b8a3611041db840a84e702d413980da87230e6c1c884ac9acb178c31646a18d461a842b44d639a8a07646b0c1ad00550eb62cc821c874f0eb424e83a68bcb0d1c23c858f06dd178e2f285e309e1357e267819a9abb133c0ce4d5b8faa16fe41987bc8b7b16fc29c85bc818706b40614d598376355e3df88250e5d35563968d5390661f526a8c3b1079d0efe1df84108f6f147c25686cd09e11be637c87b69a9f05840cd4d4d8a3a0dd41db843f0815352e1ba851b088a102a6a4c6c50e7e1f74423419f834e0bfa0cac19f094206526a3c5970bb2188a6a2c17f03560762301c5830b8917f62fe86030ad1181621980cf023517fe2ff86050ad1350e0d781d29a83144c25884f30a5134fe4e88b831a7b0ba45994d3b89ea10c41e74d39816602dc2784d37827e0ada69ac1eb0409) (q (ReplayFast.packedGroup 6 0x316c0f582810d7a18342af85e118be0bf40048c3f04ca36443af881d0e8e082415e867680130a042c486bd0c1a17742ef85e10c1e308c61283eb1a7200242c08c5c8013000c631806d18c2317c17e815518b607ac10a829f0246036c0258c47058a36543b788030eaa1d84003c21f00120962001c15518b6092c072815518b607ac1448c5f000e31ac2bc85d504ce00e440e875f04aa000c00482051b7e085a01cc1eb0e8e1d4c1028001042d001e1448c5f02aa316c0f5800705f60a5414b8c4318da02b42ec859b1b5e0962003c06d18c2055462d800700720af41638c6f0d7a0c8a01cc28918be055462d803904361d0c621882b053a17fa003c28918be01b4630815518b607ac1318295052e310c63685d90b3635c43a78751105620b43a187e30402080c637857d0c82081c003854a84071af4192420180da31840aa8c5b057a0b1c19086bd18dd04b613c86bd064100e60aa8c5b03d60804101802d008200f401c85790afa31946238c3f18d631bc1f485e4816b166c6e5406d816a01b41828dd280db055462d812d187e00e413980b503d601b417d83131ae6317c6dd820080db01b42ab815518b604b461f81eb188e18fc635826b1af61d0c415874f0eb60a6a05fc0bf09e104b613980b500da055462d83df1ba60a2462f828f04ce31ac18f82d71bae0b54637874b188e1f4401e879518a604b407083c307d23694632428f816a0f7c1448c5f1ba609cc0aa8c5b051e0a5462e821b18850f7e18280b484e702d40aa8c5b0497089c072c28f18b902d605a824b1ae630fc036815518b6308c6128309061a0c2c62f826718d60f7c6c080e181c2004c072424b80da09cc16a815518b601b412585fb18de15f413982bd016a0bec0f58c47007a0c241048c5f0e8620ac3ad8abf02aa316c0f5822718ba0a4462180ad04a117ee16b827383f2055462d861f1601092e05a82fb00da055462d81eb044a092c62f864918ba17ec415874304e60af46eb427384e62c02324c2250496317c05a82fb03f2055462d81eb047e31a42b9829318da1764129875f103a1d1c10182bd0c3f0b2c1668c47103631ba139c15518b60b3463786b70651092e18480b582aa316c30f864918d215cc1258225016a374c373874310561d6c139863f18d6055462d81eb050e0a4462f8c430baa374214dc15518b607ac14d8db318bd18fe036877084e7374c05a861f044a055462d864918d215cc373874b0fa21e54125806d04e631ac1438c5f04ca30fc35c863f0c1e0b5c16a83c307d2319a373c15518b607ac6eb8207005a00f4623813f02c91926112823f18ba374c03686490e9e20ac3a18dd7063d19260aa8c5b03d6086410b859b00c2366a30fc61f00da1b9c6ea463f8d720c8230fc0b500da055462d861f18be18fc1328c3f18a604b4154463f80da269456082f51585187e14d81f900da35e46e9815518b61d3c3a8882b105a1d0c3f18dd71b3a04fc6e182b918de18fc32586490afa22cc0aa8c5b03d63094143828b051a3174636840d0b362b2436a854b0c3e2b326cec15518b607ac623803d040e0c842bc8d9c9baf055462d81eb05ae0b546378c470afa00f410340b580da02d46eac77118d516062c087738b4208fc2e347718d720c9205ac0b50dcf055462d8dd300da07ac1138c5d0522310c139828718be175405682550ebe20743a38d7b188e155e16a831e84e7055462d82670dcd02d63b88c69016a055462d85791ba607ac101874310561d3c3ad829b18be17540aa8c5b03d6095400480ad042e310c1488c5c816b055462d85791ba601b40fc81eb04ce09ac62f8c3f016a098414d854f0aae1d3c4158743040e00b42e382a504e51dc60c18dd300da055462d82350ee6099c62f829b0e9e20ac3b88dd48ee7055462d82350af2060c6e9806d03d6080c3a2882d0ee6375617c868918de0b5c35b83209ba7055462d82cb059a311c6378dc383f2374a29dc58f0ced01b629d8c5d04e2317c147806c8a7709c462f826302aa316c113806d052a310c10d82bd05960b346238c6f0c8e1baa10dc06103d614ec10d85390a82080c6e18dd08a7707ac3a78751105620b43a1875d040614ec6e8406d84c6055462d81eb050209fc635806d187d374e09f82db0f21374605682549b9f166c3104dcd8a0e11fa6e5c1eb044e086214dc15518b60a1c62e8227053537262a0821e9b8f0d0c1e583569b8b13c469c83dd01c5319e6338c649b8736343a14dc18fa21e526b9c15518b609946b94dbf9b321d0a6ddc74310561d6c0aa8c5b03d60a5c6d6825287bf0f7c1f584f09b731af41944d9b98da0a64621406d8baa02a46cd806c9b630f742784d3786ee00aa69ac34308d60d52375c1f91a6d0dbe2c4815518b600b4020803d007231946238c3f068e11e41b745ff98da166c2ec8db08bf71d6c3a7825304a21504004821a80db02a40aa8c5b03d601b412a85d5050231aa036c75f0dd61db40368c5d0e86055462d8039050231ac2bc82271a690e4626384ac80db1d0c0aa8c5b0072318c0fa8db918d216846dd8c611b7e17fc69a822500da31941c88c6b044a16042e343918686055462d8743007234d411287f50f1a17541e585fb06a631bc1be85830b9101b615e815518b601b463782cb188e04fc029847902d501b62c282bd0b4207d40aa8c5b184630941688c470446) (ReplayFast.packedGroup 6 0x34ee10d871698df03f46a547c38fba1f0a38ec78b0e391ebe41f87ae8c3f146c0ee861e98db137c26981bc98d7116c25a814f0cb213fc238447b88c211ea096c461025931a62d984bf00ee0dcc210838c901b203c4064c67960e2c541798abe98cb118428786711b45318e0a281a103791d1e230850f0e8d317e0a581bc98bb11843a34c4786de1e0a621c3331167145c459480188b6052c4004c3f82c6056c0154741834e1d02612c3b709e119b633686690ad1308e0ae802a959b1cac0df4ac9829e13fc32c827295871ccc3ee883895831a444d2c6570d551d163a2868a916735240e448298992066240dc45b1003195423847db8a0a130c32a8546842b08541a047bf828a06f23dec4c90bfd08ae289822b0ea51ed6419872d03791e5604a8d5c8f1316fc4104085811a0214015429d8d220a72138c513097613dc138477790661dda3b9c6830d0a15a223fc4c908fd1dc63c587888edf21143b5c80f0f691d7669d875b89ba06fa3aac0cf19051d4e25d84f90a511d3e290833b1a851d1e0b0847e8a4b12e421a852488cb119427845c98b421722001c07500051d16249838c8e8305240de473f80ea062239bc587041d0816102883c87d313e41f4472981f207a22c0c7810f0e20fc3ee87370fb616040e4472788c23732373c3e902e21f7c0e486e58f161d0235ec509089e14da324c8250e51085610a883c8c7f148419b8d428c3f0cdc10145418a821cda308c04b02ca008c071460d8a3e1a7c19d86d48bff1184286847e8bf7118423f447b86b211ea2f3c3af07e91796230847a8bc31f743ed45df834e06f22eec1bd0ba3086c39345cf834605c410481c88b4b05c418940a386560d02050c0a10022028a2d1c737107e166e3c083408b03122c29445578c4a18a42b44547829609ce22d82728a8b1a4435542758a2e09d22a0c83f0fa509d629487d3107e1cdc41e827481eb06b407a81d08a7b1f4c1f5c83f10790a1e0a7828687d312f429443df86ea0eaa1b7c83310610c4e28c832d03520722182c835051611c214fc7d51a810a763e187dd10721aaa14dc38f051f1ef4146c8330f350a2e41287be850f13fc13cc45b096211c46ad8d4084eb072424b86c484e711c43df88250e5e06f2138c6ab0a52354c418425389be1aaa128c64d0d55092e3ee873e845735540de421b90661cb210cc7db0fba20a210ac83f0f0108260de8737040b20fc395420382f6350a100c51b0c2107fe0d681d2825b14341ac847c816b16942d184ac8073012c071400984b60ca2003c7690e85000e0018c6300da31840aa8c5b03d6002463782c70afa190400382fd18be0a2c143828d1886317463680610b36087c3a78751105620b43a1876b056200141138206800f01b4630800918de19040aa8c5b058e07ac01c8c5f000e317414880b5188602b412c875f103a1db415740078072317c0368c61001231bc320815518b60b1c0f582af0ede200c3aa8761025a310c14c8c6d0bb2166c003412d815a01846e48258807301b4630800918de19040aa8c5b058e07ac1458287051a310c62e8c6d00c2166c1578d87043d00260aa8c5b025a00e42b5857918d6002413a85e116a5002609680390006318c0368c6102aa316c62f82fd0402310c1488c5d00121d7c40e81fe8013000c631806d18c20bf40aa8c5b025a00e42b98c690af231ac29c81eb04a609940048c3e83ff14f429c81eb0ea61db410c81ff055d0806001820102aa316c09680390ae631a42bc8c6b01ce160414f4201825a00e429c800318c601b4630815518b607ac14682930532317c62e8c4305fa0184056821f0bce0962096c00318c601b4630815518b607ac2e78541016a31740968c6d051a0a641008c5f188631ac17e8061015a162410f8751105a1d74128826316a504b60368c61016a31742a085470b9e055462d81eb0bb2174462f8c6b03ee0a2c13a836f1886018410f8751105a1b9410182fb04c20294007813b188e0b84096420382aa316c0f580b518ba15040368c610bb2317c1458c4300c2087c3a8882d0ed6174463582750a8a0abc15e8db8816b0a1c1498dad18bd00e601c85950006318c0368c6102aa316c0f580b518da0a34149829918be317462182fd0b3201840568c6904b2160c3af881d0ea636f410b40b58a86000c631806d18c2055462d81eb0b363174143829118be310c17e80ad04b21d7c40e876d057e0aba01cc03918d6080405a8c6c8403000c631806d18c2055462d81eb051a0a4c14c8c5f18ba310c10080610ebe35d410f40b5807231ac0018c6300da31840aa8c5b016a20b43a2875d0ed6080462f820305f61adc1388324840701b4630815518b607ac10282630d6e080c6ca8c4705c20ca2102c06d18c2055462d8205057a1adc1388328840b07ac1568005041108060f582fd04ce2c0a05ac75102aa316c1008c690b0602d43b98c5c8403200401c8c6b0c5e188436086b70db100e60018c6300da31840aa8c5b03d60dbc2c4803918d20a0435e8d8b18be0bf41008c5d0522310c05682590ebe20743a3823502aa316c0f5820704070af419442018006318c0368c610b1200e4634836f05021af46c58c5f05fa055462d81eb045608643a78751105620b43a1875d040e364412c82c5187e02940568c471886012c072c12301b500e62c4836f0006318c0368c6102aa))) (q (ReplayFast.packedGroup 6 0x66272bc4ed07e5395607581ca9ca70dcc630458b86da162c1f94e5183b203fe07f8105005535de2a58d768ba7174c37d4e4f8fd616da726c22100dd392e0498194839f148425384a30daa073c2784e49893a12a40cd4e0d8f3a1f3c7064e4782f60672722c49507fd0d861b080569c8713740e34e41874a0d346ce4e3f894e104271ec76b108a1b2214dc34f09f60a6c6ce4e3b87fa1dbc3614e3986e603ac39d879d071938de260864d09060d34344838e9c6b03141fa4e3381ce0762718c3d31c5f1eac3984e2d80ca0272715c67f0c3a1b0a714c04900860fc2713c1a10375389602580da8bfb17f41dc83ec9c470ff4710c4db0d85387e69c80de9c3b19fc3614e1b8b7e11b270cc1af03b1385e2c186030ab219d2407c38f051e11b239dc73b0f66203a70ac46b0d15384e34a85e38cfe1b12203c5e3080e0f02708c7c70fd9383e02483689c1b19543a2c5ad0e89382e249868a9bd711ec1ac8dea9c1305c40d181c69ab7356c2364e078a7a14a2702c34f1b3a0f34701c7ab0f8138063ea85269ba713ec1a78dd31b3920461fe86350df31be4408428d870e0a341e64dff82fe00aa6fec68d0d8937ee27684109bf320d43554df78ce2120a6fac58f06d519ee1db84088cf319ec2a886789be70ec41ff4df189ba0ffa6f3c17f0285371e19581d89b531bc43e44d958b0a0daa6bdc5050a8935ae17d83249a9f353c3454d698dc21c7a6b1c0550b2607ca6a7c493070d31861d883fc960713e4630483f879a136c356483380a60daa416c72b037920ae1db840a904b17b41f948238c3a0ff21b3c58506cd2076022804908f9205603584ac8f4b1ebc3d247198a2a1c62407c5151be120162648de680ef108403b480389fe35ea2e7c5190b9d151e27f85468b03144c2c046e385861b8a3ffc5211ac509e627982788ea7144c3a947f78aee371a3f9c2f31ad51f9e0f88d948fbb08c46b4478b83de2c0a365c4c91a9d072e28c81ca842f07b410b452d8a2614b2158c1f105610abe0f882ae856707c415942ad83e20ab210fc1ed043d09560f7825484b307bc12c435386860d4a1aac34306a90d461a1835086af0d0c1ab447388b611ca1ffc51507fd11c622d847088db116c236452b8a2614aa362c5170d89071e28c81c6839b14640e646c78a2e1b1a361c5170d85101628b86ca8807145420244018a2a100a1fec51507f9081e28a840083d707ac10347798f161de23d1c7dd0f451cce3ee87328f431f743d046e9903a1ba2390c81d0e411c0640e87008f8f20b43e347e3905a36a23f0c82d10291e3e416878e8fa320b43fb4063901e018a3d5c80f0f551d9e40787668e37203c38d4499904a12623e7c82510451bd641986f48f4f20cc3d346fb907e1bea3bac83f0ee91dfe3bf88048f9b1dfc3f947b98efe1ee23cbc77f0f2d1c463e887108e071f44381472390061c8a2a5c82b0a951b8641586e08f9720ac3ff470b90561c2a2a5c7e10a951f263f3854a8f8f1f8c2a544e18f9e13823d1c7cd09c11bee3e484e08deb1f2c27044998f8e12621dac7a30769018e37d8062801f1bd400746ed8dda003a374c6e9001d36be33f8c438d2a06a46214da58b3208760f6821c8a4b144c29241c98a320722630c4bd0a4f144c293447b898e143423d46c98a2e1b2235ec51b0d79316e2678dae83ff14840ff4791807e36921fbc1f90f210efe16c83f6842714741df41f383e6084a1b3c34706cd0db61a3836c8287119c0a1420f83e6083a108c1f3042108360f9820c844707d411145378a3614da241c461090511f6230847c8903118424043c186960f021b4c34706d10dae1a3836a88171474205437b86920dea130c1f704c1103628e840c88131474204440f8a3a103a208c51d08211b5628f86d482ab055462d406d80da318215cc1f905710aee0fc82ba856f07e415b41d78a42075a0e8c52103a1074e29081d283ab14840ea4de1899637826bcc1f71af135162908d4483b314840ec4df1838e13741ff4def876e0fca6f6c043013537ae35a83f09bd314741ba84ac9bcf06640ce8159010903d629080f49bcb0d346f1c5ed07e10c1632e83049bc3146c284844b0a6d377e2828dd69bbb14142ef4dd18cba37426edc8390f5b1f743d6430588b614141824dd98f8620e2146c28d0f4d375e0d181bc9bab1a3428286aa860b1aac0a783049ba70a3c1c343e98a260fa2400c4c30a0a20022cfc3a7074a160c2cf85c69ba314146bd4dcd82f61d3a294c5130a51372e34882709b9307740cc4dc38a1211041f642038a3607741014831906620c43554dbf90421a2a6dec51902e207226ddc4ff0296177a6dcc4350c751cde0f987368d3705140cc46998d361a642b4479d904a1e72237c45b0296177c6ab846e9b671f7c2ef87358f161cd26d7c17b03b602540cb483d907e145c41e86c48edb20743b6427589f21a540d3833304ea36b6245848911651c6631a83fd0bda179a03bc0770e311d1e26487469b471484273833d03a5367622d846e9b37086c3c1471998d204743ce88250e31364627f8c5e9b170dcc1c64d8783c21732139c4ff04e536060a781bc9af7053c13946f1801e1f4437846e789f2068c28c86e68e8f19c43a3466d8c4a18a4336447f88c2143c23f4d73877613c26a9c95d019e2c2a396c7d510661cb40df4d49818a06ea6a1c4a9032d) (q (ReplayFast.packedGroup 6 0x2060b08e4a800302040008082853710ac2d6829a9cd306a473442138206084a450c89f114200aa7c2c51912ce25bc4ba89791d7e1a440d483b11d793e0e19689669f0305f404481969eff02640ca4f7d866e3b5a7bdc67f0d2a187471d47a988320ec42f785ad0f513de626584450a6d1ea625f85010caa0d3c73087a907993dde0eb81d50942139c29b4f75865e28d27b9c5010caa0d3c2a28dd908d93dc62248f6d1edf127429b4f6d81fa18ac2074f6b889214dc24e84a1081613b40e84eb789f63ada7b4c32f15293c1e1a68f5292bf3c1c4af4efd8a023afa14dc4b30535374e2598dd29aa30b0c6a846af8b1e1aba6f6c23d1bd93b160238efc9d77130c76247f780761fda3eec4c50fb90b8e1718eba9ecf1a5419785e2860b12d41824f658c3a3ba43634eab829e3aaa7b1c5a303953d8629284350fb23d7e406863c872311841c844079ade146434883130352124437d40bd89e202f4203437b80d60e4c1bd43059ba2137c1824f5d835e148434e851109e13d6e0d781d09eb3076c0bd819d01ea02127abc3b11e213d562ad85530b8d1b0e20c86c29b870d1c1a58dc29ea7131428385e49ea30d2c1a4844901fa102a7a7c3470696142422783ec9e9b0d1c1a4855b0aa6132c22883a3074a025c2e34f3b889a3cea7a5c3470aca154c264847d0bca058433b4f499bb21aa27a3c18b09593d1612182109e8721ec2d6887287530d1c1a484cf07513b5676a8d5c9e830ccc3628f3f892e072279ec69d09e139561998e549e770d1c1a48095099e0e92396c4f30e5a3a62581c2451e711d065818d550e8124ae4958925069e24ca3eec50708f91abe23c836c8a8f12dc2a346a98d52134c35741ed83da1f726f6c12b1bd909860fb82610ac200aa79cc5871e6f01341084f2f8c820aca003c00703d51c86390875e959712fc56542478b0e091c0238210848309047974f35834e1f6a799ca85170e3cc61998b629e5f1684796c06904453cae2ea82549e531e746c54d4787f6351a793c18300f12f8e25c8be28afb15f432086609e4b0cc41978a829e470bf41574f2180ba08723f4c51f0a361b72006c2b3001a1fa2573c33115cd3c7e030821c9e3b18042b441bb834613e40dd4e9989623a6278dc72d0a553c662dc8f178f9a1d6278ac07d0f2e1c12789c4cd03c21af2788c373083a0ffa779c647056d048602181211de502e609e80b900553c3e25c852c8a83278c23d89e4890f121c24a85270a8207226d5c4bf0b5a39826a8c6411b5501de07580769637143c2888da094af295c2d78a14959710a46a84ac7959616b45634a1b91a223543b9495f92be286c0678b1a925b007c0108772923f247c4968921085e246a496c4350852249a48fc935123e107c4964d539aa62862786c71d0fbd3c2e067811e9e1316441074f0794423c1606980cd12d9389669c8e249e07069c4014e0184363802780c26719893bfe0df8d3b02353bf6121820c89ab34e46b080da8387140c06981c0837306e426a81c29df712ec2944ef989ea149a77bc4f5085e149a77ac04f1de702c406e475d8faa1e9c10d84f90eb93bc602884829ddf014402a847c9ddb203431c4eeb86e603ac39d4ee989b60ff2773cde1164d3a16422876b10451b0e1d8861d07a63a143614ee5898a141c76f86470dd63b82771c5890ced3b762f28edd0bf53b8633b858f08f93b7e2fd85e5027e3b7602981649db7103c20684a909da0762096c4c702593586025804f08f9060676981d703aa06046b04e9d9d3a16e26a8c34f09e635443d38e009db313ac1f64ed7835e075276ac4a109520ea2769c1ab02fe074a768c65d04f1379e0d58de69d9f18241fa47e581961f92766c3b1040d1d6e3ad83d29d9712d45644ec98c3a1b226ffc1811bfd208e21583b106e6208a763cbc50cba2cca762c4b5097e27d2761c0f903ad2d865b085ad16a13afe2f78ebe9d83033c28181be9d7f1a443564ebd8f4620e275dc0511d7316440f94e0389f60f4c7018470853f0a7c2934eb7869e367275ac17115213ace599865516693ac60d38505037d375e27c8dd69d4313e475087529d5f069c0df45dd8bba062214fc83d0fa505b610d829e82d305b400a81689d5b042c6a64eab89fe3a846a04ea98caa1aaa753c36f0e713a96009809c9d471bec3954e05896638123f2c0cf018e0d4c007c797001d0ed63f283b49c2338442dd4ea18faa086c6eb4ded80d237b274fc34b09e13a763e6800e9d3711b41a683ee9d3313cc2934e978956076274ac04d03e5170e2e085c30ad1390e0758e43040d3a4e07581c69d2300ac747c1ad02020742746c5ad097e19fc28b83b106e618741fe87b30ed6126442284d90d853a2e073832b03ad3a260d181c89d0f0dec25646a7905e1a9a3d2c7a507a53a163d688468f131e243454e698d221bea711c7b31086388a24cc79d09320e340b78e689d070d341fa4e818e5635bc3d78e459c8a071a73fcd3901b539f61bc8109073532261668c889c37071c1a68e1b0e7139ee2c186031cf3156433b4e7780e238323bcc2ff0ef220ea73acdd71aaa14a2739c5e10a5139c60be809e9cdf016c0074e6d8162036a735c69f0da939a6038819c9ccf0dd42044e658a1a17fc23e864d069a353a731c4db07a539863e7879d1a9d397e1d886fa9cbb127c25581969cb7013c1b44e598956) (ReplayFast.packedGroup 6 0x181428281a3001a272c32a86a910721ccc3e181bf0bd20d3c1e489c508a22762608c2f5139d20fe41f84510b9a2764272841915ef31bc5d0483f907e11244ec842b171527665978d18907f20fc2158419182520fe7eb8b8a882b105472947a98f522762302c60505ea271a302c2010a0e2d3c17a8af71ef2104c4e785ef107e1c5c4e4894101d6181257bc20108260bd44e28af7139d2d3e1528d6c965f0c5c3074af78bde16b441f8fe0904f13f47d7400d801a1b62147c4fd06e612fc0cc819d028a01c47d7828f07191e2e3e183af1d35171625184f084e309c460885b315ed09c62d785ad15dd00361758b3505d600342e2878b16461a445978fa904e11e2e7df82f5135e2cbc26484bb09ee3ffc3e987d51ade086c2ca8a1c8da7051475045c5801a0bac7598fbf16521e2c33c8fa91a1a1b4c2e28b2303520bd459589af1e2616a44b0478b8402113c2208b23035225842d48b2a8bf31a4462386aa8b8b14242208f6f0cf516a60758f628b2b068c0e481bd0a9f05bc34d430f9b6a35ca006c6df194e153c413869f05d6147c75983391f5230cc2848de10ca6193c32682fb04023d4c1b183d907c213c46848329061e0c2c1318ced19f607bc3c585d50ebe1d943b687fd001a17e42ca85a90b8a341a4b2c4410a6d231622882008a9f209c17583391a1a3eec33c8e790a9e08046538de1089e11043018d071dce23145a789651cd6342c3b9862f0b123422773c5ad1661329e1758eb3165125965a5896501d60a6465348278dbe1a7c175851f1d66209c3268b291f5237842848461040213147a985ff164e104c220834d07b2051459884bf0b5a2cac278837303420e1c50e879b0a0a1ed21b1c3631ea5209e19582eb1d663b9c25f8b290a122cc42d682f5135e1334789853712c2104c2208b2b06e603ac37c86131cd612ac33e819d0d1601c47ea88269dcf0bac7598ee7165140061dc825f84be17aa4d2c4db09a226927ffc4f70a513e460758f908df318ec37c84009ffb0bac5974ffb85d62c8a7fbc32d16e514ee23e853b0bf53ace7598fc785d6287241fc7a706de20fc7e386a89d670bac7f88eb30dbe068c2808201098a104c7fb864d0e4e3d4c0a2834d037a1cc439a87ab107620fc2f78b30907f140441f4ff78402068c2808ff7166225842f780cf0d523fe656181be9fef11445988b271feb17bc2d68fdf0d513fce29186da9d0303ac1d88e81037d3fc61758b349fdf148c36f47c988561f227f6c4b50cb23fb2718c0cf1c623b02759cfeb1d66195433c82eb06522cc42f782811a453ace7598b35096a28cc7f6c1a310053fae1758b2c9fd30bac17a89ae9d6719647594fc985ea274a6f9c4171be53efe1968b229d7f17bc2d68ebe9a9f16bc2d68ae895b70d3c2f447c989f60d3c2d683c08c2f184c19c86d48bd312d427d846c8b5712540e4448585e62b6a1e0c4bf0781117e25f84fb069e11b4344838688bb19fc0d483330d2a178c42088430eee1f3c34582c305fd0d9e1e189d913be16b42158366879b17cc64143c188da1f042df879f1042353a077c5e9078103b60d4832d0a8a20bc6b78407075e3f240e5403b883217bc1d885010a3206a434885450d4e20bc41c8835090a1234247845d08be1ebc7df87ad0f9e1a2c1ff861b0c2e0f341e985ab01da03bc3e4803b0de13e761968f9c9fb718f47ed88088f53277c3d489dc9fcf16b42f785011d7f3f7c75f4367869e0d9a7f2c37305193f8e3098e6a9fc3202431e43d59f8e0f527efc42b1b293f762628726888b132c1ba8445074934de1a48d369fb70dbc3544fd985de2c921efc5a700e20f7a7ebc5ad0c793f5638d811c9fa7169c1ef4fab86ea3eaa7e8c43301a217cc1e943679a1e0d9c68b4fcf891a1bd27e6c97d1b5e263a7e5c3df16753f260738d4a9f8f0d343268f529f8b11241004fc38762223a7e0c32d16d93efe1d887af0df612346304fbd8aaa159c33b4e798a9a39e23bcc7790a893eee2a985650ced02d605a82228d0f156c2b286871f1915762aa855d0b893ee62a9855b0b893ede215834f1a593ed62aa855d0b8d3ece121827c860717cc31e41f183de07c418146438c8619dc2a68686872f0e5c73d8f529ebf13143938df50fb90f5e1cc881d06d50f461e884d107ad36567af8836872f0e5c6ca4faf896a206a2a7c54f0abe19da79bc0eb07fd3b8e7d78ee284fb164413e8f369f6333140c38c569f5b3ebc7d646a78d2239a43534faf8aa2157c3054e698a3239a260bc4b5097e305a77cc4171df13eb62c4867486f30de42084fa18cfe3e827d5c213081e04240154fa98caa195c5964fa78666384a6adc8f511f200aa214c429069e356c2934fa58b4e0e9a7d1c81d032d3e860b88c429f3f16b424c4f25865a2dd254ecf251ed22a727cec5011d7e311e623834087bf132c22283de9f37398c3564f99900e20241f587a70d8a398e2698e629f2f195c7cac5ef0d513e4e6b783eb0396137c2f14f9183523e3e1968f62980b19fc5c34b41980a195c32a8b40980b2d1c32c8c049f1b0d2423184ac9f1717cc31c4143856a05e40a14f89893612940cc4e59893e3962037c17d00dd39361bb8e4c9a8712746a143a9812a3d541d44f69865a3da26d0c3ab074a16146d04f87899e0662447c45b09f61bd2446c88d111e00aa52bc885110600aa041c5ad14ad)))) (q (q (ReplayFast.packedGroup 6 0x130c00683250aba2ba42d68b7b0bde0804209850507620dcc7ef828d069a3d4c32689de95d3080422882a715d115762618bdf179a2fb42d683730aba35ec41c87330f4237740c3838c99f70a8c5834ced801a2e022aec4c50c9a1a243938f53028a0d346ee855d070d329e2f683ec988f3fbc0068b7e983b034c2fa8c1d051e38bc7314c1d8a0a17d41478c1995861ab2415c4431055304e00689c2977700345114a6b8b5a16cc57549df9af62d8a471c8e3086a107460e48e39832108c609487189523682437c35b0ee612b241fc6551b95206632a87c890270bcc50747a98682366c0df473b842a3d9a36dca6b14b60d3c52f41438362050a2c5c2f315c10f362c583ee801b1b7c00682f31f922b841508bc11466068c2668b17054a25e406683cd1bc214245c98537087211045d480eb06e6046c38a87170f5e086c1ff861789a206fa1e6ca33162e25e40668bc1173a183c07083cc8c0b023c0ae81948bd3113c10045958a96204a147c503051d16060068bba8a9f16041a0428f81a606fa076c0d9026d01de36086da807713f432a8544801b1b7c0768077007613340068a210caa13f42a2882f107235bc3e183130a9e3eba006c0ed00ee00ec266800d051e16542848537088217a40d4832d145216a44a3459581da1654006803b01da206451545e980ee03b4510428f851e16561008a2a851f114478983d90bd214045cb40ed80ee14140d1803b099a00340768de10a123c4c29b84130882181432a86170b2a12d432a81a304e605144b38b6516d216b41b980eb051e05bc0ca8e770e75185e4ba8b6f10de2e92302c4cd0a1214dc2208f130a0a068c30b87a902c217fc32686048f5325c45b589df1741181626685090a6e11042098f131bc214143028595865a151441788391ade1ccc2ca460592ce2dac5b28b690fba12fc2d6837301d60d343028dab092e1cea30bcbaf12ea2dbc5d281610bfe0cb4075864d0f5103b628281a30076185c22d84b50caa09cc0a2883f11c621c41e48f8512ce03b47b9896a91c712d432a81a304e605144718f7f15ed20fe7258af7107e3e74597c2f3159d2bde1798adc90e321c45b349d98ee20d02471c4b5171e2dbc7b98b988c2f068c01d800d0c2e31bc5cb8baf079225c240cc4cd0a0e058462346178a0a17a41008b6b172e3e745d745e988a20f645b58b97175e3afc5c543d9899a141c0b08f5f103a06520a8c32d068101de01d83d900ee13340a88de10a123c4c29b86d90826110434f8a29145e28944a385ad051e0dcc07584ab0c2e1be20a8c3d900ee00ec0c1865505f6003459782bd144e28bc2f78d2305c20b5c16f8cc51a06336401e813b055a20640a8407787b2195425a803b001a068c13981450bd21b6434f84cd0a1214dc22084131e2637843f483171f1206640ca816f02f205f403888e300ee023c40848e38caa12d447185f10d5220bc41a8d6f1c1a071c4b580eb1711238e25a895d16122c347068eea902323d447c830f1ab501de56e8ba5171e01dc4ba45e9801a00ec1ec81a30caa2cbc25a8273028a17a42348b2f1c96065404a808d06d20c5c408883f85e62b52408c8111a260bcc1a78ad2902317d42f78b128bd30c5c070883f1e0a20442f48c82907f257458983c9161520462fa80d3190517a62f88b9887b30f6451583d9007613344088de10a123c4c29b841308821b6434f8baf171625c45d084bf0b5a0dcc07586f90672184c36a84ab1cb206740a280711bbe362c2aec79f0e610f66006803b0fd21184100850702c2329c36c8f4b0fba1a7c1ec84f1036206cc10081610fba0f8c1b284cd0a0e112c220844f038a20fc0cc817d0bd2356c08688db0aba238c2d680eb195920fe10081610fba0f8c2278507099a213c2f4817d0331204665386d9034600ec266800d172e2ebc2f783c912e2204429b89d909ca10ac20c8af71715204601d800d172e068c5d783c912e217bc28284cd0a32104c228844917162e8425f85ad07620dcc7ef88110d5a184c19c84d91cd619f47cf880b107d329e01d800d18df05841008507099a311e3ee85fb0b1e0f5c0ca4c3f835239524f9c6c10db1097e0df86a9018a378a01dc03b0db2097c17a899684bf0bd44f9825f139627044fac655065a311c6bd49f385ea097c6f089f3187e272c4e78941138a195421c85ad13e930fe2828de11d76104c22089cb139e25044e289c90caa16b41b980eb0c0a1be4619c3390cfa3f8a608c0cd037d27ce12f8de1089e27cc4e589cf138a272432a85ad083e27d668d8e171a2d27ce2848f7084bf0bd44cb82010882113c6f081a30a0a097c4a089c91382277e0758f8e90e30cb42fc486f81d60cb43d4c5451d4e072a12fc441089e104c34f89cf10d6219c4a089c5139212fc2d680eb06e61be419c86131cd619f4302864d1ea60d8c1ec83e104be1dca302c68b103e20843d7836f07fe136c35545e9836636d461f8365103a17a201dc2f500750d7e1af881d1ac217a677780568077265c0d18605007617a43ed8b968bd300ec4e345a38b46072201dc2f50346304401d8941079317bc28280cf086606fc1b3c7310e6a1eac41d8f9a8077304417a8605079200ec22885cd09ca3e7463785ef13be277432a84191a323eb468d403b807611247ce836680771ea47f3887110de27cc4fa865500750f2660885ef05ea) (q (ReplayFast.packedGroup 6 0x12cc40745eb877217aa6f8c1a907d635bc34a8f409bc70cc45da4ddf869a17b46534dd3886e3c3a6dcc3391cd520c626f88310f0520f641e87809b5335bc1f586c70d92137c79f40fd8c2603f26d0c34b068e0fd26cdc68d0d5935ce31580fc8b2b1654330459f8d92124c7b24379876e0de2138c59f04e22f922cfc4350b3d350e3d78d6f01d607340e584951be1206e7ec89c2888f111c40d46358c2618d227bc4f71581341e2318e9e99f710ec2964987930e260421d8be48c6b16b431a4ca787ea0fc41db8458930f10dc21a8988888726343a3898681fb03f42218c61876e1032612c2f5138130766d58b7697f71c8c3c945c5876e17142084bf18d222fbe2f886ac844310ec2128ba480df08840374bed8132357a5a7c07103352be628e8c2495e31ebc6b784df09b63912574c36508f92b963c787ec958f03ac5634653869a329a327c64f0ca636a2563ce43092a1002412c0c5104929ae2f8863c8f13195434546a18c56170e1db843f1ccd11962b486a108c90e9e1d8835d81d63912138c43515c903b62fe8ae91e2609c45bf85fd06ba024c0388ae901da12fc1be8271158e172c53584f90a521f5c3ce8b81086a345c6c5844316f50d762fe8ae91e2609c45bf85fd01da12fc56381a309f214a43ea821b0f7e0652146c5ad1ec106ee3c4847081db03b457485c3089a17f414683a681db2ba42fe8f1304e22dfc56381a30bfa170c04a8ae9089a12ec27c85290fa61f546b7821b01da05140dd80c5026e039c0e3816f0f2903b604a84cf15de113479d8e4b1f02065c6a1816f07560e940e38fb506ba039c076802a8b3f108c5f043a7899e02540ca8795095205e41d2835d02d50a362fe8ae904e20a3426485c3012a3cec226847b06b2167c46b83a695d317f4138828d0a322be45a78af1097e2ba45f88bef0a16133436b853708b62fe45f98413089219fc5f683730c3a3e7c7114ae98bfa2ba42668af1051a1b5c2858537082611241388c1d17f62e1a60ec27117012bf60a28dd295e309c41468af10a162bf25a7c27116f22d3c14682710bfa2ba410084490402104c36b84c9170e2e045fdce8d16f52d3e14682710a1e2bc457ec5cd16ed2be62918ae895eb187471e8c6095e309c45bf85fd04e22bc404a8b7695e309c45788b7895e713e473a4af18bfa06540a284f5097609c473a8a2295d32b1c1388ae916fd2bbe0bc8157032d2ba62fe8271097613e429487d504362e04574827116f22b442178271097614a43ec880d0b5e0c0c67d4ae995d2392a573c14b08e119a630987730da917f613882a513b1170e1388b768b8334e407143a78a22113404b847b06b219a41d385c10bfa170a572c41d17f52b1e1388a2293b31fcc5684813806615e40f54271854a09c2357c0530d5d16ae21a852c88bf164c1b64271851a0bcc13882eb06322b12138c5ab06fa172c1798d6d051a07144098ae713b209c419f8d0684e30bac1be85ad158e2b9457f8afd0e8e3d9c6d7850b1e26133429b8af91082210c24a8271082616fc3ce845e95cf1b5c24249d9865a2b9a409c81305e62b3c196875313b21f7a459c5ad1b7121c623e8df50bf51f6e73987868f6b0cb41988a448b570a345a787db099a1b5c28585cd0b56024c43881a31c9606740a2816f172a19fc19881c911661ce426987b490e31f6c146850b0b9a28922d5c7db051a142c5a784cd0a6e112420985cd0dae3c4c43881a305e62bd45788aef15e619fc198861d0d922114423876b049616ac630487185e628520a1c15702851f6e1528485169e307443880950fb521c6438828d06323f1a68cc4cf02be0d7a686c7bf0bf5342e28784610d3a1adc1858db10bc921c65a78c1d10e22db40d48095051a28b47fe8795032a1d1c0b78145175a0c4c27f820890e3307443886dc8fb71f6c7504871969e0a344388d0b05d6343427c8a1c9a1b0cb40d4854e9a171d1c3ca816f062635bc3e987531a133504515487185d60a345a784bb099e0254591874710e22d9c2268d090faa16fc5b584f30f2a065425481451c8134263a98d41147d21c65a784cf012a21c40a28ea1144121c625d84f50a521f4c6b7828d0d2e392c72e819702de21c40e481a3144121c625d84f50a521f64406832b0daa2dbc5678613085e21c2676c3311e49311e1758b26983b2d3c60e8e4b028a28947508b8c983b0bcc5694c138ce23f725ddc64d1fb921c62d7863a90370dd47b6428d801a0a345c247db828a0652146c28d0fb63c4c36f428d801a2de400687db051a195440d88710f922e0240dc501012a2e042f78195096a195440d4871801a2dda40dc1451e92206a146c28d001a2df23cfc8710f291c9e0698c9687b31e7c6c543979bb231aa146c00d16f2003414686df18260804209845108922eec1ec8b77170217bc2d6872702be0e5c60e4727898a1c9c73d8c1c87b3080422883d8983b34847718d1c98270804209845108922eec4f58ff513c52eee28084c50c9a195c3938f53069a304c0b08b3b16862eec59f4c138a0227ac4f189e7177717bc25f85ad07623f92574c1451bad1f6e609828d801a0a345c2455d80e2362a146c00d188e2eec14681a30fb61af42628b7c851b2eec0d187db001a2df45dd81a3188e00341008413051a157418b8fd88abb2c1c60e8b78851b311c100844908a2104c17b8ced1776) (ReplayFast.packedGroup 6 0x13e45df87530faa086c2ef8145034e06fc06287df0ee21f4c3d7806302f6147c47a88f908022e64288836112ea0334589860907e60fc427483af09da0ee41db8ba50442028c78883ff171e0dc443740a381ce028c0ec436182f60d82200ca2f09f206fc0bd80cf12ea0d860ed8198824301cc088c6a50dbd01ce031817b099a077436b874f17822dbc5df80731b4614da039ca2f03ba13340bd852f00e620e4399869b1bb901ce51785051af62b0432686550da62cc2031ca8f0cda2edc5c080631cb225d2031ca8f170204847ad8b6f0cda2edc0318a2f03461b5c5e08bbf0a0a01cc6b781cb02221ea2031ca2f170204845b78a8f1eb619b45db81a300c610045cc8503019e06fc105872b174a35bc31581cb01ce10341d7840706c1100651781a30dae2f045df80731ade350c0e58ba501ce0ef63158c6080e728bc4178e211af619545d74063945e2e040908b6f151e3d6c3368bb703461b0447b88f3077a032c06680cf018e2e642258441171e2e941b980eb1a86390c39587390e7a1ddc3b584011e6e175c26d84d106020bfc2ef825502761d7c3b286e90efe01cc0bb8dcf00c50ef65178b8102422a3c7ad81a3077a2f0428287a8877b19b436b8bb6824319b45db812106c31b5c5e041219d4225d434f8a2f151e2e043368bb70346147c3528505177e003429a853102422e94075820b17320ef46b78e9302de122c2048b8f08420d7457883af0cf60d843978835037e209435643618f3a0d8233dca2f1626033477f4409977e28bc0d18409175e1954139814517da2bda204c8f511f211840968d1906b20564408801b1d750ef65178ea112ea141454781a30e5606fc0668b13037a05143cc8121174a082c5cc8bbf077a2ebc0968361171d0ef65178fed062e2cc21b0cc6905422b72105c1a3019e106c7404121951e19b45db84cd17023a843528bbf001a14d4517897503460ce4282869f11ea23e431586d5094e19ec204840f04262e641de80e70212033c3b981bf0e621c6c1758b310286356c0ae820b02422e3c216811a8243048404883609d432a3c5c0866d176e39660f086d7001a2efa369cc5d175d19b654786d3170239645478ea1178219b451784f90346153a336c697145e23d447c832b1eb61b545df87530faa16fc18c8b3118d62ebc264850f0cda17ea750c6a51fdd39662918a8f1cb23a8408781e69d432efc255849f12ea2e04750819b0da728bc3698bbe9d43024c57b4e59977e28bc75081451cb13dc66308ba49d9f03e47be4e5d8a223b3a032c17b00c915c62b88e5c9edf087478b85b689d714341ac83ec88230cf408586d509d613bc20884a903b10be616182f89abb02646ae4f6b865a2dc20fcc1f903ee0c527b2c5cb0492065255bc00d12ad197632e8a7e956b0bac4bb465d956e2aec32e8ab4956f195c32c8ab69eb70cb45b74c038f2e1c1403d481582fa20525a0cb41181a300c32e8b449bb319546bd8dd9104d06b60d681d08e6f091439b4d8189fe3602563c427158d363e0ed8dcc85f30be46c787628adf00c42b7838308d60d54572cae50b7509ee13d8ec48f5b05ec0ee8f5a8eb714140678d9b10721ccc3d6875a92cb14244b24bef8a0a2fba3edc7db06813d660858c618882318205ec0bd0da901960ee84cd1cc601940e947798d221de27a0ce650fa5381e25d8e071ecd36b66d68df10fa53a5e74b86d49e7f0cc46d4859a9e7720744384f258a0e20747af472983a61ca40ec4d9f8af6367a790c58506d93c3e1e3838106a5367e2358d351b3e199a786c46b1a6a367c3314ef5825e03822e3c5a10b8d3bae09782a89dcf31cc3798c7a9dc7036c05981d09dc3006c009809e8137006c009809a9db704ec0a947638c820ac2388c0f30e221d8a2b9c57303d5089e11381ea82433bd409083a49d7f0cf4315810b1db5173e19885ce9d77133c69b802b01120e9275bc127035607421d3c7af1ade068c1d344038892100a738c1991ce20652379c13b08d619040a986f30cc92fee0a98bfb06ad0b6e16d86ea95eb106457a4eb3827a06d2753cf4d11e13a7e10d87d50a5517360ef85cc9d373c3408d425184a23f7210ccd990ed23c842a182b0817312ec2d6852504321a2a032c19d0332019402280b89d1b119c230816a959703445654e7b8992057c7d14e018a02033c7008eb09cf315b42cc83850c6616e273bc57103da0d4c3c787509ceb31ac0a787c50e6a06e20c2c4c1092a06141c64c5d899231721afc4c706bd39ce41d86aa907b1a3419881a30b460d0424b883c9ccf12ec2964e658f5e0fac1034bbb8a0a086c1b78ddd17761512710c72b105e37746bd8bbb828a2eea3b7c4c90a1a3b842ff44f599ba32dc2358cd289273fa469f435d8f5e35bc1ae440589ea10c429542078802081c2498e20880703ec72081df09ca139c20584a903a107360e681cb092a125c26e84df08061dbc2024e6382f607740eb4e61805e15b41e58e5d87060d4a72ac1a30b45394e0d58f589c6f05140c38e369c9b03843aa4e458296173a721c1a9065a072a1bcc10906f136b60d486951b5a14b25edcbdb06660cb45ff4bdb979e0cc45ed4ac78f5e35bc563408b8116393254ecced153939060ef8f6a982f12ec60b4e3d89663ada24cc4bf093138be25f8e649c47109c31d44d588c21352706c4b31c19385e25f8e60901f))) (q (q (ReplayFast.packedGroup 6 0xb54675823708d2059c09c8762846f190433286a51ad60aba09fc18302ca04e409f876319d508a61128237045233cc66f85850b8d0b16133826b18f2013c01985790bda098c1628cbb137211d40f5874b0e0625d403c4475809e30c45738263057a0c8457b82c719d604fc194831f02d6143c34e84751a72342c0714321809e36dc23c83e707ba05ac09e84f105a31acc19442c584ce09ac63c8c310af217b4573826317020af416282d119d633e42c78321009e0ca418f8b1b06163712190c6b3061a0c825c0c04f0066098c0f5874b0e0625d403c89b9821e013c0708e6d07c632940898cf092eb016c65280e5816203921b5c2330596204c3a587031b8205140388195030e00f4133826b18f215e42f6826312ea2bdc5c08ae5009e0dac03f800100b6043c7368ca486d7099c1358c790bda098c2bc803d0596061c11988130e921d2c6e08af717022b9402789a70e06205c0a2837d06d60f8c678838519e608fc7908cdf1fba01744dc843700f10dae133826b18f2013c2bc85ed136a396c1b585f508d21614333868915812e06787879119e22cc61e18ef492eb061c165814500e206544dd85f10d6e26fa2c6cae519a50efe1318f0905c6164475c8e95044a00b402a80471662163439b823b170233d46628d1312ea3ec467381ef01520d0c02e807f0dfa1b8409d83bf1a052e061348cbb19de33cc66f83831cc2061c02e8b6f8f2e1c1403f4b31844a098c6398c8318fa30f439b823b0aee320463b83830b3201740c3807f0dfe1c14589c78f0f9a0d4c2f985b895ef33e41338d2295cf30bc1338c3895cb344c1338cee95bb3c0465d4ac199e6099c68e466388d2198a3fbccbb19d611ac37187f68b1b315c1348c4c8ad7011c7a2402f84c60b8c6c482dd0ad616340174a8f9e2e16ea517c6b90c1d192e6cc81ec805f098c39b802f00a2192c10682250476273c1348d1d1a2625d4673859900ba16ec3f687f10f1e1c0c1a980d100f9273e67a8cf319de337c73083830b322b924bacd1d0706344a325c2630c9636242c3858d12e9192e131826919f236242c3864a92eb348c3448d1c8c971a2467942b98c960ae247bc2df1d71185e07581a3019a046c38a871706ba086c30b48f583c203b2479c0ff0ffd21be302802a909305ec3028d5d033a066422a808702ae3a4239ec4f9034e1b960668f1a840f1b94424873d0ed603ac30e8206904b318430986c88cdb19b471e481180aa3bc23dfc1e903ce05ec70c459b866237c42cd47ad9e823a623b2c1a30b460d0424b87810f060fac10d8c6d0d891b4e27c80cd081119ee0a58d9c8bfb07942fe45cf8a06173a337c4f90bbd05ce02d8173031119b63dd87af082902f63a7833b0d3e12ac05e81d48c4f376c35643d58e621cd43d5883b0d5a1aa426d83d48c4b13fc57344e38516137c6fc44d1869a0e2224dc4dd1c050d7e0b1835e88bf05140dc42bb8a2e13fc22d81a71b761a5475141cb80c6273c5c082f5177d03de395821b07d61f5436284890a51018e5df806316620bac5c04063970203dc5b7806317860cbc39d8bbe81ef050c24d8bb7099a0aec47a88f90396078422f8a8f02f61eb407a836101ee308c0cb445f83c2117a0e5c49b176e0aec5c08063178628bc4ba84d1151e0cc40d1883d17821d1c0e580eb174a11045cc80cf175e28bc27f87a8839728bc0d1841303961cf4372876b0e36212408d80cf1732112c2208b8f174a2efc1b98f3709b6178a268c49b0c3e2eda24dc06308cf148c36e445f81da2efa1bac17b066e386215dc2bb00c61b7215dc063099a0dd44ba81e105750dd65c08063178628bc1ba81dd151e0cc40d1845f1732119c6b78da90396184c07380eb1ee1119e5c0806317860cc42cd445f86ea07745478a2f00c62f0c5c08503019e068c19887a886eb133403182bb8a6e142c36c4121811e066a039c7bf0259018e5c08a2f00e62edc27c806311ea23e409084130a561f5410d82bb12ea076c6c78b6f0bbe05140ca836182f6076c07a8eb701090aee5178073176e13e409084130a561f5410d806302f60d845b781a70bbe06fc0a280cd16260dd415d819b145e086c2648466857728bc0398bb709f20d845b78121082614ac3ea821b034e06fc0678b9906ea14440668b130c121a5c2ef8145021e018c15d8375177e28bc0398bb709f20d845b78121082614ac3ea821b034e06fc0678b990a2203345898609018a177c0a2810f00c605ec26882f305d62b745988bed011e1d1c337836d194d0aee5178bb709f22dbc0d381bf018a126c26784c908b2329c5d78af900920db46c081ab08be15442c78b3105760b92268ca2f0bf6119e18e8baf1b022cc21bac0730dbd0d86031817b067638640738a2f00e62edc27c8121082610240668b1306361b7a090ca2f00e62edc27c812116de0dd4031817b067638640738d8f12ea0d84204437580c6363c4ba817b067638640d788f511f210dc1108b8f0202041c1ba843117310dd61ba84cf0a3e0edc2e186250d9e189c6f484e308ce1194015835b01220e92204ce9b0a550d86031812116de363c03983610dbd10065a7811c86c325d451780cd06362c4a090ca2f00e62edc27c8063034e04845e08bbf0ea61f5410d81bf0bbe05141b084c9175e3604598840112ea076c7258af6880328bc066831d16250d865178073176e) (ReplayFast.packedGroup 6 0xaf416782c31d2a32e467085510dd5037e00380b10b32165c16540b185a209041128577005e09a413182d904760afc63b8ca30b76013405881230fda037c3c782ae85b3001c168824119420a4466542d1844a0ae42bb802f04d2001c1318d7105a21fb43f8878f0e060d4c1e1823d00b601f408782d90476038463a42d981c231da168c2250aee098c2dd85b90c5e0afc165cccb05930a4c66d42bf847631dc344804d11ee33a211ec23d189608ec624423d847a090c66542b98aee1d44589875884830894113802f04d2001c1318229048631d46508233808604ac736422984c6312461e8c41009a0392113c599070600d42bb8e7703da17cc78c41fd807e15dc04d8d9f1e1a37042f885430fe216d202cc22f15f500f609582a880731a242bb8035047200e41a985f50be619846d385bc80731e4c6e088170fe219842f885bc805f00f46778577005e0df40038ccd0bda098c01c81fd19f20164106820f00a2011c2c38cbb189a3b5467982cf0472061c4d341fd80b20efa01cc225007a33bc2bb802f06fa001c66685ed04c601641df873704f608ec67c8cf3189a337c3448599139e16ec2b78c790fda32ec0268038813700fc69a405980b20b7401f8cba807b001c66682630b2600f42b58c4c807b001c66682631afe00f411d8cde807b001c666805504c6164c0f982bd1afe0894017837d00ba00f465d8031030e01fc37e804105a633aa020c13b043100f60038ccd04c6164c6c4402f800e3334131803d189a01041128245047633cc66f802f19de164c6c4805504c6164c0f9809b19f21a2465d818705a633ac0fdc13b05f1026e15e80550b260db423486af05b232ec6758031030e04ec76d82190e3d00be0038ccd00820914679823b19be166401e856d044a17b46268383006a0d341318059077e33e40fe868900a200bc2dd8c790fda00e63c7803880b30b7416f8059197501060038ccd04c635fc677809b19e6161c39b8f39042231e402882df079632ec67c80410f21026e0038ccd04c6026c02882dd0419026e01e8c4d000e33341318d7f19de0e0c01a8cbb013631e41e58e6103f600540208f09041e33e42a8846b044e0b2415b8cea844f2d345a4850d102107f665d8c4d032a061c16789b280830b7c02041fb841a23dc020c04119f1026e6bf8cef0aee013413e820d00b333e469a804185a61b8c6754039806a0e0c1aa857108d20f0c0b58023007100f60038ccd04c6011c762856b048616442c98cf919de00cc63c82d305ba1fda019c12b1dc2036a003c26704d631e40198c4d0256010c61885ed15ce098c00382bd00b20014020803d03fa2b9465d82e105aa038406d8af719d60f8c00d80230c8233c404d8ac10d1218cc0fd837d08f60e742de81670fd6062c04c8d990ed20eb405a8cde83f7006c04e818305f1026e124839f1dc1016600382bd04ce09ac63c8033189a04ac021857904c6036c02c8cf304923b8415c8dc10e96089c1208cde80b317b4003826700b232ec1708af705aa33ac320826b18f200cc626804304c604ac06d82bd0af208d434481eb0e861d243a68d990ed2205c3e683ad0afa337c2f8823d0b7a0df47704059800e0af41338033189a09ac63c85790bda098c0a282330e861d2c3a68d991b821f3404d8ac1046a01641be822906fa099c0198c4d0af217b42f9863306a633c41cc8ae480b3016411e8cdf0b3204ac02180db01623c7c65240598256010c04f805900d2369466f409b8af2099c1358c79006631340fd8007057a08cc3a58dc1025617b4124809b1eca0ae61338033189a15e40fd85ed06fa0e7c1d0858d19e20f1c1a9409b8086098c050809b06fa0e7c06f858d055f0f0c1a9423383d6089c11a8cdf048233ca09fc6b30d7e39fa003c5ed0af2099c1358c790066313409f80070256010c6188ae704c6038406d823307ce34e435883288467099c1358c7904c600cc626812b01c2010c06d83bb0bda0fb42888328800f2b74095804318622b9c0fd8263000e2bdc07080db07860f8c1f280231a7216343c886e319d60c3415c40078256010c56e82cb007a30c4573826301c2036c1f28d390c8a1acc193867705f60c342c18ceb158208d400387e6827f099c1358c79006631340958043186217b4573826301c2036c011816b02ca14342648d39027e0f8c16885e4827f099c1358c79006631340218263025617b406d80e10a1a39b465283bb0af233c41f684eb08f23b8457b8225049208f45608cdf0d1218cc2cc80611edd00ce133826b18f215e42f681fb04c600cc09f858d04660c841b58cbb00960afc6788f0f07023704157874b01c2036c0f5802307760b340b583ed08ee33e215fc04b025e038406d83c307ca008c0b5816508d213241ab85e51b821d2c77981eb057e33aa190c1fb046617b409f858d0066099c1358c790af2098c15e88130e861d2c6cc8dc11e1e33c4097832106a615c41be8cf30b1e32ec0258e6d194a016c154823f042e337a2c7c2bd0f2233e42c182d719d604ec10c8cdf08eb08fc2e4432184c60b161e180e0855f043c091812f194a33c402d8f151e1d08a62dc85990b2e337c1498cf6827f17b41338229058a04fc0c38adc846f04ec797413f84c617b4573826704d631e411482c5009e00cc618857908ea07ac3a18749102e04fc67c82e1064104fe3b48183027e)) (q (ReplayFast.packedGroup 6 0xd0c13182bd00160b5c2c18ccf027600e43c68f0f19aa04bc07083c306a60df423a8ccb045a00f60f7805d042e1d446c287e3049e0ab201cc02319420a44665822d0431002e1348c75069a098c27a803d069a13d466e82bd196e061c1348c75006a15dc13187930f2e1c8c3828153001600e402380a0807300e44fc85f113ed00e63c988170f1a366415e86a50cce19944f4854305e61c944d5823f1995003e00880070066335c017826918ea00b4131803905aa0b8466e82bd04c609a463a804b01ca328402d800f185a30ac6678641007e038406d80b700a20f9469c82a9044a08fc66582170ea236146a882fb00c31ac4192405180b600d42bb834d0bda33541f6838102263c3c286879702ce1c140c1807a807f012c01a8577021e04bc66a83811e1e1e4c3cb88170e0a01ec03e818305ee198c0b3403980960394650805b001e30b401a8577069a175401c818302d611a4264803d0f1a1e5c6c68705007e143c2f286b309aa011e087812f00f60e0466a403f994202b41578326807b00d42bb8f0f06ae2cc466a402383de02b402d86e0801f00d42bb834303de008c09c80db024604bc6508cd5015a016c0078f0e8073012c01a834303de05a4308816508d20f0c011813906ae036c3cb8123194202b47374033805a00d40088577005e09a413180331902013447b8d210072362416e85510506089411d8ce50dd63404161803d02d218440b28469078604e41ab82190f1900f66808d21058601c41a68ed5164e0e0468b812f01c2036c1f28023007e05aa01cc263009a23dc690803500e20d346618195030e0b3c23580391a020b4c4db8d83090500e62358577007100ce01680350aee00bc13482630b0e362401e8c730e6e061c15e82df05a6321463d846b1dce04ec019403d84c62c0a01cc13b0de600ce2fa8bfa805b0044017826904c600b40198c3d16063152019c263048e011c64088f704f604ac69082dd05a6330c01c8d00805b001c62480070022335c131802f04d231d4124803c802315dc1a68343005e09a42ea800704c600441be838306fe00cc0f78051185630b463a8c4919aa00b402580e101b639b41f2801b004602947708ca1013a089411e80610322166410e875104ae1f1c12c82fb00d20b8409f832680d333742f2864102d60b54667405185ba0b8c028827b187a314c016805981c2036c1f2802302d6059401fc4c90bc900ce008838306fa00bc1348007006632dc6228c730486011c7d9812b013e331c0348689197208bc56f403380220dfc1c1837d069a0d0c0178269000e098c01f803318ea31240168043013602d466782d719ba13d4050868901be027c03480591995037e1348c751892010c1318225047a09042cc857700c235c47b787510be61e3c3c840b584c604ec624804303de036c73680a51dc23284112823d00c2166437887571ae102c66cc82251b2608f204dc007005e09a4019801107060dfc1a682630136098c6158c2d04d231d41bf8383005a3124021813f0651026e63a802d19ba13d405082cf165900ce008837f07060d3401782690bda098c01983bf013611ac04d827b187a00b434482cf16ba0286241850d01c1026e13d8c58806700441c1837d005e09a413182df013631646428243008e00ca04dc46b05a60af401f801106fe0e0c1be8577005e09a404d8c3d18fe31ec12181330dc602841ab81830bea3b9a04dc68908d601340168039189e090c04f80a11ce201a4264805919c100e6235803f0aee098c37182c506ad00b6095812f18a50046058802f0baa07bc131802d00220134141827d04220af416e82d30a9a00e411980df1e5a062c2cc80610136331c01f822f0572087a04dc577068602d465e86410d1216641178e10807300b4058801105060b4c16e82bd04fa026c01c8c58813700b4058801105060b7415e827d0136089c0c5409b816200b4008827d05060af416e82d3013600e4663409b816200b4008827d05060af416e829101be016c01780ad052600d41698577068607bc04d8d051a4a04ec11c862f0b2e3a7204dc02d0162004414182d305ba0af401c4011805e02c4016857704d217b413181fd077e083413d820f190a00440288c3d0a9a31cc04d878d1b3207b41118c7683fb0af416e82df18e602d464240398d1207f46228cbd0c8200e20c5ccb9016a33a206fccb1193e02d634481fc805b00bc134800704c631d406f8ccb005a02d41498cdb03160f1c77a8cd4831715dc1688352816b00d4624812b01c100b600380b1005e09a463a80df199630b4615857707860a4c66d82d106a600b401a803f189232dc09580691bda027c0c584cf01690b462cb862f0baa1e346e087cb0ff618842fb86c105971a9436c42af85f6096206fc00701be3124113c231044d037e06f8007005e09a463a812b04d231d4021859904c608bc15c8d71048339b465040df8b32001c017826918ea15dc131802d006a00fc6248cb70256038406d8e6d0786008c650822f048102c62bb802f04d2001c1318225016200b401a803f047a166406f8c75189232dc09580e101b639b41e18023194209066b887510eb21e3c3e683510b7611a4344816b04530b8466e40df847a1664112857704d2098c12188f7045231646b88689151d02c605885990a8600bc134800704c608f406f823b18ee013447b8ce90072) (ReplayFast.packedGroup 6 0x7ce0bd81ef899a1a1a0f6c1df0bd107363ee82e31ea506c6355836f1b7d06b61a3801906960094284844b0db2062e1f783ed0c12036a0b4c5ad1c4505560d481a71101011e075804681531a442828eb11bba1ab401b80a901aa1c1c7954141803200a40128021114104fe34a861d0d8d04f6174809e8273006401480250042295a095c521035e341a091c5071e95045e0a281a709f208aa089c1bf022e068471940f18a1e1792072c0d3019a2642071c43b0e79037e3958ec081b312cc2d68788816f058441440b58d2a178c29e8efa8163077c76740ad805603fc0d640a5962e2c1c58a82eb16021b5c58c805506322c12050c373083e18747748e1c813f189433d857b0b29026e34a804c806700cc202407f819e10146aa81b880f705ec0ed863e80c3109c030406987d61ebc30e84270b3d0186198805080bb3af477e405b82f603e40e840599ef63f3c4204055865e1cea029c34106560192028c61d040e03ac0e6404f8bde10cc3ad404d842a1b1a025c4c10e7d011e0678c708083108471c403f9dde3ae201ec10f1c9900e60d1854680673554760402d89fa00b2018c64705b500be2e88188805b12cc238401580a60da2007c025005206d4683400b83463742003c4ff1c890016281820a8003098c0028329000a001c0178269006631d40058cd304c6013c6168c2b0baa0394007831f1942043c095812f05f61a746248cd500b6012c66d802d00021aec0278dc48003328417d805b015a06c412c875f1aea1c0410b8ccb008201f400080310306059465b4005800e00bc134803318ea002c669804f0baa098c01c8cd5007a043c09581231892328402d80ad000a0bec19286a5008e00fc66b856d0c660e1400a805101c60f0c2fb87f50ff21c2c3f780f101da16f200accd70ada0e14319801519961afc66e804d0fd61f2c6a382c880a330b46158050807f175401c8cd5021e04ac6248123194202b4027800505f60c940238c2d1856161458d803f01c601463588d38807f013c2c28b1b025631240918ca100b60bec056810f185a30ac1e183dd01b200fc382871301e603c41fc83fb038a336c2ce8054807f1a9417d80ad00b630b461585d5007e336c2ce80510dfe1c3407980f107f2071402ac0551d6632dc0c3803100f1015627886971ac901462ea86a5007e336c37b82fb015a016c6168c2b03de014435886b709e201540188cb705aa333c17e829719a1015666e805b057a015465b82d51d6604f466781c50c8203c4332870f08d21c04793816680ab016c0a2818705ca01e40a086fd036a1c2c0e280f080a314fc2ba8cdd05ae0b846678cb7027600c43f1403f8efe1ff431883fb007d011e352805b009e0d1c6168c2b047208b40168cd71996336c2c285a103ea18c41fd8b1b0d3203cc69c870d0e26038c3e8877f078600fe31185390bed0016056805b0baa00fc66e80470096336c01680050dfa363412c402d845a00b2002c00500f201f40c38041196e332c16a8d51199d001615e8005006232dc16a8f2f199d01363198689070a08e42de404b815a0fec3888258808f02b42ea86ef0ec20962020c37d070a335c2c28474807f02b402d82bd03de0b5c1708ccf196e04ec018803f0ebe096201fc76d0dd21524159403d800e00bc134803318ea002c669804f185a30ac2ea826301c2036c1f380a51a72018415e82fb061a0c1c6678cd104b21d7c3b68f230fce19041148cb68067002c017826904c600f463e804d11ee34545818d110d1200cc687812f007e32fc02082d319fa04ec154822504860be40c38c508083098c02688f71a2a04bc01f8cbf059e30dc61a827b18a206540c389bb0be617c44da89bf07ca1ac473f403f809a23dc16e80588067098c1348c7d1606344402688f71a2a15d4319803305ba0394141827b195208ec6288ce3070a0052019c26304d231f45818d110c66013447b8d150d1215d465f82cf00660a0c10882d30a9a33f4320813b007e31447968ce30b3208bc020403f847200fa019c26304d231f45818d11044a090c11d8c510066338a01ec02f000e00f2020c5b7056236143f6403f8d1219041c285bd0fd61fb43b487e1046e198417d86a5064900f602a82630b2607cc1698d7f044a23dc6c482690ad6091401e8041007230f46408c8518e600fc63d40419a2e33fc68d8155198200fe344803e807b098c6bf823b048a164c2b5805503e60b4c15e822511ee36242ea803d198634846808c5519ca061c018813b0aea010402e87f50dfa1c7c03c82f900fe054c21c842d0caa17da01ec2631afe08ec2c9856b00aa07cc169822511ee3624134803d047a0afc65c8ce919c200fe0c381fa807b18cc2b682250b3200cc62c86890162393a019c0331cf100e609783e301c100ce32587ea805b0a4c66540158b3208c42dc8f171ae100460278db11c3d003e02780e1063e0ca406d83e70d3a34e2005c02d00e200440178269000e098c0198c7519ae003c65b8195030e002c665823f0522328400a8eeb19a9005602d80350aee0e0478781131805002e0058cb7030e09a463a80350aee0d341a1805d045a005466a838116de3c3a00accb7030e30b46158263025e00e4667801519ba13d405082cf136d00562c180e10c8e0f6c1f286770d6604fc278801506160fda01cc22d02760b0401e400b996e09a463a80350aee))))) (q (q (q (ReplayFast.packedGroup 6 0x15842ad86d70c5a011c47c800f038a240447280250042246430e80ed021a215c0758cae808f003c48088e5008e224c44e80ed00c2212a023c1cb001e15842ad862d0a46071448088e50032009401080ed021a059c0d680dd0392217c02381f483930184429416781da3ee40fd85ad124a018442c41418282083447c85610ab618b446c8141044a003c48088e50392187449c853511ca24040078225028223642b0855b0c5a072430e8939113a071400c802903e63ee4492841f0b5a07bc47a820f10fe059c499814b199107be00781c511ca0094010810d0432217a0e4c1c5039224e429a81ef03e624920e4c67f066201847648847049619fc0e286dd0a6a08bc0f781a1039236f424a8af503e621cc42c8f13123507ce7a6821703c507be1be841f0b5a3ee4698414191b224040078523038a079c17982a5116904a6066811a801f24040078128824b0bd4435400f828214840bd800f03de0494478400f8282003c092833b040623c2007c14102f60494290800f0ac2154c48684cd1f1a286c0f942318f66210c0504125824a05020fec17b03f9049611281251fe60d2c2318f5d0462238425088e5082e06bc2918019005200940108a57066e0c6c31f81d90e5222e40ed80e70da6214a118c12512021484343817b025304a44354125824a3fba111c4250da504961a584631eba238434f833b035e240425d88e5082e3be43ec880d024a386474b817b0c26088c09488791f16218a094c2f511b10496472890109763be43e987af082e0d2c2318f5d0a46039c7ab8ecd0c26183424f84ab0e9e23741a38349046204a409283a48463115c10b81e8836f10543d887a70a060ec428a834f0cda223c0db83ce845f146c1a584630a163cf2028c42700a108b60688c96845702546af42298f7e3df2113c145169d089600788d484471a7c19d81af0aca00a418b825b056e0c5210fc4f918bd085e267834706920e8c1d280991ea9085634a8e2a82cb0514326812e81cb143c1a380190052039423e4155818a0592007c901001e236400c8029004a00840aa821514ae006401480250042069c3a984f90fa61f546b7821b037a051410b8dbb10d60ea462d8bed114205bc189421789f2069c3a987d5043606f40a2836f068e072c47684c7025a11f4470850f1dfa241210ac00f1d4e0552103c1db02f6085a0c5c1db02f61e520aac901001e2364472818b10a623c40e58139003215840128553043a0bd40aa88e1042a24120aac4cb00aa146c43586d7040e055210ec4cb068e0d2422583a3074a09247aa42158a0a1a940d383c3019e17bc02e80dd0c16309a106c6d711e107d649c81ad173d062e480800f11ca0d1c10681390ea613e43ea821b0bbe051410a818b098e07d20c5c2150d4a069c27c87530faa086c0df818b12e1085627c87530faa086c2ef814506de23b40d38347098e04b4240864d1af621747608928841b24044728019005200940108a5709e6069c3a9883f0faa086c0df885303170314212873d019e05961a3834b120a238472e88b8825f14146ee87351076151208bc695065e187402640e5841a1792007c8e5068e03940b2800f0a1e045c0c589371246108c25c821510f616ac3ea821b112e13e43a085df025e232210ac4b9068e132444b847d09f205146d985aa831723640b2800f03161d1c17588be831723640728165001e062c17a88768317239408b84bb084614b43ea821b0316051417a866f10c1062e17a850f068e120c33882eb10c9045e2878347124224ec49a84bf083a045c43c852d0faa086c44984f90e82177c463812f828a37da08bc3470992224c08b847c801f0394007891f08a6240460b8fb9068e04bc49089351262249c279834f08521a24696412f81ca003c48f845312023ee446e83470b5a34b4470834f11d9003e07286dd11b203940b289010a2204bc49788e31262003c290891d0b5a0d1c00c834b0052009401086971a0e22340d0875309f21f5410d81bf043e38d2007c92f05f622a41968dad1266147c007412f91ba03940b28901042a0874279818b112614441a3834b0b5a087c1fa812f07d9087e2f68f60831714441a380190696009422c818a843b0394448421981d632ca10ac16501ca085210bc33d1d85085647884ff034e144448088e5083a1cb40628da10bda0a340e541fd83b63b0a0b2c6df01cb3ee446c88e5068e006401480e5039607f410a87dd1ea60b840b242158dae072c4808fb90aca154c33a82f510e63d0c43a887d083e1954108cd330a6a3482107c347003200a43ee8f53041b19c40b241fd8aca154c36b81230cea07f4480405d8d2214541d8805c83fb237436b841f097e16b410681fd11d9083636b890483fb133428d80190052009401086910caa13f469981b10a6a19f40068f8d02f62282072c8d911ca039449d893f1ece0bd442388790496083445588f503f9083649d82f503e621e2072c0e5120107ce28d81f281cb236447280e500aa05560aa88b1065a0bd42d4887f11ea217a072c8d90db2015428d834b0a16118c35884f1034224942d684bf11ca107c44e850b0d4a3ee41a380190696009435c86b71ea624cc1068ac9119a0c7406d80a507ea039422a892b192508361a381df1e9e24ac688420782f61a1a0fecc3f10b507ee68f8cad0c3a03ac42f400f8d2e003a0fac50f08f9) (q (ReplayFast.packedGroup 6 0x6e45cd807100ea1cbc3988b9105162034225820f05b629aa135c14b08d209ac5b8426784ce124c1fdc3190dbd099e2348b7113a2099c6dd42d3867a0fdc769800f05a50fde19e8141021612ac0eb43e78d721b7a1e5c3cb0da9099e10d87d504cd0f9619d81af062905e600e81791d0d0f76315800f0aad0f6e7c1895687a72b0c35440a98d22069c1a087810f061dd410d836f06022fc40544209829e3b420c2c2091d25012e025843903090efe20c85ef1dda1cc21a9c0fb10550c2e0e5802980522ec206ac5af01a900a65be802905e62b62014c02906a60f4c5be830b0c3e2a2a185c8f512e20c2c5da8de300c22e840d18f3f06823d8c309878301ce0efa185c8f50dae25c40d18bb307ba1cc439a87ab101a20ec1ed850506ae17c426d86a91fa21a245cb8a6b0c6e10e4213861306150f76282813b07b70a8458743d386a62df40148b6b07a601545458bb5067a011c00788e900c90f4e0d188f512e22dac19680550b523d8c1a08bb51742039c3c1862b077f086c63083be879f068c19687a887971a5c36f43c7867608a21dfcec1172d0eb60ef874f09421af2183c505060d0ea619c84490c563db42538e6a80c72dac0318bac874707140f1800c87430d9c0e0439f84360e021cec5f30149037e6f880de8497034c12543858bde10cc0aa4381834e0a3a1bfc5050cae06c21b6cf290461006607c801886d706e41b4cd3b023d0d5e2828bef06ab2b0c6084353975a0c9c51543519da603fc0eb434b819a1ea2193c063064d03760d384f901b90d260d38c10868735a476d406380c62df2193c32716d507fe0bd81ff10dd0c9e2918b7d0dbe0c647f58bb0864310ec372430d876e18ac71f8db886172e2c2e18ba0860f304426f8bee8607399c67d842312e2111c5314029939600a45be42fd89b2135c71d42f9866604fa172c0c109e1016628b86950a0608541d88058832f13340ee817b032d0b8e2848af885bf11846b085c085b70d347d2416b8a2a3f0a013c017004e05aa16cc14f18d6355c0e1419183223a347a342d381fe060205dc42b069e0f42021c04301763b8a168c10b001d00fe2878d63007e03c2167c50f09050b261998006858b37c439542c1819a39d215fc6290d0a36e215cc16103290ade41c873303710ac60d38778855f18242888ca6855b15d46bb429f886617bc124429389f230441a086d303420a4a14bc68f0ba61ab2149c0e71b8d0a4634f8314851b3dac548426b977228c45d8826989f236cc6a04267977235045d8426584ca099c6938269190d099e1358267191909966488d2904ca34aa141ca0f05e628c213ec2571ada09ee17889d084b33d4c4198fdc84af2b446b68ade84ab14441f940018002320c67a826519b1093e2858f78849713e474f81b88493137426f862707a5091e0d383c8848b19cc2fd4243886a38da120c1a70a0a3fe46bd423f8a0a3b042f780cf06cd08f634b869f0645074e262853a81d305ec0ee81d281af1e0c1a040d58bde365477e40a7814e1c2406a80d701d2051c378423b8732383a11cc58916a508de108802a845f04cc29b422585e629d210ec65515b508662188e008423021c037420f896e19ea106c4c51e49082e1408a2e840712dc312400d8d4a00320fdcf51001d03be07d8e408183030407741f79b86003a0fac3430fc906ee25a81ba83e714742e241ef88660c0a0e4c4fb1c0906b625c85aa82cf0cc479841558a06055426e84db18323b020aac503019e0f4c71887ab09be20dc3564153828a094209dc1a3182102ee0218e6c804b1434574401383ee3b4c0098261004204140c0401383ee004c01280bb030103de3a784ab0c19018e27c81a700c62a2c06ec32d0a9d018e014813b12e2069c27c8063176a1a5419780f7037e03340a98ba1084a14ac3e9877507d60c0406e85d90d8d054e27c8063176a1a5419780f702160cbc34a8029027625c40d384f90a2606fc76080cd172e35345c584b9086e374c14f87d3091e1dd41f586fb01ba175c3634063805204ec4b889cb00c6011c5d041418c56104209dc9cb034e13e447388eb02762a2c0a087d30faa35bc10d83131c86177c0df817502ee029c01b86ed0e46054c1758bb082831d4c5d8413b8276081c5da413b89f2381c5d840a99dfa02a209cc33d0c56042c20886cd1d2d018e212873d161e018c4e582f105422b62031c42509f214ac3ef8771034e1f5410d81bf00c603ac545833d018a3b045cb85df028a1f64406873d161e0fe4291810f11d223b40bd80a309ce13b427781cb024a17b430386010cd218e2092c3f507e611641cc8d5e80c713e40d384250a561f5410d81bf018a3b045cb85df028a1f4c6b7810f1c862a2c01489cb02f6018c0e540dd834e1a5419785df037e0bfc18080370276031c16082550e42054a031c4250a561f7c38e87d70f3a148c1fc8401095e133c5d88b8b08b216b414683731bca0e1a023c62b02f60cf4085841103b2129c6fd402985ea2ec200cc1df089e3dda007c00f00323fba007c8d91202049447888e51202003c00c813911ea214c48285050416238448280630aca154c0918675084e08747dc88ed11ba19542d682108033072c023800f038a050448080ed0042009408688e510a603ac2138cab08ae0f0c21380eb0d4a00640148025004223c452b84f90c2e055420440478282) (ReplayFast.packedGroup 6 0x91c04f819f05d2278204fc04f0d4a027c4de420380fa080a102c04f048e29fc0cf8a9a8407013c19141b78872047a03ec08500fa013c69f405f844e0452027c04f036e0814123404f8406013c548805f010a07742668007048e13fc1558b71178a069c34a850b009a14dc0e587a90c3a033c5d384411735013e1018007048e2dc402781ca85570cbc5b84203810a01f402fc9d1057a06dc02f86a5013f12dc12384ff16e223fc47d809e80bf27440db805e813f069c34a832f1b76151c395872f0eea0fac145830105fe1b1436385d90c821a0404f405f896e001c123851709fe116c5b88bc511fe23ec10181a7065e36ec23782bb009e19441a5872b0e6a0fac41d8dfd00be366a0dbc319055d00b630e8f3e804f05ec0f084cd0556009c0cc4007800e00b40db8976840b166c5b841b7810a3c4c1238331034613fc5cd87a901a60a8c58a407f8126391a016c00700fe25dc016808503c23c4c2668247040a2a6c5588ab915761a542858d870a6e2abc2098449036e2aca102c085048e100c0fe832b03962dc411a8ba6805b00b4165407f810a001c03ec61f1521001e03e82470662001c4e8407d92ee091c15682af0d4a081411489a3115a22bc54d80c300fa1a5403f4205810a100c4e8824703962dc45d3832f1b76081409f42af805a1b62156c08501622a42155c4cd02f603e472981d0852f145472f4287875e0fb213cc3610a6d09ae5b8819f8d2a0cbc0a784ff0bbe1cac3ba819f07d61b1424482c31e0509361988a9084530cbc1988a9a8187068c0d38a9a810b091c27f8bb9096208a404280c284532ee412384b109fe2dc419787da810b02145dc824712ee0cdc11480e702162e9c21287ad0c3a072a042c0851772091c25884ff01872a4419887da810b2ee41238d410faa086c3e987750a2e13fc22d827904d62dc40d38695065e177c757830105fe1bec48088fd13a20514062824d05560ebc0ed81951bce03e4061808484f301ec133c2a504f9091e0168bc68407080c3e2828b0e6a20d46dd8dd516e5088e11189c880ff01fc15d41f3953a0d040f987828417068c198813c83e7086c1054129884e04a2081c69d0a220de46da802b020607ca094c1290c3a399438a42358c3a026a105cb75034e360459b41b78c3a06da03fc5470e561cbc3ba83eb05160c0403f82fe83eb0cc43b241f186362c6202fc29700bd031e0ee8964809f013c346851709fe116c0d3832f013617e43d483410c2a186430e86510cb6031c3c087750df607c41a283b4815b021c05641a58662053c3b2413d8696029208ec4a3073500e627f811c804717c4066803917de0d5c09e8717101220dc0a7876704de29ac11a802282e710e421389c51d5a272209ec0cd056e2fba08ec54709c6080a011c0cd0c7a04a4011811e8223042c1ba407f8bb6190425b84ff0d8a1a0409e405f8d020f141564035835e0cdc394402d80be1b5c0168111064500b602f86d704ce044401a81a31b021cd441d811d006a099c0d18d810e5e0a2c3958d6f029e01fc0888ec712ee2f14401802d09162e443508e93174d00d601a805f04da2a4203fc267006a017c36b8f1304da044403f81a31b021cd441d811d978a3b1c0e58f95173501fe2348111006a017c0f086d70cf23c4c32e8abb15722ac42f7820b1a45017e1338bb900be3aac548405f84ce053c01a817b02e613fc1238287177212c46a0827900fe1f4c3ea87df0cbe1ebc10d85bf0ee21c746c085df037236740d084dd034a0314066834d01460c1c5eb890f163a18241578bdd07e20df421d843f03ea04745ec805f07fd0c1e0bd80a3019a011c18d8b21163e22ec21d811d1e220ffc02f81f4850f091c55a826782222cca123c207006905ce0888ec716660a1c5dc411182221b5c1338bc503962dc434881a7022200d427f845b02e60a34548830712ee091c2d48f6306822e6c5d380e70f021054315844108190c1e08780a885b70cf4023800f00c9099e18b826684f7181c78e426d83ba3732133c111006a13fc58a8bc5039608460b98a91034608441468b71069602a2108c1731522068c108897718220d5c01c873109b61c5c3d58fd11736099c21c842717221a845d34267819a046c30b80e7061a2e9a108c5f102e62a440d18f1307522e6c5d380d3051e10641b34173920223f419e8064804713fc26f81a50d5a20e441b87330ece06e4136826f029a008c3a185728223044427f8bb909620fec14687da822305cc088831d178905ce01a8047040e05ec1fd8172831308443ff417392ee13fc5dc84b10a521f543ef821b0ee205cc1a48b1482e72f6458e8425052504860ae812082ab109c30b407d829613fc6dd81bd03462a6a01ac493006a274201cc21b06de0c1a01ac2db006a0a340038a90806b0b6c1338a910346146447d88ff03963ad40a584b709fe116c36b8bc5037a00e4395872f0e6a194432d8d6f0c920a2c41d8e090312083c14b817304f609f40388035069a05545cd834f172211145d380eb077e01f430d854b0df905560a581a309fe06f43958d6f1c12039c36b82a1061a0a940aa42db85b6072c5b88dbb0e6a20ec13384ff04fa0a8458a8bf10dae2f1220ac3af076e1bec28a8ba685b70b6c1334411888237ba16dc6d7035e02c409c831702ab052c27f8bc5039625dc5d38b15084e03342f8815506d6))) (q (q (ReplayFast.packedGroup 6 0x16b421c8e2e806f04bc12080371ade14144ab884d10a20f6c18984071c8609ac0ba8177015e0d0a108c00701ae067e1758a7a82ff16b425f838a82a7005c282800903c2141c0a98c5d02c21f741a68967013e05fc0968b6682ff19340038b650b5a10e470b880b14d60bcc0afcb0505422b3a0a9c323002f1414004812302a6027c0bf815f002e237c01a415f82c204b426282470a0e317433586730d3e07740f0851b08c2001c15f860305e6080c0af8563033e236c18b80cd0be208e42d684d51935057e15f869f07ba15a412e900102be18045698ad7157e10e430b4203913e057c112417f8a0a001c0a9809f02fe0bac594417f8d3e00240918507098a146c230824702fe04b41ac847b089605640c783a51f7a0ddc1878d3682ff1314004824702a6001c34f81dd0246118417582f3188e22f453d8ac5087209741508b2b0c2e2c020a9c00903c2048c0bf8153002e213c01ac3390a0e34640b087dd18ba19ac33981430d3e13140e683dd073202247d58db50069005e0b087dd0a0e31743358673098a37d41068017039b0814255819a82ff13140048247000e0784091850708c2054c62e8161025619ac179884f12b6057e15f82050ad212ac25383b903361edc0438db482a7054c004415b85d625820a9c1e10273030c4b04009839600b44e98009005a04e400389c1034e1a441ab89ad054235b209cc13903be00b44a041398182002401689c101ae267a077c1530bbd002600486d881cb358c0e6400984ce078c0588008818f0bd44cf40c385d6001a060c02d13a5026e7f48006805b0bd4003c02d000d01361eb87dc806b141c230851b09e203040a08314805b04e401a80e5005a2e6c5e38b710a06033c15581a70f5100d601a809b098a039407780c3178e2dc40e582ab0d2a01342cd861d1522031c5d340c3805a026c07280ef006a043c5e38b7103960aac34a80c3009a184c30e8f59174d0396016809b02722f1c0728b9b0a06033c0ad80350c3e0c6469f415b952209340d187a881cb00d404d84c502721a74016846101ca091c30f8bc711fa24040e58a9104ba01845d340e5813600d426280e502721a74352802d021e141c230851b11fa27445e381cb02b606bc7ae831b066e2be41dd80a509aa2e9c0668129084e039c7be8e191bfe0c6477782291665056e5488eb5049a395209cc09b01df1b5c01a409b978a00b404d850501dd002630f81af0a0e118428d869f0272002427880c107ca050616a82d71fb904ae339836281630cdc0d785070d3e04ac0fc80b08137026c01a84c511fa2f140a0815b03ba091c16986d882b72dc40e589d1005a1a440d3835702fd050601a809b11fa240436c80b1866e187c0d78507098a118428d869f001213c401283bb1bfe39440ad824a8137026c0588a9081df080c5cd40b1978a20f45e38505006a072c10880d7162a2dc418b81411665026e01a802d021e078c1008413098a2a445e289d10346057c5b881cb047e0ba45cd8b33062e259458a8617174d00b64bb8291006a00b436b85070b9a03bc0f680b103962e6c5d38b91178e026c5b84291805a0a444bb828d840e1b6205ec1af0179092e15a8de680133b94004402d806a092c1468a9112ee094c36b8bc7039600b45d3428d84960a8c01a8d3f18261b5c0a28a9113a22e6c2e78bc684970a8c1258977006a141c6c381e1098a0a340b08f3b0329092e1518bc503962a440d1803513a22e6c2f7824b02fd0a8e01a82911e2625da148c26712ed002619c800905210a361518328804b058c01242358a0e118428d83591a32112c6f58d391d7508a629a8c890d6e3262061c035098a030c0f1896504520cb42cd828d132508a655e8ab9156608a411a428f88be304a146c5a918410a1e0a28c128497141406983d5051d035e19680d682bf2eec39c85a48207141410d836f08be0942003c007176100d636e81cb020600d4061828d177213e42a78a90806b040c003830b006a1b7c3a3820717722ccc5b8897701c62c540a0c2e70281040e0e5800706161b7c15680350a1e13241438bb902b2057c0a2831b11fa0abc3158901162a040c1258b9a855f13e45488ba71bae108c74f42ad86761a7c0d781f9006a05ec70c800706161324088800f027e1b7c28782878d6e17ea0c3c32d0b4500d64e88bb9030e00d47b586e6806b00d4548418793a20fec69e417f962a0bc40a0c2a115bd00d669f86dd17721b7c003830b006a2dc4338833d09f2072c4e884bd07d21f543eb821b0f3a177c0bf8145028231941678ba717220d342118373030e0e220bfc49f095602143944035806a05fc25086df0a1e0fec35b8edc84d71414158425d9cfa36d4171425383c23f12125c42f049505e60bc802a848f057c01242279b6a00ac12e8290840b0f746dc40d79776035a101c09f0395000e21c8002834b086c1b782531d81067e18b88b682cb033c3ae8404827f05640af80fe813f033c14f83c881370cbc742813e810b139c0d08d0c80b7076c02d407d825a059423d404f869a0a1a003c24700fa0694003804f048e01f45af806116b2091c03e83310346013c003808509fe168c1a087a91ec6125c3c080cf01ce0fac4128b5480fb091c042807d040a080c285809f099a077429b826b009e001c123808509fe2ce45af81a7065e026c3d4861d019e2d642208b54813f) (ReplayFast.packedGroup 6 0x2d9a04dc61f004d01be20f8060804f001c17a8027041d01862d680a0804f026c011c3190031005600c802300c21b5c54a80190dae142c6c38b95001200642858d871e260054003830b0dae2e7c03781fb099a1a942d6834f004e01fc2e586b9063a0e7469740159c1e00540cb406f83c21b5c0fd850b099a14dc22484131b0e24f460d8c1f00fe0d841b98aff032e16cc57e40658dae0062011c0190dae008a029c0190d4a0c7409e402392f6002400c8023061613fc03786a516ea069c029813d0656241c7b48e6305a20192029c053063a0062029c1a7000e0064004830b09fe12d4266850b0186232c4668a8100a607743c187850a6e086c3ce84131d82177c5ab8145089625940cb8b6116a215745ad406f80321b5c030861f1529018600c86d7004700b44ea401993e6001c030806f00c20064011828d152502a625a85ad1c2a05fa037c8f50045018600c80c08047006401189788033008c03080070032036403788f509fe3e0c4b380a9039503660038061096a008c32a801900de23d44bd81a304e6051427f81cb05e6256c150895d0be21aa441c8835106e1ccc3e187cf101a06fc2368f05069a050c4b585ad01b230cc31b4143899a02642258e490749041620f8fd680df001c00c83a3000e00b417982a51351006603080230db200640828f1303c2081c0374105800e030c4ab833d03ba011c7318ed3001e0414179884f12c207fc4ad40198db201840168007004625044cf8655067a077c07c80191eee072c22889c50f92271a037c0070caa2a240e58f9510721f0c41382f3028a392c53a402382e6008c03084ff00de050c1254213854204f20a1c1a316e63fdc1e78f63019e039c0758b9d077a2ea2037c1730046092c12680c10396030c59a8903120a13340a182a1162e05545d4862b1b72129c2558213024201ba126c58b000d092e5e48173804601840b986d8840710e47064173840605cc003865502a62b3c0e581cd048f0a845824203800e195427f81cb013e0bcc0e68203047f2c2c1508ad48407001c32a81cb039a12d40d18273028a043c1d1800d09fe08fc28481cb099a195425a85350542080c58486a117da0264586816f09520e940758e1a840716b421c8203075e0edc58680eb06e60d7437c881f0c26036433e8db8847f001c32a81cb039a0bcc0618ac5062e2afa0e6c5f107a600d20b9c9f5000d008e36c80231526030448182da80471b6403081cd004605cc00381cb15060bcc0d3869114ea0d5c0f5c2a114f1073603086d9004605cc17d80070caa13fc25a80c303960bcc53a82a114f217c406686a9039a20e441b83350e661f0c3b3877b037211b41378d7d029a15fc0f542038caa16b421c83c1069a0fb42f68fda82e707740bd826d099a05cc46882da82e7001c34d8dd8804700b44cf8203005a13fc0e5809f138e00b40e589c110d205cc3488023047326b4108c2a104f9080e01684ff0406072c04f89c6840700b4003865509fe030c4d781cb10d20c5c0b989ad0be2008c35484df06a907363d488310681018618580098406030c0308009039a1d1c0978b2282b707f44b340f1898a0d1c0fb86b501e1028630e863b100e1ebc1f580a080c3001c00481cd0e8e084447a815b0422001c0e5820305e6030c0e680090e8e1a940308b2b158a08e459485030542082a11cc747117e22f434e846101620972101c009039a1d1c06182028423001c00481cd0e8e067c30f81cd800e0bd40e64205811623ca0e6c205039a083e09789c0840b002418c809a84071b5c59b41cd80121b5c4ea41b382b625a203fc1db00fd061e351900082a70bcc003412f80aa001a091c41b074d042634f83e481af13fc10740b18992091a057c753000d020603f8848807b0f0c01e407d8a020f5201ac505027500260048007006a01f407680af033e0204112407d80fa00d6057828d015e05ec01a8009000e02dc0ad40af806a001c17a827d054a250203ec009006a2adc0034035806a001c057800900fa0bac5b98b35034e035c05b8a9302de061a01ac00705d61b64057807d039600d459a40af800e3f2403ec0090402104c2838007001a01f405780b118ba058432687dd069a035c0848f7f044904260038a831af620d40e58dab150d035e0bd80b6816301f419140af8012001c057809b021e002410085070db2035c1fb845506be0b4c058800681af1314003802505a602c617a886680fb0024003800d0a0a080428384c500fa187c0588c5d02c219cc33587dd0db2072c04f80d707ae229c0e640d780fa001c09180b10c3e002400681610a0e3174339866b0db213142308247040502c6058807c80df00ac043810900dd02c600480070c3e00340cf407d800e002436c807d015f0034063407d8a0e146c23080b1017900de09682e108f5005e0d983bb08c900260e586d9000e00240ee81e10246141c2628017006e31740b086730cd625e401a8a930346240c7fb82f30b4616a47b18ae102de2ea4073819b0aae2fb4630820c806b05840038123120600d4481869f02c21f741a6850718ba19ac339864d024613145c985ad0872385c405863b0c7a184c2f68205039a1dcc800820c806b04b401a40379fe2001a00bc007001207740f081830a0e13142348505002e054c7108bbb10421e6c10882bd18ba05843268037013e035c544807d150e)) (q (ReplayFast.packedGroup 6 0x1e0038015165d00660138a83002b006418c801480b7193432a8c5d0615008e0138225000d005600480af0faa086c27c80150346008c06182a1160230441528960802b001c013819e8013005400482a5018d00260048972802b016c02f809b00da00247e0801500121d1c03184ff03460d2c060406d81360c6402d405f8012009c546405b800e0024013810f03ce16045464027802a001c013805b09f2381c02f806d00f201dc4b388d511a201fa036c05f000e13e4703807700da091a03cc00700be13e47038ffa80ef054c003805f09f2381c567405f80be0c6403b807b027101de03b831900bd01de1ba80e7022202bc3ef871d0ee21f5410d800702f601dc066829305d606e408a8425086e05140388d5f169501de02f831b000e0bac580405f801201da02dc027002a0024003805b054a121202dc0a1001225cc0978b6d02220dd45d180e70252072a013c015004e01e402d805f067a011c10380af0fb220343eb879d0faa086c00384f9097605ec004808b0146006418c81cb02b625bc75785df0846031478281450a222fb4053896a8147017c103800705e6256a045c0a900bf0cf402380af0fbe1c743b887d5043613e40bd82931822109421b81a103b2039c02f84cf1711016e05787d50436001c17984f901162b8c4bd81db00b6318c725408b815e1f7c38e87710faa086c27c817b052630441a08425086e068419581d901ce042c02f84cf182901e600a800900f2081c4b98015004e01e404d80cd008e0cf40bd8009000e00643a38697061613fc05180c717462db40e58349084e1cc438d880d0236039c045815d02422fb424f8b8d01b21b52045c17b067a076427684e703ae35140238ba311de003c47980c90116073c5c680d98c2605a2064c047001e0cf40bd8188818f0024242800681470c6400c407f80b606ac07c81db02f603d403f8605093a08da013c0150142031c0648207004e028c4ae831d0153081c09c40a38396011c10380af0fb220343ef871d0ee21f5c3ce87d504361f4c3d7800709f212ec0bd800904420bcc175815f034e177c7578033028a0314051831d18ce2c346a98bed0a222c24053c3730b5a04146ef838681470314110817b16022cac59485110c1204941d784ed01463c4420084cf188d009e064833d008e081c06380af0faa086c3e987af09f205ec0048007014e259c4bc896f034e20fc01386911b96018c4b6864d09920a5c042848d03b2039c6f940a7818e032406c833d008e029c0d38153006602a458b82a115c102a6013823e814f02bc3ef871d0fae1e743ea836f0b7e086c3e987af000e13e425d817b038a00245b488cf11a62dcc2128153159e02a40318655104e3aa40d28145029a137c26d8bed037e2d9478880a70fb61df419a40a982f605843658bed00e22d940898373019e02a45b340d9840e02bc3ea836f000e03644b0896709ee25e206cc0c3000e12ec59a8b23004e086459440c99632054c1508ae2818f031c00c831b01920c2c18c80af0faa16fc0038c6b1601032619b81af0d3e07e435b80c8818f07c406340c98222003c1ba84c90a1e04fc2fd40c796320c5c03d80c9120e031c4bd40c997922cdc1048bb4818f0dd40738111001e02bc3ea836f0fa61ebc003817b0a421184264813f018e190c2568bab17922cdc1b88425134a0ffa063c5ff09022e7c1a681648183002418e8b10814300240508b1081531324365850d00e2134423e40a1800e002415084848137001c0048ffc80f300245de406d815e1f7c3b887d50436001c17984f902f603341498349037210dc0a28acf17da2d9202fc0cd00be06e2032c0e10a1a1352013c0af0faa086c27c85df028a001c1b780090076372c031864d0f79008e003815305d62b1200ac267004e001c00a80af04721f5410d84f90046250409d80c6804700540118239000e072c61280e31281008e00481e913aa002401183c6804f005405787d5043613e40138211128226b460881a3133d009e003801509f2381c4e08941001207a400a82111efa039c08582231359008e14c80f68033002436f4015939a002601680070396002400a8019004623d418584ff03461a94013833100da0194052812f1e7e3d8c3d486130c3a039c06989dd18c2276a036c007002a008c076853505f6072c0038015004e0bcc198867f004603b40048019061613fc08781a30d4a030c2918065014a0d0479f81f51ec6168c3d487810f0a18740a68147092a05dc06480d307d61f3c3ce80f30bc61c3c38986930eda1c043dc82b300f202a421e813100d9019600a800705e6008c47a82a11351009e00c86d7000e005401188f513a9008e00a81a30012009c198806512e213fc01181cb014204bc7b18f3f0f52039c309861d12be31844bf40238046026a050c00705e60194150895a813704e4032c0270396019400c86a5002a001c004802909fe04bc19881a305e6084c5674065804e072c0048019002a00a427f86a50636082a029c4ff0a062e5a013c0190dae25ec00c86d7002a072c004802909fe009c0d181c519da014c0f9402780320c640618065166d005604d8015004e04bc541409b80320c640038015033e009e0e5809b00120064013830b0a16077426685370826001c09780a105e6391c567809916c902860ee817b099a01840cc8e47028a01c414d8b6912ca) (ReplayFast.packedGroup 6 0x265a0cfca49043a291a0cbc0071461064e2668e468313001c5194173800e26741d1899482d70cc47c94169861629320b2c4fd1d51056e0ad840e82bf195401c415b881a1274272853682ab10bc4c14153980e001c537401b80363a920a6c951000e26220a3c007133104fe2738e56827b064c0c684ac82772f6c551413994463dd4510412f82c20832094ca6f0c3a2992092ca61069e2972091c7b5146e0ccc5294121954217bc555411b973e046c54c832f1541046e1988333179904460888f5282271f74088c3e10401042e00380d71705037e0038b63034e037a078cbd301da2a5a072c0070a0614145fb40df800e2d8c06388410436070c5bc40d7800e2a147d08b62819330340768aaa8137145c0038b630d2a031c0d3809b1081031e34a8b83039638ac5bd409b829613fc10d8d49013501fe00389e50a0601fa061c1e1012a11443cf407f800e27944f689eb13ae034c2f9867f0d2a1b0c4f3840313423e9c03cc39f108101be284851704aa10441d789e70f46211c715406597a62f445e58061179d018e76c83f107da13a4712405f89fe209c3e2828b0e6a20d40e084df1d51014e34a816b10820be2027c45b01ae013c270402d8a0a17bc067802c807b385c41a402793d219544f64023899a05ec6e44019800e25640678aa0800b01e403f8004802b0514031400580be005401180270db2142c0d18007003200f4029830b00ca1334002810f1b0e23d40f080c901862f9c5fa8537029e17cc21581c908920ec45fe40058346001c782806f01922d0c59e85f3000a3b042198b3f0e621c6c3d5880d1e1602ec0f780711fa62cea037cf050346001c0a781c10e561cbc398828b0e361eac4068c6b180e262c5fa85f30176048c0f784331e162f9c1ef8bfc80cb001c4f689b105b2279201ec50b000e00f4087806504a6361c47a80c317ea2f9c5fe85f30a06034c21583b10f4a208a032c26301ca131428581a30a36001c4d889eb13ca17cc28180d3037e1cac6f889d70d3a0b7c262850b0d6e1ae476f8c9d19160b1c647403d8346001c782803d00ca03245a18b3d0be600147608433167e1cc438d87ab101a3c2c1e881ef00e2169c1c18fca80cb0194782826301c2039418f86b70d7231d46428001058e0c2463d40659e0a098c07080e5000e01944c18111131101961318f0501c203940e58007045210cc5bc403d84c6071400389eb03c6250c4f285f30d7200f200cc019000e031c59240198032071436c84c500ca01ba054c43916ed019613184c50a36001c18f869d00ca03dc06f80f701e2262c42a8989130a02a44c084bf0b5a107c11883730f3a0e1c35b8f0681ef142c35c841081bf001c0e5815516f501be00389ed13d6078c03740199e26006201fc03f0be217cc5fb403f981217d45f94027802a008c0038019099a009c01f850b01ee14dc185841301be042c53e8aa9154e2a840a784b50cb2034c16c85f30935042e011810b0031037e01f850b099a009c07b85370826001c6f0896501be042e131861f063d03de00381dd03c229f4554895905822a9201fc2630651009e2668007007e080420986d9004e094c46280f6804f1b6413180e5000e042c070802714fa256455080cd154e04462f986b70d7232741668c8a804f009c36c410b899a00fc36c82010826001c6f0896501ef037c013c61f004d03ce4c58985130201b44c440df95522a8c54f806d154d00fe131800703ba07844ac80cd0652133401f81dd000e29f400381dd154e07844ac88a3114a133428d86b100ca08a421c8433153e02a4550406f9bc2259403789e281bb11841e182e30a8201be03789e681b317cc01e408b800e0334069898f1e262fe2031c2490385008e031805f00461b64352808b014903265a288f512c5022e003808b1649030e60388f51311022e00a80c30116031e18581a3000e3b2c5c140c3800e028a045c1a3000e0c6c0b381cb00a20304061808b16f2037c5b1408b800e18245bb8b7b0896022a061c4bf0b5a11745b140c1800e2e0a057c00716ed02a611a81590259029e04f8bcc8147270c5c188f512d10286284828104fe104204dc4ff08b616fc37a80d7075e3a0a045c3b709d501fe0c182ef1a7d01e60038b2480ef027c5bc40238046018e0038b25000e0bbc5c140238db2017c00c80230d4a0294003831b004e0c2c5c181dd0d4a029418d80150396001c592867f09fe001c0a78c6b0cb21eec0dd8b6307d616b410a8076804f001c5c181dd0a16001c00a81cb00c6009c03bcb7b00b3093c5bb402787f2003c30e867f03ba05ec73d84cd0a6e104c003802706a20cac3648841043601645e580771b0e25f202cc007034e2ddc6f0805916f101de0ee817b000e2f2c6f08f87179a051409f8503019e389c0e8406383ba05ec73d84cd000e2c9433f851b0d0e009c1a8832b00ee069c34a8e131082210c3bb87cf00c60bfa03bc00716c501b633f861d00da0dcc17e406d8cfe145c2d6823106e61262031c4bf0b5a0b0c345405f800e2dfa016c433053e0e82013c00711ad008e0038a848033001c4e14015800e2e1a004c5ef13c9001e0168015054a002400c8007054a0056004801501ba008c00480af0faa086c27c8015004e255c1a481ea8047002400a801981ba008a00ac015001202bc3ea821b09f2017c00c81a3160a30444b3405f8542)))) (q (q (ReplayFast.packedGroup 6 0x30c583807f01da195454f8aa10f92086203fcf1315522fd40d180d302e501be0ca814501920c8c07882b9061637645c140518006003429186d9000a1a9435b86b90d621aec18c831d014a014429a81e1134227b44f589f113ae068c03f86951b5e37c4248872b009e031409f806f01ba054a027c04f037d014628d8013099a3c4c5778195033a3ccc16e815d094a05f42e0833f017d004e4d080ed13d9000e0fd8051001a148c00180050dae0c8c009826d1035004e1368d3e80070034001820912d2000c006801300b31b5c5c2401380a2070c00686d90d721ac435d80130a6a14cc025404f837213fc0ff404b863a2c1c066851b170e012c1858c1309aa05140dc872b07d62d8c0e580c7039e03dc5bc404b8a2e2c1c06684ff1386052c5b181cb0372069c34a804f01c2073c5bc401397060c7458381c300020c2c0258b8680030c7428d84c51826135416e816300260002025c0cd1386052c5b181cb0372069c395872f0a8e0fac3ce86490d12031c0258058800700340018968804b3cd41854003801a014435286d9004a14d40e181cb0a0a027c5c180df13862de401b800281bf037c1854025839614140e1809f02860c2c2628b7911ae00920a1cb8301bf057c4e14051801a288c0288523000a1b5c194800d17062c9417682a115a101d6395873515e239ca028c1fb001a014403a80df131a256436b831902e23f344c540df80ea00341048075001a037c18e8b8481bf014403a80df001a0c9436b80d7170d037e0068c0d15521b5c18c831d181e2f4c58382c91be20334185872b051d01d6028800d0d4a07cc36c89690306078c0af830b00ea037c54240758a0e1314352851b062e1a7c58384d5022603346418c3d0be200fc03a822c81bf072c1c28b6302e2068c2628e211ade3a4c5bc896516f5014600680510a66078c0f980df028626344ac84430dae0c640d184ff131e25f41128df1028a20b20a1c0df03e601440f1800d02862aac36b8319063a1d1c5568a97160e0c2c34a81a7019a13fc0df872b07d6059c2f1414381be07cc02881e30a6214cc29a800d034608240e38c0917a21b5c18e874718162c1c1858df10285082618c8b84838f00345b181a3001a146c5c286b90dae0c743a38b070616033427f84b5037e089439582231be203840e78bf882a713fc1854143819a13fc56640df83e6014429885330a6a00344b481cb03c6016c1048a850a0a027c5bc8b630d22037c1858c5d02c200dc128864d0fba2ddc41a834d087236aa06fc6910346141422d8dd91d520514417819b1c9235bc734816f038e3a4c1d780e708162dea028c00d0a36037c0a186b90d621aec36b8319063a2c1c0a989eb13e2250c4eb8051044213fc281830b13ca131426a80f682a72c1c28d84cd15de06540ce815d05ba12940be833f1e66389405fc0bf04c9050e0068b8513860ae40ca830b028a209c3e2828b0e6a20d4636816481bf003406f86d71316050c60740df801a3034006850513da054c554898b070a037c5fa4051846a0142004c00913dd01464d0805113cd06ee4c781bb12b1059e0b38a84846b275c19989a08463133429b84131b0e1124523806d149506161778a7c80732d041858039060a26c206fc1a3099a06540ce8965028a05bc0c28bfc81372e1c0a5809b01bd08b66f08be484530c645b14225833605bc6028c43170d088e27f814500c606f41a6872f05163672110c943134208761628348817f35e405f82608433070c47a8aa684273d2440042118aaa0b4a107c3ad1509082e5e688191795082618b8209160d009601282d28413073454241138c1e044c170811083ff0a1c1854143863a2c1c066831917a6069c0a189ed1be21d1c395830b09fe06fa001c00316ed07ee0068a2283e700345c1417383c206540b981451ab105ce0f084cd17ea06540a2816102ba0c2c0618e3d17cd050e55481c313d901de4f2809f12850156282807712d100360068007054a0a0a006c1d9001a015435286d9000e07cc0fd81cb032e05cc4a384cd062e14240038a190be2082417986a9141e20e441a883710761e843e187cf101a1dc41a0832b03fe133427e84b5104e11b40a2834d0336050c2558a251cd610e431a42098c9a195462e8a2a82e71a9417a817283f707cc00680550d4a1b6400381cb02a3251c0fd86a5000e0bd40b984cd1442001c0a887830f0a0dbc3e7879d007607fe0fc8a2b087216b40b08e2e83f7001c4a98a43141206a41968f630b52039c1de8a6483f3289401b8a2a801b00340ec41f59dca096c084400d80aa1a9400381cb03e607c418b860f01c2065c513894713f628640068535039d07c600381f114420546003815113f507ce0e181c883e3001c510878306de001c77e8a2682e7001c0b9899a81ab10cc06a40138512004a086c3bb0219079e18882e480ab0724266805503ba391a02ac1890dae001c0ec831903ce2824506805513f9079e0e4800703ce07840768a3083cf062418c80070dae048c18e80a5146a001c0f3816b03d7166c521416b800e166c79f83411292184c30e87810f0628f41f5816b0f4e178c07384d309b631847e88a3a83cf001c2cd8a4083b3001c7e38a30839307240cb41cf886617cc11641c985ea06820e1c1dd0325013e39787350516013a0ddc33312f906ae0038a2a834b001c51a41a1800e) (q (ReplayFast.packedGroup 6 0x10c51e806d1471010e0ee8de1099a25940fb8537082605ec02180071ece0bcc4208843004616fc3ce8145008a055c03283f5069a016c52a806114c501960ee817b09da03a414a81d080b712d403884730d120e3c05640598dae1aec35c86b7000e000c02d80e100ca016429a81cf173e280c08d816a80b3019429b841304760162032c00712aa25242cd894480b3001c02c8a0d140627f433f80d10be60cbc64e8f990d1207ba02cc007024601640b5824f173e29b409280d10be6325202dc6d70d761ac435c80070006016c29a801100ca048c02c816b12a901960038a0d13fa045c50240119c52146c1db80f707da08cc06d80b3023a004202dc00712ca378429b841300b601644a6895500c2253a02dca0d140a01845004059800e048c0b58a451f22299a029c03d001a062201ec03b001a1334001803d012602540f088f51a9e014c5288887111227fc35d827880a7000c7898167012a383c0f084cd0616013404a80930b96245448980c917d22fdc1b08fb6807b288c00680590076133400180710db21ae435d8319063a1d1c583830b096a13fc01e81dd0a6e104c029806510ae215402d4065960e12d427f841300a63c140bd81dd099a008c0a2806900ca245c48c805a80d32424485805a80cb069c0e0872b0e620fac38d8e131d160462029c1dd099a25946f0805301e6263a029c1dd1bc213344b280cd00ca2f545ff8beb034e16b46c580530f35019606681dd1bc213344b28065034e031c42080538436029c0e0403d8db21d1c18584ff160e01a4070803d0a6a014c0dd8983131e03c403c8e1280a7073c5e68aa1043a2fe201ecb07007a263c06c8b9e807b2c1c7828747061600f40dd898301e2256470985f300a621044c287a7049e02ec061403d960e1d1c18584ff00e20aa404c803c80d31b643a3830b09fe2c1c0388069131e2f54556808b06921cc438d8115023e039c075843917fe2fac1db8d4a80d32c1c3a3830b09fe25a45b1869506921cac1f58f330bc500f6066803d152e2f2c0d1843906d2013a01ec0cd06921cac3988df10e3606dc06f403b801a13345c180070076078401e80030db2013635d822e807700345c18007007a00ec05b817b03ba133400180710db229cc44a889712a629a435c86bb06320c7429b8a4300861a54197804d00b70204154404d8a6e104c4b28de10252299452c86c700d20dcc25988450f320e243b5834d02c900f636b8a7080772e0c00386d914e6282418c81ea806b1b5c606400d80061a940b186d9001a0254789816711ea00d4003820701be042c40c8a02806b23d40b38f13012a00d46c7816909fa1954054820b053a067a01ac0bf154100360b18003001a0c5c01a803d0076033c09781aa807714240018163001a0c5c01a803d000e01c40d58c5d02c21f74326834d03f212fc2d6803b0be21aa441c88350f421f3c06a403d800e01c432a803b0be21aa441a82f3128e283c04c8203144900ee0038a18806b1a940b186d9001a09b418b84cd00062c1c2f8803d01c2183c01d8035149a054c2838161048a013201ac4cd0616141c40e816100b63d7c354837d10721ccc01a403b960e17c403886550d5220e441a87330076288c01acb07006a033e04c82a8807b003418b8b070be21a940b186d904da142406781731296293462e8161006e1f743268a47069a1aa42d68439007905ce28485f1000601c402d830b0d52058401b87dd107220d41a687330f421f3c01a84bf0b5a0356705817e819f288c583865504da2a140e689688077383421c8968806b260401a8a9e801b058c001800d000e033c0b980b7007628ec51f8819147202641798a10807700ec0c1809901a902de0bd81dd016d03560038b9712e2035450b4183825e001c5cb8fe714a900ee01d88390f86029c413417382f607740038163099a000c03885091bc214dc20980b703562884003803b106a383451240cf801a033c0f841518a361f7410683930721033e352800d000e054436c400d9446058c006817b03ba02a405b830a81532d8c6ec80a7828a008a006c163001a02a4185850700b6029a054c655014f25a4053824112d2033c5bc400d82c6000c284805b02e6063c006830b006e1f741a6896901522d8c6bd8c1d106905f628285ad1c1a203c3978835069a097a006c163096a116c0b985350a12016c2828b631af609044178839018a1f0c5428e69001a11b41d7865282e7058c284805b099a000c03889651bc214dc2098173061605843ee8199069a05bc5bb84bf0b5a36ac41a8d7b01e22a5c0208bce82e713342848537082637840b1805b000601c40b98e0d16ed05ce41a89de82cf07847898c6e82cb179c1fe4163832e2e0a0a9ca49160e073c4a5403f807e3c1464140a7800e1414053414387da0a141f7402d805a2de2056c17b111602b450a410b954a001c50340f192fa001c4a440df953e001c50040dd800e25a2061c981000e2532029c1a900a502fe54f8aa910322a92006c69108b613f432a81650d4e1e2c41c4003801a000c511406f83c208c2028c10b170d000e0018051001a060c03782a504ad01fe40d8d3e80df060c3f98b8280a30034001805103be064c4e140518006003402886d700de07844e1406f8192004c037807f06520a9c5c180ed013f29f41768a7680ff065478984cd0a0a0ae40ae83170616) (ReplayFast.packedGroup 6 0xc7400881df002a0c2c0998200802b100c04d8b068023005c36b800f155a002c00480011706003418c80d6801b000c03889ef13421aec36b84030b9a27c44f389e3097e16b420f836c800325a40068015002e1ae4358831d160e1aec18c80010a6a131436b800b00950036008830b002e0c744b4814b160e1aec35886b9000601c4066836b084e10cc5bd800d16f1005e0048b84802b0054004800f0016000c0388aab12b2078c36b8319063a2ab454b8b07034e1a54066804f0e561cc41f5871b042a387408f81151546184c20980e702b500560048035000601c436c898b06320c745e98b07034e033402787310e36047c08a8439084e10cc0738be717fa35345fa400994461a945c1800f0016002419483230d4a1b6400a801703ea061200bc6a50071005635286d9134207d401c40098d4a2e0c36c800f0a36005c00c8009003a0c5c58385f100360c2c2308507002a077c05e40158be2000c550813101a601f428384c50a0a23141008f3b0826005200ec0090032005c3528b830db2003c001801f03be007418584c50a0e20744628f3b05c2084412c401d97060074004401f8d4a048454b8aa100363bf418588390e6637740a2820d012e0bdc53b40098032005c35286d9001e002c00189a113ca00240ef840313ce106400f89d7062e0cec76b8b070c1e08cc0938726803f21b428281a700ba116c18584c50a0e20741694019802e1a9436c800f041e004400b8b83003207b4185801d9e6a2d8a00cc00f1509005e3528b830db2003c005851b002e0c5c58385f1003a183c78280e11852006400d830b0a0e050400f81af017a042429a8ebf03cd007e4ac81e30eaa2a8200ec017062e2c1c2f886a517061b6400580030a12004400d830b098a207401b8e2d013a019c0358d670da238640f181130045006e32a8212802f005c02a40198a0a01da00bc6a5064a2e0c36c800f0016000c28489c3002e057c18584c5103a00dc0958e2d013a007c010806700d6359c36886cd0d9e1a14341892d030209ec1dc85eb0a6a09dc1f940178d4a1b6454b81e300320092008c00b1385003e007801105ea065c007401180160684007ca2300162e0c40d8b830006005c00d8317160e004434f86d703460714005800300e2146c0f1801d02e2003c18584c50a0e044c26a803f0047141c262881d1bc204ac04e806700d6359c3678187125900764a189ef019a0e140e685f113ca193401381111ea608041f18c828037004436b81a31706002c0018071003600742618171001e0c2c01180e50bba0514106809713b1008e0018071003a068c0b8800f06161b5c01b8b8500e2068c0b8800f06162d8c28284c30d222ddc2d68d7316f60dcc20f838d0f36086c1b780ee803b043c051401b80221b5c0d181c50016000c03881e3138605c4007830b003201545c240198a0e131440e84611bc204ac00d809d003a019c03581b50f6e359c1dc892c80232e0c0018011002f04c407640118db2148c002831d160e0c640e2800b00a2148c00281a3128627c44eb80cd1be21cac027400f896e36440a5802e801b1104008400b801a076400685230016003c35d86d7000a294c0378a4e801f002c001800d0646288c0f08f13012a024c2668523000a09b400788f5013d003e2e58aed17ce2fd421585b1045e141c2978b410cf234ca005c00b0dae0034291802280170034001807106520c8c5c186d904da005c0058a51131a2aac5fb81a308663b04398871b1e15002e038800b143e252c52486571f2e0bb42198839106a284c3d087cf0132291c25f874480171b64136800b0616141c007818d031e074c3418150801f1b64136800b0616141c266881d001e3de44388145005a06ca005c00b1306258c1cb8f96801f003c266851b0a0e20741008455072a02241cc8f530fba3ef40ac803103221b44113400b896a002c53e8019029e017a005c38500162cf200bcb85144614240068b830db208f41918329099a000c28d8017031e00f442b8963060a25c440e8041007500f6001818f0a6a142436c826d0a3600f40488089042e04b45a0867906160c144618db5014229f459f842701d630ec65a810d09e100f6001818f0a6a141428486d904da133428d803d076e050c1a3834d009201045a0830b060a2cec2d6843907810106230876f15f2159c34188151b6900f6038803b16820c2c1828b3f14fa2cec21381a302f900ee0c7851b08c21dbc3ee85590d060dec09e401792d209b45428509099a01c413689651bc214dc209803b103a118400785050a36068c01e8b3b12222f8432b80eb00ea06f40a2876f0aa215642af8683002e20540bc403d8a121334038826d12ca378429b841300762dec2d684bf0346146428280eb1b1601043cc879b0922125c0ba817715e21bec563810306fe06c41a280ab0766186c06588c10c9d00ee18584b5007629f45518a9f18d616b41ec87c080770c2c25a8b410346002c1398b3f167605142d6804102de0662011c005144500362668003001a00ec01e80070046024c04a8f1303c2059c47a85cb0106013404a8e0f1132226c52d86db14be282c21583611a59008e01e803b001a133400180530d721aec36b8319063a1d1c052805903ba14dc02182a903ba000c0bd80070132023c043802308aa055c7478a56808706940ee8de1099a259429b8413000e))) (q (q (ReplayFast.packedGroup 5 0x2e007831d160e038c4b48005804a0014007800b0e8e0c74583801117e630040b683808023003c18e8b0700161d1c00280291a821f5410d838116f100160e5800f00161d1c1938d410fa635bc00b8011034e13e43ea821b037a05140df80c50a2200046b98b7b000a004c1958e8902de08aa009c44d012a133c000822b095212ac1d583a507960d6c1528d96800b2e0c6a087d9101a1f5c3ce87d30f5e35bc25884f904e200145bb801506e6004c19583870cfa0d341e586130e3100562d684b109f2005200bc00d1509004e21184b10b5a0dcc0094011801e002c3a383271a821f4c1f5800d0632004413a8b86802b3a24243849700270e1c23580b8802313e45538aad15521a5405a8e2b1c3a03f409d400b801a003c18e8b070002079400580210702086c3ea83e90025002e0078511001a00040f281a709f2004c1f487d50fae086c00a81bd0ce200dc0a282cf069a2e0c0058aa7005a2a7a006c02500220034007874709f20c745838327004e3502008c00f001a1d1c0c58017034e13e418e8b070a521f5410d8381037e081c0628b79001e1d1c0c585110046076c209827101f60edc09b808d07990036012800d09f2003c18e8b070002069c00881e9003a0fa43ea821b06920e040df81bd10aa263c4c18015018a05141fb82d30a2219c463283e708b220441b28e2900ad00460d384f9001e0c7458389c307d21f5410d8381037e06f400a80c50022301c17b82a515d5004627c800d07d21f5410d81450022003c33882cf069a143c3eb802d17050046007850f0ce217ec2508c6501f200045f58bdf067a004439483e7026a04fa016c4350f3a090c6d5400d801e0c645b184f9001e0c74583800d003a0fa4013c7d504360d244b4401d9286038c00e400d834e003c27c831d160e003425c85290fa61f541f5821b070206f40a289c3002a19c428785fb093a031c1a98b78801b069c27c800f063a2c1c00683e90fa61f541f5821b070206f400a81450ce2143c63285fb17ce2f945ef849d042a0d4c5f0400d89f227b400680b4804b08a4007402383fa0cac00787470316005c18c8b830a4e1f4c1f58b871c262d8a00dc01b16fd0086550800b17e9007e0198b78801b0cbc4e14009801a002200ec14713d5006e0038a2c80333504193401789622f8a00ac327034e087a008c1d503ae1284042400f80021b7a006c00700022dfa005c1c50bf900260008a2c800b072c5bb85ad1705000e0c78f3a8003072c000800505ea000a002c1970001000e00581a10003288c004800b0a46000400286d713de00d41778b4680030024007800b000600045c1800d002e1ae435d86d70632) (ReplayFast.packedGroup 4 0x261c29387d70f3a1f3c0bd85230dbe143c00140138182005427c8001000e12ec4c38012800713240cc819b1c5e000a00ac001002a0302009c0130a4d0056002817b03b603d400380150616236446b8804802b001c27c80150a4a2dda00ac00700271f542df8c6b1649004642a8423001a00444c281071a990046209843b0846003410b8985005604046a6400d88760552002c0010009002e0a78268800713240014005892601fa000c0010036003c00280070632288400780110e8e003400581cb000a004c1a0400b801a003c0088747000a1fa4003831d00020cac1968a3113f6286444281cb110628ac25d820702f6011c6a0894714521f5c3ec843b05061e74406800b144a11642d688b3020a362c1b98acb0c2617b40388387144e0f2c1a68511093e018c0cd4013800a001c3c385e11a8206b45348a5509760c0a008c1c9000900360028007001e0c6409c83410f021e1c00683eb0bc211a40d28005000e1a5436281cb091206b477b81f9144d00363c385e11a11002e0bd8bed02ae057407f8204800b288c00684f9001e0c745838319000a002c54b8bd101e2068c190400b834e13e4002800f063a2c1c0058f05037e086c3ea8d4107d21adc35d832718ba0072005c00509f2003c18e8b07001605341a4873d0436261c3ea80370031)) (q (ReplayFast.packedGroup 3 0x1e0a28001000e053c0028a22800f1adc23f80068017030425d8af31509001e1858a2a800b001c00082eb146100060008007000900060008b24800b000450e4003800a002c00685230006363c1e380e7000e13e47f7831b160e03340e5843b081100360038b870d82119a005c003000a001c03d89688007001c5b181cb018212ec0d3800509f2001c00180130016003429387d50436004400f801301b9004627c807280170004003830b00162c92006c43b001a04b405881590021004e001818b0009000e06084bb09f2001c00a89870a4e1f5410d8003028a19ba001c0050182004c1858015015e16b427c84bb000e) (ReplayFast.packedGroup 0 0xf000a000451180090006002a000c001000e072451181491385))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25683 : (runProg 6 (evenMask 217) (s25683,get4 s25683 0) p25683).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4085 := (m.poolC true [11, 35] [16] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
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
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h64 h78 h87 h88 h91 h94 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u92 := (R u28 Z1413 28)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25683 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3820,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z904,(R Z5064 u78 78),Z904,Z904⟩,⟨Z2020,(R (R Z5775 u96 96) u120 120),Z2020,Z2020⟩,Z2770⟩,⟨⟨Z166,(R Z4124 u78 78),Z166,Z166⟩,⟨(R u94 (R u88 Z1136 88) 94),Z5246,(R u94 (R u88 Z1136 88) 94),(R u94 (R u88 Z1136 88) 94)⟩,⟨Z2205,(R Z6927 u16 16),Z2205,Z2205⟩,(R u43 Z3016 43)⟩,⟨⟨Z341,(R (R (R Z4504 u27 27) u91 91) u124 124),Z341,Z341⟩,⟨(R Z1490 u30 30),(R (R Z5431 u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2337 45),(R Z7348 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3353⟩,⟨⟨(R u107 Z556 107),(R Z4859 u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1850,(R (R (R (R Z5668 u27 27) u91 91) u96 96) u120 120),Z1850,Z1850⟩,(R u113 Z2549 113),Z3614⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3859,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z968 87),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z2056,(R Z5851 u124 124),Z2056,Z2056⟩,(R Z2809 u23 23)⟩,⟨⟨Z192,(R (R Z4208 u27 27) u91 91),Z192,Z192⟩,⟨(R u88 (R u87 Z1228 87) 88),(R Z5269 u96 96),(R u88 (R u87 Z1228 87) 88),(R u88 (R u87 Z1228 87) 88)⟩,⟨(R u107 Z2230 107),(R Z7053 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3150 109)⟩,⟨⟨Z380,(R Z4608 u120 120),Z380,Z380⟩,⟨(R (R u94 Z1567 94) u96 96),(R (R Z5503 u120 120) u124 124),(R (R u94 Z1567 94) u96 96),(R (R u94 Z1567 94) u96 96)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7390 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3415⟩,⟨⟨Z618,(R Z4927 u96 96),Z618,Z618⟩,⟨Z1882,(R (R Z5687 u27 27) u91 91),Z1882,Z1882⟩,(R u113 Z2605 113),Z3658⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3882,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1025,(R (R Z5144 u78 78) u120 120),Z1025,Z1025⟩,⟨Z2077,(R Z6732 u16 16),Z2077,Z2077⟩,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z239 65),(R Z4429 u96 96),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u28 Z1310 28),(R Z5317 u96 96),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u43 Z2251 43),(R Z7182 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3211⟩,⟨⟨(R u65 Z449 65),(R (R Z4739 u27 27) u91 91),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R Z5611 u96 96),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64)⟩,(R u49 Z2495 49),Z3467⟩,⟨⟨(R Z696 u30 30),(R (R Z4991 u27 27) u91 91),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1939,(R (R (R Z5703 u27 27) u91 91) u120 120),Z1939,Z1939⟩,Z2664,Z3712⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4052 u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1093,(R Z5171 u78 78),Z1093,Z1093⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6833,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2968⟩,⟨⟨(R Z297 u78 78),(R (R Z4484 u27 27) u91 91),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u94 Z1352 94),(R (R Z5361 u27 27) u91 91),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u45 Z2312 45),(R Z7309 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3317⟩,⟨⟨Z501,(R (R Z4826 u27 27) u91 91),Z501,Z501⟩,⟨Z1773,(R Z5649 u120 120),Z1773,Z1773⟩,(R u113 Z2516 113),Z3522⟩,⟨⟨Z821,(R Z5009 u124 124),Z821,Z821⟩,⟨Z1981,(R Z5754 u96 96),Z1981,Z1981⟩,(R u113 Z2714 113),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3827,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z908,(R (R Z5070 u78 78) u124 124),Z908,Z908⟩,⟨Z2043,(R (R Z5784 u96 96) u120 120),Z2043,Z2043⟩,Z2780⟩,⟨⟨Z176,(R (R Z4152 u78 78) u96 96),Z176,Z176⟩,⟨(R u88 (R u87 Z1176 87) 88),(R (R Z5250 u27 27) u91 91),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨(R u43 Z2213 43),Z6940,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u28 Z3067 28)⟩,⟨⟨(R u87 Z345 87),(R Z4514 u96 96),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u94 Z1497 94),(R (R Z5445 u27 27) u91 91),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u109 Z2357 109),(R Z7373 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3378⟩,⟨⟨(R Z587 u16 16),(R (R Z4864 u96 96) u120 120),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1859,(R (R Z5673 u27 27) u91 91),Z1859,Z1859⟩,(R u113 Z2553 113),Z3619⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3863,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z992,(R (R (R Z5131 u27 27) u78 78) u91 91),Z992,Z992⟩,⟨Z2060,Z6086,Z2060,Z2060⟩,(R u87 Z2831 87)⟩,⟨⟨(R u1 Z200 1),Z4232,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R Z5274 u96 96) u124 124),(R (R (R u88 Z1253 88) u96 96) u120 120),(R (R (R u88 Z1253 88) u96 96) u120 120)⟩,⟨(R u107 Z2239 107),(R Z7061 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z388,Z4644,Z388,Z388⟩,⟨(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R Z5590 u27 27) u91 91),(R (R u94 (R Z1571 u78 78) 94) u96 96),(R (R u94 (R Z1571 u78 78) 94) u96 96)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7464,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3434⟩,⟨⟨(R u45 Z634 45),(R (R Z4940 u27 27) u91 91),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1887,(R (R Z5691 u27 27) u91 91),Z1887,Z1887⟩,Z2633,Z3674⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 Z1034 88),(R (R Z5149 u78 78) u96 96),(R u88 Z1034 88),(R u88 Z1034 88)⟩,⟨Z2084,(R Z6764 u16 16),Z2084,Z2084⟩,(R u113 Z2934 113)⟩,⟨⟨Z255,(R Z4460 u124 124),Z255,Z255⟩,⟨Z1317,Z5345,Z1317,Z1317⟩,⟨(R u107 Z2272 107),Z7278,(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3236 u64 64)⟩,⟨⟨Z471,(R Z4757 u78 78),Z471,Z471⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5617,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u49 Z2502 49),Z3493⟩,⟨⟨(R Z747 u16 16),(R (R Z4995 u27 27) u91 91),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1956,(R (R Z5707 u27 27) u91 91),Z1956,Z1956⟩,(R Z2677 u120 120),Z3733⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4075 u27 27) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1105,(R (R Z5180 u78 78) u124 124),Z1105,Z1105⟩,⟨Z2155,Z6869,Z2155,Z2155⟩,Z2978⟩,⟨⟨Z307,(R (R Z4490 u27 27) u91 91),Z307,Z307⟩,⟨(R u28 Z1425 28),(R Z5373 u96 96),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u109 Z2322 109),(R Z7318 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3321⟩,⟨⟨(R Z508 u78 78),(R (R (R Z4839 u27 27) u91 91) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1779,(R (R Z5656 u27 27) u91 91),Z1779,Z1779⟩,(R u113 Z2521 113),Z3553⟩,⟨⟨(R (R Z829 u78 78) u96 96),(R Z5015 u96 96),(R (R Z829 u78 78) u96 96),(R (R Z829 u78 78) u96 96)⟩,⟨Z1988,(R Z5759 u96 96),Z1988,Z1988⟩,(R u113 Z2726 113),Z3774⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3831,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R Z5077 u78 78),Z932,Z932⟩,⟨Z2048,(R Z5792 u120 120),Z2048,Z2048⟩,(R Z2786 u120 120)⟩,⟨⟨Z182,(R Z4172 u78 78),Z182,Z182⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R (R Z5255 u27 27) u91 91) u124 124),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u43 Z2218 43),Z7012,(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u45 Z3115 45)⟩,⟨⟨Z357,(R Z4554 u96 96),Z357,Z357⟩,⟨(R u94 Z1501 94),(R (R Z5449 u27 27) u91 91),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u109 Z2363 109),(R Z7378 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3388⟩,⟨⟨Z606,Z4882,Z606,Z606⟩,⟨Z1866,(R (R (R Z5677 u27 27) u91 91) u124 124),Z1866,Z1866⟩,(R u113 Z2557 113),Z3635⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3874,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z999,(R (R (R (R Z5135 u27 27) u78 78) u91 91) u124 124),Z999,Z999⟩,⟨Z2064,(R Z6244 u16 16),Z2064,Z2064⟩,Z2843⟩,⟨⟨(R u65 Z221 65),Z4252,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1278 u27 27),(R Z5289 u124 124),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨(R u43 Z2243 43),(R Z7066 u16 16),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨(R u88 Z396 88),(R Z4680 u120 120),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1582,(R (R (R Z5594 u27 27) u91 91) u120 120),Z1582,Z1582⟩,⟨(R u128 Z2477 128),Z7834,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3455⟩,⟨⟨(R u109 Z663 109),(R Z4981 u96 96),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u45 Z1892 45),(R (R (R Z5695 u27 27) u91 91) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2647,Z3682⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4003 u27 27) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1063 u23 23),(R (R Z5155 u78 78) u96 96),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z2093,(R Z6772 u16 16),Z2093,Z2093⟩,Z2952⟩,⟨⟨Z263,(R (R Z4470 u27 27) u91 91),Z263,Z263⟩,⟨Z1327,(R (R (R Z5353 u27 27) u91 91) u96 96),Z1327,Z1327⟩,⟨(R u45 Z2299 45),(R Z7299 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 Z3244 128)⟩,⟨⟨Z480,(R (R Z4764 u78 78) u120 120),Z480,Z480⟩,⟨Z1752,Z5624,Z1752,Z1752⟩,(R u113 Z2508 113),Z3500⟩,⟨⟨Z772,(R (R (R Z4999 u27 27) u91 91) u124 124),Z772,Z772⟩,⟨Z1966,(R (R Z5713 u96 96) u120 120),Z1966,Z1966⟩,(R u49 Z2682 49),Z3756⟩⟩,⟨⟨⟨Z141,Z4087,Z141,Z141⟩,⟨(R u94 (R u88 Z1123 88) 94),(R (R Z5190 u78 78) u124 124),(R u94 (R u88 Z1123 88) 94),(R u94 (R u88 Z1123 88) 94)⟩,⟨Z2178,(R Z6885 u16 16),Z2178,Z2178⟩,Z2991⟩,⟨⟨(R Z321 u23 23),(R (R Z4496 u27 27) u91 91),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u28 Z1430 28),Z5383,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 Z2328 109),(R Z7326 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3325⟩,⟨⟨(R u43 Z519 43),(R (R Z4843 u27 27) u91 91),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1784,(R (R (R Z5660 u27 27) u91 91) u124 124),Z1784,Z1784⟩,(R u49 Z2525 49),Z3581⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5020 u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1992,(R Z5763 u96 96),Z1992,Z1992⟩,Z2749,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3848,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R (R Z5090 u27 27) u78 78) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z2052,(R Z5803 u120 120),Z2052,Z2052⟩,Z2792⟩,⟨⟨Z187,(R Z4182 u78 78),Z187,Z187⟩,⟨(R u88 (R u87 Z1184 87) 88),Z5260,(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u43 Z2225 43),Z7025,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z376 u24 24),(R Z4588 u96 96),(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R u94 Z1552 94),(R (R Z5453 u27 27) u91 91),(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7384 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3394⟩,⟨⟨(R Z614 u92 92),(R (R Z4917 u78 78) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1876,(R (R (R Z5683 u27 27) u91 91) u120 120),Z1876,Z1876⟩,(R u49 Z2579 49),Z3652⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3878,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u28 Z1009 28),(R Z5139 u78 78),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z2068,(R Z6278 u16 16),Z2068,Z2068⟩,(R (R Z2864 u24 24) u64 64)⟩,⟨⟨(R u65 Z231 65),(R (R Z4324 u27 27) u91 91),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1305,(R (R Z5307 u120 120) u124 124),Z1305,Z1305⟩,⟨(R u43 Z2247 43),(R Z7174 u16 16),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨Z406,Z4708,Z406,Z406⟩,⟨(R u87 Z1613 87),(R Z5605 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,(R u49 Z2490 49),Z3462⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4986,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u109 Z1924 109),(R (R (R Z5699 u27 27) u91 91) u124 124),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2651,Z3696⟩⟩,⟨⟨⟨Z88,Z4016,Z88,Z88⟩,⟨(R Z1068 u23 23),(R (R Z5162 u78 78) u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R Z2100 u120 120),(R Z6777 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,Z2962⟩,⟨⟨Z277,(R (R (R Z4476 u27 27) u91 91) u96 96),Z277,Z277⟩,⟨Z1342,(R (R Z5357 u27 27) u91 91),Z1342,Z1342⟩,⟨(R u45 Z2307 45),(R Z7303 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 (R (R (R Z3312 u96 96) u120 120) u124 124) 128)⟩,⟨⟨Z489,(R Z4774 u96 96),Z489,Z489⟩,⟨Z1768,(R Z5635 u124 124),Z1768,Z1768⟩,(R u113 Z2512 113),Z3506⟩,⟨⟨Z776,Z5003,Z776,Z776⟩,⟨Z1970,(R Z5735 u124 124),Z1970,Z1970⟩,(R u49 Z2694 49),Z3761⟩⟩,⟨⟨⟨Z162,(R Z4108 u120 120),Z162,Z162⟩,⟨(R u94 Z1130 94),(R (R Z5210 u27 27) u91 91),(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2201,(R Z6919 u16 16),Z2201,Z2201⟩,(R Z2995 u124 124)⟩,⟨⟨(R u87 Z334 87),(R (R (R Z4500 u27 27) u91 91) u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u28 (R Z1437 u27 27) 28),(R Z5404 u120 120),(R u28 (R Z1437 u27 27) 28),(R u28 (R Z1437 u27 27) 28)⟩,⟨(R u45 Z2333 45),(R Z7330 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3337⟩,⟨⟨(R u107 Z542 107),(R (R Z4847 u27 27) u91 91),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u107 Z1828 107),(R (R (R Z5664 u27 27) u91 91) u96 96),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u49 Z2529 49),Z3596⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5045,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1996,(R Z5767 u96 96),Z1996,Z1996⟩,Z2757,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3823,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z905,(R Z5065 u78 78),Z905,Z905⟩,⟨Z2021,(R (R Z5776 u96 96) u124 124),Z2021,Z2021⟩,Z2777⟩,⟨⟨Z167,(R (R (R Z4142 u27 27) u78 78) u91 91),Z167,Z167⟩,⟨(R u94 Z1138 94),(R (R Z5247 u27 27) u91 91),(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2206,(R Z6928 u16 16),Z2206,Z2206⟩,(R u107 Z3037 107)⟩,⟨⟨(R u87 Z342 87),(R (R Z4506 u27 27) u91 91),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1492,Z5435,Z1492,Z1492⟩,⟨(R u45 Z2338 45),(R Z7349 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3357⟩,⟨⟨Z565,(R Z4860 u96 96),Z565,Z565⟩,⟨Z1853,(R (R (R (R Z5669 u27 27) u91 91) u96 96) u124 124),Z1853,Z1853⟩,(R u113 Z2550 113),Z3615⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3860,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z986 u91 91),(R (R (R (R Z5128 u27 27) u78 78) u91 91) u96 96),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z2057,Z6006,Z2057,Z2057⟩,(R Z2810 u23 23)⟩,⟨⟨Z193,(R Z4214 u96 96),Z193,Z193⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z5270 u96 96),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨(R u107 Z2232 107),(R Z7054 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u88 Z382 88),(R Z4612 u124 124),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R Z5587 u27 27) u91 91),(R (R u94 (R Z1568 u78 78) 94) u96 96),(R (R u94 (R Z1568 u78 78) 94) u96 96)⟩,⟨Z2435,(R Z7393 u16 16),Z2435,Z2435⟩,Z3417⟩,⟨⟨(R u45 Z622 45),(R Z4934 u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1884,(R (R Z5688 u27 27) u91 91),Z1884,Z1884⟩,(R u113 Z2616 113),Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 Z1027 88),(R (R Z5145 u78 78) u124 124),(R u88 Z1027 88),(R u88 Z1027 88)⟩,⟨Z2079,Z6742,Z2079,Z2079⟩,(R u113 Z2921 113)⟩,⟨⟨Z244,(R Z4430 u96 96),Z244,Z244⟩,⟨(R u28 Z1311 28),(R Z5324 u124 124),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u43 Z2252 43),(R Z7183 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R Z3232 u64 64)⟩,⟨⟨Z455,(R Z4741 u96 96),Z455,Z455⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5613 u96 96) u120 120),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u49 Z2496 49),Z3488⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R Z4992 u27 27) u91 91) u96 96),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1943,(R (R (R Z5704 u27 27) u91 91) u120 120),Z1943,Z1943⟩,Z2670,Z3713⟩⟩,⟨⟨⟨Z113,Z4064,Z113,Z113⟩,⟨Z1095,(R Z5172 u78 78),Z1095,Z1095⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6857,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2970⟩,⟨⟨(R Z298 u78 78),(R (R Z4486 u27 27) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1353,(R (R Z5362 u27 27) u91 91),Z1353,Z1353⟩,⟨(R u109 Z2314 109),(R Z7313 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3318⟩,⟨⟨Z505,(R Z4828 u96 96),Z505,Z505⟩,⟨Z1774,(R (R (R Z5653 u27 27) u91 91) u96 96),Z1774,Z1774⟩,(R u113 Z2517 113),Z3524⟩,⟨⟨(R (R Z824 u78 78) u96 96),(R Z5012 u96 96),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1982,(R Z5755 u96 96),Z1982,Z1982⟩,(R u113 Z2718 113),Z3767⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3828,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z929,(R Z5071 u78 78),Z929,Z929⟩,⟨Z2044,(R (R Z5785 u96 96) u120 120),Z2044,Z2044⟩,(R Z2781 u120 120)⟩,⟨⟨Z177,(R Z4154 u78 78),Z177,Z177⟩,⟨(R u88 (R u87 Z1177 87) 88),(R (R Z5252 u27 27) u91 91),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨(R u43 Z2214 43),Z6942,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u87 Z346 87),(R Z4516 u96 96),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u94 Z1498 94),(R (R Z5446 u27 27) u91 91),(R u94 Z1498 94),(R u94 Z1498 94)⟩,⟨(R u109 Z2358 109),(R Z7374 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3382⟩,⟨⟨Z593,(R (R Z4865 u96 96) u124 124),Z593,Z593⟩,⟨Z1861,(R (R Z5674 u27 27) u91 91),Z1861,Z1861⟩,(R u113 Z2554 113),Z3620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3866,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z993,(R (R (R Z5132 u27 27) u78 78) u91 91),Z993,Z993⟩,⟨Z2061,(R Z6234 u16 16),Z2061,Z2061⟩,(R u87 Z2833 87)⟩,⟨⟨(R u1 Z201 1),(R Z4240 u120 120),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1254,(R Z5275 u96 96),Z1254,Z1254⟩,⟨(R u107 Z2240 107),(R Z7062 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u88 Z391 88),Z4648,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1572,(R (R Z5591 u27 27) u91 91),Z1572,Z1572⟩,⟨(R (R Z2459 u16 16) u64 64),Z7608,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3451⟩,⟨⟨(R u109 Z657 109),Z4946,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1888,(R (R Z5692 u27 27) u91 91),Z1888,Z1888⟩,Z2639,Z3675⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3980 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1039 u92 92),(R (R Z5150 u78 78) u96 96),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2086,(R Z6765 u16 16),Z2086,Z2086⟩,(R u113 Z2937 113)⟩,⟨⟨Z258,Z4466,Z258,Z258⟩,⟨(R u28 Z1321 28),(R Z5348 u120 120),(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u107 Z2273 107),(R Z7293 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3237⟩,⟨⟨Z472,(R (R Z4758 u78 78) u96 96),Z472,Z472⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5618,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u49 Z2505 49),Z3495⟩,⟨⟨(R Z748 u16 16),(R (R Z4996 u27 27) u91 91),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1962,(R Z5708 u96 96),Z1962,Z1962⟩,(R (R Z2679 u120 120) u124 124),Z3735⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4076 u27 27) u91 91),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1114,(R Z5181 u78 78),Z1114,Z1114⟩,⟨Z2175,Z6870,Z2175,Z2175⟩,Z2982⟩,⟨⟨Z309,(R (R Z4491 u27 27) u91 91),Z309,Z309⟩,⟨(R u28 Z1426 28),(R (R Z5378 u96 96) u120 120),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u109 Z2325 109),(R Z7321 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3322⟩,⟨⟨(R Z510 u78 78),(R (R Z4840 u27 27) u91 91),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1780,(R (R Z5657 u27 27) u91 91),Z1780,Z1780⟩,Z2522,Z3555⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5017 u96 96) u120 120),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1989,(R Z5760 u96 96),Z1989,Z1989⟩,Z2731,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3842,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z934,(R (R Z5078 u78 78) u96 96),Z934,Z934⟩,⟨Z2049,Z5796,Z2049,Z2049⟩,Z2787⟩,⟨⟨Z184,(R (R Z4176 u78 78) u120 120),Z184,Z184⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5256 u27 27) u91 91),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨(R u43 Z2222 43),Z7016,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u45 Z3117 45)⟩,⟨⟨Z360,(R Z4582 u96 96),Z360,Z360⟩,⟨Z1503,(R (R (R Z5450 u27 27) u91 91) u120 120),Z1503,Z1503⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7379 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3390⟩,⟨⟨Z609,(R Z4902 u124 124),Z609,Z609⟩,⟨Z1867,(R (R Z5678 u27 27) u91 91),Z1867,Z1867⟩,(R u113 Z2558 113),Z3637⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3875,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u28 Z1003 28),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z2065,(R Z6262 u16 16),Z2065,Z2065⟩,Z2852⟩,⟨⟨(R u65 Z225 65),Z4263,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1279,(R Z5295 u124 124),Z1279,Z1279⟩,⟨(R u43 Z2244 43),Z7158,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u94 Z3191 94)⟩,⟨⟨(R u88 Z398 88),Z4692,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨Z1588,(R (R (R Z5595 u27 27) u91 91) u124 124),Z1588,Z1588⟩,⟨(R u128 Z2480 128),Z7835,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3456⟩,⟨⟨(R u109 Z664 109),Z4982,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u45 Z1904 45),(R (R Z5696 u27 27) u91 91),(R u45 Z1904 45),(R u45 Z1904 45)⟩,Z2648,Z3683⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4004 u27 27) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1064 u23 23),(R (R Z5156 u78 78) u96 96),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R Z2096 u120 120),(R Z6773 u16 16),(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z2957⟩,⟨⟨Z267,(R (R Z4471 u27 27) u91 91),Z267,Z267⟩,⟨(R u94 Z1338 94),(R (R Z5354 u27 27) u91 91),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u45 Z2300 45),(R Z7300 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 Z3246 128)⟩,⟨⟨Z483,(R (R Z4765 u78 78) u124 124),Z483,Z483⟩,⟨Z1754,(R Z5628 u120 120),Z1754,Z1754⟩,(R u113 Z2509 113),Z3501⟩,⟨⟨Z773,(R (R Z5000 u27 27) u91 91),Z773,Z773⟩,⟨Z1967,(R (R Z5714 u96 96) u124 124),Z1967,Z1967⟩,(R u49 Z2687 49),Z3758⟩⟩,⟨⟨⟨Z148,Z4088,Z148,Z148⟩,⟨(R u88 Z1124 88),(R (R Z5191 u78 78) u124 124),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z2179,(R Z6901 u16 16),Z2179,Z2179⟩,Z2992⟩,⟨⟨(R Z323 u23 23),(R (R (R Z4497 u27 27) u91 91) u120 120),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u28 Z1431 28),(R Z5386 u120 120),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u45 Z2330 45),(R Z7327 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3326⟩,⟨⟨(R u43 Z521 43),(R (R Z4844 u27 27) u91 91),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R u43 Z1789 43),(R (R Z5661 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2526 49),Z3582⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5022,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1993,(R (R Z5764 u96 96) u120 120),Z1993,Z1993⟩,Z2750,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3849,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z959 u23 23),(R Z5091 u78 78),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z2053,(R Z5813 u120 120),Z2053,Z2053⟩,Z2793⟩,⟨⟨Z188,(R Z4184 u78 78),Z188,Z188⟩,⟨(R u87 Z1190 87),(R Z5265 u124 124),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u107 Z2226 107),Z7027,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u109 Z3139 109)⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4592,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R u94 Z1554 94),Z5456,(R u94 Z1554 94),(R u94 Z1554 94)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7386 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3395⟩,⟨⟨(R Z615 u92 92),(R (R Z4918 u78 78) u124 124),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1877,(R (R (R Z5684 u27 27) u91 91) u124 124),Z1877,Z1877⟩,(R u49 Z2588 49),Z3653⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3879,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u88 Z1016 88),(R Z5140 u78 78),(R u88 Z1016 88),(R u88 Z1016 88)⟩,⟨Z2069,Z6666,Z2069,Z2069⟩,(R (R Z2865 u24 24) u64 64)⟩,⟨⟨(R u65 Z232 65),(R Z4357 u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1306 u91 91),(R Z5310 u124 124),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2248 43),(R Z7175 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨(R u1 Z414 1),(R (R Z4712 u120 120) u124 124),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1614,(R Z5608 u96 96),Z1614,Z1614⟩,(R u49 Z2491 49),Z3463⟩,⟨⟨(R Z693 u16 16),(R Z4987 u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u109 Z1925 109),(R (R Z5700 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2652,Z3707⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4036 u120 120),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1070 87),(R Z5163 u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6787,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2963⟩,⟨⟨(R Z294 u78 78),(R (R Z4478 u27 27) u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1343,(R (R Z5358 u27 27) u91 91),Z1343,Z1343⟩,⟨(R u45 Z2309 45),(R Z7304 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u128 (R (R Z3313 u96 96) u124 124) 128)⟩,⟨⟨Z495,(R (R Z4787 u27 27) u91 91),Z495,Z495⟩,⟨Z1769,Z5637,Z1769,Z1769⟩,(R u113 Z2513 113),Z3517⟩,⟨⟨Z808,Z5004,Z808,Z808⟩,⟨Z1973,Z5737,Z1973,Z1973⟩,(R u49 Z2700 49),Z3762⟩⟩,⟨⟨⟨Z163,(R Z4112 u124 124),Z163,Z163⟩,⟨(R u94 (R u88 Z1132 88) 94),(R (R Z5235 u27 27) u91 91),(R u94 (R u88 Z1132 88) 94),(R u94 (R u88 Z1132 88) 94)⟩,⟨Z2202,(R Z6921 u16 16),Z2202,Z2202⟩,(R Z2998 u124 124)⟩,⟨⟨Z335,(R (R (R Z4501 u27 27) u91 91) u124 124),Z335,Z335⟩,⟨Z1466,(R Z5405 u124 124),Z1466,Z1466⟩,⟨(R u45 Z2334 45),(R Z7345 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3345⟩,⟨⟨(R u107 Z545 107),(R (R Z4848 u27 27) u91 91),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1833,(R (R (R Z5665 u27 27) u91 91) u96 96),Z1833,Z1833⟩,(R u49 Z2530 49),Z3609⟩,⟨⟨Z883,(R (R (R Z5061 u27 27) u78 78) u91 91),Z883,Z883⟩,⟨Z2006,(R (R Z5770 u96 96) u120 120),Z2006,Z2006⟩,Z2759,Z3816⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3825,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z906,(R Z5066 u78 78),Z906,Z906⟩,⟨Z2022,(R Z5777 u96 96),Z2022,Z2022⟩,Z2778⟩,⟨⟨Z172,(R (R (R Z4144 u27 27) u78 78) u91 91),Z172,Z172⟩,⟨(R u94 Z1141 94),(R (R (R Z5248 u27 27) u91 91) u96 96),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u43 Z2210 43),(R Z6930 u16 16),(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u87 Z343 87),(R (R Z4508 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u94 Z1493 94),(R (R Z5443 u27 27) u91 91),(R u94 Z1493 94),(R u94 Z1493 94)⟩,⟨(R u45 Z2339 45),(R Z7351 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3359⟩,⟨⟨(R u28 Z573 28),(R Z4861 u96 96),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1856,(R (R (R Z5670 u27 27) u91 91) u96 96),Z1856,Z1856⟩,(R u113 Z2551 113),Z3616⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z989,(R (R (R Z5129 u27 27) u78 78) u91 91),Z989,Z989⟩,⟨Z2058,Z6008,Z2058,Z2058⟩,(R u87 Z2828 87)⟩,⟨⟨Z194,(R Z4216 u96 96),Z194,Z194⟩,⟨(R u88 (R u87 Z1233 87) 88),(R Z5271 u96 96),(R u88 (R u87 Z1233 87) 88),(R u88 (R u87 Z1233 87) 88)⟩,⟨(R u107 Z2234 107),(R Z7055 u16 16),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3158⟩,⟨⟨Z384,Z4620,Z384,Z384⟩,⟨(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R (R Z5588 u27 27) u91 91) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96),(R (R u94 (R Z1569 u78 78) 94) u96 96)⟩,⟨(R Z2456 u64 64),(R Z7395 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3418⟩,⟨⟨(R u45 Z625 45),Z4937,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1885,(R (R (R Z5689 u27 27) u91 91) u120 120),Z1885,Z1885⟩,(R u113 Z2617 113),Z3671⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1028 88),(R Z5147 u78 78),(R u88 Z1028 88),(R u88 Z1028 88)⟩,⟨Z2080,(R Z6748 u16 16),Z2080,Z2080⟩,(R u113 Z2924 113)⟩,⟨⟨Z247,Z4434,Z247,Z247⟩,⟨Z1315,(R (R Z5340 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u107 Z2269 107),(R Z7184 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3234 u64 64)⟩,⟨⟨Z459,(R Z4751 u78 78),Z459,Z459⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R Z5614 u96 96) u124 124),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u49 Z2499 49),Z3489⟩,⟨⟨Z724,(R (R Z4993 u27 27) u91 91),Z724,Z724⟩,⟨Z1949,(R (R (R Z5705 u27 27) u91 91) u124 124),Z1949,Z1949⟩,(R (R Z2675 u120 120) u124 124),Z3715⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4072,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1101,(R (R Z5175 u78 78) u124 124),Z1101,Z1101⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6863,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2971⟩,⟨⟨(R Z299 u78 78),(R (R Z4488 u27 27) u91 91),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1357 u92 92),(R Z5369 u120 120),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2315 109),(R Z7315 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3319⟩,⟨⟨(R Z506 u78 78),Z4829,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1775,(R (R Z5654 u27 27) u91 91),Z1775,Z1775⟩,(R u113 Z2518 113),Z3525⟩,⟨⟨(R (R Z826 u78 78) u96 96),(R Z5013 u96 96),(R (R Z826 u78 78) u96 96),(R (R Z826 u78 78) u96 96)⟩,⟨Z1984,(R (R Z5757 u96 96) u120 120),Z1984,Z1984⟩,(R u113 Z2719 113),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3829,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z930,(R Z5072 u78 78),Z930,Z930⟩,⟨Z2046,(R (R Z5786 u96 96) u124 124),Z2046,Z2046⟩,(R Z2782 u120 120)⟩,⟨⟨Z178,(R Z4166 u78 78),Z178,Z178⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5253 u27 27) u91 91),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨(R u43 Z2216 43),Z6963,(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u45 Z3108 45)⟩,⟨⟨Z348,Z4536,Z348,Z348⟩,⟨(R u94 Z1499 94),(R (R Z5447 u27 27) u91 91),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u109 Z2360 109),(R Z7375 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3384⟩,⟨⟨Z596,(R Z4866 u96 96),Z596,Z596⟩,⟨Z1862,(R (R Z5675 u27 27) u91 91),Z1862,Z1862⟩,(R u113 Z2555 113),Z3632⟩⟩,⟨⟨⟨Z35,Z3868,Z35,Z35⟩,⟨(R u28 Z997 28),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z2062,(R Z6236 u16 16),Z2062,Z2062⟩,(R Z2834 u120 120)⟩,⟨⟨(R u1 Z206 1),(R Z4241 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1275 u27 27),(R Z5276 u96 96),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨(R u107 Z2241 107),(R Z7063 u16 16),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u88 Z393 88),Z4656,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1575,(R (R Z5592 u27 27) u91 91),Z1575,Z1575⟩,⟨(R (R Z2460 u16 16) u64 64),Z7818,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3452⟩,⟨⟨(R u109 Z659 109),(R (R Z4954 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1889,(R (R Z5693 u27 27) u91 91),Z1889,Z1889⟩,Z2645,Z3677⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4001 u27 27) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1042,(R (R Z5151 u78 78) u96 96),Z1042,Z1042⟩,⟨Z2088,(R Z6766 u16 16),Z2088,Z2088⟩,Z2946⟩,⟨⟨Z261,Z4468,Z261,Z261⟩,⟨(R u28 Z1322 28),Z5351,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u107 Z2275 107),(R Z7294 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R u128 Z3238 128)⟩,⟨⟨Z477,(R Z4759 u78 78),Z477,Z477⟩,⟨Z1731,Z5619,Z1731,Z1731⟩,(R u113 Z2506 113),Z3496⟩,⟨⟨(R Z749 u16 16),(R (R Z4997 u27 27) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1964,(R Z5709 u96 96),Z1964,Z1964⟩,(R (R Z2680 u120 120) u124 124),Z3739⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4082 u96 96),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R Z1119 u24 24) u30 30),(R Z5182 u78 78),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,⟨Z2176,Z6871,Z2176,Z2176⟩,Z2989⟩,⟨⟨Z315,(R (R Z4492 u27 27) u91 91),Z315,Z315⟩,⟨(R u28 Z1428 28),(R (R Z5379 u96 96) u124 124),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u109 Z2326 109),(R Z7324 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3323⟩,⟨⟨(R Z511 u78 78),(R (R Z4841 u27 27) u91 91),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1781,(R (R Z5658 u27 27) u91 91),Z1781,Z1781⟩,(R u49 Z2523 49),Z3557⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5018 u96 96) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1990,(R Z5761 u96 96),Z1990,Z1990⟩,Z2734,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3843,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z936,(R Z5079 u78 78),Z936,Z936⟩,⟨Z2050,Z5801,Z2050,Z2050⟩,Z2789⟩,⟨⟨Z185,(R (R Z4178 u78 78) u124 124),Z185,Z185⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5257 u27 27) u91 91),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u43 Z2223 43),Z7018,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R (R Z374 u16 16) u24 24),(R Z4584 u96 96),(R (R Z374 u16 16) u24 24),(R (R Z374 u16 16) u24 24)⟩,⟨Z1518,(R (R (R Z5451 u27 27) u91 91) u124 124),Z1518,Z1518⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7381 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3392⟩,⟨⟨(R Z612 u92 92),(R Z4904 u78 78),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1870,(R (R Z5679 u27 27) u91 91),Z1870,Z1870⟩,Z2575,Z3639⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3876,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u28 Z1004 28),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z2066,(R Z6266 u16 16),Z2066,Z2066⟩,(R Z2861 u64 64)⟩,⟨⟨(R u65 Z226 65),(R (R Z4268 u27 27) u91 91),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1286,(R Z5300 u124 124),Z1286,Z1286⟩,⟨(R u43 Z2245 43),Z7161,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u128 Z3195 128)⟩,⟨⟨(R u88 Z399 88),(R Z4696 u120 120),(R u88 Z399 88),(R u88 Z399 88)⟩,⟨(R (R Z1598 u23 23) u27 27),(R (R Z5596 u27 27) u91 91),(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,(R u128 Z2481 128),Z3458⟩,⟨⟨(R Z665 u78 78),Z4983,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1913,(R (R Z5697 u27 27) u91 91),Z1913,Z1913⟩,Z2649,Z3684⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4010 u96 96),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1065 u23 23),(R Z5159 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R Z2098 u120 120),(R Z6774 u16 16),(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z2958⟩,⟨⟨Z270,(R (R Z4472 u27 27) u91 91),Z270,Z270⟩,⟨(R u94 Z1339 94),(R (R Z5355 u27 27) u91 91),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u45 Z2301 45),(R Z7301 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3263⟩,⟨⟨Z484,(R Z4767 u78 78),Z484,Z484⟩,⟨Z1755,(R Z5629 u124 124),Z1755,Z1755⟩,(R u113 Z2510 113),Z3503⟩,⟨⟨Z774,(R (R Z5001 u27 27) u91 91),Z774,Z774⟩,⟨Z1968,(R Z5716 u96 96),Z1968,Z1968⟩,(R u49 Z2688 49),Z3759⟩⟩,⟨⟨⟨Z159,Z4100,Z159,Z159⟩,⟨(R u88 Z1125 88),(R (R Z5196 u27 27) u91 91),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z2196,(R Z6917 u16 16),Z2196,Z2196⟩,(R Z2993 u124 124)⟩,⟨⟨Z328,(R (R (R Z4498 u27 27) u91 91) u120 120),Z328,Z328⟩,⟨(R u28 Z1432 28),Z5389,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u45 Z2331 45),(R Z7328 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3327⟩,⟨⟨(R u43 Z525 43),(R (R (R Z4845 u27 27) u91 91) u120 120),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u107 Z1815 107),(R (R Z5662 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u49 Z2527 49),Z3589⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5023,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1994,(R (R Z5765 u96 96) u124 124),Z1994,Z1994⟩,Z2754,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3854,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z960 u27 27),(R (R (R Z5115 u27 27) u78 78) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z2054,(R Z5839 u120 120),Z2054,Z2054⟩,Z2795⟩,⟨⟨Z189,(R Z4188 u78 78),Z189,Z189⟩,⟨(R u87 Z1194 87),Z5267,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2228 107),Z7032,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u109 Z3141 109)⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4600,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R u94 Z1563 94),(R Z5461 u124 124),(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3399⟩,⟨⟨(R Z616 u92 92),(R Z4919 u78 78),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1878,(R (R Z5685 u27 27) u91 91),Z1878,Z1878⟩,(R u113 Z2602 113),Z3654⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u88 Z1021 88),(R Z5141 u78 78),(R u88 Z1021 88),(R u88 Z1021 88)⟩,⟨Z2071,(R Z6715 u16 16),Z2071,Z2071⟩,(R (R Z2866 u24 24) u64 64)⟩,⟨⟨(R u65 Z233 65),(R (R Z4422 u27 27) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1307,(R Z5311 u124 124),Z1307,Z1307⟩,⟨(R u43 Z2249 43),(R Z7177 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u94 Z3202 94)⟩,⟨⟨(R u65 Z437 65),(R Z4718 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u87 Z1618 87),(R Z5609 u96 96),(R u87 Z1618 87),(R u87 Z1618 87)⟩,(R u49 Z2492 49),Z3464⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4988 u124 124),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u109 Z1930 109),(R (R Z5701 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2653,Z3708⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4044,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1076,(R Z5164 u78 78),Z1076,Z1076⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6800,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2965⟩,⟨⟨(R Z295 u78 78),(R (R Z4480 u27 27) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u94 Z1350 94),(R (R (R Z5359 u27 27) u91 91) u120 120),(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨(R u45 Z2310 45),(R Z7305 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u128 (R (R (R Z3315 u96 96) u120 120) u124 124) 128)⟩,⟨⟨Z499,(R (R Z4801 u27 27) u91 91),Z499,Z499⟩,⟨Z1770,(R Z5640 u124 124),Z1770,Z1770⟩,(R u113 Z2514 113),Z3519⟩,⟨⟨Z810,Z5005,Z810,Z810⟩,⟨Z1976,(R (R Z5747 u120 120) u124 124),Z1976,Z1976⟩,(R u113 Z2708 113),Z3763⟩⟩,⟨⟨⟨Z164,Z4116,Z164,Z164⟩,⟨(R u88 Z1133 88),(R Z5237 u96 96),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z2203,(R Z6925 u16 16),Z2203,Z2203⟩,Z2999⟩,⟨⟨(R u87 Z336 87),(R (R (R Z4502 u27 27) u91 91) u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1477,(R Z5408 u120 120),Z1477,Z1477⟩,⟨(R u45 Z2335 45),(R Z7346 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3351⟩,⟨⟨(R u107 Z547 107),(R Z4849 u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1837,(R (R (R Z5666 u27 27) u91 91) u96 96),Z1837,Z1837⟩,(R u49 Z2531 49),Z3611⟩,⟨⟨Z895,(R Z5062 u78 78),Z895,Z895⟩,⟨Z2017,(R (R Z5771 u96 96) u124 124),Z2017,Z2017⟩,Z2768,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3826,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z907,(R Z5067 u78 78),Z907,Z907⟩,⟨Z2038,(R (R (R Z5783 u96 96) u120 120) u124 124),Z2038,Z2038⟩,Z2779⟩,⟨⟨Z175,(R (R Z4150 u78 78) u96 96),Z175,Z175⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R Z5249 u27 27) u91 91),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨(R u43 Z2212 43),Z6938,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R (R Z3047 u91 91) u124 124)⟩,⟨⟨Z344,(R (R Z4510 u27 27) u91 91),Z344,Z344⟩,⟨(R u94 Z1496 94),(R (R (R Z5444 u27 27) u91 91) u96 96),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u109 Z2356 109),(R Z7372 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3372⟩,⟨⟨(R u28 Z579 28),(R Z4862 u96 96),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1858,(R (R (R Z5671 u27 27) u91 91) u96 96),Z1858,Z1858⟩,(R u113 Z2552 113),Z3618⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u28 Z991 28),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z2059,Z6085,Z2059,Z2059⟩,Z2830⟩,⟨⟨(R u1 Z195 1),Z4222,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1239 88),(R (R Z5273 u96 96) u120 120),(R u88 Z1239 88),(R u88 Z1239 88)⟩,⟨(R u107 Z2238 107),(R Z7060 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3179 u64 64)⟩,⟨⟨Z386,(R Z4636 u120 120),Z386,Z386⟩,⟨(R u94 (R Z1570 u78 78) 94),(R (R Z5589 u27 27) u91 91),(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,⟨(R Z2457 u16 16),Z7415,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3433⟩,⟨⟨(R u45 Z628 45),Z4939,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1886,(R (R (R Z5690 u27 27) u91 91) u124 124),Z1886,Z1886⟩,Z2628,Z3672⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3885,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1031,(R (R Z5148 u78 78) u96 96),Z1031,Z1031⟩,⟨Z2082,Z6758,Z2082,Z2082⟩,(R u113 Z2928 113)⟩,⟨⟨Z249,(R Z4456 u120 120),Z249,Z249⟩,⟨Z1316,Z5343,Z1316,Z1316⟩,⟨(R u107 Z2270 107),(R Z7186 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R Z3235 u64 64)⟩,⟨⟨Z466,(R (R (R Z4756 u27 27) u78 78) u91 91),Z466,Z466⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5615 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u49 Z2500 49),Z3491⟩,⟨⟨(R Z746 u16 16),(R (R Z4994 u27 27) u91 91),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1955,(R (R (R Z5706 u27 27) u91 91) u124 124),Z1955,Z1955⟩,(R (R Z2676 u120 120) u124 124),Z3719⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4074 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1102,(R Z5177 u78 78),Z1102,Z1102⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6867,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2972⟩,⟨⟨Z300,(R (R Z4489 u27 27) u91 91),Z300,Z300⟩,⟨(R u28 Z1424 28),Z5372,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u109 Z2317 109),(R Z7316 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3320⟩,⟨⟨(R Z507 u78 78),(R (R Z4838 u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1778,(R (R Z5655 u27 27) u91 91),Z1778,Z1778⟩,(R u113 Z2519 113),Z3531⟩,⟨⟨(R (R Z827 u78 78) u96 96),(R Z5014 u96 96),(R (R Z827 u78 78) u96 96),(R (R Z827 u78 78) u96 96)⟩,⟨Z1987,(R (R Z5758 u96 96) u124 124),Z1987,Z1987⟩,(R u113 Z2720 113),Z3773⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3830,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z931,(R (R (R Z5076 u27 27) u78 78) u91 91),Z931,Z931⟩,⟨Z2047,(R (R Z5787 u96 96) u124 124),Z2047,Z2047⟩,(R Z2784 u120 120)⟩,⟨⟨Z181,(R Z4168 u78 78),Z181,Z181⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R (R Z5254 u27 27) u91 91) u120 120),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨(R u43 Z2217 43),Z6988,(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u45 Z3113 45)⟩,⟨⟨Z353,(R Z4541 u124 124),Z353,Z353⟩,⟨(R u94 Z1500 94),(R (R Z5448 u27 27) u91 91),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u109 Z2361 109),(R Z7377 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3385⟩,⟨⟨Z602,(R Z4867 u96 96),Z602,Z602⟩,⟨Z1863,(R (R (R Z5676 u27 27) u91 91) u120 120),Z1863,Z1863⟩,(R u113 Z2556 113),Z3633⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3873,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z998 28),(R (R (R (R Z5134 u27 27) u78 78) u91 91) u120 120),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z2063,(R Z6242 u16 16),Z2063,Z2063⟩,Z2841⟩,⟨⟨(R u1 Z207 1),(R Z4243 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1276 u27 27),(R Z5282 u124 124),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2242,(R Z7065 u16 16),Z2242,Z2242⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u88 Z395 88),Z4676,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨Z1576,(R (R Z5593 u27 27) u91 91),Z1576,Z1576⟩,⟨(R u128 Z2475 128),Z7823,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3454⟩,⟨⟨(R u109 Z660 109),(R (R Z4979 u27 27) u91 91),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1890,(R (R (R Z5694 u27 27) u91 91) u120 120),Z1890,Z1890⟩,Z2646,Z3680⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4002 u27 27) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1050,(R (R (R Z5154 u78 78) u96 96) u124 124),Z1050,Z1050⟩,⟨Z2090,(R Z6768 u16 16),Z2090,Z2090⟩,Z2947⟩,⟨⟨Z262,(R (R Z4469 u27 27) u91 91),Z262,Z262⟩,⟨(R u28 Z1323 28),(R (R Z5352 u27 27) u91 91),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u107 Z2277 107),(R Z7296 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u128 Z3242 128)⟩,⟨⟨Z478,(R Z4761 u78 78),Z478,Z478⟩,⟨Z1742,(R Z5621 u120 120),Z1742,Z1742⟩,(R u113 Z2507 113),Z3498⟩,⟨⟨Z753,(R (R (R Z4998 u27 27) u91 91) u120 120),Z753,Z753⟩,⟨Z1965,(R Z5710 u96 96),Z1965,Z1965⟩,Z2681,Z3741⟩⟩,⟨⟨⟨Z139,Z4085,Z139,Z139⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R (R Z5187 u78 78) u120 120) u124 124),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,⟨Z2177,Z6872,Z2177,Z2177⟩,Z2990⟩,⟨⟨Z318,(R (R Z4494 u27 27) u91 91),Z318,Z318⟩,⟨(R u28 Z1429 28),Z5382,(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u109 Z2327 109),(R Z7325 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3324⟩,⟨⟨Z512,(R (R Z4842 u27 27) u91 91),Z512,Z512⟩,⟨Z1782,(R (R (R Z5659 u27 27) u91 91) u120 120),Z1782,Z1782⟩,(R u49 Z2524 49),Z3559⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5019 u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1991,(R Z5762 u96 96),Z1991,Z1991⟩,Z2748,Z3795⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3847,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z5082 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z2051,Z5802,Z2051,Z2051⟩,Z2790⟩,⟨⟨Z186,(R (R Z4180 u78 78) u124 124),Z186,Z186⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z5258 u96 96),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u43 Z2224 43),Z7023,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z375 u16 16),(R Z4586 u96 96),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u94 Z1550 94),(R (R Z5452 u27 27) u91 91),(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7383 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3393⟩,⟨⟨Z613,(R (R (R Z4909 u27 27) u78 78) u91 91),Z613,Z613⟩,⟨Z1875,(R (R Z5681 u27 27) u91 91),Z1875,Z1875⟩,(R u49 Z2576 49),Z3641⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3877,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1005,(R (R Z5138 u78 78) u96 96),Z1005,Z1005⟩,⟨Z2067,(R Z6268 u16 16),Z2067,Z2067⟩,(R (R Z2862 u24 24) u64 64)⟩,⟨⟨(R u65 Z227 65),(R (R Z4322 u27 27) u91 91),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1304 u91 91),Z5301,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2246 43),(R Z7173 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨Z401,(R Z4700 u124 124),Z401,Z401⟩,⟨(R u87 Z1612 87),(R (R Z5597 u27 27) u91 91),(R u87 Z1612 87),(R u87 Z1612 87)⟩,Z2483,Z3460⟩,⟨⟨Z676,Z4985,Z676,Z676⟩,⟨(R u109 Z1918 109),(R (R (R Z5698 u27 27) u91 91) u120 120),(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2650,Z3686⟩⟩,⟨⟨⟨Z87,(R Z4012 u96 96),Z87,Z87⟩,⟨Z1067,(R (R Z5161 u78 78) u120 120),Z1067,Z1067⟩,⟨(R Z2099 u120 120),(R Z6775 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,Z2959⟩,⟨⟨Z272,(R (R (R Z4474 u27 27) u91 91) u96 96),Z272,Z272⟩,⟨(R u94 Z1340 94),(R (R Z5356 u27 27) u91 91),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u45 Z2306 45),(R Z7302 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 Z3293 128)⟩,⟨⟨Z488,(R (R Z4772 u27 27) u91 91),Z488,Z488⟩,⟨Z1756,Z5631,Z1756,Z1756⟩,(R u113 Z2511 113),Z3505⟩,⟨⟨Z775,(R Z5002 u96 96),Z775,Z775⟩,⟨Z1969,(R Z5729 u124 124),Z1969,Z1969⟩,(R u49 Z2693 49),Z3760⟩⟩,⟨⟨⟨Z160,Z4104,Z160,Z160⟩,⟨(R u94 Z1129 94),(R Z5198 u96 96),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2200,(R Z6918 u16 16),Z2200,Z2200⟩,(R Z2994 u124 124)⟩,⟨⟨Z331,(R (R (R Z4499 u27 27) u91 91) u120 120),Z331,Z331⟩,⟨(R u28 Z1433 28),(R Z5393 u120 120),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u45 Z2332 45),(R Z7329 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3328⟩,⟨⟨(R u43 Z530 43),(R (R (R Z4846 u27 27) u91 91) u124 124),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u107 Z1819 107),(R (R (R Z5663 u27 27) u91 91) u96 96),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u49 Z2528 49),Z3591⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5043 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1995,(R Z5766 u96 96),Z1995,Z1995⟩,Z2755,Z3811⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3858,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z962 u23 23) u27 27),(R (R Z5117 u78 78) u96 96),(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨Z2055,(R Z5849 u120 120),Z2055,Z2055⟩,Z2801⟩,⟨⟨Z190,(R (R Z4206 u27 27) u91 91),Z190,Z190⟩,⟨(R u87 Z1200 87),(R Z5268 u96 96),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u107 Z2229 107),(R Z7037 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4604,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R (R u94 (R Z1566 u78 78) 94) u96 96),(R Z5491 u124 124),(R (R u94 (R Z1566 u78 78) 94) u96 96),(R (R u94 (R Z1566 u78 78) 94) u96 96)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7389 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3412⟩,⟨⟨(R Z617 u92 92),(R (R Z4925 u27 27) u91 91),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1879,(R (R Z5686 u27 27) u91 91),Z1879,Z1879⟩,(R u113 Z2604 113),Z3656⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3881,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u88 Z1022 88),(R Z5142 u78 78),(R u88 Z1022 88),(R u88 Z1022 88)⟩,⟨Z2076,Z6725,Z2076,Z2076⟩,Z2893⟩,⟨⟨(R u65 Z237 65),(R (R Z4424 u27 27) u91 91),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u28 Z1309 28),(R (R Z5315 u27 27) u91 91),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u43 Z2250 43),(R Z7181 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R u94 Z3203 94)⟩,⟨⟨(R u65 Z440 65),(R Z4720 u120 120),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1621 u91 91) u96 96),(R Z5610 u96 96),(R (R Z1621 u91 91) u96 96),(R (R Z1621 u91 91) u96 96)⟩,(R u49 Z2493 49),Z3465⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4989,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u109 Z1931 109),(R (R (R (R Z5702 u27 27) u91 91) u120 120) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2654,Z3710⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4048,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u87 Z1083 87),(R Z5170 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6812,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2966⟩,⟨⟨Z296,(R (R Z4482 u27 27) u91 91),Z296,Z296⟩,⟨(R u94 Z1351 94),(R (R (R Z5360 u27 27) u91 91) u124 124),(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u45 Z2311 45),(R Z7307 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u128 (R (R (R Z3316 u96 96) u120 120) u124 124) 128)⟩,⟨⟨Z500,Z4802,Z500,Z500⟩,⟨Z1772,(R (R Z5647 u120 120) u124 124),Z1772,Z1772⟩,(R u113 Z2515 113),Z3521⟩,⟨⟨Z812,Z5006,Z812,Z812⟩,⟨Z1979,(R Z5753 u96 96),Z1979,Z1979⟩,(R u113 Z2712 113),Z3764⟩⟩,⟨⟨⟨Z165,Z4120,Z165,Z165⟩,⟨(R u94 (R u88 Z1135 88) 94),(R Z5244 u124 124),(R u94 (R u88 Z1135 88) 94),(R u94 (R u88 Z1135 88) 94)⟩,⟨Z2204,(R Z6926 u16 16),Z2204,Z2204⟩,(R u43 Z3005 43)⟩,⟨⟨(R u87 Z340 87),(R (R (R Z4503 u27 27) u91 91) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1489 u30 30),(R Z5414 u120 120),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2336 45),(R Z7347 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3352⟩,⟨⟨(R u107 Z551 107),Z4852,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1849,(R (R (R Z5667 u27 27) u91 91) u96 96),Z1849,Z1849⟩,(R u49 Z2532 49),Z3613⟩,⟨⟨Z898,(R (R Z5063 u78 78) u96 96),Z898,Z898⟩,⟨Z2018,(R Z5773 u96 96),Z2018,Z2018⟩,Z2769,Z3818⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25683 ok25683)
