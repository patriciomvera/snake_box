import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s28796 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408249) (lf 1153025969217847332) (lf 90117)) (node (lf 101716705222823) (lf 1080966174814896186) (lf 101716705222823) (lf 101716705222823)) (node (lf 8412670170696942895236) (lf 900814491527741484) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 128108474212521) (lf 1099000916437008432) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 110512261177481) (lf 878301993499017246) (lf 1044931877553012784) (lf 110512261177481)) (node (lf 25841409253391) (lf 837753097467314200) (lf 25841409253391) (lf 25841409253391)) (node (lf 1712209) (lf 1080963973643862070) (lf 1712209) (lf 1712209)) (node (lf 13577312604388730732592) (lf 127552476479496) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1220755) (lf 864793387331960867) (lf 8781713156148537688168) (lf 1220755)) (node (lf 134152365310100) (lf 8855211861385427648542) (lf 134152365310100) (lf 134152365310100)) (node (lf 8120901705) (lf 116562057953358) (lf 8120901705) (lf 8120901705)) (node (lf 25636487230) (lf 114359142055956) (lf 25636487230) (lf 25636487230))) (node (node (lf 999886538786652302) (lf 819738704729260056) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 4094124077) (lf 7084369471799921393704) (lf 4094124077) (lf 4094124077)) (node (lf 1925349) (lf 14966980688) (lf 1925349) (lf 1925349)) (node (lf 3178809) (lf 13153894460) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1335435) (lf 3383707) (lf 8560081975002093977638) (lf 1335435)) (node (lf 8560118009301034107016) (lf 14228258892) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 99135754527527676485877828) (lf 100060658843694) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16040943819) (lf 140749837066296) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 864783498371137576) (lf 8781713125362212110384) (lf 11476885643)) (node (lf 62125695672361) (lf 7084387477402337886232) (lf 62125695672361) (lf 62125695672361)) (node (lf 123709085573265) (lf 8265042167208377647162) (lf 123709085573265) (lf 123709085573265)) (node (lf 141303419314385) (lf 7231889363602151653384) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671562903) (lf 900827140743299136) (lf 10671562903) (lf 10671562903)) (node (lf 135802505322675) (lf 8855256897381701435422) (lf 135802505322675) (lf 135802505322675)) (node (lf 1558296054108602394) (lf 1044957718224109576) (lf 1558296054108602394) (lf 1558296054108602394)) (node (lf 3482023) (lf 93469628776486) (lf 3482023) (lf 3482023))) (node (node (lf 88255274378863047984037892) (lf 86871082893342) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576082975) (lf 864783495485456424) (lf 34638576082975) (lf 34638576082975)) (node (lf 7315726437) (lf 1044957720103157796) (lf 7315726437) (lf 7315726437)) (node (lf 3195205) (lf 127557308317776) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1351813) (lf 102264245534755) (lf 8707664936990316838954) (lf 1351813)) (node (lf 26941055131685) (lf 711652307095502872) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560262138234951729288) (lf 1008911876090232878) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1080994218402152620) (lf 1004417078864248894) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 87420906365063) (lf 116561320181804) (lf 1153051259327840312) (lf 87420906365063)) (node (lf 132503030800529) (lf 8265042148516679974936) (lf 132503030800529) (lf 132503030800529)) (node (lf 9003002018649834406084) (lf 8855337980866691924032) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121131109) (lf 1062924286098374664) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330573028832560988168) (lf 1008916280780783688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524279021593) (lf 8855337962174994251806) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956932425629850) (lf 122605076447246) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3359007) (lf 104465013653546) (lf 3359007) (lf 3359007))) (node (node (lf 100616656707719) (lf 1080956279210246184) (lf 100616656707719) (lf 100616656707719)) (node (lf 105015844192414) (lf 94563100639276) (lf 105015844192414) (lf 105015844192414)) (node (lf 15906676901) (lf 1044957720237375526) (lf 15906676901) (lf 15906676901)) (node (lf 3359063) (lf 747687702123823140) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11208417415) (lf 89620398587928) (lf 8560226092389193351210) (lf 11208417415)) (node (lf 11879686309) (lf 954855490180153368) (lf 11879686309) (lf 11879686309)) (node (lf 12249124504285802504266) (lf 131955623329838) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 131407344877774) (lf 1099005867393450088) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 114910844559503) (lf 123158389325870) (lf 140753461166140) (lf 114910844559503)) (node (lf 12550824083) (lf 6862945487022662680606) (lf 12550824083) (lf 12550824083)) (node (lf 2023641) (lf 116561654939720) (lf 2023641) (lf 2023641)) (node (lf 13872496543863466164312) (lf 114358739402766) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1532059) (lf 123159530176579) (lf 1532059) (lf 1532059)) (node (lf 34638710399019) (lf 7379472340983537303592) (lf 34638710399019) (lf 34638710399019)) (node (lf 193520556769360) (lf 140752454844436) (lf 193520556769360) (lf 193520556769360)) (node (lf 3326247) (lf 134152230699056) (lf 3326247) (lf 3326247))) (node (node (lf 31338833174537) (lf 14228258862) (lf 31338833174537) (lf 31338833174537)) (node (lf 140750441922744) (lf 954865387127128108) (lf 140750441922744) (lf 140750441922744)) (node (lf 66527500755017) (lf 1099000916034355242) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178857) (lf 8707655926492527198244) (lf 3178857) (lf 3178857))))) (node (node (node (node (lf 155659) (lf 3506553) (lf 8707800041680603316260) (lf 155659)) (node (lf 101716705222821) (lf 927847086018904128) (lf 101716705222821) (lf 101716705222821)) (node (lf 13893181639) (lf 1080958476085723180) (lf 13893181639) (lf 13893181639)) (node (lf 1049465172316979368) (lf 1004410480989077554) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7379454313395251101828) (lf 107212987531294) (lf 140749300006960) (lf 7379454313395251101828)) (node (lf 61026049810447) (lf 927825091356901400) (lf 61026049810447) (lf 61026049810447)) (node (lf 53331750412361) (lf 116560447340598) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192107185) (lf 6125057697579801018376) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14295441557) (lf 900827140340645946) (lf 14295441557) (lf 14295441557)) (node (lf 31339772796967) (lf 864777994169073694) (lf 31339772796967) (lf 31339772796967)) (node (lf 14564368585) (lf 1004380791356112904) (lf 14564368585) (lf 14564368585)) (node (lf 17248944352) (lf 8707691946493453205524) (lf 17248944352) (lf 17248944352))) (node (node (lf 8191210140077751713934) (lf 927825095786348568) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 35738356244535) (lf 8855256902879259574312) (lf 35738356244535) (lf 35738356244535)) (node (lf 1925351) (lf 15973736558) (lf 1925351) (lf 1925351)) (node (lf 3391803) (lf 15972810812) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3506559) (lf 882796790993616934) (lf 1089541)) (node (lf 90068884532267570048622626) (lf 116562058149966) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 128106595147973) (lf 100063611633710) (lf 128106595147973) (lf 128106595147973)) (node (lf 9224444023324234301610) (lf 116011630624828) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1417355) (lf 1080971124227833896) (lf 1062947375842558002) (lf 1417355)) (node (lf 91882494649641645491191848) (lf 954865385784950808) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 132505178546321) (lf 1080966172667117626) (lf 132505178546321) (lf 132505178546321)) (node (lf 9445818464107210014928) (lf 1153014972222357512) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 12282159251) (lf 116561117970467) (lf 12282159251) (lf 12282159251)) (node (lf 9076626847213796245654) (lf 8264979101420431556638) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 2056413) (lf 1098994316682887176) (lf 2056413) (lf 2056413)) (node (lf 3293449) (lf 104464745218086) (lf 3293449) (lf 3293449))) (node (node (lf 125905692598437) (lf 1080950781652107294) (lf 125905692598437) (lf 125905692598437)) (node (lf 4228309039) (lf 1008898681950797864) (lf 4228309039) (lf 4228309039)) (node (lf 7852630117) (lf 140751649669156) (lf 7852630117) (lf 7852630117)) (node (lf 3342661) (lf 129757942218856) (lf 3342661) (lf 3342661)))) (node (node (node (lf 13221798021) (lf 109964250185800) (lf 882798990016872490) (lf 13221798021)) (node (lf 59926403964965) (lf 7379409281792660979736) (lf 59926403964965) (lf 59926403964965)) (node (lf 5302231115) (lf 116561654906926) (lf 5302231115) (lf 5302231115)) (node (lf 1957999) (lf 1099000917376532542) (lf 1957999) (lf 1957999))) (node (node (lf 113810124955783) (lf 94568939716652) (lf 1044942872669356092) (lf 113810124955783)) (node (lf 1080961228892078224) (lf 1080947480969445400) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 729159) (lf 1008911876090331200) (lf 729159) (lf 729159)) (node (lf 134706416615636) (lf 8560145008904202862600) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 972861642219094152) (lf 14227701795) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12416639145) (lf 1080950779504328734) (lf 12416639145) (lf 12416639145)) (node (lf 761933) (lf 1044957718626762766) (lf 761933) (lf 761933)) (node (lf 3490079) (lf 129753781469226) (lf 3490079) (lf 3490079))) (node (node (lf 1035927981128999074) (lf 900814493138354220) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 35738356228145) (lf 1080958476085477420) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892455) (lf 1098994318696153126) (lf 1892455) (lf 1892455)) (node (lf 3391835) (lf 6789167521225479897124) (lf 3391835) (lf 3391835)))) (node (node (node (lf 40134926082057) (lf 864780748853870616) (lf 1153049059365027882) (lf 40134926082057)) (node (lf 1062946280693907620) (lf 774702701878804504) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12322785372643846045710) (lf 837769591349788726) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 62129856946225) (lf 140753327775852) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 936845489248256136) (lf 13087211566) (lf 8707908142365311565886) (lf 936845489248256136)) (node (lf 12416606357) (lf 8264898036627138740254) (lf 12416606357) (lf 12416606357)) (node (lf 1728663) (lf 1008922878186094664) (lf 1728663) (lf 1728663)) (node (lf 13872496542763149099064) (lf 8560027918612425900046) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 12550627475) (lf 14228414584) (lf 12550627475) (lf 12550627475)) (node (lf 11584834534455803985946) (lf 8855211866882985787432) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 1013431976714764496) (lf 14966669354) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3309867) (lf 127555295051826) (lf 3309867) (lf 3309867))) (node (node (lf 26940786647049) (lf 864791193677463606) (lf 26940786647049) (lf 26940786647049)) (node (lf 581699) (lf 7379562415175108132908) (lf 581699) (lf 581699)) (node (lf 62129453998121) (lf 1004403883784994864) (lf 62129453998121) (lf 62129453998121)) (node (lf 3342701) (lf 8560118002699601379364) (lf 3342701) (lf 3342701))))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1153049058962374692) (lf 1204357)) (node (lf 128105521160357) (lf 105562780926016) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893165191) (lf 8855364991469339918380) (lf 13893165191) (lf 13893165191)) (node (lf 7449976939) (lf 116010825252920) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885804043) (lf 1008913529518686238) (lf 8560172052492199690288) (lf 2885804043)) (node (lf 91277957943849737030778894) (lf 83570937151512) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 62127843418185) (lf 7379562422871689527354) (lf 62127843418185) (lf 62127843418185)) (node (lf 141303419363505) (lf 7231862342004387381256) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1220741) (lf 116560715268131) (lf 1220741) (lf 1220741)) (node (lf 93696104703966975552176150) (lf 1008893184392413214) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 14564270233) (lf 1004393985495842824) (lf 14564270233) (lf 14564270233)) (node (lf 141303352131776) (lf 101166076067876) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 417827) (lf 83572548370456) (lf 417827) (lf 417827)) (node (lf 35738356211743) (lf 837761894768394280) (lf 35738356211743) (lf 35738356211743)) (node (lf 1990891) (lf 1004396186398179364) (lf 1990891) (lf 1990891)) (node (lf 3277117) (lf 114361960628286) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2483200005) (lf 89620802043934) (lf 6789194546121779052586) (lf 2483200005)) (node (lf 102815948431499) (lf 123159530569824) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912455598217) (lf 116560715268142) (lf 114912455598217) (lf 114912455598217)) (node (lf 7584194605) (lf 127558314950716) (lf 7584194605) (lf 7584194605))) (node (node (lf 1417349) (lf 864785697394393132) (lf 1062950674377441336) (lf 1417349)) (node (lf 106114751766697) (lf 7379562404179991855128) (lf 106114751766697) (lf 106114751766697)) (node (lf 8855446076609906933904) (lf 1080980471284629562) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9445818463007429755056) (lf 8560081958509419560968) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 6715326495144419672198) (lf 1008913531800387648) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953558553) (lf 864777994974527518) (lf 35737953558553) (lf 35737953558553)) (node (lf 2056415) (lf 1004392886386851854) (lf 2056415) (lf 2056415)) (node (lf 3178773) (lf 129753513033766) (lf 3178773) (lf 3178773))) (node (node (lf 15369347237) (lf 819747500822282280) (lf 15369347237) (lf 15369347237)) (node (lf 106115691405471) (lf 1008922876038610984) (lf 106115691405471) (lf 106115691405471)) (node (lf 7852564517) (lf 1004399485067329574) (lf 7852564517) (lf 7852564517)) (node (lf 3457353) (lf 130857722298476) (lf 3457353) (lf 3457353)))) (node (node (node (lf 2617368583) (lf 123158389719136) (lf 1071950177185005610) (lf 2617368583)) (node (lf 59927477755949) (lf 8855148807692109463576) (lf 59927477755949) (lf 59927477755949)) (node (lf 13893197963) (lf 14227701806) (lf 13893197963) (lf 13893197963)) (node (lf 7449731119) (lf 1099000917779185732) (lf 7449731119) (lf 7449731119))) (node (node (lf 927828394321764490) (lf 109962102112302) (lf 1062963868517138492) (lf 927828394321764490)) (node (lf 1466419) (lf 1008922874964869144) (lf 1466419) (lf 1466419)) (node (lf 679959) (lf 927847084408291392) (lf 679959) (lf 679959)) (node (lf 974963) (lf 8707800026287440527368) (lf 974963) (lf 974963))) (node (node (lf 972878684850651272) (lf 123156241842252) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 101717107875993) (lf 1080980469405581342) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843423) (lf 9932791828) (lf 1843423) (lf 1843423)) (node (lf 3227941) (lf 101166881374256) (lf 3227941) (lf 3227941))) (node (node (lf 1384489) (lf 1008900884195442732) (lf 1384489) (lf 1384489)) (node (lf 1441187619047702576) (lf 7379517379178834346028) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 16040927463) (lf 1004403883382341674) (lf 16040927463) (lf 16040927463)) (node (lf 3440993) (lf 8560054952304818077732) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92918464454791) (lf 116561320017944) (lf 828759092486406192) (lf 92918464454791)) (node (lf 61026184060971) (lf 7379472332187444281368) (lf 61026184060971) (lf 61026184060971)) (node (lf 131405666967695) (lf 954868686333149238) (lf 131405666967695) (lf 131405666967695)) (node (lf 62129722695761) (lf 639585917903945736) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 12013707411) (lf 927841589735833654) (lf 8707800059272789360708) (lf 12013707411)) (node (lf 16443138197) (lf 6715389548831227346974) (lf 16443138197) (lf 16443138197)) (node (lf 2023623) (lf 1080973869785677896) (lf 2023623) (lf 2023623)) (node (lf 7852630077) (lf 140747018305550) (lf 7852630077) (lf 7852630077))) (node (node (lf 14765211796) (lf 1080987068958376032) (lf 14765211796) (lf 14765211796)) (node (lf 138001260109995) (lf 864783491727212584) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 14161477688) (lf 843877) (lf 843877)) (node (lf 3211569) (lf 104465953177656) (lf 3211569) (lf 3211569))) (node (node (lf 57727112224777) (lf 1008906381753581622) (lf 57727112224777) (lf 57727112224777)) (node (lf 1613893) (lf 8265006130714777223212) (lf 1613893) (lf 1613893)) (node (lf 108807751456828358694338600) (lf 950367285326413872) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3441009) (lf 882795691481989156) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 1204359) (lf 3473789) (lf 765703200144965670) (lf 1204359)) (node (lf 6789194545579406164104) (lf 1008916277358231624) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 57729796874309) (lf 1008900882584829996) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846266603) (lf 1062965522885083192) (lf 16846266603) (lf 16846266603))) (node (node (lf 1663115) (lf 774711505823563816) (lf 8781587024572645507120) (lf 1663115)) (node (lf 62125695688749) (lf 819738700165857304) (lf 62125695688749) (lf 62125695688749)) (node (lf 123709085573321) (lf 8855301948771138011194) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507057856689) (lf 747672308961034248) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 2080579607) (lf 1008913531397734458) (lf 2080579607) (lf 2080579607)) (node (lf 135802505339063) (lf 7379517371482252951582) (lf 135802505339063) (lf 135802505339063)) (node (lf 761883) (lf 116007604027400) (lf 761883) (lf 761883)) (node (lf 3260675) (lf 114360215797796) (lf 3260675) (lf 3260675))) (node (node (lf 1466531) (lf 819742003264143390) (lf 1466531) (lf 1466531)) (node (lf 4362592287) (lf 837761897721184296) (lf 4362592287) (lf 4362592287)) (node (lf 1990819) (lf 1004403882979688484) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 134153170223166) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000343173) (lf 94568939913260) (lf 8560081977201117233194) (lf 10000343173)) (node (lf 1053936882281627786) (lf 123154966970464) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 128107132035209) (lf 900825483422728238) (lf 128107132035209) (lf 128107132035209)) (node (lf 132507057873069) (lf 130856849883196) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 43433863667727) (lf 107213927055404) (lf 8560226100085774745656) (lf 43433863667727)) (node (lf 132504104607917) (lf 8855301930079440338968) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728707) (lf 1080966173204283450) (lf 1728707) (lf 1728707)) (node (lf 16846332147) (lf 8707691939896383438856) (lf 16846332147) (lf 16846332147))) (node (node (lf 10330428896601853558792) (lf 109964249628744) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279136281) (lf 8855301933377975222302) (lf 66524279136281) (lf 66524279136281)) (node (lf 1728667) (lf 1004399483456716814) (lf 1728667) (lf 1728667)) (node (lf 3424537) (lf 96768432144426) (lf 3424537) (lf 3424537))) (node (node (lf 88858040197222780681601030) (lf 92368641032232) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 105565935583414) (lf 819749693805674540) (lf 105565935583414) (lf 105565935583414)) (node (lf 15638241477) (lf 122606687060006) (lf 15638241477) (lf 15638241477)) (node (lf 3359055) (lf 17181868148) (lf 3359055) (lf 3359055)))) (node (node (node (lf 13355786375) (lf 10939924600) (lf 8781505956480817807402) (lf 13355786375)) (node (lf 130304007577771) (lf 6862945483724127797272) (lf 130304007577771) (lf 130304007577771)) (node (lf 59928820162629) (lf 1008919572671741998) (lf 59928820162629) (lf 59928820162629)) (node (lf 1080995317913796814) (lf 1062977069569114216) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 11879456911) (lf 113262784528430) (lf 140753058463804) (lf 11879456911)) (node (lf 11289920815357025861650) (lf 1080947481506611224) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12618104419557378146326) (lf 8855446067257749012544) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 16577781943) (lf 96766553096206) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959676955) (lf 116562058567758) (lf 3959676955) (lf 3959676955)) (node (lf 106115288604825) (lf 1080950780041494558) (lf 106115288604825) (lf 106115288604825)) (node (lf 1585320401323098192) (lf 1004407180440879124) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3162407) (lf 114361021104176) (lf 3162407) (lf 3162407))) (node (node (lf 57727112241189) (lf 102264245534766) (lf 57727112241189) (lf 57727112241189)) (node (lf 141300197744817) (lf 8855256905078282829868) (lf 141300197744817) (lf 141300197744817)) (node (lf 16577781927) (lf 1004417077522071594) (lf 16577781927) (lf 16577781927)) (node (lf 3539297) (lf 792723698397610020) (lf 3539297) (lf 3539297)))) (node (node (node (lf 84122371432581) (lf 774708756708950046) (lf 8707691961886615994416) (lf 84122371432581)) (node (lf 34637904994319) (lf 8264916047727113371672) (lf 34637904994319) (lf 34637904994319)) (node (lf 8191291231262545068174) (lf 954873084379725878) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13577312605488510992464) (lf 96766150443016) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 151734014066692) (lf 1008913531129298998) (lf 8781695128555888640080) (lf 151734014066692)) (node (lf 16443023509) (lf 774706002426953758) (lf 16443023509) (lf 16443023509)) (node (lf 1777753) (lf 14228062284) (lf 1777753) (lf 1777753)) (node (lf 208914457788476) (lf 93468420816916) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 1288063580369010702) (lf 711652313672171544) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1126004372998013082) (lf 1008898681950552104) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 942183) (lf 1826876) (lf 942183) (lf 942183)) (node (lf 3277107) (lf 129754720993336) (lf 3277107) (lf 3277107))) (node (node (lf 57728185999369) (lf 900822189719748666) (lf 57728185999369) (lf 57728185999369)) (node (lf 117111478853765) (lf 7600959372857044434988) (lf 117111478853765) (lf 117111478853765)) (node (lf 132506789404841) (lf 1062972119417978928) (lf 132506789404841) (lf 132506789404841)) (node (lf 3178869) (lf 1071946878650122276) (lf 3178869) (lf 3178869)))))) (node (node (node (node (node (lf 155653) (lf 3424633) (lf 7674728330355460833316) (lf 155653)) (node (lf 97318121824393) (lf 102264246042682) (lf 97318121824393) (lf 97318121824393)) (node (lf 1026937276495052932) (lf 927836086473424940) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132506789159081) (lf 140752455073840) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 110512261243017) (lf 878307491057238046) (lf 1062946276330930224) (lf 110512261243017)) (node (lf 61026049810471) (lf 864774695634190360) (lf 61026049810471) (lf 61026049810471)) (node (lf 44535523156041) (lf 954876382914658358) (lf 44535523156041) (lf 44535523156041)) (node (lf 132507192107241) (lf 129751499767816) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408787) (lf 864793393975787578) (lf 9003074085033454960744) (lf 14295408787)) (node (lf 134152767963284) (lf 774706005379743774) (lf 134152767963284) (lf 134152767963284)) (node (lf 5973286937) (lf 1080987070099226720) (lf 5973286937) (lf 5973286937)) (node (lf 210014640652350) (lf 127553281785876) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 999903581552459926) (lf 837753103238774808) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362575917) (lf 819747496258879528) (lf 4362575917) (lf 4362575917)) (node (lf 1990885) (lf 15571083368) (lf 1990885) (lf 1990885)) (node (lf 3211577) (lf 13959299132) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1597579) (lf 3408255) (lf 7010564480006927826982) (lf 1597579)) (node (lf 1400875) (lf 123154966773836) (lf 1400875) (lf 1400875)) (node (lf 99135754527523827993837576) (lf 927841584031383598) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040943787) (lf 140751649833016) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624500363) (lf 900827139132686376) (lf 9003074054247129382960) (lf 13624500363)) (node (lf 62126769446957) (lf 7379535382582227583000) (lf 62126769446957) (lf 62126769446957)) (node (lf 132505178595473) (lf 900822188109135930) (lf 132505178595473) (lf 132505178595473)) (node (lf 141303419314353) (lf 7674611221371986198536) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 10268893319) (lf 105564055633984) (lf 10268893319) (lf 10268893319)) (node (lf 7010591510958326464662) (lf 7084387480700872769566) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827037) (lf 1062965519663857672) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 96768163708966) (lf 3514795) (lf 3514795))) (node (node (lf 10773348921001831055364) (lf 927828394321231902) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 4228341807) (lf 7600959370658021179432) (lf 4228341807) (lf 4228341807)) (node (lf 7852597349) (lf 1062965521542905892) (lf 7852597349) (lf 7852597349)) (node (lf 3227973) (lf 129756331606096) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1613957) (lf 107214867136570) (lf 828755793951522858) (lf 1613957)) (node (lf 33538393350187) (lf 6715326495137909162008) (lf 33538393350187) (lf 33538393350187)) (node (lf 8560262142083443769480) (lf 1080969471201902638) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131957302050988) (lf 1044957721847988286) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 113809185431687) (lf 1008900885470511148) (lf 1062953972912341052) (lf 113809185431687)) (node (lf 132504104607889) (lf 900803496411463704) (lf 132504104607889) (lf 132504104607889)) (node (lf 8117540287063797563540) (lf 900825486644019264) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 1675405039932162148) (lf 1071931485487333384) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10330573028832560971784) (lf 1080973874818842696) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 11511056563710617518104) (lf 900806794946347038) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1810525) (lf 1004407180038225934) (lf 1810525) (lf 1810525)) (node (lf 3408159) (lf 107763548586026) (lf 3408159) (lf 3408159))) (node (node (lf 127005875314855) (lf 92368641392680) (lf 127005875314855) (lf 127005875314855)) (node (lf 1581121) (lf 927836086473179180) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 1062965521677123622) (lf 16443547845) (lf 16443547845)) (node (lf 3424599) (lf 7010510435711887654948) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13356032135) (lf 107212584632344) (lf 8707800044979138199594) (lf 13356032135)) (node (lf 130304007577765) (lf 8264898033328603856920) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249124504285802504260) (lf 14228062254) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 1974385) (lf 140753059438696) (lf 1974385) (lf 1974385))) (node (node (lf 11879456905) (lf 131952334995502) (lf 7674728344649111994430) (lf 11879456905)) (node (lf 16308986035) (lf 7084306415907579953182) (lf 16308986035) (lf 16308986035)) (node (lf 1777815) (lf 1008916274136842312) (lf 1777815) (lf 1777815)) (node (lf 13872496543863466164280) (lf 129751902421006) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10671579283) (lf 123159530987616) (lf 10671579283) (lf 10671579283)) (node (lf 33539064487979) (lf 774711499985092648) (lf 33539064487979) (lf 33539064487979)) (node (lf 141302345474257) (lf 14966620196) (lf 141302345474257) (lf 141302345474257)) (node (lf 3162411) (lf 17181311024) (lf 3162411) (lf 3162411))) (node (node (lf 57728185999399) (lf 131951059927086) (lf 57728185999399) (lf 57728185999399)) (node (lf 140750441922736) (lf 8264979109117012951084) (lf 140750441922736) (lf 140750441922736)) (node (lf 66527500738633) (lf 140752455024682) (lf 66527500738633) (lf 66527500738633)) (node (lf 3309929) (lf 1153018272636338212) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3539321) (lf 1153035864822644772) (lf 77978150488493595035746308)) (node (lf 97318121808009) (lf 116561118625856) (lf 97318121808009) (lf 97318121808009)) (node (lf 15503794375) (lf 94566053675052) (lf 15503794375) (lf 15503794375)) (node (lf 1080992019110232232) (lf 1062965522482430002) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 7379454317793767399558) (lf 927848736225869854) (lf 8707718983484380266544) (lf 7379454317793767399558)) (node (lf 61027123585063) (lf 116558433468440) (lf 61027123585063) (lf 61027123585063)) (node (lf 62127843434569) (lf 8855446061760190873654) (lf 62127843434569) (lf 62127843434569)) (node (lf 141303419363561) (lf 6272631650169745866760) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876933) (lf 102265520750650) (lf 10268876933) (lf 10268876933)) (node (lf 34638441930791) (lf 900806791724908574) (lf 34638441930791) (lf 34638441930791)) (node (lf 14564368537) (lf 1004384089891045384) (lf 14564368537) (lf 14564368537)) (node (lf 17248944320) (lf 91270471270436) (lf 17248944320) (lf 17248944320))) (node (node (lf 303139) (lf 116558434271256) (lf 303139) (lf 303139)) (node (lf 35738356244511) (lf 819747499211669544) (lf 35738356244511) (lf 35738356244511)) (node (lf 1990887) (lf 16376389748) (lf 1990887) (lf 1990887)) (node (lf 3522875) (lf 16375513148) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1409359877) (lf 3539327) (lf 140748628918310) (lf 1409359877)) (node (lf 90068884478223274941366282) (lf 1008919575893114958) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128107132035271) (lf 864793387331960878) (lf 128107132035271) (lf 128107132035271)) (node (lf 1941613) (lf 122608700391484) (lf 1941613) (lf 1941613))) (node (node (lf 1187973) (lf 94568939110444) (lf 8707718984583891894322) (lf 1187973)) (node (lf 11216124826914795126824) (lf 8264979098121896673304) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132506252353681) (lf 102262635069498) (lf 132506252353681) (lf 132506252353681)) (node (lf 8892402629997261095088) (lf 792708305234821128) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 10671546503) (lf 116561118781504) (lf 10671546503) (lf 10671546503)) (node (lf 9076653869361651826838) (lf 8855274911780210950174) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1810587) (lf 1099000913752653832) (lf 1810587) (lf 1810587)) (node (lf 3326217) (lf 107763280150566) (lf 3326217) (lf 3326217))) (node (node (lf 11342749829) (lf 86871083253790) (lf 11342749829) (lf 11342749829)) (node (lf 4228309023) (lf 1080956277062467624) (lf 4228309023) (lf 4228309023)) (node (lf 7315693637) (lf 140752454975524) (lf 7315693637) (lf 7315693637)) (node (lf 3293511) (lf 130857453863016) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1105927) (lf 13087408204) (lf 936842186350624810) (lf 1105927)) (node (lf 59927477723179) (lf 711652309108768792) (lf 59927477723179) (lf 59927477723179)) (node (lf 5167996939) (lf 1008916274136809518) (lf 5167996939) (lf 5167996939)) (node (lf 7584211023) (lf 140751649882174) (lf 7584211023) (lf 7584211023))) (node (node (lf 711647915559436422) (lf 107214597963822) (lf 1071964470836232252) (lf 711647915559436422)) (node (lf 1080969475564863632) (lf 83570937397272) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 974937) (lf 1080969471202000960) (lf 974937) (lf 974937)) (node (lf 2023543) (lf 1153025967338799112) (lf 2023543) (lf 2023543))) (node (node (lf 972878684850667668) (lf 14228414540) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12416639129) (lf 86869472280606) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 1062972117136277518) (lf 15101305045) (lf 15101305045)) (node (lf 3522847) (lf 130853293113386) (lf 3522847) (lf 3522847))) (node (node (lf 1035920284480454790) (lf 94567664287788) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 35738222010417) (lf 94566053429292) (lf 35738222010417) (lf 35738222010417)) (node (lf 7449944167) (lf 1099000915765919782) (lf 7449944167) (lf 7449944167)) (node (lf 3318163) (lf 765702100633337892) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205152082650513412) (lf 878307490654584856) (lf 8781713122063677227050) (lf 9740205152082650513412)) (node (lf 26941189349415) (lf 6715389545532692463640) (lf 26941189349415) (lf 26941189349415)) (node (lf 12322920481182758551566) (lf 954865387798216758) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 62129856913489) (lf 140753327874156) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3422724115) (lf 837769597188259894) (lf 1153049060707205182) (lf 3422724115)) (node (lf 16443187379) (lf 8855193846986918133790) (lf 16443187379) (lf 16443187379)) (node (lf 1827015) (lf 1080980472224153672) (lf 1827015) (lf 1827015)) (node (lf 16846315707) (lf 765690006005432334) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 14228676728) (lf 12550627467) (lf 12550627467)) (node (lf 105015911276715) (lf 774711502937882664) (lf 105015911276715) (lf 105015911276715)) (node (lf 1153045214564942040) (lf 14161412144) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326251) (lf 129754318340146) (lf 3326251) (lf 3326251))) (node (node (lf 57727649128485) (lf 900819990696493110) (lf 57727649128485) (lf 57727649128485)) (node (lf 1614019) (lf 864785691555921964) (lf 1614019) (lf 1614019)) (node (lf 66527500509225) (lf 116010288382000) (lf 66527500509225) (lf 66527500509225)) (node (lf 3285391) (lf 8707691955289546227748) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 8781713118765142343716) (lf 1335429)) (node (lf 128104447385737) (lf 109960827076680) (lf 128104447385737) (lf 128104447385737)) (node (lf 8486430125394151096454) (lf 1008922876307046444) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742763) (lf 122607895019576) (lf 7315742763) (lf 7315742763))) (node (node (lf 1171595) (lf 1080953531370700830) (lf 1153029268558086192) (lf 1171595)) (node (lf 1450033) (lf 6863008534118911098904) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 864793388137316410) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507191877809) (lf 8560027915313891016712) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14295408773) (lf 116561320296506) (lf 14295408773) (lf 14295408773)) (node (lf 93696104730989123407757334) (lf 1080950779504082974) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1008925627771322520) (lf 1004396184519131144) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 141303352131776) (lf 11006345252) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 1351843) (lf 756691608480841758) (lf 1351843) (lf 1351843)) (node (lf 4362592311) (lf 954865386858692648) (lf 4362592311) (lf 4362592311)) (node (lf 1925315) (lf 950356289404665892) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 127556100358206) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 107212988088350) (lf 792726996932493354) (lf 4630683653)) (node (lf 129205167038635) (lf 131955623592048) (lf 129205167038635) (lf 129205167038635)) (node (lf 128106595131529) (lf 1008908577555300398) (lf 128106595131529) (lf 128106595131529)) (node (lf 62129722466349) (lf 129756532932668) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 94567664795780) (lf 878307491996762156) (lf 8707718987882426777656) (lf 94567664795780)) (node (lf 97318390276241) (lf 864774696439644184) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080987069898621072) (lf 116560715776058) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1990771) (lf 8707655911099364409352) (lf 1990771) (lf 1990771))) (node (node (lf 1253401) (lf 1080969474624847936) (lf 1253401) (lf 1253401)) (node (lf 66524816023607) (lf 7600923336363444011038) (lf 66524816023607) (lf 66524816023607)) (node (lf 1826971) (lf 1004393985898496014) (lf 1826971) (lf 1826971)) (node (lf 3277077) (lf 130853024677926) (lf 3277077) (lf 3277077))) (node (node (lf 8412490009117514285188) (lf 837761899331797032) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 106115691372703) (lf 1080980470076669992) (lf 106115691372703) (lf 106115691372703)) (node (lf 6778560549) (lf 1004400584578973734) (lf 6778560549) (lf 6778560549)) (node (lf 3490121) (lf 134156257230956) (lf 3490121) (lf 3490121)))) (node (node (node (lf 9597689991) (lf 131951059927075) (lf 1098971775351881770) (lf 9597689991)) (node (lf 59927477723173) (lf 6346436649659320827928) (lf 59927477723173) (lf 59927477723173)) (node (lf 1053955576127045770) (lf 123151745384494) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110620845065368920025317422) (lf 1062972121565462608) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 927828394321764486) (lf 109964249595950) (lf 1071971067906097212) (lf 927828394321764486)) (node (lf 11289668611578869858322) (lf 1080980469002928152) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 974919) (lf 1008922877649223744) (lf 974919) (lf 974919)) (node (lf 974951) (lf 1153035862943596552) (lf 974951) (lf 974951))) (node (node (lf 1269787) (lf 123158389325900) (lf 1269787) (lf 1269787)) (node (lf 12953526441) (lf 116558836727838) (lf 12953526441) (lf 12953526441)) (node (lf 1827023) (lf 1004393986301149204) (lf 1827023) (lf 1827023)) (node (lf 3260709) (lf 11811651632) (lf 3260709) (lf 3260709))) (node (node (lf 26940786663461) (lf 1080958478233501740) (lf 26940786663461) (lf 26940786663461)) (node (lf 1441187619047669808) (lf 819749695282135084) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577798375) (lf 122606955495466) (lf 16577798375) (lf 16577798375)) (node (lf 3473761) (lf 8707628904894762926116) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110510650499207) (lf 1008913529116033048) (lf 7231952435987167510576) (lf 110510650499207)) (node (lf 34637904994343) (lf 774702703892070424) (lf 34637904994343) (lf 34637904994343)) (node (lf 131405532717199) (lf 8855301946572114755638) (lf 131405532717199) (lf 131405532717199)) (node (lf 62129722695729) (lf 90169080578056) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 927848737836482614) (lf 1153035866970128452) (lf 12013723795)) (node (lf 12416491669) (lf 6862963501421172195358) (lf 12416491669) (lf 12416491669)) (node (lf 1630359) (lf 116562057609292) (lf 1630359) (lf 1630359)) (node (lf 208914994790492) (lf 8781505941087655018510) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 1302559) (lf 123158389522528) (lf 1302559) (lf 1302559)) (node (lf 855786745484361882) (lf 92364077383720) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 876645) (lf 14966784056) (lf 876645) (lf 876645)) (node (lf 3244337) (lf 107764488110136) (lf 3244337) (lf 3244337))) (node (node (lf 31339370061833) (lf 1080963975791640630) (lf 31339370061833) (lf 31339370061833)) (node (lf 97926681079912863791333380) (lf 8855301941074556616748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 108807751488355205487591464) (lf 1004410480854859824) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3457393) (lf 936838887815741476) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335431) (lf 3506557) (lf 7010528451209908797478) (lf 1335431)) (node (lf 8560118009301034123428) (lf 1080973871396290632) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 44535120437257) (lf 1080958476622889004) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726091) (lf 1071979319209607224) (lf 15906726091) (lf 15906726091))) (node (node (lf 10403045515) (lf 878296496611885096) (lf 1153035865627951152) (lf 10403045515)) (node (lf 35737416622121) (lf 954863186761662488) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178595529) (lf 864793391090106426) (lf 132505178595529) (lf 132505178595529)) (node (lf 141303419347153) (lf 8560036922513145774088) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 3691192343) (lf 1080971125435793466) (lf 3691192343) (lf 3691192343)) (node (lf 135802102669479) (lf 819741998700740638) (lf 135802102669479) (lf 135802102669479)) (node (lf 680011) (lf 122604673794056) (lf 680011) (lf 680011)) (node (lf 3285391) (lf 127554355527716) (lf 3285391) (lf 3285391))) (node (node (lf 1351717) (lf 837756401773658142) (lf 1351717) (lf 1351717)) (node (lf 34638576148527) (lf 864783492532666408) (lf 34638576148527) (lf 34638576148527)) (node (lf 1597603) (lf 116009483075620) (lf 1597603) (lf 1597603)) (node (lf 3506497) (lf 17181425726) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11074084997) (lf 107213927612460) (lf 8707655929791062081578) (lf 11074084997)) (node (lf 8633913990596238000266) (lf 131951059992688) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560262142083443769540) (lf 105558217064494) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507057823917) (lf 134154579509308) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 9961593105863866925062) (lf 116559775629347) (lf 8707800052675719594040) (lf 9961593105863866925062)) (node (lf 132503030833297) (lf 864774699392434200) (lf 132503030833297) (lf 132503030833297)) (node (lf 1990867) (lf 900825483691229248) (lf 1990867) (lf 1990867)) (node (lf 16443662515) (lf 882780298319200264) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 927851487487967304) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35737953443865) (lf 7600959365160463040542) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056395) (lf 1004400582968360974) (lf 2056395) (lf 2056395)) (node (lf 3473689) (lf 97867943788586) (lf 3473689) (lf 3473689))) (node (node (lf 88859811084653856798556166) (lf 927833891879370792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 864796144299327646) (lf 837764092583591980) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15638241445) (lf 1004407181648838694) (lf 15638241445) (lf 15638241445)) (node (lf 3457359) (lf 6272640672762163413028) (lf 3457359) (lf 3457359)))) (node (node (node (lf 10134610055) (lf 13087408248) (lf 7674728333653995716650) (lf 10134610055)) (node (lf 11611234469) (lf 7084306412609045069848) (lf 11611234469) (lf 11611234469)) (node (lf 100344827939109294114947140) (lf 1080977167783411758) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 131957436268774) (lf 1062977070374420584) (lf 131957436268774) (lf 131957436268774))) (node (node (lf 14026940559) (lf 14228414510) (lf 1071986461069115452) (lf 14026940559)) (node (lf 12550856883) (lf 6346436652957855711262) (lf 12550856883) (lf 12550856883)) (node (lf 1777875) (lf 1008911877701107776) (lf 1777875) (lf 1777875)) (node (lf 135805928259766) (lf 9529950222) (lf 135805928259766) (lf 135805928259766))) (node (node (lf 1302683) (lf 1008919579315667022) (lf 1302683) (lf 1302683)) (node (lf 864792845495894168) (lf 6715389554328785485864) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1585320401323098192) (lf 1004410478975811604) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3211559) (lf 127555160834096) (lf 3211559) (lf 3211559))) (node (node (lf 31339370061863) (lf 105562780467246) (lf 31339370061863) (lf 31339370061863)) (node (lf 141300197695665) (lf 7084387488397454164012) (lf 141300197695665) (lf 141300197695665)) (node (lf 15503777959) (lf 1044957720505810986) (lf 15503777959) (lf 15503777959)) (node (lf 3162467) (lf 7010555471708161441828) (lf 3162467) (lf 3162467)))) (node (node (node (lf 92918464454789) (lf 878296495940796446) (lf 855780690384879664) (lf 92918464454789)) (node (lf 61027123601455) (lf 8855211858086892765208) (lf 61027123601455) (lf 61027123601455)) (node (lf 8781650092566125297806) (lf 8265042165009354391606) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13577312605488510992432) (lf 101164197019656) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 10268876947) (lf 1080963977066709046) (lf 1153049061915164752) (lf 10268876947)) (node (lf 101167016476820) (lf 7600833264370896437278) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510288969) (lf 1080987063388209228) (lf 6510288969) (lf 6510288969)) (node (lf 1711431637323710524) (lf 96766955749396) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 1288063580368977934) (lf 756688309945958424) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1126002723126591642) (lf 1080956277062221864) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 942187) (lf 14161526846) (lf 942187) (lf 942187)) (node (lf 3359031) (lf 130854232637496) (lf 3359031) (lf 3359031))) (node (node (lf 97318121824421) (lf 102264245682234) (lf 97318121824421) (lf 97318121824421)) (node (lf 1026937276696404162) (lf 954873083708637228) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 128108608430249) (lf 1071972721602969648) (lf 128108608430249) (lf 128108608430249)) (node (lf 3277173) (lf 140748494700580) (lf 3277173) (lf 3277173)))))) (node (node (node (node (node (lf 90119) (lf 3449251) (lf 8560172045895129923620) (lf 90119)) (node (lf 128104984289447) (lf 900825488254632000) (lf 128104984289447) (lf 128104984289447)) (node (lf 5302198343) (lf 116559775891500) (lf 5302198343) (lf 5302198343)) (node (lf 1080992019110461640) (lf 116010422599730) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 6198790635083801870468) (lf 900809546275553310) (lf 1071953475719888944) (lf 6198790635083801870468)) (node (lf 34637770743823) (lf 900803493190025240) (lf 34637770743823) (lf 34637770743823)) (node (lf 53331750412365) (lf 1008922876978135094) (lf 53331750412365) (lf 53331750412365)) (node (lf 141303419363565) (lf 134149546344456) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10268876933) (lf 864793387533336634) (lf 1153051262549065832) (lf 10268876933)) (node (lf 1499191) (lf 819741997224280094) (lf 1499191) (lf 1499191)) (node (lf 8120901657) (lf 131955623395440) (lf 8120901657) (lf 8120901657)) (node (lf 210014640652350) (lf 129752305074196) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 999903581552459918) (lf 864774701003046936) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 1423172670715281452) (lf 954863187835404328) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1876163) (lf 15839420524) (lf 1876163) (lf 1876163)) (node (lf 3277113) (lf 15570108476) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1597587) (lf 3441023) (lf 8560118003799113007142) (lf 1597587)) (node (lf 32438747504683) (lf 131951059927116) (lf 32438747504683) (lf 32438747504683)) (node (lf 99135754527527676485877768) (lf 116560446799918) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846250155) (lf 140752455139384) (lf 16846250155) (lf 16846250155))) (node (node (lf 1187979) (lf 1008898681950502947) (lf 1153051258790969392) (lf 1187979)) (node (lf 62126769446953) (lf 837753098675372056) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353737) (lf 116560715415610) (lf 132506252353737) (lf 132506252353737)) (node (lf 132506789224625) (lf 8560054936911655288840) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12282175639) (lf 107215269232704) (lf 12282175639) (lf 12282175639)) (node (lf 9076653869361651925158) (lf 837756397210255390) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1810643) (lf 1062972116733624328) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 101166210285606) (lf 3547567) (lf 3547567))) (node (node (lf 10773348923200854310916) (lf 116558836924446) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 4228341791) (lf 954873083440201768) (lf 4228341791) (lf 4228341791)) (node (lf 7047258181) (lf 1062972118612672548) (lf 7047258181) (lf 7047258181)) (node (lf 3260741) (lf 130855843250256) (lf 3260741) (lf 3260741)))) (node (node (node (lf 11074183301) (lf 105564056191040) (lf 8707691958588081111082) (lf 11074183301)) (node (lf 59926672416811) (lf 6862900447727854010392) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443753096) (lf 105561169854510) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 130307833233580) (lf 1062972120357503038) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 113810124972175) (lf 1008913530458210348) (lf 140750239547452) (lf 113810124972175)) (node (lf 864788446778294416) (lf 116558433714200) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 9003002018649834406036) (lf 927847081589702720) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16443662549) (lf 140746615652360) (lf 16443662549) (lf 16443662549))) (node (node (lf 101715094462601) (lf 109964249989192) (lf 101715094462601) (lf 101715094462601)) (node (lf 11511308769138242404392) (lf 116558836367390) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 6510321741) (lf 1004410478573158414) (lf 6510321741) (lf 6510321741)) (node (lf 3440927) (lf 114360618450986) (lf 3440927) (lf 3440927))) (node (node (lf 127005875298439) (lf 94567664042028) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356260921) (lf 116559775645740) (lf 35738356260921) (lf 35738356260921)) (node (lf 16443547813) (lf 1062972118746890278) (lf 16443547813) (lf 16443547813)) (node (lf 3490135) (lf 8560036937906308562980) (lf 3490135) (lf 3490135)))) (node (node (node (lf 7305658333200028598407) (lf 819744752580083736) (lf 1153035865225297962) (lf 7305658333200028598407)) (node (lf 15906250925) (lf 8855193843688383250456) (lf 15906250925) (lf 15906250925)) (node (lf 61028331806735) (lf 7084387493895012302902) (lf 61028331806735) (lf 61028331806735)) (node (lf 62129856946281) (lf 1071986468652433516) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 14026940553) (lf 131954482479150) (lf 8560172060188781084734) (lf 14026940553)) (node (lf 8929061901273685835922) (lf 7379454321087469649950) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1728711) (lf 1080973869248512072) (lf 1728711) (lf 1728711)) (node (lf 13872496543863466033208) (lf 130851414065166) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 10671579275) (lf 131955623747696) (lf 10671579275) (lf 10671579275)) (node (lf 34638576115755) (lf 954857690277183528) (lf 34638576115755) (lf 34638576115755)) (node (lf 141302345441489) (lf 14966636582) (lf 141302345441489) (lf 141302345441489)) (node (lf 3195179) (lf 11945869362) (lf 3195179) (lf 3195179))) (node (node (lf 57727112241161) (lf 9664659502) (lf 57727112241161) (lf 57727112241161)) (node (lf 140750441873584) (lf 8855274919476792344620) (lf 140750441873584) (lf 140750441873584)) (node (lf 66528037642313) (lf 950357389721616432) (lf 66528037642313) (lf 66528037642313)) (node (lf 3342697) (lf 828752495416639524) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3187075) (lf 8707908128071660404772) (lf 1106053)) (node (lf 128104984289445) (lf 1008911879311720512) (lf 128104984289445) (lf 128104984289445)) (node (lf 13490512007) (lf 954876382243569708) (lf 13490512007) (lf 13490512007)) (node (lf 1080992018976014504) (lf 1071979318806954034) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 7379454317793767399556) (lf 116559172583454) (lf 1153025970023153712) (lf 7379454317793767399556)) (node (lf 61026049777679) (lf 1008889885857529880) (lf 61026049777679) (lf 61026049777679)) (node (lf 62128917192783) (lf 1008906380142968886) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192074417) (lf 6493992579054663139336) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 117108257235077) (lf 107214866579514) (lf 117108257235077) (lf 117108257235077)) (node (lf 34638307680295) (lf 927828389891784734) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101272265) (lf 14966390792) (lf 15101272265) (lf 15101272265)) (node (lf 17248813248) (lf 93469494558756) (lf 17248813248) (lf 17248813248))) (node (node (lf 319523) (lf 1008889889079164952) (lf 319523) (lf 319523)) (node (lf 4362592315) (lf 7084387486198430908456) (lf 4362592315) (lf 4362592315)) (node (lf 1892547) (lf 2097375) (lf 1892547) (lf 1892547)) (node (lf 3178813) (lf 2097212) (lf 3178813) (lf 3178813)))) (node (node (node (lf 2483101701) (lf 89620399390744) (lf 8781505954281794551846) (lf 2483101701)) (node (lf 90068884532266470469812234) (lf 1080977169931173966) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 114912455614601) (lf 900822184887795758) (lf 114912455614601) (lf 114912455614601)) (node (lf 7315742797) (lf 122609505796156) (lf 7315742797) (lf 7315742797))) (node (node (lf 11611021445) (lf 107213926809644) (lf 1153035865762168882) (lf 11611021445)) (node (lf 11216124835161333678120) (lf 8855274908481676066840) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1080987069898670280) (lf 954876383183093818) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 9445818464107209818288) (lf 7231916385199915925512) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12282224791) (lf 116561320345664) (lf 12282224791) (lf 12282224791)) (node (lf 1515577) (lf 837756400163045406) (lf 1515577) (lf 1515577)) (node (lf 1827027) (lf 140752454746120) (lf 1827027) (lf 1827027)) (node (lf 3244303) (lf 114360350015526) (lf 3244303) (lf 3244303))) (node (node (lf 15369314469) (lf 774711504548495400) (lf 15369314469) (lf 15369314469)) (node (lf 4228243487) (lf 954876381975134248) (lf 4228243487) (lf 4228243487)) (node (lf 7315693605) (lf 1004396186532397094) (lf 7315693605) (lf 7315693605)) (node (lf 3375433) (lf 134155988795496) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1006706695) (lf 14228414608) (lf 1044928579018129450) (lf 1006706695)) (node (lf 33538393350181) (lf 954849992621932568) (lf 33538393350181) (lf 33538393350181)) (node (lf 7181295691) (lf 1080973869248479278) (lf 7181295691) (lf 7181295691)) (node (lf 7584210991) (lf 140752455188542) (lf 7584210991) (lf 7584210991))) (node (node (lf 7600770206283894702214) (lf 107214866432046) (lf 140750642249788) (lf 7600770206283894702214)) (node (lf 1080969475564830864) (lf 954876380901392408) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 729111) (lf 105561169952832) (lf 729111) (lf 729111)) (node (lf 991351) (lf 8707745983091911983112) (lf 991351) (lf 991351))) (node (node (lf 7969822186296669536392) (lf 14227701827) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 106115288719529) (lf 954876381304045598) (lf 106115288719529) (lf 106115288719529)) (node (lf 1843421) (lf 1071979316391034894) (lf 1843421) (lf 1843421)) (node (lf 3178789) (lf 134151828045866) (lf 3178789) (lf 3178789))) (node (node (lf 8486322021408760414342) (lf 927836090902626348) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 11806208975238779568176) (lf 6863008545114027376684) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 7047274535) (lf 140752454991910) (lf 7047274535) (lf 7047274535)) (node (lf 3375457) (lf 7010528450110397169700) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605869319544422404) (lf 89620398833688) (lf 9003074050948594499626) (lf 79791760605869319544422404)) (node (lf 34637904994347) (lf 6862963498122637312024) (lf 34637904994347) (lf 34637904994347)) (node (lf 12322920481182758518798) (lf 8264979114614571089974) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 62129856913457) (lf 140753462091886) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10134659219) (lf 878304194132918326) (lf 8781713133058793504830) (lf 10134659219)) (node (lf 12013838485) (lf 756691606870229022) (lf 12013838485) (lf 12013838485)) (node (lf 2023647) (lf 116561655300168) (lf 2023647) (lf 2023647)) (node (lf 16846250171) (lf 1153022669206519822) (lf 16846250171) (lf 16846250171))) (node (node (lf 1269909) (lf 1080987063388209187) (lf 1269909) (lf 1269909)) (node (lf 138001528610995) (lf 819747494782418984) (lf 138001528610995) (lf 138001528610995)) (node (lf 1153045214564942032) (lf 14966718512) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3457327) (lf 17181327410) (lf 3457327) (lf 3457327))) (node (node (lf 31338833158153) (lf 100065222426678) (lf 31338833158153) (lf 31338833158153)) (node (lf 1630403) (lf 7600923344060025405484) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487820872) (lf 122607358148656) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3342703) (lf 1153022670682914852) (lf 3342703) (lf 3342703))))) (node (node (node (node (lf 1597573) (lf 3416479) (lf 1153051257985663012) (lf 1597573)) (node (lf 101716705222793) (lf 927851484065415240) (lf 101716705222793) (lf 101716705222793)) (node (lf 1646665) (lf 1080980470345105452) (lf 1646665) (lf 1646665)) (node (lf 7449960491) (lf 1004407182856798264) (lf 7449960491) (lf 7449960491))) (node (node (lf 1269899) (lf 1080971123556745246) (lf 8560226095687728234544) (lf 1269899)) (node (lf 26941189365801) (lf 7084369463003828371480) (lf 26941189365801) (lf 26941189365801)) (node (lf 62128917192777) (lf 954868686601584698) (lf 62128917192777) (lf 62128917192777)) (node (lf 141303419347177) (lf 8707601867903835865096) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1745045) (lf 1008908577555300387) (lf 1745045) (lf 1745045)) (node (lf 101717107957927) (lf 6863008537417445982238) (lf 101717107957927) (lf 101717107957927)) (node (lf 761939) (lf 1004399483054063624) (lf 761939) (lf 761939)) (node (lf 3162371) (lf 104464611000356) (lf 3162371) (lf 3162371))) (node (node (lf 1368227) (lf 774706006990356510) (lf 1368227) (lf 1368227)) (node (lf 35738356146207) (lf 8264979106917989695528) (lf 35738356146207) (lf 35738356146207)) (node (lf 1925283) (lf 1004399484933111844) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 129755123646526) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4630814725) (lf 92369916657704) (lf 7010555475006696325162) (lf 4630814725)) (node (lf 837764100167843978) (lf 14228258936) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 128107668971721) (lf 1080966172666970158) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315497005) (lf 129757338239036) (lf 7315497005) (lf 7315497005))) (node (node (lf 1171471) (lf 900814494413422636) (lf 8707746009480191049784) (lf 1171471)) (node (lf 132503030833321) (lf 7600923333064909127704) (lf 132503030833321) (lf 132503030833321)) (node (lf 679955) (lf 8855446063959214129210) (lf 679955) (lf 679955)) (node (lf 7852679219) (lf 1153018270757289992) (lf 7852679219) (lf 7852679219))) (node (node (lf 13745439023113) (lf 1080971125838446656) (lf 13745439023113) (lf 13745439023113)) (node (lf 31339772715033) (lf 954868684722536478) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728715) (lf 1004396184921784334) (lf 1728715) (lf 1728715)) (node (lf 3293461) (lf 134151559610406) (lf 3293461) (lf 3293461))) (node (node (lf 1368103) (lf 864783497096069160) (lf 1368103) (lf 1368103)) (node (lf 105015911309471) (lf 116559507816488) (lf 105015911309471) (lf 105015911309471)) (node (lf 15906709733) (lf 1004403883113906214) (lf 15906709733) (lf 15906709733)) (node (lf 3391821) (lf 17181802604) (lf 3391821) (lf 3391821)))) (node (node (node (lf 10134560903) (lf 131952335257712) (lf 140748897353770) (lf 10134560903)) (node (lf 97318390292645) (lf 756688303369289752) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 131948912148526) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192090831) (lf 1071979320820219984) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 927828394254614662) (lf 13086851118) (lf 140751447654460) (lf 927828394254614662)) (node (lf 11289920815357227327522) (lf 8855446045267516456984) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 581655) (lf 1080980471687282752) (lf 581655) (lf 581655)) (node (lf 974903) (lf 8707908112678497615880) (lf 974903) (lf 974903))) (node (node (lf 2080595987) (lf 131954482479180) (lf 2080595987) (lf 2080595987)) (node (lf 12953526425) (lf 8855446048566051340318) (lf 12953526425) (lf 12953526425)) (node (lf 1826975) (lf 1004396185324437524) (lf 1826975) (lf 1826975)) (node (lf 3309861) (lf 104465416306736) (lf 3309861) (lf 3309861))) (node (node (lf 31338833174565) (lf 94567664648236) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115691389105) (lf 954863188103839788) (lf 106115691389105) (lf 106115691389105)) (node (lf 15638257831) (lf 1004407181917274154) (lf 15638257831) (lf 15638257831)) (node (lf 3490145) (lf 1153014974101405732) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110511187370119) (lf 1080971123154092056) (lf 7674674293757002055728) (lf 110511187370119)) (node (lf 26941189316623) (lf 7600833261072361553944) (lf 26941189316623) (lf 26941189316623)) (node (lf 131405532684431) (lf 864791192066850870) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722499121) (lf 91268592222216) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7748434236364146507923) (lf 116561320263734) (lf 8707908145663846449220) (lf 7748434236364146507923)) (node (lf 16443187365) (lf 7084324430306089467934) (lf 16443187365) (lf 16443187365)) (node (lf 2023575) (lf 123159530176588) (lf 2023575) (lf 2023575)) (node (lf 208914994790460) (lf 1153055654555844622) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 1288046537603203086) (lf 131952335061104) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 1126004372998078634) (lf 927833887449923624) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 942181) (lf 679996) (lf 942181) (lf 942181)) (node (lf 3162419) (lf 114361557975096) (lf 3162419) (lf 3162419))) (node (node (lf 57728186064937) (lf 100065222787126) (lf 57728186064937) (lf 57728186064937)) (node (lf 11953940559313576148996) (lf 864785694508711980) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108807751488355205353373736) (lf 1044957720908464176) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3482023) (lf 1044925280483246116) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597575) (lf 3539325) (lf 6789194543922755797030) (lf 1597575)) (node (lf 8560081976655523119240) (lf 109960827437128) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 57729259970569) (lf 837769590141796398) (lf 57729259970569) (lf 57729259970569)) (node (lf 15906726059) (lf 1098994319904112696) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 92369915854888) (lf 8707908134668730171440) (lf 11476787339)) (node (lf 62125695688745) (lf 8264961083723387158552) (lf 62125695688745) (lf 62125695688745)) (node (lf 114912858284177) (lf 900822185156345914) (lf 114912858284177) (lf 114912858284177)) (node (lf 141303419347121) (lf 6494019600652427411464) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 3691241495) (lf 107214866939962) (lf 3691241495) (lf 3691241495)) (node (lf 105015642841255) (lf 954863187164315678) (lf 105015642841255) (lf 105015642841255)) (node (lf 679963) (lf 1004407179635572744) (lf 679963) (lf 679963)) (node (lf 3318163) (lf 129753378816036) (lf 3318163) (lf 3318163))) (node (node (lf 10773096719422698307588) (lf 864777999537930270) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 34638576148511) (lf 954868685393625128) (lf 34638576148511) (lf 34638576148511)) (node (lf 8929278100447367282850) (lf 122606552842276) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522881) (lf 127556503011396) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221568645) (lf 13087408174) (lf 9002803834970951778346) (lf 13221568645)) (node (lf 1053944578863022218) (lf 6198817661073102192664) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 927847081589604398) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131957302051044) (lf 17181597756) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 87420906365067) (lf 116559776604204) (lf 8707908139066776682552) (lf 87420906365067)) (node (lf 106114751733905) (lf 7600959361861928157208) (lf 106114751733905) (lf 106114751733905)) (node (lf 1728659) (lf 954873085050814528) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 936823494652952584) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560988180) (lf 116561655914568) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 66524816023593) (lf 954873082769113118) (lf 66524816023593) (lf 66524816023593)) (node (lf 1663131) (lf 1004403881503293454) (lf 1663131) (lf 1663131)) (node (lf 3490073) (lf 101166478721066) (lf 3490073) (lf 3490073))) (node (node (lf 88859811120682653817520134) (lf 116559508013096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 105565935583390) (lf 864785690750468140) (lf 105565935583390) (lf 105565935583390)) (node (lf 16443613413) (lf 1004410480183771174) (lf 16443613413) (lf 16443613413)) (node (lf 3490127) (lf 6494001601647080685604) (lf 3490127) (lf 3490127)))) (node (node (node (lf 11208351879) (lf 878288798956634136) (lf 8560172049193664806954) (lf 11208351879)) (node (lf 130303739125925) (lf 7379454317788934766616) (lf 130303739125925) (lf 130303739125925)) (node (lf 12249052440094493458500) (lf 113257751363630) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 131957436268750) (lf 1071984269629177960) (lf 131957436268750) (lf 131957436268750))) (node (node (lf 97316511015049) (lf 14228676654) (lf 1099008059235991612) (lf 97316511015049)) (node (lf 12282388627) (lf 756691601904173086) (lf 12282388627) (lf 12282388627)) (node (lf 1827033) (lf 1080969471739166784) (lf 1827033) (lf 1827033)) (node (lf 66528440295481) (lf 104463134605326) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1269907) (lf 113262784872526) (lf 1269907) (lf 1269907)) (node (lf 1531963) (lf 6862963506918730334248) (lf 1531963) (lf 1531963)) (node (lf 193520556802136) (lf 1044957719029415956) (lf 193520556802136) (lf 193520556802136)) (node (lf 3260711) (lf 129754184122416) (lf 3260711) (lf 3260711))) (node (node (lf 26940786663433) (lf 109960827043886) (lf 26940786663433) (lf 26940786663433)) (node (lf 106115624272048) (lf 7379535393577343860780) (lf 106115624272048) (lf 106115624272048)) (node (lf 9076870068535266164902) (lf 1062972119015325738) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309923) (lf 7674638258362913259556) (lf 3309923) (lf 3309923)))) (node (node (node (lf 92919001391241) (lf 107212987285534) (lf 882802288551755824) (lf 92919001391241)) (node (lf 61026184060943) (lf 774702706844860440) (lf 61026184060943) (lf 61026184060943)) (node (lf 8781650092566125265038) (lf 116560446980150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 13577312605488510795824) (lf 9127297032) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10268876947) (lf 1080971125167358006) (lf 8781713142954398154832) (lf 10268876947)) (node (lf 134152768077988) (lf 954857689606094878) (lf 134152768077988) (lf 134152768077988)) (node (lf 8120967257) (lf 123153356161100) (lf 8120967257) (lf 8120967257)) (node (lf 25636552814) (lf 9932603412) (lf 25636552814) (lf 25636552814))) (node (node (lf 10551816850382935736334) (lf 774702708455473176) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 35738222026797) (lf 92367030173736) (lf 35738222026797) (lf 35738222026797)) (node (lf 106994141370981130044981282) (lf 14966833214) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3408183) (lf 17181376568) (lf 3408183) (lf 3408183))) (node (node (lf 92919941079177) (lf 116560715972666) (lf 92919941079177) (lf 92919941079177)) (node (lf 954873085387358340) (lf 8265042159511796252716) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789388489) (lf 1071979318672736304) (lf 132506789388489) (lf 132506789388489)) (node (lf 3252619) (lf 8707718976887310499876) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155655) (lf 3473785) (lf 8560226089090658467876) (lf 155655)) (node (lf 101716168335497) (lf 105562780565568) (lf 101716168335497) (lf 101716168335497)) (node (lf 98531217785703672605851654) (lf 1008900880974053420) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1080992019110461608) (lf 1004407182454145074) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 7379382255801213173892) (lf 900827138461597726) (lf 1098975073886765104) (lf 7379382255801213173892)) (node (lf 61027123585067) (lf 83567984361496) (lf 61027123585067) (lf 61027123585067)) (node (lf 62127843434573) (lf 1080980471016194102) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507192107217) (lf 17180983304) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1253525) (lf 878307492936286266) (lf 1153055660864077932) (lf 1253525)) (node (lf 34638441930803) (lf 837756396002197534) (lf 34638441930803) (lf 34638441930803)) (node (lf 15101272277) (lf 1080987063925211232) (lf 15101272277) (lf 15101272277)) (node (lf 141303419248833) (lf 17181081620) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 999903581552427150) (lf 83572548010008) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1564735) (lf 8264961092519480180776) (lf 1564735) (lf 1564735)) (node (lf 1876131) (lf 15839518828) (lf 1876131) (lf 1876131)) (node (lf 3359035) (lf 15838576700) (lf 3359035) (lf 3359035)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 855775192826740774) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 9664659532) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912455614661) (lf 1008906378532012078) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772246187) (lf 122608297689148) (lf 15772246187) (lf 15772246187))) (node (node (lf 11611021451) (lf 1008913530189774888) (lf 8707691962986127622194) (lf 11611021451)) (node (lf 11215908654132681343016) (lf 7600896311467144855576) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 123709085524113) (lf 1008908577555447866) (lf 123709085524113) (lf 123709085524113)) (node (lf 141303419117745) (lf 8707628889501600137224) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10671546515) (lf 927848738507571264) (lf 10671546515) (lf 10671546515)) (node (lf 9076653869361651925142) (lf 954865386187603998) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1810635) (lf 1071979315988381704) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 11140562982) (lf 3178761) (lf 3178761))) (node (node (lf 11611218085) (lf 1008893187614048286) (lf 11611218085) (lf 11611218085)) (node (lf 34638307647519) (lf 116559507456040) (lf 34638307647519) (lf 34638307647519)) (node (lf 7047258149) (lf 1071979317867429924) (lf 7047258149) (lf 7047258149)) (node (lf 3293509) (lf 17181573200) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13221666949) (lf 107215269789760) (lf 855777391849996330) (lf 13221666949)) (node (lf 33538124898341) (lf 7084261376612771282968) (lf 33538124898341) (lf 33538124898341)) (node (lf 1663051) (lf 927851479636181038) (lf 1663051) (lf 1663051)) (node (lf 131957302001836) (lf 1071979319612260414) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 113810124955787) (lf 1080971124496269356) (lf 936856480001851452) (lf 113810124955787)) (node (lf 1080969475564863656) (lf 1008889885857775640) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 9003002017000365523092) (lf 116561118068800) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443547861) (lf 7231979435594699227144) (lf 16443547861) (lf 16443547861))) (node (node (lf 828746454143238280) (lf 113262784528460) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526455) (lf 1008893184392658974) (lf 12953526455) (lf 12953526455)) (node (lf 794717) (lf 1004417075643023374) (lf 794717) (lf 794717)) (node (lf 3473695) (lf 127554758180906) (lf 3473695) (lf 3473695))) (node (node (lf 819747502366670982) (lf 864785696119324716) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 35738356260913) (lf 1008900880973807660) (lf 35738356260913) (lf 35738356260913)) (node (lf 15369543845) (lf 1071979318001647654) (lf 15369543845) (lf 15369543845)) (node (lf 3359067) (lf 6494019616045590200356) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 837759151089598488) (lf 8707908131370195288106) (lf 1122313)) (node (lf 15906218149) (lf 756688308335345688) (lf 15906218149) (lf 15906218149)) (node (lf 12322920481182758551622) (lf 7379535399074901999670) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 62129856946257) (lf 1099008066416705644) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 14027202705) (lf 10939727918) (lf 8560226103384309628990) (lf 14027202705)) (node (lf 12416606373) (lf 954855490582806558) (lf 12416606373) (lf 12416606373)) (node (lf 2023635) (lf 927851482454802504) (lf 2023635) (lf 2023635)) (node (lf 13872496543862660726840) (lf 7010501416418004992014) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 12550660251) (lf 131955624009840) (lf 12550660251) (lf 12550660251)) (node (lf 11584834534455804051482) (lf 8264916056523206393896) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 9445746397716005191888) (lf 14161362986) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3244331) (lf 104465550524466) (lf 3244331) (lf 3244331))) (node (node (lf 31339370061861) (lf 837769595913191478) (lf 31339370061861) (lf 31339370061861)) (node (lf 565315) (lf 837764096744439852) (lf 565315) (lf 565315)) (node (lf 66528037642281) (lf 950360688256548912) (lf 66528037642281) (lf 66528037642281)) (node (lf 3178861) (lf 7674674287159932289060) (lf 3178861) (lf 3178861))))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 8781695104366632828964) (lf 1138821)) (node (lf 101716168319113) (lf 1080969473349779520) (lf 101716168319113) (lf 101716168319113)) (node (lf 15503843527) (lf 8265069181109560524844) (lf 15503843527) (lf 15503843527)) (node (lf 1925227) (lf 140752455090226) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 116561320067102) (lf 7674728336952530599984) (lf 1138699)) (node (lf 61027123585039) (lf 1080947480969199640) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750395977) (lf 1080963974181027894) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303419363537) (lf 738665109706276872) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 14295441557) (lf 927848738104918074) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407855638) (lf 116558836121630) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101272217) (lf 1004392885984198664) (lf 15101272217) (lf 15101272217)) (node (lf 141303352131776) (lf 96768029491236) (lf 141303352131776) (lf 141303352131776))) (node (node (lf 352291) (lf 1080947483117223960) (lf 352291) (lf 352291)) (node (lf 35738356211759) (lf 7379535391378320605224) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892515) (lf 1004393987374891044) (lf 1892515) (lf 1892515)) (node (lf 3244349) (lf 107764890763326) (lf 3244349) (lf 3244349)))) (node (node (node (lf 4630585349) (lf 107212585435160) (lf 1153025969352065062) (lf 4630585349)) (node (lf 90068884532267569981440010) (lf 113259362320462) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 128107132035269) (lf 927843783054671918) (lf 128107132035269) (lf 128107132035269)) (node (lf 7584194637) (lf 127557509644348) (lf 7584194637) (lf 7584194637))) (node (node (lf 1417361) (lf 837764099630121004) (lf 8707908135768241799218) (lf 1417361)) (node (lf 11216124835161333661736) (lf 837753101628162072) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1080987069898670224) (lf 1008922877246570554) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9445818464106941382832) (lf 7674638242969750470664) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 12282159239) (lf 1008911880586788928) (lf 12282159239) (lf 12282159239)) (node (lf 35737953558569) (lf 7379562407478526738462) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827019) (lf 14966439950) (lf 1827019) (lf 1827019)) (node (lf 3293455) (lf 127554489745446) (lf 3293455) (lf 3293455))) (node (node (lf 11611185285) (lf 92368640786472) (lf 11611185285) (lf 11611185285)) (node (lf 106115691405495) (lf 8265069178910537269288) (lf 106115691405495) (lf 106115691405495)) (node (lf 7852564549) (lf 950356289538883622) (lf 7852564549) (lf 7852564549)) (node (lf 3424585) (lf 17181769832) (lf 3424585) (lf 3424585)))) (node (node (node (lf 2617319431) (lf 14228676752) (lf 1062942977796046890) (lf 2617319431)) (node (lf 59926672416805) (lf 8264852997332330070040) (lf 59926672416805) (lf 59926672416805)) (node (lf 15772278987) (lf 109959216431150) (lf 15772278987) (lf 15772278987)) (node (lf 62129856700463) (lf 1062972120760156228) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 927820697673220230) (lf 107215269134382) (lf 1044949469739221052) (lf 927820697673220230)) (node (lf 8855301943827363070096) (lf 8855364980474223640600) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 974931) (lf 954876383585747008) (lf 974931) (lf 974931)) (node (lf 8121147447) (lf 1153029265873731592) (lf 8121147447) (lf 8121147447))) (node (node (lf 972878684850667656) (lf 14228676684) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 106115288719513) (lf 1008922875367522334) (lf 106115288719513) (lf 106115288719513)) (node (lf 1810645) (lf 140752454795278) (lf 1810645) (lf 1810645)) (node (lf 3195173) (lf 17181261866) (lf 3195173) (lf 3195173))) (node (node (lf 1035927981061849222) (lf 116559776448556) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187619047702584) (lf 7084369473998944649260) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 7449927719) (lf 1004399485335765034) (lf 7449927719) (lf 7449927719)) (node (lf 3408225) (lf 7674611236765148987428) (lf 3408225) (lf 3408225)))) (node (node (node (lf 84122371432583) (lf 927848735823216664) (lf 1153051258388316202) (lf 84122371432583)) (node (lf 26941189349391) (lf 7084324427007554584600) (lf 26941189349391) (lf 26941189349391)) (node (lf 12322920480632667160590) (lf 864791189114060854) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 62129856716849) (lf 140753864745076) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10403094675) (lf 864791194952532022) (lf 9003074061943710777406) (lf 10403094675)) (node (lf 16443138213) (lf 774706000413687838) (lf 16443138213) (lf 16443138213)) (node (lf 1826967) (lf 1008916275747618888) (lf 1826967) (lf 1826967)) (node (lf 138004951548090) (lf 882783596854083598) (lf 138004951548090) (lf 138004951548090))) (node (node (lf 1810581) (lf 1080987066810892384) (lf 1810581) (lf 1810581)) (node (lf 138001528610987) (lf 837761893560336424) (lf 138001528610987) (lf 138001528610987)) (node (lf 1153045214564909264) (lf 14966734898) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3178801) (lf 12348522552) (lf 3178801) (lf 3178801))) (node (node (lf 57728185999397) (lf 116560447537206) (lf 57728185999397) (lf 57728185999397)) (node (lf 1663171) (lf 954868685662060588) (lf 1663171) (lf 1663171)) (node (lf 108807456308923179341512744) (lf 1004407182319927344) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375473) (lf 855774093315112996) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 1138823) (lf 3441021) (lf 6494019617145101828134) (lf 1138823)) (node (lf 128105521160329) (lf 116561655496776) (lf 128105521160329) (lf 128105521160329)) (node (lf 57729259986953) (lf 116559776251948) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040960235) (lf 1044957721445335096) (lf 16040960235) (lf 16040960235))) (node (node (lf 1400971) (lf 107212987891742) (lf 8707800048277673082928) (lf 1400971)) (node (lf 35737416622125) (lf 7379517368183718068248) (lf 35737416622125) (lf 35737416622125)) (node (lf 12396716465226540220488) (lf 8265006138411358617658) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507057856721) (lf 6494001586253917896712) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237015) (lf 1008908582051905594) (lf 1237015) (lf 1237015)) (node (lf 105015777091751) (lf 7084369466302363254814) (lf 105015777091751) (lf 105015777091751)) (node (lf 761931) (lf 1004403881100640264) (lf 761931) (lf 761931)) (node (lf 3187075) (lf 107763145932836) (lf 3187075) (lf 3187075))) (node (node (lf 1400995) (lf 86871082647582) (lf 1400995) (lf 1400995)) (node (lf 4362592303) (lf 8855274917277769089064) (lf 4362592303) (lf 4362592303)) (node (lf 1990851) (lf 950360687451242532) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 130854635290686) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1122437) (lf 107213659177000) (lf 7674638261661448142890) (lf 1122437)) (node (lf 1053944578930204834) (lf 1080987065535823968) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 119311039013001) (lf 102262634922030) (lf 119311039013001) (lf 119311039013001)) (node (lf 110016382146554406048989228) (lf 130856044576828) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 25840603750407) (lf 900827139401121836) (lf 1153029269094957112) (lf 25840603750407)) (node (lf 106114751766673) (lf 954868684319883288) (lf 106114751766673) (lf 106114751766673)) (node (lf 1745107) (lf 1008908579166224442) (lf 1745107) (lf 1745107)) (node (lf 16577896691) (lf 8560117987306438590472) (lf 16577896691) (lf 16577896691))) (node (node (lf 31337759285257) (lf 107215269593152) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279136297) (lf 8265006123018195828766) (lf 66524279136297) (lf 66524279136297)) (node (lf 2056403) (lf 950356287928270862) (lf 2056403) (lf 2056403)) (node (lf 3375385) (lf 17181229094) (lf 3375385) (lf 3375385))) (node (node (lf 30239724216359) (lf 900812294115098664) (lf 30239724216359) (lf 30239724216359)) (node (lf 864796144299327646) (lf 1080956277599633448) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 16443580645) (lf 116009617293350) (lf 16443580645) (lf 16443580645)) (node (lf 3490125) (lf 17181818990) (lf 3490125) (lf 3490125)))) (node (node (node (lf 11208302727) (lf 131954482741360) (lf 8707718980185845383210) (lf 11208302727)) (node (lf 11879686315) (lf 6715371531134182948888) (lf 11879686315) (lf 11879686315)) (node (lf 59928551710789) (lf 8053686318) (lf 59928551710789) (lf 59928551710789)) (node (lf 132507192058063) (lf 1062977062656868435) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 9731956873) (lf 113260637044782) (lf 1062977062656868412) (lf 9731956873)) (node (lf 11289920813158002606098) (lf 1008889887468552216) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 974871) (lf 116561118429248) (lf 974871) (lf 974871)) (node (lf 16577880247) (lf 91268994875406) (lf 16577880247) (lf 16577880247))) (node (node (lf 2080595979) (lf 13087211596) (lf 2080595979) (lf 2080595979)) (node (lf 12416524441) (lf 1008893186003435550) (lf 12416524441) (lf 12416524441)) (node (lf 1843297) (lf 1004399483859370004) (lf 1843297) (lf 1843297)) (node (lf 3326245) (lf 107763951239216) (lf 3326245) (lf 3326245))) (node (node (lf 22542605918217) (lf 100065222246446) (lf 22542605918217) (lf 22542605918217)) (node (lf 141300197744825) (lf 8264961094718503436332) (lf 141300197744825) (lf 141300197744825)) (node (lf 16040911015) (lf 1004410480452206634) (lf 16040911015) (lf 16040911015)) (node (lf 3514795) (lf 6789194542823244169252) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261111943) (lf 107212585238552) (lf 8560118009296671146032) (lf 110512261111943)) (node (lf 61026184060967) (lf 954857689203441688) (lf 61026184060967) (lf 61026184060967)) (node (lf 8781650092566125297862) (lf 900819986133090358) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 62129454063665) (lf 93467615510536) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1220629) (lf 1008906383028650038) (lf 8707908152260916215888) (lf 1220629)) (node (lf 16443187349) (lf 7379472335485979164702) (lf 16443187349) (lf 16443187349)) (node (lf 9076798002143725928598) (lf 131955623329868) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 208914994659388) (lf 91269397528596) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1288063580369010710) (lf 131954482544752) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 1126004372998078618) (lf 116559507210280) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 876647) (lf 1728572) (lf 876647) (lf 876647)) (node (lf 3227955) (lf 127555697705016) (lf 3227955) (lf 3227955))) (node (node (lf 57727649128457) (lf 864793392700719162) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 900814488574951468) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789404873) (lf 1062965522348212272) (lf 132506789404873) (lf 132506789404873)) (node (lf 3506545) (lf 1062939679261163556) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 792724797909237798) (lf 1204363)) (node (lf 8560118009301034123400) (lf 113259361976396) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 57729796874249) (lf 864791188308672558) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846282987) (lf 1099000916973879352) (lf 16846282987) (lf 16846282987))) (node (node (lf 13624270987) (lf 107213658374184) (lf 8781695110963702595632) (lf 13624270987)) (node (lf 62126769446959) (lf 819738703118647320) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353743) (lf 954873084648161338) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507057660081) (lf 765686707470549000) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10268893331) (lf 900825489529700416) (lf 10268893331) (lf 10268893331)) (node (lf 105015642841239) (lf 8264961087021922041886) (lf 105015642841239) (lf 105015642841239)) (node (lf 614427) (lf 1004417075240370184) (lf 614427) (lf 614427)) (node (lf 3350935) (lf 17181212708) (lf 3350935) (lf 3350935))) (node (node (lf 10773348923201055662114) (lf 900806796556959774) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 4228341815) (lf 8265006128515753967656) (lf 4228341815) (lf 4228341815)) (node (lf 1876069) (lf 1004407181514620964) (lf 1876069) (lf 1876069)) (node (lf 3547567) (lf 129755526299716) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1220741) (lf 107214598701110) (lf 1153018273038991402) (lf 1220741)) (node (lf 1417261) (lf 6346391613663047041048) (lf 1417261) (lf 1417261)) (node (lf 8560226109437932765320) (lf 116561117970478) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1080994218402152620) (lf 17181696060) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 113809185431691) (lf 116559775817772) (lf 8781713129760258621496) (lf 113809185431691)) (node (lf 132504104607913) (lf 954873082366459928) (lf 132504104607913) (lf 132504104607913)) (node (lf 134704470204565) (lf 8265042170506912530496) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131123) (lf 1044909887320457224) (lf 8121131123) (lf 8121131123))) (node (node (lf 84628054252196339615170568) (lf 1008916278633300040) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 66524816023577) (lf 8265042151815214858270) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056347) (lf 116008006680590) (lf 2056347) (lf 2056347)) (node (lf 3522841) (lf 11408998442) (lf 3522841) (lf 3522841))) (node (node (lf 88859811120685952352403462) (lf 1008898685172187176) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 105565935550622) (lf 900814488306303020) (lf 105565935550622) (lf 105565935550622)) (node (lf 15906676933) (lf 1004417077253636134) (lf 15906676933) (lf 15906676933)) (node (lf 3244369) (lf 6789149506826970382372) (lf 3244369) (lf 3244369)))) (node (node (node (lf 13355835527) (lf 774708756306296856) (lf 1153029268155433002) (lf 13355835527)) (node (lf 15906218155) (lf 756688305382555672) (lf 15906218155) (lf 15906218155)) (node (lf 12249124497688531386436) (lf 123159530176558) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 131957436235982) (lf 1099005866588143720) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 114908697059465) (lf 123156241842222) (lf 140753326932028) (lf 114908697059465)) (node (lf 16308953267) (lf 6715371534432717832222) (lf 16308953267) (lf 16308953267)) (node (lf 1777863) (lf 927851479636213832) (lf 1777863) (lf 1777863)) (node (lf 66528306077753) (lf 107761669537806) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1269899) (lf 123159530176547) (lf 1269899) (lf 1269899)) (node (lf 34638710399027) (lf 7084324435803647606824) (lf 34638710399027) (lf 34638710399027)) (node (lf 193520556802128) (lf 1062972117538930708) (lf 193520556802128) (lf 193520556802128)) (node (lf 3309863) (lf 130853695766576) (lf 3309863) (lf 3309863))) (node (node (lf 57727649128487) (lf 9664299054) (lf 57727649128487) (lf 57727649128487)) (node (lf 1153027620231119024) (lf 837764093791649836) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 1908841) (lf 1071979318270083114) (lf 1908841) (lf 1908841)) (node (lf 3342691) (lf 8560081973902582349860) (lf 3342691) (lf 3342691)))) (node (node (node (lf 110511187435657) (lf 819744752982736926) (lf 936845484885508144) (lf 110511187435657)) (node (lf 34637770743847) (lf 819738698689396760) (lf 34637770743847) (lf 34637770743847)) (node (lf 8781650092016033906830) (lf 1008906378532192310) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 13577312605488242360368) (lf 114358336749576) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117108257235091) (lf 107214598504502) (lf 1153052360450097232) (lf 117108257235091)) (node (lf 134152768077972) (lf 8264916051025648255006) (lf 134152768077972) (lf 134152768077972)) (node (lf 6510288921) (lf 1080980472626806862) (lf 6510288921) (lf 6510288921)) (node (lf 25636552766) (lf 104463537258516) (lf 25636552766) (lf 25636552766))) (node (node (lf 105014031999119) (lf 83572547764248) (lf 105014031999119) (lf 105014031999119)) (node (lf 4362575931) (lf 6863008542915004121128) (lf 4362575931) (lf 4362575931)) (node (lf 1892581) (lf 13959323728) (lf 1892581) (lf 1892581)) (node (lf 3424567) (lf 12751192124) (lf 3424567) (lf 3424567))) (node (node (lf 128104447402149) (lf 1008908580776837178) (lf 128104447402149) (lf 128104447402149)) (node (lf 1026930679425286276) (lf 8855337969871575646252) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789388457) (lf 1098994319367241776) (lf 132506789388457) (lf 132506789388457)) (node (lf 3375481) (lf 8781505953182282924068) (lf 3375481) (lf 3375481)))))))
set_option maxRecDepth 524288 in
private def p28796 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151c8dd5157896e455a5adcb5b24ba2b6c9218b670a9a49540b881532421490e92e8adb16d613f42a3855d0f9a20843a0924924ae2d6c0a98161248549760ad924924ad1df618783670efa496e40a8788a4b300dc059477b90421dea92bc17124ab04545b251f38a9a056c2aa81210a1e444c890856b07ae47cc0b851db8a9e476a929c13d249e1cda928c2f702e11d8e3b1877aa41347943ff47c190421f0426c51d1872247449045155896e4552927c821103e4762926c1090a161312925c161077547463a0837f23a149262a78b64a48f05848ee5223a44647823cec79f0f39491641387bb8fea1eea921cb5d073a4442908c3ab242149061aa8146a47f1bfc91ed1e70ab948ee255856ca473140491bc5e50dcd48d61d691f4a4670ebc1ee51ef82b647ba2acc4fb092a1562918c4bb0a8148be8868026a45b19746c4522b894611f2914c1110365489e083814aa44b15549125211a4224442912c3b1222d488e410881f23c548868ea8119243f1f640bb874b8f3e1d2a90ec0df029d486e8f38558a4330c3c3bfc8050efd485e3e89215900a1ce2909c54d2415484688e91d8a35f46bc0bb520f902a204c37c51f18a3215728d5d1ab103d1e6e0ac855b0f9a208408c83a123e11d263a4879b07a148360628478a41712dc2625209823a471a903cf7107963d52902c0670281480e25b84c0a4031f5c3ea51ff8232471a046c40d09ed022e045800d011947f614f83d2a3f70b6c1b951f986fe1bda8fbc2db06ed47d63268700a3e7053c049805301f547c63a08176a3df15541d9812d030547b62ae87cd10421d0440f91be95db04ac576416582ca02f40c051eb8a9a05c28f0c73723c204f23cdc7d70f3547a68ec91e78f9a4796410881ea3c71b541c986fea3c303dc0b851df817a02ac01351dd820e05c28edc10902e1476636a83ab0dfd475e1da812d222d475627f855ca3a71bfc40f91d190421e541e751cf873204162a386f7238a204c26588150f9e157207dc10501f6009a8e6c5510a9a15aa8e5c4090885472640a8812a38f0e2c0ac8176a38b1bdc37f91c39026470640a8822a37f44940bb51bd8242052a8ddc6f70aba44ae8958812a37304940a551b785b60c9a8dac6bd0ded46ce3eb8748a3631f543eb8808a35f0f3c8d6c741235720843ca51a98aa2191a0d0c0350341469e284854f0985469619f85050281468e3258700a343025c8a745db8bb6176427b519f8c46196a8cec5950b12015c0e5519b90121f5c39e51998eea1d328cbc5b50c0d465630e809704be08ea8b7d16f0e9d028605085408ecb1854144809104551d662ea820522e115c6028828103161d640dd85710aee067c8c691928eb3062c3ac875b101a203c3a68765033e15cc8c947918fd61e428c9c091050208aa8c8c69107b20b328c7c09d047146368ae874c8f4f1f2c3d3518ba2da1d328c4c5cd0be1461e12b80970469461612b823aa307103401343f587ce0fd28bfc26f012245fa885c615221546060c585b1033d1d463a887fd0f1e0e128bfc18b0482089a8bec50909ed44c60239130a2f7185c31f517982d605a4013476390421ffa38bc7630e2e1e363c68384a2ef164432d47158e2a002a8bac05d047216240e742ada2ca0ab23bac80d0ee91cfe0a087258e4a1cfa8b9d1730ee9100e1f584028ff71e943f587faa2e720343c6517180ba072a8b7c80f0ee11fa60e381c9002e162411e471f8e3e1fa28b6c80d0eb145ae2e886068fcf1f9c31b47df8afa1c7c3ef51698c2608a28b3c6190c3615028b2c759101a1dba0e2c59d004e07142ce80270db2458e097832aa2b307ec0c99163036615fc2c09158a2c7003400781cb0b1208e28b0c61d04711de607582d28e371c6c3bc515f82c20dda39ac3eb0092171c1ff471d8e3a1cd28aec80d0ec5456e04b8238a2b3072c00b8238a2af14248aac54f09891e8e3fe87a2a2a7064c02485c7036545463fe8750834b16b401881a4a29f188c11c46478a96141c2b446438c8616043235147831e014414081ba81a720843a040d181a2005c0694a15942a451c2488483145928568a38a1b090e28528a6c33d06660cfc52b514b866e0d0454a51498922179487b5147943e28942458a12a28b013c2e681baa2872dac2f48c00a283137426d815f1687028c2a04b418d7616dc3644aeb8bae185c330472395d62b945a185e716811c8640388090e421c8c3d8873d084a135409f513f900e1fd43d8513d8aa21434253856895db03048904aeba27a2bb42f28aeaa27b17a42f58b588c1b1a84305c60d0afe182a89dc551096e141c27b513983be074c749512182b606026f9c553224137c66f98df109ed44de3128238a26b0dec899c6ed0dd61672222c165004d10fe22284df087d44c61f584bf0b86100a897c3eb0b8e0454201461f8c42187c2a0512d82ba057c01345f58a22053a2f9c5f50ae217ca895c8150f9d44a6224845ca24f20a423387bd8e461ef2892c4d70dfd448e2a884992243102423e465f8c4608f232ec65f0b12197288fc6ff223b1d243eb882886eb1b642ce4151846a08e40b086250c4e15020a3c15109c6051a1b9c3750a7e0dca88dc5cb0c2a194a88cc5b70c09445e0b38182a22b141419c86e4a227056c0c15111823a05da887c4ff0ab1443604a80990a81442e0c7828706c208a2884c18b0341) (ReplayFast.packedGroup 6 0x13663e184d88e331f1426c44078f56101a005c71900154af6366915b82b2456a95dc5cd037b06340de52b982b64ade0908182a22b1b3c88a52978a224a5a8d3c4b7234d1d960c78764a31f065c8c75171832a45c28d0c19723412bb62aa8aeca24315548905137832e44da32fc1970cbd0fee1f583fa88030fac20040f5897a03d20d9c193036507360ca81cc839f06540e74235832e08d22b6c5510ad915ae2a8856a8ad315442b445678aa2159a0e5c195039507260ca81c8838f06540e344c7896e131a261c4b70985114e1f7845287fb0fac1fe43ff87d60ffa23cc55308f115be2a8856e88270fb4209423d832e08f211bc197046d08ee0cb823a8473065c11c447b8aa611ea23bc55308ed11f62a9847c88ff154c23f42e583320b920c3c555030d06062aa8180a22f155488b41838aaa060a0c2c555030906261da8188a32b065c8ca4759832a1d628acc25522b148ee05580a50c8f009c07d811f029104e632381388f5b153491d46478f5a271c2a884ab0c8e2fba3d6c7ad0a9a15442b5850717dd1eb64e387410a9a44f45f4860b17ea2fcc2f387ad0aca3e842488bea8f5b1d045f98a6f0aa215a4240913d09422fac5f48bed0a0601a42f487aca56b0e1c889c55522254ac60ac9285870e4a8a887c6431c4718bc7bc47d58aaa2bb405280d7004e049c890473f88121274221473b89fe050490b910e8e731cfc3ec44c582ca009a09ccbf114de1d045fa81390a8e1cec2a3834109fe388c39c855d098a1f545f987d70bce2024374527da4121b9239ccbef096e4ac2262ce230a8e0d0427f88b1116615743ea87d117de1f5c40284b70a9e0454404873909864ac426286e90dca0fe417585df09ae050403389c70952110c279840d225a03d49554fe795ea15540969113076a4a145ed481f806e021209ccbf1027213742718e2314de1d045f48bf50bd60d0427f86cd0dce466c3ff811910422bd440f86ff070e444a711c50917dd04e65378bf517e204e471187130a8e2fbc25b854f256212dc3a0834109fe15743ea87d10fae201440487390dca1ba426b85df027a050407b806703e2130c4e38beb22a612a47f38443090a49f2711ce2317e94ace2db86c90b16181a7f6c5470d9a201a711c7410682388c2a384ff0aba1f543e887d7100a202439c8bef0a9e4ac437286e909ae04f40a080f703e2130c8a98feca563153c35e811509894abe08d831282731d045378bf517d217ac5f7854f02714ab62a781710226040c955c0a5004d4a0e2a9840909ed1eb620284490c9610943d684668feb052c0a780ff24ad05962aa81648f6f0ed409683268f63206c39ec7d70f6d1cee5f484c1a3aa1f543e887d7100a202439c9282827312dc0348505068204e426b84d302821cec39e87f50fae1ec440484230dd20fc435e84c0a55302f40608026a50714141a080690bd64a0a953c4a900fe05242798442900f13f44094139896e14141a085eb23361b9c26a880710121fd43eb87b10e7a108c09c83f101ee130a8cdc505068201a42f5814123361b9a409c8130ded4a961a58b66a54704640bb52a1a3560f4a94fc0f724154a762f586e6a5371e541e852998bce1b3437347af900a1eba941d28302814a5e090807f02914a562418c0691371b9c3ff87fd9042226a3bbc7fd0eed4a4e8d886e6a523208440f928f873e470636a86fe8f1347043c451eda3da1334265911ea477154491d528d8c9e2ef2945c4fd074a47b2906c555081212749065289866e4a1e36786e68f5b1ee43d652858dfe0e8c5de528389ae1b9a940c33d07a549fe2f385eb17fd49f62048bec8fe31a0440188050fe149ee0c982fca4f3124c5f5522985fa48a417f524987321b3419e81190a0a492444d514f832e453a93bc119027949d61d39110a4e713cc0a451618c163eba3dcc8210f7119fe366867e8287065c8b041398286133409c5271875248fa33fc64d0cfe1c0c3f7d1e50fdd49be26684cb06251fce3fa87f2a4db0a6c1cb83d2a4d71e541e95267824215540c0814f029602f407e9256a49b0e5c577524990421e543ff873707a61b9c0fb8140a47f06dc1894df3893637ca3b6c7f50ed9204e3728325864a204a8d6c38b02320f3c8d691c696d747243cb48998a0a22620c4c555025a059c0c44b5d89e613c41934b5b888e150256dc4b70a9e4932529c547247d226e40f86fe913304f48cd86e4864b20544004323864613d419247418e822d6c8f78adb11322d740ac8b6b1136294c8ebc1190d9a456e1d2911fa23e05da5b3c10916cd22663a08b5b11320ebc0b082db06e60ddc376915a96cf0494285814a96cb14a4295837696c315548eb49ad86fe0f3a3a0c741135a141c5b249ada4921d042a8856916c226b25afc50f244d1d069248b5f16d62d9c27e85470aba1f343e88821100a1d0440f87391136294c19f926715b604648e3813d16ba03dc934c16102e1499e5ad812d0aaa499c889489b96b6226444d834b020e49a40a3815f02ba495c4d65227824a0d2c9135269a49247725b4c6cd071a474a5b1c177235a0f4a5b0cb6b227a12ac5b0860b16d22d8c32185e50c5e3ea2893d1270e05499e5b5838724cb1b3437f52638d9a1b92930c2db06960bfa92fc07f0be949762a887072475495e03c806f004d49562aa815b03022bb405e80df01f60522921c4fd2377)) (q (ReplayFast.packedGroup 6 0x44dc1b95359893e15b29abc25f02854d5628c911ea6a7046c44c53518a1a15aa9a7d115269b48249475219a43220929a5c4090936110a990d3210ab9469e1fc8113234d159e26f8566a66f4cdc21d5349875e0b6c5b2533f87564cfa3fec7fd0f994d1e3268702a68b0274013534380ee009a3f2c09d0fc94d061d68bc4a67f0eb45dc533d87461bfa99dc067036a087a99cc0970471207e02b881ea66f00f4201533587de1502999c5c50d914cc61a9821ea65f137c23b532d874647d2995c627014608e28dbc4e309c20ebc8db5329904a4762993ca6d264b05641d291ec8c03160411c45fb8bf618042ce53238c2e1672990d1b122294c7e19182fd263b45641b9531b8682179c37443118fa248543e6877b023604f40a080f700ce0bfc10f82d1036a0c42971c15925c51ea63d48756a63316fc1ff53178d9a1124202864b25b94b5608e92d4a62b00dc96c531388c24c3e39e88288f5f1f1c3d784d90dce109408b832d261d4bce38c88088f171e2c40e4bef8e96202a458c357028d04d64588bef026a271e2858109138e4b36084850b2599271e2a788b38086130a458cbef026a04244589309138d22c65f781350a1604242a784c307f24bcc5f781350a9e142c084920b116222cc0a48123225a4942988c4f108854c3e033814ea61b102423b530ba402157a984c07f028d4c1e02183fc89eb13d40a55305880a48aa981c0c3004d4c0602e81cea5ff1b7c7bc52fd8bd64a2297dd12d02e11f9e2be87e6a5f301f40a352f78242059457680faa5eb171c20152f380fe271a978c2fb16820c0a977c7bb0fa54bb6090814ea2230e740ac91108c8f048c32352eb8bbe1b8292ac12124a94ba602b821aa5cf0fc435e9202a5cb1eec4138702a5c70e9495152e180860ffa96fc11b0daa1c6441486fca5bb119c92286fca5b7153c08a83492416130c36383ff0e6a44e411052d9812602ca96bc4a50a9a14342b452d582b20852968c053010d4a7e366929ea59f1eec3a3408d80b60232963c4d70dc94a7e32586fca51b479437e5287a21a02ca410c507104149e62ce844f0caa11da938c6cd0df93f9e8ec9209222935462c586c8825304a49674bf5813a453a57ac3ab15ea476209ac135138d2fce01b80b3002e021a30fc6bd253d11ce30f847308a52fc619c928697db102423c4beb82360ce40a045e38d9a294a09cc40508d104d609a84810bc604e25f4c54d22792056097881495eb20a439fd1b302f504e609a848102722fc457a82c117d6123c2428be917da0204301873f087e142407480430186100c2bf85c7043a08841a481ce95eb2fc409a927917e51fde05280ab25a11b7623692450e0104d609a86dd09562fcc2538be917ea17942508bed080a2fac224862f251a119c33c87bd8f7a1fda537c1150d911b765378bf117ea49c43e691e51fce29bc5fa8bf109fe04d493887d1242a2bd409e813b0f9a2fbc08a8d511e0e1c4c35084a91e062fa436e92c697b704dc7434af5826a22c44598bdb15ea4b4e57680ab01b60294968d121179f049c0134bbd89c6448209acbbd17de29bc09a8139116222cc07b81371cfe01c403d808117ea0ce45e7912d259a138c0528027259f0b7407a52cd8a9e4b0e261920b257f170c1ff4fe789ae046c08c8fe7179d45be39086e6a21315342b44135826a178e8d48bee842b0e7488f4135977a04d45fa813903a23dd473f8217041e08540408fa11e323d645f485e300621794884916f055d3c062028d7f889211a209ac135177b2fbc08a8f00826b2fbc0338a6f17e213fc09c81351eea2f6c57a8d7f17ea2fc42a3855b1f4e1f3438987b905824afc7ac80e917d202d40628bed177a10143e0846d0d9e09ec13b8bcf1f220c5c7964bdb81ee2fbc5f8854f24d22f6c961854517d54b0e9618a6ea597049c07a514ba296131a964c5ff04414b1e20b87c0a58b16e41ff51638382458a95fc7cf0f6a1424301873f087e2fb45f583f122514a2e35e91148e631f1c94592bf07e21af426347158e2a1cc2961c79b17794b068d88560a57f179437452a78f9a1582945c7af0f8e179421084d30dcd49c62828560a457112423351d785da07fc194519385b60c8a8c2c64d07521c0a8bac64b08cd45a60d681ab0805452e39a8302a28b102421d5139807200f4261512f80b213da410c54b0acd205609480268feb142c3fa48078a8e201a390c5030e4105460cb8150901f1444953480d82b2475a402c1592515200e36a92708f3713fc3cd47ed808244ba3f5c553245506862d981a08fd3065c3f447e5832e45d23eec19723091f6e0c691928faf0cf48a547cb83ba44e23bcc1910ef11f260f291448f3f063c8b441a5831606920dcc18d03710b5e0c882d685ab064416a42d983220b62169c19105a506ee0c681ba837f06340df422b831e08aa113c18f044d08b60c7822c8453063c114422f831e08ba1f9c3e707e5067e0c5819e8347062c0d1419d831606723c5c79f0f151c663eb87188f671f5c3d947a1901e1e823a7c80f0e9d136640284d88f8f201440147ab902a1eaa3dac8150f69148641085208f0f20843c347938f261fb23e2c7930fc91ea63c987a8880f1f2c203472f8f961cba394c7cb0e511e163f587848e671fac399457d901a15f238ac80d0e2915f63ed857c8f871f742be45218f8e14823d5c7c90a41) (ReplayFast.packedGroup 6 0x164c6fe910b1b62502469c828f1cce355c0e094229aaf0e1c27684ef039e0c141a483271bd20b741e28343004e00dc01f8d15026e355a885c5530aaa173c14581bb0096014406a8d389be35084154823f0aa64f646f682691b9e37c43a6915d221637f432e86851c0537c60c584eb09da13bc26e81a1033a46046f880311c0244c46ab53d9a84208fc2a9855527b2357c3a6915d28560a1c88587651cce350415980d0a85715446f1870d28530ae43844e678aaa393e5b783a515b9357e0c5823f034206740cf802d0062169c2d885ad285a0994200cd251abe399c72784bf08014f66a10855327b250a4a15865d0d22378aa17c051037550aea1582850aa6197415d82b5135d1a262a986890cb950b61328e5aa857154c2aa865d05761a440688d4ea85308fc2a985551bbe397471c82650b4e0d84732819f0c261d348ae8229050a3534a13c0d901a14f66a10823f284e377c71c826506c2399430985ad033e1d348ae822927b20a146e387591a99509e2a9868d0cb950962e781ba8d07154c341865ca837506c1de54238aaa4dc2a10c2a91ac550662a986232831507e2a986230ba21982a0ec3470655506e299853105b60deaa0cc5d70cc1505e1778326a82b17bca09c7c50ec1503e02980cca81b154c2a889bf137612144dc4d8b8a66148c0b842a9834e08fc12d826704c235a46c38d791ada50346b983cb055236246b68d791ae60f2ca0742a98c2609c433482a90ede457411483631ade0bbc6c5540f8c2608fc2a98555281e5044154876f22ba08ac0488d2f015e0342a08c5530cc61972a07c26f04d634bc6b285d722e150366bc8d8705ea362e3788d8aa813154c2aa9408a817154c2aa826d04f2377c6a69409813a501e02e80d4a807500c70b8de903d63662a02c50f0ad5500ea018df503de3652a01c1e703ea3682a00c3a3075a2bca9ffc2fd097e0bea9fec5c104ba19128c7c61d04b2463a8b2c0510b9a09d4155916503754fee3288700a7f310142448468a7ef143c0a54cdf8926337a671c4870916338a66fc48d092a337a9fac6170c794fce32b840f08ed100621985b9007a10029f8c07f101e05242fe84f3080610f2077c4fb0912156a04dc0ef0136009a9f7c4fb0ac14fb627d84890ca21584946d28d0f99487e26484d5243e156a9f5c48d0c964fa437e84cb09a6156c9778466a7d3209c41487bb2402119c264855aa7cf192c8ba86d525c904362858079021a05229f2c1090a9e142c261920b0b8602ac05283ff00fe191c0a453e3812e08f29f0c03d0b7210cc1ff53df8c3a170412e8640a7671b349d953dd8572196a9e7c2e5060149fe1aa83e09d6f04242614e979d2e07540f68e9a9d2f3adc0eb90249d133a5c0f581df03ee3a2274bd27f03e2076474b527fa79e3a328a1d143209a3fd41209080a287450c121824d1fa1450e7ef82472071306e3a0927f2286306a9edc0f105c94f6613f8228a7af03640738478a0d313f4249935ea0234364834824720213f6e81a8fdb048e41ea7f7d3d727b23ff41288feea7b3093412790c2a7af3f6c845825320f54f562e081b2a7a707640ef8fdaa7a346c437353cf83ca3ef2949c4fd0bce4a4c2ae53cd8a96141c2b553cb931e124c4c353c989fa1572235c46b0a2e156a9e3c60326954f162a2855aa7871514249855a818f03240638026a78306540c9821ca6ab153c90152c18c6a3ed28f4c11d0d9e13f41d593550e2b47a42ae451d80564a8c0bd851d02ae055402684d901f20fa438a461f8f8e485430f523789fa12549609236896b178425a53bf8a9e49a29dec5470ab54eee39980f8a5cf141409e461f8a0a187c88a445b8a92116a30fc61f0279116e31785070a9646a42408449253e208c3da91c908b64b9c37953b98892192c230930f0df94d4e3679352a76f14a42958378a76b12a43018442a7671b9490486fca76314f42088478a75f13cc0958479275b114401345d38db6174c22153918c36114a954c5090885477e11c86230c3a1ab2893c2751e6522ce01f88b28f8719442028449224d1cee9c8873a8f8344b4956473ba55211169c88187030a04ac222407b80f601c4013471d8126033a316c15b15da4e448ef8184896b123c2a384ff0e7604f40158417083a1f0428d84b508b618b43e1871d01f14eae06293a981d21f5605587d4a74f020407453a58bde1f143ab53a380e244b29d0c16703094e7e27184f308814e7620880c308f14dd60409374a7371b54529539981564aaa9cbc6d5061d4e5605880268f531ea41f952cb82c64b2a9c9c12724491bee37283250df54e460939112a71f056c0b8538d874e317a9c5c5ef00d64e2639487e2a70f11c42575385889211aa5e7c12b179d45d62488449080a45d29c1c4a10ad94e062808abea5e74bcc373537f8a1a129c2b7537d8bca3eba9bdc62f0df14de628684a50add4dde31a86f8a6eb180c254843ea6e70904127824d209d420e123824921054dc69b89373075a0e8c58a5373960a0e9460e537187520e7c1d58b06a6df179433f536989fa4da2023c04708054db690486e6a6d71dfc412928ea6d31414568442b886a10ac27b5367848e093481f47fd8ffa156a9b2c555078139be73586f11cdd4d8e1d583ad184949f693e86fea6c348042ad535f8dca46c68d8855aa6bb14143e392150dce135c09e535b86ee))) (q (q (ReplayFast.packedGroup 6 0x1ae026806a8ae30eb41d48ade897f399c1d6855507462b82258c4b11a6a0a3c6ef44b1850e0a146a644ad8daa4b52200c415095906ee8c58d5681f303e46f683c51bd1037620080dd04f606ea06ec0dd1bdd10066a68e4704f237f2183c64b1cd90abe2a3932485570e641c9838d16290aa63268b74854f072c00e859c8517155461583a5161108a6027942483770a3c1458d39281236c206ec27d04ee350ca048dba819b080c047c057008f175c0e540058aa6155406e80d080070d9418382d4800308fc6a7800100065084016819d0e9a45b43a7877105524574002804700ce0a4c2a98555011e188ca0c865d0cc2507c33185c9043a0abc1e18397019a39341df83051b9a06e602781bc819b154c32e941f00ce13ac26e868f088603342a98551015e26fc4dd89b70d9a4fb2066c0af1385023e0008d88808f154415382ab0786198ca08870f1cd900160338293031608fc1348005011e10040dc8683043a033430b86830aa60aac33186590b92011c3e48d64819b1a0c033823f0aa613ac2a884dd0556198c06680db0886360466f8ce3175d0336a0685550aa6024c066804b0c2e154432c85c903764e1c6df41b98aaa38e46e3804f037206ec182857704520d741b08e4707760f0c15344018aa615542ba8555080238e46a6917f054e0d741b1836107863834723831d077510062a986170bae1ccc32c408f8aa6377c3418ddb0f922bac6d640058aa61554047809301aa01746b2826b1ad1000e0008d4f0526508415485530aaa00141348003011e024c00380d51a2601741358d10811f154c0478aeb080234d41358d32880309bc13a8dac811f377c1378d4c800708fc0018d88800f154c2aa93d88007154c2aa86830006376c690800727b23522003c6830aa615c45758dc08007169c0cf874f0ee2154c001400584be00046a79421047e154c2a8809708021d343a987570e9e45b43ba87910e3e1dc4002808f000e349c73284331a9a09d413c8dc71c8e12fc15786630ce619d472e8e550872039425844bf8aaa0f0c1e583bf062e386a003c0971a1a197c1ae86230aa619842e4865d0cc6506421980071a66371413c85ad1b760dac6d984bf0ef20b546a9857b0d6a18dc6e591311b9a36f434784591b7d12fe2aa8305077e0f0c1c2400786ba09d41398d4306d634ec25f81bd000e0b4a25fc555060a0efc1e182ae8867154c2aa8432811f154c2aa8e391a3650646dc827508663502023cdc1285e3522002c553047e3624001c7330cb9000611f94211a9e12fc000825f0006023c2b98047000910060c581a1033a067c8c080310b4e16b4200404781ca011a002c23f1a9e508425f800104be000c04780050ae7349433482aa800b0aac2a985510cc619a43368005096210e472d40f9878e0f24709408f812e065c299852304ee09f413d808f01f234246a58d411a6600dc2d68057033e1d4c3c8838506ba4f8c2c98027045704040b840f98aa61554068940901ae3442001c25f097e08fc2a98555000609dc13e827b011e03e406880db000a0aba07ccd4b0cd20aba047c5550786023c6a08d331a860f2c1df83171a79023ea048d648007097c25f823f0006011e15580058cde19a47294003847e00b40ce87550e52097c25f8003082a001406d82ab00d619a40268d4a800b154c2a88733095d000e11f876e800350846a784bf05260aa411f82690b62000c3a6875522da45743d387290002011c01a80f90ae6342c20d876f0aa615546ec86150eca08ac6a3808f000a5094a038dbe9a1716c43b782ab00d619bc0028dd90c2a08aa3b7c5530aa212b4399c663055515ce033855309d6154426e8415087a110434b84af01b601ac0268d2e81f308fc02380350b6612fc07c823f0ae608fc2d882aa8ae716c42a985510aaa198c33784ad1bb2347c30a87650456351c047843381ae503a07cc047082a0fd2023c0f90c2a375a000c003008616fc1ff84150866342c0004003833a000c0cf40018b6216fc02183ff0ae61854201874d0ea64574399822b0002011c08a876e886716c420a8d0b0ae618540168433231a0672685c5a70cda172c9d2819e886710542d8802d033a1d543ab87290f8a10cc2d387738cda172c2f745b18aa61554138827704fa36b469a857580ba024c06a4433886615ce6ed842f1bb219bc1554433882a08ac002806a81f3154c2aa8dd704e21d941158d45011e0014a1294071b79011e02183ff01f209c402340f99a2610cc6ed40478456002407c40038b62169c2d985750ae6167c0148001000600b4018804704e208ac3b387770ee638ac6ad8e5105e238241b182d88ee70ffc3b791311cc24f84695476f9a1610cc6ae44bf831608fc3b9876f22a245740d0819d033e000401680310b3e15cc2d385b10b5a100412f804704e208aa023cdd71aaa378425f80468803100472d4d5f8aa21c226a7cd6d04ae353a6abc051051a50926a7d4211ada357c3a6915d1aae08fc2a985551a9e3754a158e470eca509c6a1542b8aa619743488e4c9a9f50846af874d22ba154c2aa941b056e0ae41ec80d1245a08fc6f187651a9d506e2aa941b077d4f6606b80d09be3015c0134d578a6614c41c38d5706f2095c6b64d579be2095c6f89421047e37b412f8df90b5a067c3a6875322da1e146ab510b873e0e9456f4d57812e065c11e865f0b12) (ReplayFast.packedGroup 6 0x35a2003c1d11a7a34c40f781ed1a92197c6844001851e35b400080f9051e03743b280071aca076c6b9400784b203740d280070002357c1a385b10ea5096600080f9051e069406e8765000e14cc298823104f6096469981db03a6508c69e8d3105ce0dda13dcd5f1c99096606e800101f20a3c3b282310a6614c4291942306ee0de404e843305d60bb4934423189da13bca0e40dd8aa60694003865d0a6614c42a8870f01ba1de43ab8e6d1c9a378c1bc8287078e0a2a0d2c28f01f200046a08ded04f609643ab8e27046206942ba427b9bda1a0c3998e1284b30a3c6f680f91a8200040e88347046216c412c826d80ba071a118c0010a6614c4713942306ee0de411882e7281210cc17541a584e609b46dc94091ba5001e14780f9000214cc29881a50eca1dc40038d3303b6074c69e8d31068e0b9c2d88d4306ee508a003c771000203e414781a50eca14cc298871f0ae6001c13d834705ce16c41bb942319c516c617383470a6614c42aa83d7078216c41bd471f800e1dc400080f9051e06943b289bb0e3e1a546868cdf16ea1bc40ee8d249a1b0004175828f09da13bc177832904b614cc298837b26ca0f7238fc001051e1c7a66fce1f03b6372a4ddc00101f20a3c0d287650ee20bac1798d8a8ee3000407c828f034a1d9469c8db10ee226ec68a81d703c236546f482f51c06380434a86f11bf126ee14780f9000e34e23b8cdb11bea07940038d148ecb35b40e887650ee235242ea81c903960d1c02b8d3d03e634223b8c1d103ea07dc69e8d09068e1d323b2c1d100ba45c40e385d5068e360c0fa8d7284f726ec6868d20834b0a3c00081d1034a03743ab87650ef22bac66f877122e217542eb86af01be338c1e3871704f6502a671cd1d03ee390a66fce4d078e09cc38b4aeb8aa21c324ddc1f703e6385a3b8c5330a620de46d687711b751de63b280dd00021544a04809d0866337c17547658aa21c343b2477186c21dae3b58227872e089a3b5c5550e2e0eb45914765851e380a3abc28f000215442aa83bd283608c4a0484330e1a16c41758db11a2a075c6ca42eb85d6074c0ee8d0e85d734440f48d8e81bb0a3c07c80010aa20374a0d82eb19be1dc2175d41b0aaa0efc14780f91a7200042a883170e1a34cc2d881d31a61069607c85550aa6069206ecd391a860f1c175871704e60374a0c8d328e2f155414587910e2d0bae6a185330a6234d41bc826d05150a3e07c828f0aaa154c15d81a4851f03e42a8828f0e1e3632147c5530aaa0adc0d2426f8c962c320d2c0d11a5d03e60d28d7d01f206942a9826f051e0bac15c922c85d715541cb83a3075a0ea45918791162d09be07c81a50aaa0bac3c8826f0e2f18dc5848393160918de1cc83ab183d09be15b826f0756275a137c553057219742aa826e85d7154c2aa822705160adc15c89d90cba0e94137cb0d1626192c6c442278aaa0e341cc8b0681f30694000823f0a6614c43bc837904de0bac6f78ded1b9e508c1b080910aea089c07c871685d706943bc826f0a6614c41bc800105d6508c2ba80f907ba0a2a2bac551068e1c3431b42eb834a000471382eb1b76076c0e981df1c2a367c72182f51c921bc47268e450d2a357a175c1a50ef23754713826f000208fc2ba8e470eca1d9c3b587770f260bac72486f11c9a39146af86630d2a1a6c7218e4108ca446a175c1d113761dc46cf82f705d607ac0f48d591c0e1d5c0758363060a0b4a4ddc4ed09de0bd4177832719c515d6713800103a2154c27684ef0aea2bac2eb8e4503921bc472482f5282d09be4dd827904de37524ddcdef050a373a3bcc7790aa226ec68f83470e19347e68f8000937700044dd8d1f84b61dc2686c1f503ee345a671c1d11bde38540ed81f303ea338a4ddc9bb1b15338e3ab8dba93771de40d28d5f00020744299853105e60ba417b83770fd215cc12c869516ea508c6f781d31b3d1de60d280b5000216c43b8857501ba18dc3a98e028c6f0d1c1a587910ef218da3c8c5330a6247da3bcc5550ef22c24541880d18891de61bf8e3e8c6f15546158b07186e492454041a5800215442aa8791077e506c4dd83170e1a16c40d28dcd1c06074c6d542599b3a37b40e98db8834b1e44a0d8555077e26ec2a8870d0b620ef416d835d060a08fc12c86371b560bdc7078e6b1ac206948cc877893771e446b9941b0aa2338c38689ba9a17342c0fc81ed1b41342e69081ef1a1d26ee0008555077e0ef416d84ef09da0ca40e88dab03de07b44dd4ce38aa2337e38685b0975f096c17d47919b1a0f5c6b980010f2207d40f981db03a226ec6b24b759b8a1bc46e549bb9a1a197c6c147919b1a0f646b64771a80626ec3c88de903aa07b43b849bba80607446ca8d9903b607cc6c7865f1a1d1e460e881d303ce07a46da865f1a2d1dc60e894031b62197c68a476f80ae072a3abc1c9038e175402b8d208ea707446d581d303d23734696874d80ae071a399c1db1b711c7e0e88e031c4a07cc0fa81db1a5a398c32f8dcc8b63000412e82550b62373431b82f51c0638940e881f303ea34b402b81cb0baa398a341c1d11bda384c0f981f51a3638c432fc0570baa072a31bce6f1c7d16c671f8e0303b639bc17a8e248aeb15d4134941f283215ca2bac5530d062bac2b9c5730aea363c0f58dc08aeb077c0e98da08ae736546fa81d91b61)) (q (ReplayFast.packedGroup 6 0x2fb624e8bec86fb0df415183cc9b43143424c85689b3f1af46cec54d1b39108690582a70d7a0fc4374913f0841367628381152415366625493a69b2b12842b484df09c611e429e818081db04ac07680269b23046c36785050f8e48543bf8beb027e0c4c2ef8067036a069c10e4a5d8bce179452e4d8f8c0602041a4821e9b1b077c8b24d8b8a924dea6c4c5052635027e293809e95eb047457a453186a614c231bc3ad0c6d16de2db916a9b0f1b548c24d838c3a4ff25f8c24121052fae2828bf0880f14145f543e987d2101a6c0c54d2705207e101881e9afb14149c04d73813a08d20d0c347236d062e0c581a09acb065c8c34d6381a64a8a6b0c12124490a9e28382a69abf0e349324d5d873247b26adc47d08f610449d64d598ab212543e987f30d0112fe16d81ad035612fa268c4b722f911ce06991c702b21344290409f813e11ca409c6cd1025355618182fb0d761b226a9c121029e059492b4d4f87d6153c6a6c1150985352e22493f89a930dfc9bd43c7a40e0f141e38f509a8f418c84b824321a135161f589bb002a165c2c2810725f202bc0d986c90605350e2f391029a8316342c286090f96181a69ed3611035231e2a486f2917322e43178635118d22e64aa8631117134ee41191c90de534e624393b89377153c4dd4d35874a4992698c38707b934be283854b240534ae1f7859307da16342508d0a9a4f0fac1f6858d0b0a1434253843b087a02043034d2587d626ea68dc6ef0a81344e87b90950cd243e2688c6cd0ff9342e32d847699c7196c23f4cdf841606ca617c64b0ca223923eec54520d119fe14c867e8f9712a43ee476b9d121dac3e58fc503d23a6a5bac3eb07da14442204b0d874a46fa577c53f0a5205c24e6c353057e0f924a3d3e304d124ee4a38485091e24ea4a3c947091224e24ddc50b1d6d1f761f583ed00fe144421e47918a224fc23b5ce891d623f7c0eb90208eb308349144689841a1d4a298c1a705620882291c0970fb913b619f92e6897f0c8c0e081c322f244cc1bb44b1834e0bf2228c0bf08a211e2183c49b22890b7e7448e9705be3fa40f98e9285bf3a5c7ef42a78a96130a147c54d280909ee4e680b9138909be8f3928e846314149a68bf0834b47a45dc419b833606946e9824d1b2106961218ce2833737b46ca82471b9d037600680170165023e66f808f049a094c6fc408f9b2a09446d24007808616fc20140059af209446c340018002154c299853115de023c1c38379034a508c1a38231000a001c15f82bd0cba12c406e85530cba15544f189d906c20e941378e3881bb154c32e84b10aaa377c4f189d90c960e9458640078002023c299853115de0e1c1bc81a528460d1c1188005032a13b4277832705be1e4425f80dd000e066c6e88d9103da34440f78d131bb64674153419b8a6614c41c38379097e0a140cd827b00ae072c2ea828f06c2038c4ec428f9c2638c40f78d9c84f70a3c13d82471a3607b4709427b8aa636746d3824b06c2369461786990c9630d206ec08f0a6614c4577838706f20694a11834709da13bc193852305da05c2002c5530aaa001406882bd097e03748b887590afe06cc14740dd8aa61554006800f01a9023e0478d251a5d023e0478aef000209ec18380dd0ed50c1e13d8307011e2bbc3448b748ed7377c71c8281048e092c6e38da71cca07ec3b8430795de349c6ea8d2b0aa61a4432e427b811e2bbc0cd8d891b1a09ec232864b060e1a743538e531bb2092c7164307811e2bbc68580010a6614c44f18c43057a0f641bc876b1c4d09ee6858553187a0f646be419b8aa61974344869116e9023e5778d0b0002154c09a819b07aa0f640478bc3138a0b0c32e83071791023e0478e6d0512378a047c5530cba0afc3468741011e09ec1408dd103c6376a047c9bb011e0a3a13dcdcd0aa6175c698419b8002342c09a8aef0aa637540cd8d9f04f60a241408e471b76175c0fd8d3183961984006876484f7154c13d419b8002342c09a8553033634c413dcbc3138a0b0ca15827b179134c60008d0b026a154c14482811c8e36ec32e85d7057e1a343308741233a03e41a3828e9a570a247234aef80022bbc30e933895df34ac291853302e214c40008097046a0ddc1768d7d1a3e1e4600085551a622bbc99f83a50f222eea698c0010aaa0eb46988791280134ce17683769a63155457783a915e134b63288cd095d72bac6c64d2b9b1a349e1ec8aea9a4b154c2aa94269a4304040134d1f9af2361c1298d629a3b08e41bd4d178332065c1bd4d15812e4d5a688cd111ba6092471a4d11848e094c6ee47c9831a1f22685cd0b1b19207e071881e9a1f162411c4d0d8a6614c42aa871f06ed342e1e18aea9a13065c11d8593004d338e1208d9c99bf38d46f6824f1b392dd671f8de3049639aa4ddc9bb16ea36840ea8dc096eb078c0f78d8e937736d470b81d91b311de62e281b28ed71dac72291951baa091c6cf877180824f523b5c24b04a637546cf8097047601043b2c58103651d5e04b82348ea716ec399c04103651c7e18b83be8e2f17540e446838d6a0b622d8c3bf06ed0a9e2ea85b5054d15d60ac92a28ae716ec1098433807606ca175c2db077d0a3e6858d991a2e07c470b428b88924faa13dc64b1c8d096634a9196844f015c0e641a5844e1dac1d1871681f3175c0e440dd8512) (ReplayFast.packedGroup 6 0x14248ab84a91a9e1af47658865068e0f741c39265104620a48e49201278a12144338e670156217c75b8a7490cf02ac4338aa71d6f1f040618bec90cb14246a780ab096e13f42a28a9310ca29ac3e0808d9cce01cc206881701d2110c3e38eb701193b2e08c8e150f9a1f440699215254605d41c380b507ba03a419692049d6f177c36586e085bb153c1a3914b0d8a1b1c96d81a71d36138410d8013002a0b740e186398c72167274dc531034e276697480869127224c27e85450aba1f348f29265075a15149928e6113b13a5e0ae812891271b342a284fd0aba1f348f288929cbb0d1c9194cc199820d1c72e82c307ba0e1c27e8545247a4992737c381248539b653b8e671551372e6e590669cd71e2c1b44e5d9cc213f42a28e5d1336398e91e8e6280174eec0054e6787024dda732c4851451398e366933d132d39762a284fd0aba1f348f286cd264a3972730c347075e2ebc1a383af1ca9397637f83ad13b12ebe16d8baf06e5395616d837305f6025c02080b299832a6c58e8e150f9a47946604e5387820f8a728c6350de533063668cc09a630d4c1ee4d1186a634c2660d3630dfd201656f880516fd224e37f83ad13ad101e20388931ca2336408392b90a8a34442478cc1252e283a728c1070e1204848908355196a46f41f280d700a600dc049851101120ac40594e13a5ee4a5a449c4071126384c08a8cd49c27056c7098cd49c4f01040d380b29a2313f41c38d109a070e1c2f148939126340c71384fd0a8a0454088896512ce33ac2478a330ab61cec3e68e4d870e39268f292649c4f389c27e854502b605c42a7896512ce33ac2478a330ab618b43e6838723ca4702713d1ef02b6321c709c54f02e1224e4498d039a06310e08a854f271d224e4498115022204044b2896714662bb4955489391261af40ad915712ca259c0b8852714664b4c9068c61188633fa076c15b01da444a621c65d0e12121432890fe912747bc4498c4281db061404980ec988747bc0ad817101ee04545698c8706724d4a449c4fd0a4e153c5698c87222a202490093c5090a28cc9068cfe880f101c66c8b390d9a13f44498a5292df0eac3fe4893875a310a203c40712de224a6a3c07f196b041c9204893912a224c0838355028e00dc3918b508a431154290432b8a220caa645c40908a125be4b792a5244e06847138d02865700dc1ee832b01c6080c02b808892df041c1aa8147006e1c241f280e31c2625c44b78d030e47041c3914b558c6a351a391c50b138e476c6d6912c880f101c528872316422d541a387090d9a14145298ad5870e0f82429c54f17b11c8e5aa8a510a92046c19c85050aba1f445a887c70a9e045488a8beb0c3e1af42848bd906a61c8a203c85315aa101c1a381190e121b348ad8cb5075e0f824b6c47b08fe1024259440795aa322c19c86cf023214144b683ab23b2378c4128829242a46cc28e84069c8f42c486f83d72185390e1f884c68deb18d437a4e0d87023e1a5edc635118d214e42984fd0a9215743e691e517b6045493283ad18c12f6e5ed870907be383216ec3470562069c8b182fb04d20b7404b939497b70d1c721870907ca3df478380e317b539161a08f789c87152438483df264a28025ecce4324150f7e1a383af05b60f7c191931d05f5214e429854909fa15743e6924f015e190c5ec863513c71c247da48538a9213f42ae87d1242a1f34069898f13e6214c08c84070d9e0ce493b851d074e278a721c5092295390602b81ce9c73123c2f590b89c6b1cd42634e31891e1ff2716cdad24752dd6288807f1b5a2dd40a44e2b83260bea50dc48f1435389e2a2932519613896039843e9c3f0eb461a4e1b844a0da270bc073088538562a291d49c2747a44f9434d869a0af49194e0fa4ee485c8ea4e0d95aa2ab42a28804950b02c497d47bd957a2a1431780b90f79382608c915a9c0f17942f389b69c070dfc8d647bd8c9e38043de867c9c03193c9c24b6b96d60f426fec00d001e032a6fcc6bd1b3a30c26fac50d0932472a6f7d2cf08d137b635e8d9d17251fc63f886e6854b0a9415187409bd347946ef4d91834e046c36787c70efe364488a830f01ee1af416883009bc7046c9294de18d7a36746354ddf873249926eec38d2542357a6a6c54d0a0e35326edc505067e1b9a6eccf711ede0d8479e4dd7864a1bca6eac197012e009a6e9cfe117e240ea6e8d0b1208a0d8c8534083820e020a6e7c349034e08626e6cdcd20ae42ac1b190c29b9b3734827835f208137361b283612151372e82286df20d915661f684b909ed02b62a28558814f029c05680268c8f138c3234dc785c203d608f80f489eb138427a4dc5824601925bacb750a2201fc055923b0b0e163c2018607273d370676590eb03e240026dfc199032a0ca26dec4df24e5350683c907308b241d25bac07f1a822dd26ddc443087a16e4201481d80a600dc044435782be05740838357028e00dc40e4db9a0ca42b41b190d49b6b05740cc82e50b2e44b26d9c5111376042421881489457124c2438a2a8dd3043c44046e38dc6132c3744db18c961c0c922938486fb0e2c1bf837c91030d5c97c481d8166069c35dc30305f61aec172437d9b1620743ce83cd06fa0a943a0487f90fe22040134dad824601d40a44dab8a1e153407285688107020c4584da78a9e05846d2c11502e1)))) (q (q (q (ReplayFast.packedGroup 6 0x102422889d9004d221609d808d110a101a59dcbeb027e07941894885910a2cec08a8a3098cf0ce408e889896771b3c07b83390a0a047416181150756476441287c7242a1dfc5f5813f0626177c0f28067036a4cc45d842958bbe4cea09dc407011a0a5409d8b3a98670b0c72e4bd7818603a25bbcdd70dc92cee08a86cd09fa294c1d68a8a963f025c05949d9818601cc07441c3817e4c0a09dc9d909fa04ec08a86cd26c6294a09dce1509fa03dc0b081190fa2485409d806724ee0d0419683af022a0b6c1bb86cd14a60eb45bb82bf05b60dcc0cb83230386237489984bf2591276670a81190f9a479436686ff257a0eb408a8c30852b023414a8885822a2b4214ac08d080e045414a8a31058639746424295910a045414a8caf022a152493288232392399c211c0af18250a561d283ad1865023604682950846293c4ec93bf169d2766594811b251e0e7c41287c710ca2fac88a83530d7a2ba45a785eb22ae2cfa211c295011a108c4ec93bf15a1276619c811d07564764412877f10ca0d4c4ec4a9d8a9e29e68ab8e3493b34efc5d8880318bd224e2de86c890cb0ce436787c70efe4454429c30f0d7a0b4417f4425a0aa40fc1268fd48847108c555839d02b210942a483811cce20443c38892884712b48ec8fe7104a1af43e38caf17d6153c5ec915706a6108a3d9c54f22ae131c168873506010a560468407052a2c7c3d983af05b62d9493447b396520d1c52785050a921ecc4ec83870d9a4994411882523921f1c7338aff0572214c37286e10682177c57488650a6200dc74d48538d7a214c5a749d9868e276415c83dc93b31b34594854915fe399c40891e5267a2c4247bc54f0a811ece2a48b29058602bc1ee8aff070e399c8e19264852b023414a87b31539224e1b4822515191ece2038347099e39841d7852185860f72267caab0a920e9493288232392399c212ca79015e2632211cca10bd62e52188c5530812134214ac08d080e0a5408c854908460d1c18882c3015e48cc1ee8387015610940ac9265104620a48e491b31cce05f44618bc71826231405a80b90a9e1f04607817109464ec2212c549084a2f8c93286351a750c464068310884b1af44498cae884715242828c7b13e20b0c0578bd711ee0cb41a989d9170e31b42f5806902b2399c408881b102e1ecc3e386e709a6133c2128521084523de2a483dd070e499441191c91cce276463643119cc227fa14ac505011a101c2a48311058602bc05580a511ee2cec1a38e9724660f741c382950d9a499441188250f8e47243728e670d7a455c609491787020894821429597c6245c61982951ea12cee2a48bd713b231b458ace6710222a9e8f28d3493b34efc64248f7814a02ac05782c302320cb41a083dd070e23dc74b9233122e27649324a498382009a4ecc1590a92208c41491c92366399c0be8741016a366248bc919122e2e54553802691ef23e447b8b870c064dd40408d990442087c8b4805d0f810c460468311110b20344ff43119cc227c2046c08d0d9e13f42a2840713b247a41888a49091e156c3e787d123921f1c4428b3b015e28fc58a8bda96770c444bc4b158d7a2934449c54f22952216196835311250c4618882c3015613f458a93c50902123c2428885110e2cec59e854f0f8205c420880c30a7a11e258ac3050f9a1f448f287c717d6445435e8b150a9e4efc26381710e6a4b840ae8bed86022c662c182e4962b2cf42f591c11a222b9a188c4fd06224f14247899e86231f443e391150d7a2fac2ef83390d9e13f4188899f0bd6264a54bc54f098d2766046840723d227644bc80af147e151454b8635149a1bcc9df88112522291254bc6bd22ae29324eccb15015e15144ec8a970d7a455c5938afd1cce4a444084a978a8a44543ff880123ca47249478a9693b3029405584a9015e0b0c27e816124d24efc2938529111e223458c93c5090a27645a64b1989521b3c3e687d123ca1f1c8e086fd17d60e1c32485df16ca1aac17080071c4a009a58ac4fd0a8a4c8435e915713492bc61e083dc93b32fb498680c32342009c170837a86230afc1a9831091274a7451e480593b2088216ec82324c902362038cc1100a02342a785450d9a25e40579269147e29145208e6723864cf2046c805080e33042a784fd0a8a023416e82c3015e49a4449834722960f7435e838724ca208c41491c924022a5c9e2848f1cce2bda449c54516322bc44338b1485bb101c402808d19822664633854f068e452c35e8e6f1126153c1a3914b0d7a39bc36684fd0a8a26544cf848f0ab61ff426087d1070e264c3e382dc98cf39844cd42dd8dc2177c16e489385722652046ccc10a9e12dc27e8545234e14248ab8d4f0d7a224c16180af24d212a40b880a50a660574046834707ba0e1c3669265104620948e487c70dca0d0454b8e67234e21e43a087c1154f07046c74a979ca22bca43fce6707020894735408d89fa15145788b15011a21fa449c9991cc2266c27e85451cc5219630181a705f60c7410d4805880e33042a784fd0a8a224c16180af24d205c40a98865100a29d41a383dd070e49944118829239248049e2848f1546399c5384a758a8a2a5c5498a6b10cf123c69e8e66900b151470a87cd01a64a8c1c383dd068e0d4c40284c125c6319a432c54f02e214f4299815324d202bc16184fd0a8a) (ReplayFast.packedGroup 6 0x179c7d442d98d9a2ddc2828a60855316042c886c883db321c7f38ad280c714145694029854215340e2817102be05745c48b4d06ea1af4934806300524acc16f8d5505b215fc2c085850b0e167c31786b703da0a1e1ec8fb483db153493485230c5e0a4c0b8815f07861d3c0f693dd150a0aa43bc85e721ae43a4833910106c20a1c540477994b229541d2864d21d90aa631785490d660d0404580590a1a368421d84810de6206c40c873d0fe6118433e8449055107b605980370d661de42f3900d03da3b523bcc74114b20e041d290c28e9f42cc78490b1216a42f48228feb0066179c1b081a3048e1d4235bc2930a9a05c429e8be901ce038c2b4914909be3de49eb86b3157a121c3de42df8b8a098439942d980c615349348b4d05b20f645698e6106823df216cc54d24d2018c6aa85810a4615fc5a692b302e2057c1ba82df1cc20b649ee8ad306823cf47bd8dd91ee20a1c61a42d99cc20b640598635006e1adc8208341074a2ab235bd0bd1fd607c475c42df9aaa15340b8815d24d2161c2c285810afe018c5a683750d7a02bc5f480ab01b2039c6be865b1ab60b7c82083a51c3d0b7e7bc86351792304432893b280530f0c0e882bd056202cc0148041006e355417d85830b3e0b9418282df0c5e3de435983430f061d3c0d18f1c8d673c1409b8e8285bf0b6431a8e0d14010b665f2880d14f5018e2a6817102be14f429c8b4d06ea49a41e1817307ca0f7416f862f0ef24acc6a0819305de171402081b30d9208fc057825b0b1616442cb86b30d6e44b416c80631ba2179c1a08337215e435c8338363152537465308565867220345bf40638aa2205432d832922e2018c27b847f0a1a159450a90fd1a2619b484b42d99e1242c48538dd101d60b648b983849a8335542bf858127c6196c7318d410bce40340f3909c9a8309a43a08dd30532375c5b7477982be05748008e2700822fa476542df87ba15340b8815f02ba14f429c8b89169a0dd435e92690ef2389c9598e6105be064c17785c500821b242c585910b2e1adc8968d4106822b4a6a0c3e51cc235047358ad29a83064c2a888150cb60ca48b8806300ae13dc23f850d0aca285473f8d4103ee42e216fcd5505f616042c182e5063a4f8c16f826924b1389e71390019aaa4bc417d821b0b060c74172477987ba0e1c2a6817102be2d341ba926902e602bc5f480ab1d964acc82087791aaa40042c0823aa08315249328823239239b41a08bb2a003400481dc6351829400683c8feb217a4dcc60d4ecb9d96064c2e286c90b16165c88c912d00e2087c0e083c09d97355497882210b0a161c9d14eb784c6190a731d079217a19b485f4e418436390411042a1838a0a845184e51a76e49a2150cb4d078605cc09d862f015e190c7da8b4d015e190c0e283c302e604ec3178e5106a60f6c1eb834718262ec464282a1271a422a6e0c5e7054242726b1c0371a7b095c58f4b898b86010c20143759b32224a0e2c54f1ac634f428393cd2352484c15393bf09021af41f885c3038a0f6c0b888b325c2057c218842f01662b3c35e8b4d1cc618ac1a3835314f209a41ba87e90ed50dd65c484ad172d07162839213054e170c1f886bd235212046a793bf0aa2153c25b8b4d1b8205c445992e10a7a14fc0ae815f1b42109c05986c5038a0dd4567c62f1cc507161ee826104ae197417d862903320714172437581660a9c1f8850724261af41c38375159e39ae7f389f2959f15245679129261e49925f7c50502321b945f7817c86eb141c90986c5054e170c2a884b70cba0c7c17d819304b6205431483752275398e2a484630f621bca730ca65101a2e5a6e0c5c30c86366431e859502e22a1471a826725c205741ee82fb081a0b9418fc321063e13da69ec3c302e604ec3178d3d169a39447da854f1b8218f42c493f506a6465c71a8e6094f3153c17a8a789cc33edc7b1866d1f5d394669e83c302e604ec3178b4d07ca38d47da4d3b9a76499271ac2650c85389626e85409baf0e049b98ff69b8316f42df84c69b33160c2c8863c9ac702ac6b18d9d1a9a2fa436383fe9ac72d340578643078605cc09d862f1f6a34f65a6870899830ce47bc4b4d878605cc331808d0a9a1c1c96b925d24d215b49e68d7d169a0d4c0458cc113161c1c9e683530a9a05c40a9926925ae34f415c83e3070e358c3ff911517d608542f584ad193d34f62a6817102be49740598041001a1c1c1a98347065a05740a9926925ae34f435e830105ca160c2c58609039a08543b583d50756370210ac11d0d9e08546f64d3d8d9e1b94688d24f0ffd33061e181730cc60234383854d24d215b49e68b4d068e2a6c1e181730cc60234383854d24d249742b693cd169a0d1c63dc80d13cd2d362a483e507c20ae415f869f070e2d349328823169f47247364b4d9efa0d049608740911b0d5465a84f50a42351405283c1024a3a5c442cdbf24ad0236203808d027622344424b1d8892121432893e90e0527662068442911b2c7436784fd0a8a04540808111134a0b0c44687fd07522c3a446c88f111a12042478485167a27645a64b1d969e2c7463d4c338a124f1a58ecc3316392d3e58e8b4f18f704544d24b1d822a2c725a7c545022a0d1c290838724ca208c8e48b271cce02bc57e47218bd61c82442c115169d04ee09d91e9110931b624293c493b3)) (q (ReplayFast.packedGroup 6 0x2fa433183250c1615340578643014a154435e862f04f60dd40739149174a391455f43758d9a198c321862f07ba0e1c1ba86df03da0ce42b243258cc615340578643014a2fa42a8862f06a60af41a683dd070e1b341ba86df0aca0ce453b8a8b064a2afa2b2cbd518f20c9461243759c3242c483c8151208a090c3528bfa864b124433f421b80c603dc10d8763064a279c3178f79131622643de911d24c90c963b1821b00c618bc3318be90c160dd41798347015e0c941eb83db0ac90c9686f832522091e1e19683870ea90dd65f486630c1618bc05783750f0e1b7c882889907b243a23c3d0bd21620c962f283248ec703dc3b1878713cf0cb41a3898b13ce0e941d58c6a8f0f1d8c031821b01ee198c71a878693cf499441292150ef122661d283ad1bf11e1e1ee83870f0e499441491b313161ef61a092e31bd91e1e9328825242a262c3bcc50524ed1d8e03186630e9d1c8639092388eab1b3493288250f8e48e4373842f8bce2e9210dc063043610ba352d265241248e2217c42f131620344fe442f86a60af4057837587ba0e1c5f483750dbe2fa4317842f1c1a327c248867f1bf110be3178bfb24ca12444138bc50fe6193433c43758c5e15248588325092242ec2508375195a1b349dc437589220e0498b8c0c864b327c1c08bfa84370d4c35e80630cc6190c6cc82b10152086c1ee42f7838a023435e802900c618bc331936915a20464192837517620bdc51885e7085e190c3528347190a344494446a584f60a848608c8507b2317c1d390b2885f0adc72e8c5f190a0e9c0db86cf25121d8c1894375864a02340e28ad10d7a00a4031862f0cc60d4c217835304f633046424325838a4da401480630c5e198c2a48caf06ea2ec417b85e714621d3c3528347015e32146099289064a399a352c6a521620e04609474f815e190a352c2b705410dd60148063038a1a941a98caf0c5e198c7c3838106ea304a352c3530cc610be321837585620a8638483e4850f10bc962408d8052018c3178549038a0a1c046832d0de6205c36687c716ee1b8c28285e714c1023604680630c5e3ecc2a480630cc618bc71a82a0811b0a1c031866322620dd495982f90c5e3e7c78e8fa90bca179c046428780c618bc1438fb30a92018c331862f06a6190c15882a08437040408881a705fa06649ed831d0432086c2da863d0b12164c9a18604850f018c33183750552044417886a50cc60dd4317874f05620af458f828706e51d3e1a9862f0a920a8615083dc8d4b152431786a5070e15243178d3a8d4b0d4c1ee82b1046e373469d83ad18610bde568834117610a861c38d3a838b045401440d18c863ed2046c0350b660fd43d387550345018e07b811501a20cb41a9808d00c62ecc1a38ad3190e1b3c08c91d9075620943bc87c70efe2cea046c11501a20d4c19683c302e602342a680f70e0e4b5c92e856d1afa12044c586cd142e26f42f5806922dd034608a83c302e60234068821500c6071407b82a105ee09ec5698de3190d0bde1508115078605cc04680d1042a071413d89e6854304541e18173011a03443a782158e0e0ae41f240d181ee071408a80d100c60854569827b190e22646f1427b875e48cc16d931e842b152460a8b15196103460e283c302e602342a6870724ba4d642b683e50d3e1a9415080d10dbe4364378910481a305cc068910704f63bd20f6ca61066e2a6a0e2c11505ee0be4178811105521af407b821506ea1e1c05481c503da0ebc919825706e507160e287bd05622b4c1a08e60838b2b4c08c81c48f7b08f413447878f0e1ef458f8373075e1b345698c67190d1ef61e18173011a15343c380a510321ef24f3cad311330ce4643481981ce15b411c83d906e51ef691981ec8f0f152481d8cb1074a34ea3bcce490e6d1ae627184e1065236fc5244215822a0bdc08882a90d7a0f0c0b9808d0a9a1524383925d26b215b42b583e507c2136c15c82bf0d3e0e1c10a81a105420b6469d86350e820cdc53542d986720d045c242a182e603448608eed04f718d413d4215842a1ae437742158a9a15440b6910d0a8202cc2508452838b1b3444c40598a9a15440b68b5b08c100a60e282a100521de45a6854d24d205c40ae8059068e1524317821505b202bc1a9832d02a61e1c36687bd0bbe182c2868da10ad2120440c93b915992066366862f0a92141437393b90ffe493c64147bd868e0d4c2a692691f6a0f5c3de8a9b14c20eac2f390e88f7b20349088de08f0f441c1eb90ef0d6f0e941d589e685b3366413393ce842b190c1a38353065a15340b8815f02ba054c93486b701660034020803706020b942c1858b0c0e07347da82d907b61dac10a8b848d6f0d1c1a9832d0a9a05c40af926917d202ac3058fb507b60f5c16c856505ce06cc2c0823b1b9a2e4c6e08be08acb0d9c1d583a51bc10d9e3058fef183643a216ccd4305b10166317830300822d3435b82ff0a9a05c429c926906ce02bc13081a707ba262c2a88f790d660d04045808500b21594286831e86cf0bfc16883030a9a05c40a9862f0a921ef47bc86df103239b453b8aa910220e041d2878706cd206635985731f511ef63178fb28ef30a840e287788f071acc7bc4779969a1534934874f95a6203465846b784ce190a014c1c5169a152435e837500520cb41a98347256607b431782d90b3f) (ReplayFast.packedGroup 6 0x47e431a898312fa05843d9c0a90f662604199811d15ea0c4c1e98d8d0dc530d61cc8d3a88e711cc4088d9f23f1309e5f286b9064a262c35c80af184e15241cc92651046472453b83830df1309e31a8a76982347946af4be58d722ec44c24be38892124439ec81b0e7a11825d8c6b9099e2ada5a1c50724252b462868409093210f24f4c1a706b525861f691828f670b6c0948815004e086c36c859d046644d235cc7b30d720cfc0b081190a0a15346f491e08deb0e0c37a473787e2023235cc6b90f661cdc1a0832d17d20ce45058be91b3a045435e89e905b60bec2a489db136a0eb40d38bb11a751cde35c873712572fa450547378d722fa46ce86bd0a0a1b3437287ff12be392235cc32514161ae433180af026a18cc38580d08d731ecc35c8a0b064b045419246b982c215346d38171014a02ac0808737065a0d0419c892d19aa2e7463884ab05b61ae42b4473782c215340b8810101ee02ac0528da7023232f49738737242a046466a84ab125a24ac2b480270d9a392499484e123360e1c6388b9d0692458a192c54d0a0e22cc192495f875a276a488c2cb1eb9229624c84090a1a4cdc6fa47b38f662106420833f1c062444566487f867e1414366839924f92106267833f1c062104566477b8ef615d23d9c7b3101a32523d9c36702324af44fb479789424e723bdc3a1187d1d161208ffa899f4f348d484ab0e1505565a181508017055400583cf9b4e2b42159c6cf06661b920abc6bd0f65055600584ce816f1524733400b879e002c6d38a30801721fc45283cf1b4e317c3cb83cf0566369c43f8c27162a0cfc08c8c850d9e36443bd874509da469493a817b12be2584015815502ae02dc0054b3b860616f46aa4797879e309c43f8b15067e1e5c6d38c128f2f15241c18be4879f21fc6138b15067e0f3c05789ff067e380a1e7c119182246b41e791af17c61e5c28c8b3a984f21fc19f80290e1a3df41a488a49823380c1c18be2914b49244528acc97cb18d41e78b77a41e1e5a43fc02916ee21fa5d8c63502692e9605280ab10292e2668a82eb86f60bac1bc4b779b4e334a5adc6c722a92d3654e830090ff00a44068c968f33152443f477b87221cdc90a80d30ef61e640bd831304ea0f4a59dc635241d2c6690a92e6962b0e541c88c26959b0cfc08c85050d9a0e6437f8e49104a20a439b91b3234a147409e4abd815e4682549c48701723802540c487017205f49678e0094f71af48ab4375a57e1ae4261402980520dd42a6850f0ad22d7c0838355196a491c0a591eb01ca00dc0918357011236d421882ff05f626ec0c985c5225a165c3644a6b8c5e231a2edc5db03991ef62c685970db615623c7c5970b260fbc68d47798b0a163430247638b1a0fb42c983ef19c50d5e083888106ad0dd60148355020e0dd41f28cb507861d8c2038e350c5e1de486086bd0dbe0c0c882826104161d4a3bcc62f06aa1e3c1f047638052041c1ba835507ca32d401b80e31a7a0f841c38763057e0ae4059801702be02240b885110a52489c3bc837b05a21ef2524c00d01652066049878686eb00a41aa83750e111de601b8a490ef2082c130881903662c6417f4a4981c600dc00c801f023e02cc0a582b113cf1444044481984160b7a3bccd5516320bea1bac029020e32d43b1881902c2371c3bc83d906ea0bfc0cc8a3111333514052925686eb041c3bc92470a52058444c837505de096c1bd43759aaa0bec31d837491330aa435e81070ef20e1c923852902c2371c65a8549113234ec31a89d09133058401b8d4500de0294013823903320dea3bcc5210ef12066014810702e622343b18a308f7b1b345d88c8524ca0cdc08e92188f1f0e1c2a48d3a8f0f014c065477987ba051c6b18e508ec700a408493bf0a9e349428589bb0ec6271c0144763a34e36b48ed8355254a1c8c6da819327fd1d561a982b107c9012602492f487f70ff41fd8735007a16e411044398872182a390cde301ee2192352c15d05c919fe04980ca8acb16042c186ee88bf1b3422f92648963201403b822088bf179c9b643858a9e04545ec4061838e072403085da86cf2fa40558115064b141c90992bf054d0c3e218913907fd0bde0b6854085b3141408c813e84bf028c11e421b881a134210cc24d2029071630e823a833f01c40e08218811b117c28b846280c7038c1504059a4124992014c029011a071417b8059065a0c942a6821b007e0d7436080630c5e03dc1e1825f05e60ba41a382d906e62c7c12b823f26c6422c8618ffd24ca0e14412878f242a45443bc819f053a2a2a16cc353065a0b6212fc353065a198c321825f05d20dcc16cc38707ae15ac9a884f90ea9016610d86bd00c60164187827b1c4607b616c81ec861f086c02c83250d7a018c33186431c6a099c91983dd070e0bf4168830f03da0ce44f7430f8d9a499441289ef0efe04741874059864a086c35e80630c5e016413d83671ef10dd61b5826880b30744192821b06ba1af403186630786190c71a8267047e48cc1ee838709620db402c836793de0ce44c540598c5e15249328823104a1ed48e487c70df20e143c791512302365c7eb80590cee262c5f589ee864b153410d816100c603dc5f480af014a0c941ba82f305d20d1c19686630c8635f431787870d9a0ddc376881906ce0eac5c28a9b18f21244034872086eb))) (q (q (ReplayFast.packedGroup 6 0x5cc55b8a9b02761b3c33184930ab61f443e386e70bce2984403c353057a0a822cfc6cf0702201a215c4b502ae10ac67a91e918f910ae25a81570a2613e427184e109ba136c08b81730a92108c70a87cf0f6a02bc53a813b0cc6124c317864308c23de47d1844906a610ac24e859f175929d608c8e150fa248540a087cd01a6204c08b8929823224a463886cf0a3a0e9c61f490b8a8e47543e680d3194a444463e44b582ae045c25a890b03422ada485c4b502ae242c562491787023fb2485c4b502ae13e408b81730a92108c55b83470276198c24982a10ab60adc5a787ce896b055c27c8117096a06843868cc7120b058416d8423102603dc0579269026a14a4052863506f6050c7da44b582ae045c25a87dd0aeb0d1c05780a5046a245c2a391d51efa3dbc79e87cd01a624145ef83610ae9241612582431ef23d4434e86429027151c70747dd9992151c8ea87cd01a61dec64944b582ae045c0b984231c2a1f3c8e480af07f20d1c09d8663221d0fe609a80b71929055e27c8da7022a153c28480af102612d41fc817102a62b1c5528a7315320e04367811d073a201c0ab877c87f313e42848115015e204c25a854f1b4e04643ee817102a60fe46538c0718fe0e04367839d0efa0b447f386bd16992406603864319f618c472343f9823214242a784f90a8e47543e687d101a64a8c1c3890109820fe495e8ca917220d4c290490198ee0e7464e47dd89f214240578813096a369c08b8cc90a8e47543e680d31926444463744b58a9e04546d3811702e6152421184b514ea1b3c433813b092618bc3ee855b0d7a1f3c26387b50e6d219e2a481351562219c55044b58a9e04546d38173023238543e687cf0fa21ed48e487c7242a12d409d84930c5e29ac35e808d9c86023225ac135121618d405b8c65120a240446386cf17d61afc36084b4902702bc2848da709f2045c5518acd15660d1c5638385154a29cc2a386bd0702204a566c115015e153c6d38acd068e05c40528153046a2b3c48bcca7180e245c6294acf8a8e47547be87cd0e12034c9428520959b369c08b8119257a324a551cda70a92108c5668acf1b4e2ac45518aab05bb0e9416e4acf891e156c3e791c9155604d405b8aa0959b15242a781151b4e38543e787d123922aac09a890b0c6a02dc26083f9091e2e3420383491efa3de434d8f74955747240b983470276263e1c289158d7a29aa485cc910ff302dc09a476580a6009a39ec50125f905a60b48dc6879f15f43fc41918082025c12d87650471045e1e18173022e0e643868f9b077e377c41492010fe20644952873c8323377c41492010fe2242c16d8f6d03222b341e7490b9bbe20a490087f1054a24545668aaa8e7b002c67a44cf8a9e36921fcc4950e610e2e07b935c854b0dfc7c64117899e143c88484cf16be155c152815907160dfc39e8117001631f208bc50f0a96043c153920b0b860c3c0a48147022e309a152c98f0aae0a942ab898f099e152c0878d25054e271c1fc800b12161c8a152c2a51949263e5f284ce90830d2c8dc44cf8786263c420855707862b3c2678b638016261a4c7cddf104a48545b1833f0232263c9734b638aae369c567c2a51589263e07b89338a9a49a23a4c05d019505de3a481769257120c98248f192fe0a7c4c748eb8f9a47c488f47f189fa183239ec33323a118362a3855c8863151c217c4fd26bd0e4626692c6805312146bf400b8016108c1c882a50052271c2878109137615342b492130b860c3c0a48123028e1af41f883eb09024b5c8d39251225a2b3c499439180520a9400584230a9a491c64a850f0ad215244958cbd072233543178a0b094202bc667813517c602da1c8c4ab14150df61d68c3e854b002c211850f0a9a15a40838b5f248e0a944dd9213138e34948d38db316b610c435e913d25ae36846d68117023e051c6ea832d14f249440a9815f225a02cc2ca863d04d20a4c1be839116c50df647588f10e7a23ea152c00b084615349238b5f020e143c2b48481051e30d425384a1095602bc440860d18ce31e4367811d176610bc152837d193e140431787f09767190c6758bb319fe40ec28085eb080a395c9794c79990e0df46354c67867a0ccc5c24c358016108c2a68b5f248e30d419989ee986b27bc8e889fc885f17942174c27865a46ba5f2c54d248d2dd6091821a962b041c9304af584b62c7a497c23f250d1e464dd83eb27c911ce204849d1b75108e2398a310016108c2398ce9020e1e440418b748f23002c211847319d228c4083851100fe12a46de8791008610f2239c02900161c34211847302e64a946d38b1507763e6a239c92f1262283465f807f0a22041c71644238052002c20a8473138e0e649328823239226242118a30931315241c19376905f15248fc414d824a0d2c0a64473882a271c669400b805211cc00546e38bce1b8a3d9c62708a511ce6138be90d72262c6138be917ca1ae457a898917d21124239898f0c5e1eca39ec4870c5e11242a4873d23f11ece2a48d9f186911ce8d38be9105e20b428685490aa2198c36683991bbe11cc412882b13061f1c3bf879d02c2367408a8b5b0d7a1b1461a86350f6625f257acc270d722f9424c88210e16469c5f4882f105a14342a485510cc61b341cc8ddf1046209441591c90f8e1dfc3ce8d9d022a2d6c35e86c5186a) (ReplayFast.packedGroup 6 0x19c10f43d185460f4228ec4950a39167e24a85608aeb137c23c451d8f9a4fba27ac7930ec1130e5ca84ad170d05a6366889a81fb03f40b444c185360f4a1e4c6030e2107760ee8228878b0f141e48f5288430f1c7bf437d872a47f21bac1071101013608b804d06ea331a031c50f09564422026c04d00c6045c1ba8ab32352129c65d84a1198a101428084ab19961794240854b0a0e1ba4952810f173631bc19b842086eb01342ab800a844b04741d3923e80c7045c0318375009a130425084a70902045c031822506fa141c2a584c31b3a353408a86c7061e02bc09a86430c621aca261c54b0a0e141435c8cbb198a179420281150841130608b8063009a46a41ba44b58702108e3188f8686fb002c66543758016331a112c04d0956045c02691a9198e04cc5d840638aae018a0a0c3ad187103d636683ad0dfd01e61ce8278809b05040318423009a0dd44a98951020e02bc4408cb5044a301c5d4807900de22640718ca7070244b409480f507ba056463f82d1070e1b3c08e83370ef90dd60a083550099050608b806308463322031c04d020e0504031804d02c249a42948d1704490a861c3832d0a4108961aa8cb502d22262031c141009a08941aa8063196908960b9888c82af3a5c0ab41ed904a1f1c3704175891233ca0abc34b024a051c27a8884828301340a08da702c2045c083888124d205a42948d1702ea055c66380a50156151c4968b9d18e2495c32386cf066e05242178511091e32f20abc1070696055a0bac107014a02ac0b092690a52345c0b488810a8e13f435e8b15198e24b45ce8c7124ae191c0a48511197a123c8d8873c8283013408b8141020e02bc09a88810a8e13f464a8cc7173a399c40d881724021f1c2ad8493091e101c65e880f0a22177c420928918e1050656d86bd02121e444e392a5015e240c98488ef026a0cb42cf413b87021be2026c1410276369c562813b1b4e0134196811702e607b409d8da70282045c55b413b828204ec5638547009a050409d832d158a04542a780af02e2054c5528a87070a29cc1d082250d7a0e041b4878b0ded04ee0a0804d065a045c0b98549084613f40ba813b0cc6124c317855b0f9a1f3c3e980d323921fcc4c78aa91cda056415b86f309820f7436f8a9b070e1a0433c811d02fa09f4545417588462a840ac8ab702ea02bc54a8135073a1e645414175954221ac43484fd0a9212dc08a80af1d2e04d44338e6722ae469c284881b102e1af490087c70ab612042498485080e2ad42048451102a009c94180730d964bac9a54141809a0cb419c834102820a840ba84b518fe2e0c2a391d5057a1f3472683dc82eb045c664854702ea4752150c1411b4e0134196811702e60dd40f6c13b096a198c15082bd03d90dd62118e1502eb1f346d3811706fa39220abc2db1b4e0584057926905fe14a405282a91a390506026834106720cb40a0815706ea33d41a0832d0a8e47543e681751c910dd608a854f015605c4052815302ba2f640ba827912a2254c63f8ba90f820af40e084c1033e363c177837484f3151c9104175870e0f7415e8b7307422e420abc1171992151c8ea87cd01a6055c08b827882af045c6648117065a151c8ea87cf2392045405781350a9e324c5ec838123690506026834106720cb408b8173084638543e687cf01a647240a0813b0cc6263c0ab84c107ba4ac463541578a920adc15e87411cce2e4a0a0c4231c2a1f3c8e487cd01a60cb408b8279022a153c05781350c6a2f6435e88c6809b01340a08da7158a05046d39369009a045c2a48157096a29d20abcda7156d05060ab804d02822b1408a9155015e1af45528ac7122e29ca0a0c04d02ae045c0b98549084613f40a0813b0926156c3e791c902ea02bc73644c1868e0a820bac115122a45520a0cab71542108c08a9155015e1af448b8134809b045c0268da702ea331c0a08cf4896b0ebc231c347089714841fcc70907c1050628281190a8e475440987cd0fa2034c90a814101ee49a49a48da70a0a046463e89490d9e14741d38c5082eb013408b8173015e05d409d86630c5e190c4f141758a0a108c40981191c2a1f4490a81411b4e045c0ba8e150fa21f340698505125105d628281170e1a2412026c157009a0fe40ba8cf48857258470b417582ea045c08a854f1a9e45545ad84c3015e1af466480ab02e24b840a98c7f194e254460386cf073a44b41c08bef00e6240405a84a9058603a21fcc157009a05d428281190a8e475440987d101ee242c057854f22aa187c35e8c691cde2f4a0bac175022e15d466441758a0a045c2a391d510261f3c07b91c90aea05d48aa87dc84f31dec64a41758d7a02bc09a8c9307021bda026c5050232055c08b81730a92108c70a88130f9a1f3c3e880d30f6a472490a80af028200ac21584b507f204ec33184930c5e190c535846308c23e8c7bc86c10a3e112c22480e706a64a8c0ba8f5d009a09e405d872d0f460fd426092370d9e2e1225ace150f9e4724282881301ee1f4408c81730a9e455430f86bd096a29ac09d44b58ff23192215c5050846046470a87d1242a0504033881301ee02bc3e791c902ae045c0b9842b07f20d1c09d86630c5e190c3c1442b8a0a108c70a881301ee02bc3e791c922aa2aac35e8bdb0269055e0ab842b158a055c25a842b09f2152453ac423022e)) (q (ReplayFast.packedGroup 6 0xb760b880ed822203b214ac295146627f464189ef251e20a49008a2118ca4f0a14ac9fd190627bc94788250efe105c505829506a60d544de898b0236200c4f04295852a2782041c083142e123c510429593fa320c4f7928f104a1dfc90a87c70daa0e7c20b8a0b05ba262c08d84ff100626f415f8a3510ca0ce45f580f7052a04fa641c9fd082e282c6338c8326492a9e89593c4920b105c4828a0a8f3705643cd4905a3de24144d242dd882e282c427884d06aa041c51a82dd134a47cc8de938f146213e42888a210a861b347188a1685bb28d420b8a0b196a00dc083835513fa213c42682dd015228842a48aa7004e1f7408f814b0a22022415881a71aaa4bc42bf8e40954f002c27e841714160d546378a17091e156c55387cc85bb27f40ac8a35139e324492d82dc80c3392c030902e99230e0470d4c8b8ca211249f493fa99071514510441793c20e5c20b8a31146a1b0e27e85e2879f0f3c3614c6589fa28d220bc41719052d3e240867d0c5e28823ffc9170f291c664f78b5f131511760058a20882f105c22e8a16882f105c2a693510a2b0f0c385445d946a105c5198c9113de1b3c19992390ffe47943678b4e882f153451a8c9113de1b3c19983c325ae285c2808c9718ca322c1c991c113fa262c0b48823104a20a408d87b5242a49a407b813f083e105c20e87190a2a146c22e8a20992f32444f787bb104e478a648ca35025a444c5b089e1070e27f43668d5f104a20ac3e3879d16be262c19f8c9106fe0f32648c98b1bb6177c149829f05360a5c51989bd139e4b5c0588349034e201204dc50f0136061a645c121051e3214890870b0902127c05a92d7144228a47808a168137026c0c14c6593de31941c48333146909be137855c990b143c8844c83934a045c51a4c7989fa48f46af4c7789961bfa1dac3b525712d3e5a789e098e304b48894c6f824601d42fa4c67a3de269209ec11b067204f2632d1ab251d30e6366833f23a5108686f8ffb049241521e3ca750f990f1621083c7078a3dba61ac45908360fca613c50f0add190611f86408ff70fd43fd86c2892f199c2328496935b06ec7bf835f06ca3cfa0ddc35f06c63d020d1c1bb03451da63b48f5f224e3b923b4c76904fa0a3479147699db209dc76b400f802e003c044472f802e003c0424435886a182a05dc0bb0e5e1da20dcc3090371176625587070add058e0b181808b870d1c16d9193064e17648b84395894226b20bcc0b9072a05e490f8dee861f2b6c4dd85c30212153c2858147061e46a25f7c4871b612f8e762841d21992f7e01180150165004e010801301652f6e2e192e097af13f49e84b85893a2f5a5c1c0c100c2371216bcb83170906e68b68775037215e416b409b829e052c029803901351e860908165030203a40b192568b4316842e6841f0ce217ba3adc5a50f920fcc3d0875a97b33c4c1208f3e9793048465a912101ae4c525dfc54d271d1896312823a90d715540ad886a9767479c6af4bb189fa158258ec7b923ca2c725d7c505067e1b925b3c34f16cd2eb629f815d0ef52e6e0ad92d903012e4623b847b0822032a5c6d14f002e072a5c3cfd71fd2077c7df4b859e1e3c440fa8f1a830b056c0c24b83970607ac0f38f7697073d6c0f78f5096e71b541894b5b8c4a08da5a7c397268d2d361e1804c844b1b3c19b8224963b11b426986fc935b03146ca85270a5611e426bc4f3030113561a7925e82f705ec0bc84d509ae147c972846e830f04840c3479f84961e7a480c9011b0d0e261c489ac961b2c344e24af58a9a4972555c54d17922f0489e8bbf15562f0c2508af4961b12ac57ad1a9178924a693381631aa51ebe3258fb0834b069457a8a68834b24a43d781a495eb20345dd8da7178924a602689c490d321a417f4203829e0f7402b820303951ebe1a78b6717890ace159920923c51d1e96e851b0f5d13261cc91e501a624a2235c74708d61eec264846c959f006c01080ca959b05846da409f8a7a027a40ec0d710392ad62888dac8b6f1a2c2db425f8c4e097a3d7c5010f5d187e19c861e9557121c98b47318a021cc225fc193097d2aa62a38d5c8f87120c3e147c181561f02551c127275d2a6e10891d6952b15246a44a7582b247940698b0c93c702743a4498f817227922afd24f0abd24a6892817a922f479438049158bd235622afc7cd0abd13361d684cc87a30e0c1e844cda7f61cfc41484cd2402183239fd3fb105202e439f4803866a200a485c3ad0c9a1c044148905a40246cc8ea851925452406985882891df0eb49fd48eb913627d2463c4ff0c19226e2a384ff0e29226608c84fd0d9a392447545fd893a322a2fbc5fd0bed22360208af4910b0d240d382fa89830e84632433d867a13022fbc5f70b39220619f838a90d712e499a4869a6660bea433d0dd20a6091484346f78a8e1bda420c1991c55205e08c84ec827718c409d480f975e39522cfc60308750e2e27e85e50b3e12543e8838b0e611fe635e83848fbb040474b453180ce14c21c2c34707091e6e1d08278852b0a5418947998a8a1e6a3c9c55327e61674899923088d71d1c06987bb0f9a11aa3c8c40f0fd51e2e2fb843e82af0d3c6a28107014a055a3bed2ef01dd1dee2748123245d1cf620784f68e5b151458e46e98696041c0a346c78bce4a22359c2491e7d1a062428fa68c8f) (ReplayFast.packedGroup 6 0x4aea007c6b31e1a003c39a8f42801f00ec3598f0d145208347a381fb1e42003c73b804f04123cf40e8802f083a1c9e79f86f11e9a0be41778ef91e7604dc07581b980da06e43934a298d663c34510c03b142f0b7c7a686f11e7d003e007803b9e72094479f400f8d663c3411f803b0416038c00780b2828b01540a280849417039c165468381d61a0a4fecf0d1e3a092c78949f393e61ace12986b293e73d241238f8693df00ec66f45f1a82617c24e7c115153927167d4841d1f3d26967d992ff1f511c967dc8faf0dbe3df204cc5910c89004e00980990e4a090c5ec409980263ce4786824d1e7d004e4f7823f131601042e080b31e7e057c00982f902e2273c322401393de08fc02080b313162f7c00980991e760bb44e240999ace35a404c815f0b8208fc3b882d10c8a162430c91350a82153c0b789a493df08fc02080b3131617044f7816f13fa090c6b68d6b13e527f62e0823f1aee35e44f9d10d0c3219124f7c23f008202cc0af898b0b8219144e28171139f153c15449c5953a01824d2c2ff07060e041a98c94931725bc4c58f4904863e1a4c5c251048a3cfa4b7cf391eba092c7a9491795da1f02482caed2731187e08d861e91fb0e6448b474390461d0c89291c691f70e6453a837f25351b7632886dc8713153c084938e86670ccc1c448b1a242007401180ce90a7379c6f283091b5d213e6f586f11bfd1ec6039939881df03bc328928c89db1ec437c4391867e0e44276484d872e1cb237bc11522a9188635e86f688a71884229480b991e321c4058c73022e310c59048138e160a3a405c80b0786323c2038c809017323c2ab880b1642002c640480b93e623ec0ad8aed11fa4ab464347e58a8a121464540b782b60ec405b470587461944382447188e219723edc3a3075a2b8204dc121013515de8b6915d228e15dc3ed4487890e12442418c5a890f31342438c468ef7416c20e8ea28edb107480147259e723d4c1238f0e86fb19343ff837c8037006c01080ce8e4304848904719853e27922e1c0db0e3913ce4ce800b140d12fe980821c882f041c458439d8bd228721b2c123225d0cae6158b09073a307a193c36504fe0c3460e411f823e1dea16ec6a705950a565e38b0d17962aac4e2429185224dcc5f8903285233f647fb82451f9508960928355244e32d4270832a840713bc5d641ed8a1604249df89bb23b6153c0a3814b26ca00f45d641898d9a07b469a412b8caa4c3205bc54d05b9020e27f8a5280c302dc20b8a0b00c228d4095898b075e27bc19c811b076226944f083870a0a03d4412877f100626f41a9872080c328d420b8a0b01060f841a989bd13c20d1c4f783e3000201844d282250efe209407a4061937a27bc4f081b7010602dc0b3818309c60ea4030412b882e282c041927f025626f420b8a0b016e35844d28a35070e0ebc4f089ef044a1dfc41292648257105c50580b706aa020c51a89e102560ebc4f783e505260afc519864d1b0e209c41487f32402062451884fd278628820c4c083169e309a095c417141649fc041c0b70256020c5f28a308107020c51a84fd031227bc20b8a0b016e04ac6b089a5023a1b3c1d591d9104a1f1c3bf8355020e214c3724083946a13f420b8a0b016e04ac6b089a5031227bc3678337137a491c041854312dd04ae4c582950bbe28d420b8a0b025628c43838a330bca285c20b8a0b0e0e28cc1018a35031227bc4c5833902360a44514929f16322092148c4091b42229424c85270afe1604685412b816e105c5058203146a06244f7898b06721414427884d0aae204c2a389a50762059c0c29393030613cc09580ed02e2149c9db8a21012e009c0588041006e273c3f28bf50c6a1c241488b3b1e110a5651a818913de0ce4282829502d1080e07b8a35031227bc4c58339016e105c505884f109a058410189a5076206149c9818324d2024c51084f30256149c2a1854d276e009c51880b1008200dc4e787e517ea18d4384829107ba463c7bc4291946a06244f786cf082e282c1a983db137a3a243b58bd70d4211dc7324203816e03dc51a818913de49a42a691e91461062620b8a0b016e0ebc1a381a105b6464c0c48125064e1b641014189816e105c50583af05b60d1c427898b05220bfc17e80f7097e26f438c89a5031204b42e14719946a0d0428284171416204c93b8a310e4a1c1c405929914650a46148845d8afe3542148c98b0d7a105c5058c67146a141405b841714160ebc1a39193036a0b6c1b989e1075a03d4414890514621c1c51a86cd1466088c4f0919f075a48d43268825104e1f1c3b686e10522179405a80b9142e448c51442958752278205bca35192227f441287c70d9a02dc14a8a31082e282c427884d0a9a117437385050a02262c50b8355020e31bc542445d88ba26f414a8a31066e0d0438c4c9188ba26f414a8a31082e282c2f585e7142e28cc641c70726f127f651a86cd13fa4cf44f0445d990627bc05b841714160ac41a9829507ba0ecc22e8a3499070a5451a8c8308bb11744d24c83852a28c42a68417141602dc05480b113fa4a3c41287c7146a069c1588353109e21340ad91f302e2262c0808beb004e177c25840b7946a273c4fe80b7134a056436689e10f130e8c648878926793196411925b192102de20b8a0b13fa273c8f789ef251e208c8e480b71441))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8408683870672046c2a384fd0d9e155c932882502d21ff43e392150efe2194372831301ee1b042e6813f083e07943e4804f0ebe1d843e285ef0cc6123438483e91c421362010c0c102b62bb405e810d00421b541674021857a0adc01042cf8a8e0e1c3fe848111d2239c62b93ab090a31720b2cc431515053e0868353015e0082086c3b3185203041d98a7f09fe340a07fc355059d03061aa80ff024205941d983870182043427d8389184a1b542a387fc821b497c46888d30fea312207fc121082603fc08683d724be053a086d3cd26fe312207fc413024205941d9855511be23846258c5f252e144403f925f096e043407f835912c22e0c013441388260e2462f4413882a053c1eb828e829f15541d981210a1e1ef41ca814f00de1ca42c7859911b6104c36d913a890f143c90e8c84831b06342e787de8183048492f872b090e03046258c590906314a060c72b0242497c06082c30c5a311c2468c4c8c5b12542448c5a818304840b2925f0e5618b439684810f42030492f862d0e5a035c07d81468e5b234424488d68e5704842bc44878902048492f91a9184e1c1c2438c508e53143c494462d91a6122446c40bd89fe218c43092ad1515008605e80211886236a05ecc4311b900865e480ab02b62bb495683b1004202f41c08c30817b056c57692ad01d602f401381010faa2a2c7c683d704133dbc77e81371cf903ae57687f680432f2401080eb04120e1c14a88ad14d21b5427f80ab0a8e1ff42408bc1090a2f0c2bc80c5154508260758021115a18b2075c0210e820c140db80eb031e0ea479440eb8e822f241c383b1041203ac19a833714f90826536811b1006059e3bf8825238103ae3a081b70daa0e1c94788250efe0c4c5e4811b188629da010cbc90e82217c08d833511921b3c45581b700420e1c1d8831326d622ba010c8ab0e82065c0ca8199004222bc10480ea804300840cc816707624d6a393c2bd1a611ace1d4872c8c27209c3dd892a8be717940b445f183aa41da2f6c12d2241176e07b88168afb0ebc1124579818a44821f9c393249e0cc4935429f853e0fcc22d8be90aae20ec41c857923e626522bcc57d1395116e96b881287e7300445a88b7053e155c1f9813523e615e21f9c29f190a0fcc5ff84ab13910fce1e1829f0cc6204a14fc54d07e604d414f8a711802141419f855717ee002c57b815b08b62f445b08bdd0b970dfc5b4445b8236488a14fc45b07e62fa43318643139604d42ab85cb053e0a522e5c62f0cc6244222dd2d717d2274a1f9c3f31906116c2a691ef0b9636846058bd314e6302460185050672192c9d986bd1b3a30122e5c45b0a9a4b5c5f48da113a627542d08c4318191686366862f0a9234e222dc5a115f2153496b8da116062c0457d845b15f916862d08be9139516862ab8be90afb002c4ea427b868e09ea1f9ca710aae30044e483f30af32bdc0058bf687e7153492e8c010a0a22d445b91ef016e2f445ee83f3251e0ce408d882502d21dfc2ef8c1b16e60d4c15e81b50faa087a222cf2f03de3c2a1fac11b10050fce1d4839f17750c6e3ac82fc8263007401281310ab10bbe81281eb20390b3e0838840845f3c2c0f58f2e841306dc1cd901b06c6409a075c1b701d5063e0e4826d038e1634006844481d70e6c81140bb8b161822048c15b173600fc0b8406d80da122494a406d97fa12145fb40038d66000c31589fc805716e4970400f81220a2423280bb045d000e0758003001e0914125823f1f023d4c7b785c722a627bc0e8820d03f639f47c28f270b9a013c0c78f83083e16843f087e322da1ca40de83091eca0bb477e8137005601b20c7c04101ce4bd405987ed0a9e02540b840eb8006003c122824b0d6618ac11f89fd1f023d4c1049152807713dc18d85da806707940194003801e091412586b30c5608fc4fe8f530082000c0e8820b041a07ec73e8f851e4e00cc1408edb0126036405940338b9a107401785ab0eb61f243199414800718ac35989fd0082003c12582451ea608fc3a982df1f0a000c77e803b1ede0b9c7b280eb1ede00cc2d5823f1f1a0f6c0c781b927761e920c7c41d083239f47c180e30d4e0b3a01dcf8b0dbe063c20a841d1cfa038c01d418f806616ac0dc87fb0f4e18c42bc87e30bd900ee7c586df0112022c02b8adb1e4e078c5da4003849609147a982df1f1608fc02081b30afe1d4c7c282f305da3dbc7b28003082a107473e80e3020e022a001c6df049609147a9803b1cfa038c00186310be6078c3b78f2680071ad42d583e70c26063c3f087750afa000c2e58f7f1f1246447c6403b8dbe16ac01781f9007618d41f9403b8f4e1f8c31885f2801f1acc786800f1e7a3cfc1288f390412285a007c6b31e1a288401d8f43001e10543598f0d03a23cfc1288f39041607ec73b8f21005e013c39341b980660fd201dc6b31e1a08fc2e381b91cee27bc01d41b98e563cf43598f0d047e454c0e8800f082a17c47a682f905de3be479f8f3b005604dc12880eb1e7207ec790804f03711cae3598f0d047e454c104803a8be31acc786823f22a617c479081fb007517c62d486b31e1a08fc8a981d1001e105402785f11df200ac09b806d0e561f1479f82511e7208347a386df231117c62d486b31e1a08fc8a981d1001e10541768f3f1e7609441848f39041a3d1c36f85cd0be2) (ReplayFast.packedGroup 6 0x31b44a744a587d60fb421d80df088110be21786bd07d61294030442f8dca21c48f78281090e23d436783390a8e163c217455d810a1b944894333866602144838487050213f4382855d0f9a479438147058a8a2432381c6cd0b3e2332199cda7125a0a043668333090d167e32883970e050cce4a7884d11b9030614080c1112213f424385470666156c3e691e50b3e49c2377c86311ca1f2c46944cb890a151426584d30ab64bbc915462d8f9a1ee454988cc8b47352c05c88cc8b3f194443e446b817219441d6846b02f50a2e2a2828a8b37021442144d98d3a3e9a1d0cb610f790a06042891d1b4e25aa0bfc65107523bca042c17f010a121c14089730742225c8f788ff12ae136447443a182fe0a044b981590b3621dc13c83a111d1166e1f589bb12d50a06140817f12ee121c2c9858d0b0a255c31e862f0cb21eba140c08502fe1c1c3d6885a82ff0214140817f0c720f1e383823b8f5a01820bfc23b078e21cc0bf83c7090e1b34971874b10561c1447043c782fe29d43e687f085030a0411d817f090e166c1e3880d10e50f1e24683c71761166e40688748a870d4c2a185e50bd622a22a1c9430bce228a140c17f0c7208ec3668e0910e108ee042817907d626ec030417f84760a040bf4333890a2222140c3eb1376223a0bfc17f04760ccc42e887d04761b34282817f010a0d7424385930046163400e87050ca20e8c06a866110520a04900834711120f94636870711210cce04282c3106508ee0bf8085090e0ccc11d91ef02b615541ae84b90f1e150c2a7936912c6166c1cf88f48b371b343fe858f890a253a26cc39f0fc90c6e8259037049a3f3a11ec023003a036c067423b810a00742a68707047a47320bfc35d097205fc2a8854d0b4608ea11ec56d09c6163a11dc0c102ff121c0bf8891112a13f4325927110524804636888882ff0214011801d0e1205fc0c283e3019e16142c9863d06ba00942cb91ef05ca008c15b823d117237320bfc5930aaa02148f7823b0636163400e81cd09b21ef432c802102fe0f543b4431b8b1a08ec2c2860709b2165c3848d4f0d921c9211dcc4309b202141a991ef0b260d74012859705ca0fac2cd83ed0046161438486c907ca1d5415e831b047612bc21d8a151b711366042835d004600742719121019e201c62185970b0a1b24012859723de0b9426c815b0aaa12e40b7878e89b3161400a80af03660c02199c0850bde05e61aa8d44818318e444740858666167c04286ef02f2121c2c9858d0e3618b426c86590e22030226ccd2709b220ca316c00b12a6349c42543338b3e02140bc833311f2349c41f43338dde18b41998c110f291c6e42b8d2712e1178e9e2894e8b3f18b42cf86ee810b18b437780850b3f13f41c685e2810b1bbc0bc862d0b3e0214439871b07d64dd4453833f1bba0a6c470471b8b3e05e404288508b3f05e496b87cb10a102165f48084894b14249aa408587d600541f6801d0a1a167c25280848ddf05e4372896a8b332244234c00b12a505e6234817889171c6c3d244698aa20d7425c854d0b46155c234848b112a25dc0058954891718b4243848b128a166441387bb22ea255a245c4870dde221c245931711111bbe2c984690b1a19643bc86ef090e17943258faa8ddf155c00589388bdb164c2c2863c88d318b40bc84690c72216c2a6859706ba164c377886b022e223a234c4ab0aa20d7425c854d0f1e46a40ad896b009a223a0bcc62d090e05e44a2894109fa357c414920118da24e20bcc4690e52121c27d8c6d0f9a1ee46a580b523ca151422484890c5a1cb40bc928f11fd05e60bc85ed112d05e60ac817911d11d661f5871d11e91cb627d8bb318d91ca624384690e5218b2395d0552112091486f4729891213ec4ab8c11254d1c7608a8a9688d3254c243862d12e611a43dd88271abd11a64b984830892101423480b50016224489086c189c6353c4b14085810a10f2316c847126e18b449886c106ba170a316c4870e521c743164729890a249238ec545124918b649b86cd09fa18b2372c5091a9d1b0602688828c73141c6a7462d8ffa0e8c467459f87d60fb428684a50b3d06ee7bf81bb1ecd0a062c98023047a163400e81cf07823bcc816828120b117be09088b08b87155425c854d0b47056c3c74599871a468a26cc12d1161121e4ac83eb1a9a1364493848710de256c27f860d0f9a47944ae9265072e2362243c59912b615342d188f3090e222c2569247121d168e2cc8b5f12b5121e2cc895b0a1e154409085590b4623cc638912111620c6424345a38b32256c28781210aa20c143de459992ba136449381171116043608692b889b313646d389588a97152c69244d989b2222c621895889b31364479811d121e4af44ae458f8b86448226cc4d912b6243c2a391ef264a222a26ccb5f121e257443791ef101a222a209c9f313f90fa631d86388373168c20e81b88043008462189e0859f15342b641658126292438e414fa4ca479c9e4410d870e1b0a05ecc770c19008601080bd1886317a05ec0bd021a1c1c47188e515da1f04630410da79a1eb463040bd872a0ecc05e8c231852168461040bd872a0e1c5f480bd18ba313c9f38c56817b02f41c38505067205a42f28c43189103063258fb6817b03040108a8d152202f457a8a8e817b0e5454485a1150d00860608165029e)) (q (ReplayFast.packedGroup 6 0xac415b82b9027a0f6495b852b00361c22186c30d033a3584260462d880e2eaa09ec2b7056225ec01cc2b1056e00e44df89af0572270441b8835031e18b44c991ef016e270c4d884c11b0e04f4412462d85620adc01c81879386026e00589b880730adc15889af057200e44c980611b4e26cc4dc85d10f3100e615b82b1135e0ae44e091ef137217444d885451201006e28792ed02424fdca02856907b2061c04d80390035026e04d850f003a005404292ed0c5a15a232cc9af26de26da329c2fb0d7605c400c8acc807300e4029862d893202222f7c58b22ed17464e08493137106ee0dd89ad0bde0d8479d45718fb6393a260c4c116da0e7c5b744c187460ea45bf418f87aa0f6c1588347031e3e6c0cec5710ba22db20c7c34707aa0f6c158823f07863e347cd84c1113a2db40c7839f033913061ed83d505620adc1a389b107523e6a186ca550752295a0cecf37061a3db417482e71e0e3c7c018875103390e9e385856c873716a43f342ab8dfa1fbc33c40bda3ca480405e413da42a121c07b813c82d708e4995823702d615020d2c2ab034a13041cd83a7164513062608b16865f181c8a6833b065e2a7a303c60714b6453453346078c0e2e0419c8ba08c0f0cc48a68b8a8a3f0e5c1cc8b0a89db147c27684608be314ec294932f0ad117be4d68f648bdb124c5538d8a80f3056403c45e38296279c0a344d5824a13522e8c3ab15b9170e3788e5e8b671e143ae45ab8c2e16f431f41fd83fa1dba2d1c7670eee1a0a2d0c6f11a31166e0ed83091701165e29c852502e1077613b81dc8973174425c458f862e1d3225cc4bb097216d4991455d806e12e425e80930ec9152e26d8e2486571164195451d8b9e355c27ac4f50ca5125e0498748872312dc47b40cb803a008c065437d8ffe0f4a00fc019003e032a195c55d08361e8c3df8496852b0e641be40ad810a02b414a84a310790a9e2a3832a852b02141f683ef08ee192414a88e1054e151c474832b89fa486c93842a7907a23a414a88e1015a151c04283ef07da11dc324866324e220a490091d50dde123c46a429591ba021405688e907da0fbc24f84770c9249c441292150f8e0fac4108d2f054e152c38386bd01ee218c1c888ce815b02b4263883c815b239404283ef0b260fb42c688e1107a02b4467865b099a11dc05a80c5093a21f446984c90a39038620e8ed0815b20f42c68593010a0fbc1f680ad093a342a056c58d0b26239447088d3010a20f41f683ef0cb611dc46a80ad0f9a47942a284cd01c20a5443e91d9264a232c46683af064d0a5641e8085018a13320d2c2ab0655062e0d28294806b00d40c5413d8a0a04f22aec5ab186915660398b848a87035c40c412b889e04aa266c7630109131e6958084813f14d404f44b184c21a22252c2670ee1028e05187b2890f046c432446985623a6a217c4950e610f8e00684b0876302049da43a1822a29e2193c70907c50bbe2a78402831716cc3d4818a8567010c00392a92631079e0f382b3170e076c0f18fde83cf0c9c17781e703de4082193cfbf1f7a07d47e242b383a607642f84281890a28b2138d3cb131908f611e8f3304e23c8211ec27704d63d2a0c1cf951ed63d241938f3083033edc7d386671f6905ce7ca8f970cce3e42098c39723e9037e0268117108d03061d6873e810b037c0428da70502030409880850b2e1614364827b23d21d62098c131018211a41404131810a2f942cb82810b0a18e436480850aa203040b9858d04f61b6c098850d03022bd405785ed0ef222e47d485431349060606082810aae002c42540df81be030408b828081bf0a04060804d108d021604284870182037c0c081830e0e246426688cc8307021406f87090c72244a06fc0df03030304140804d0b35037e2cd80df010a060448c84870306242425486811219060e14080850302246427e80c1090e12242b087cd0f72168c486418181be2bd42cd40df8502021406f808512360304140848702f2246427e890d0c5a31b20bcc50d2399037e48d89090ef24df2060c0c1010a05e406f85c31231037e0bc80c10302037c360922481bf06040bc828101be21cc2828931030623e411e896307d6153c26386bd056508f608a896283072d84060418181822d8414084870302138c0c18d4f12ce16844a741838306060427191cd1a9e1c1c49641838302138c2c6801d030647342a68d4f0ad21a9c347823d039e1da446e41838786121c2c9858d0cb21c2c6178fb683030a0406085550f7a141c2868487222e23d41c386cf127a23743e1894e81bf03042aa812101be060428783a08303030406f8d61024205e42aa8281090e24c43668b610f7a2384288859f0ca2250441387bb1256254a06fc0c102f2021448c854d0b1a04842aa850f0ab2165c36d856902b604842aa850f0ab2008c00e818303020c6406780df25d90cce412929e82f3030419983b102f217bc1d8c281010a121c21783b1121247bc47686cf27da23321d8c3b1004600749d080cf085e0ec49d080b5094a1c9c2c7855d07c1163e21783b10e4e4e8405a84a50aae1c2416183dd0abb0cb414084fd090e24ec2f186cd0f9a1f4458e87c70ca21b9c44f85eb11a5129691284e31a9d10be14084870aba10bc37283b12742489427184a50bbe13f42c685850e4e181c16183dd065a1b3437388092402) (ReplayFast.packedGroup 6 0x60a309c0031f61182e0018f86859708fc16545f5806e20122c1c6310c6a33ea04cc583013117be1d491c08bc718c431a8ac88bc318c431a8cca8bbb50a41f045d9936a01a450241b7866e06da278c49b09e20c422e4c1c1043916ae04280c5019a1332297c6df21010fee1fd90b6831b06343b0444d889a2842197c3c3065d0cae017832a89df1a142d5428780860a1a095c49b0255027e297809e88d30d4c234411f89de047a1abc16106ad14761d287428887258422144f189e21b5c93c446588ca0a3428e459f8ca2184c2cf45b785c24b2a1cdc2db0f6d08ce32a8233073516a62a986d90e7915f63be8139889204e2097c12f03820ca22b1c397132d132604284a3042109f613e84c88273120c09c45318ca2184c9fd451b88f20212222c62f0889145e1cb89e489f70e341cc8b2c835f0e5c1c68b068217042c0d782fa88e70a5c4b7446d872e11b2237c33b24d909f613e88fc88db0f0c1c986371609119e1cb8a8e889f2a04517444d8e3228ea222c4930cf90f3e317867a836f06dc93786c68737113c31443778a2201fc239434da3864cb2199c6d50d6508ee29d853d06ed04161c6837f0209053e1d1814e82eb3454132412186660e6c5a2823b19ea0d3456291ef18fa1b542a3806125720e1c090823b19ea253c4a584451c2615e40ba87fc869b0d34652839b168a47bc63e839f0daa08ec0418cf487370d34652823b055e33d21a6c333047633d467c834d168a2d8463e84670d850d3667c823b19ea0d348f4857d18f90d3611d8cf519f22b1422688988667331c03083cf168a0e6c628423b84760ccc5a2894f12960d34663870719f233dc366815b0a9a47cc8f780b7158a31f465285050672046c947839f046220942ef85e7242a1dfc5d3831306a605c40da80f701da04fc1ec864688cf0ea462843cd8bbe14c21a6c333079a2d1211dcc51047633dc1998b450c9a3edc32e839500c10cce1a68ac5051e0ccc1e78cc708ce158c1a68ac5129e252c1aa810727ee048c5424333879e331c199834d158a041c65a80370166057c8f54467869a32145624333879e331c1a68ac50a1e176467b8cf9069a2b1428786cd17d232146708481094217941998cf2869b33e41e78cc700c22bd4030846726fe33841a68ba70bd64582233c34d174e0f3c663870719f233dc28283410bce05a4226c3ad18a10d3608c83cf198e33e495e8ca50a0a01842a6834d24d231f407b83391bc511164a7894b09f613fc6708e13158905d60ba8ce0879f33e45a68060879b31441cd8060820b30e42a384ff020a183452987cd0f9e1b4436991e523921c0437c85a90c220f3a1cdc39b0c9219343288cf7088a33ca1cdc94f129611344149201073633d4233860d158a13ec7098ce08737253c4a5839b158a143c92a8c8487370e546798be919c2101422688270f76140c1e684810735119e22688292402231a226d1e30e0231f41c38c70873732141cd8ac5067e33e21cdd109089a138c95a839a889b0e0c0578c04879b119c236851b016a4b7c890812d18f90e6e380882b0f3a0f3414988270f76208c8e48be919c20e5467984050a9a253c4a4894d12960f0c1d393a90cc602d467c846f18a24ecc0b486bf0a2e113414b85e107361be22d6c3b30e750cce199864b080a1d1a2bbc3ad01721b7226bc6570f21130624793ee88e30334160807b01d1111606284a308f61fac29e84d6863714ac1bd43098bd61b3c5eb42f186360c2412382f086130c247f940bb8b0602ea21cc35925f110961a984a486f3013c2e6938a86873aac1238e9c861b137c27085dc819b0fbc06643098636090c7ee42f1a096090483f429185220bc4123824d1e710bc678782431e190a467898f3f04823d4a132c42504ca1d148444265a6ce090c7f1421187da0fbc23b808483db0a440f68211048609447e942119fc2092c7e341ed85224dcc1298dd2837b08443a941a387da0fbc04284a3031f11dc5fa932b08f105ce0b98fe520860904838417382e640c41268fc882e7091c1218fd680db01b46078c03091e2fe209ecfbb1f7a090c7e040f981f24064120901e81f309341239016801f185400740cd87da033404240f396f22df452a889915b90336251847880a3000c7bc403980063d22018cfa91f3e10647d1401f82c20de200dc01b088a3c9200dc01b1eee075478d401b83b2078c7884011856e004409e92a500c100460c7801107c20adc1588835106e04f40f68060802300e413282b100220c3400d8a5507460eb452c8b611479006e1ec8224802300441ec82b705720ac44d8801b044a299200dc2b105720adc1ec80110786063c7b883430f023e547bf801b090219c40b98f930b6e1b2200dc23f13620a4c7c8801f1f2e11c476e897b0036049479480cd0bea19644e1401f8d0219947c98439024a17d4305401ba2da15dc02881bd1e8217248cf401187b20ac4182830d1f2a006c2608011147a12b452c40118982063c1ec82b1060a0c347b882b70572007c7cb80f90bde3ca41848f6705ca4f6c00c801101e6178a00fc18f1ee23dfc18282b705720ac434486c11e520bc477f82610d763c5400f85ad0062068c76e42f185e21b263788f988d831d340e481470b164f6a344c3051ece0c2479487170fd23e4c0dd8665172d1a0652a864d14c913061ec813d248e095c9db401b831e))) (q (q (ReplayFast.packedGroup 6 0x1dfc90a87c70aae289c4d089df06722fac16c81b7079a026a084c10923b5113e0308c43089e28e42b0844f132223ac4d5444f80c2310c21889f10862018403c85d1089e49944128115090d17462e8843180f21b0c1c384308ba326342b0c0b101fe130e030854f1a4a1c8a03bc07713b110be217899707521eba078c30301e20bf2256c9ab1352265c36683410a0a179c32684ac82d30eb40b444ada6da49c2227c3a907562c42218c5dd07b910be1d587ae8743289c51d844f13c90c4e2a281208573101c5a441878faa280a08ec689134d01e6057838b015e047403c87b706a60d541a382b90aae1c1c9e6818715cd0ae615c8a3d15be2b8457484ff22164e6a15cc4c30a8e4c945bf889b14b10476057811c855f1c1c9e6411d80f20ae41a38355085e1edc08e89ab03a20abc3d18c830e0e1a1c38d411d868e0d5408e899912f24d3c11886bd0bd6018437b8509133d04760ac83470d6e394c1a383550e0e0f5c34486cd065a13f413c89810f7a05a408e882500c21dfc1d093d30625042608491a70f9110be1a383550f6e10bc50187d5133510be4c184ff0c1a1f348f28a030d9a266c35b86fe80f302bc03c838b9886018203cc34700f109c62f38a2480f302bc03c89f500f21edc50184ad135501e605783550f6e01e4138838b18f626621c5c5571486002c54c427186a60d5403c89810f960cb44f881151016153c1c587f10fa21f1c4d889eb14f6362203cc7cb0f6e01e4138842f1b3a1af488a880123924d3c5958a6b164910be6ce86bd1fcd09c63e583550f6e0cb41388a51148a4a3c41283530f8e28f46ce86bd0dc509c63e5855706aa1edc0058353065a367435e8ac9154a297c9a686e280f301e44d3868900f309c43e5807906a60cb44d48115085e1f443f8442f8a0a153c3e3842f222a1b1c53d8ae480f31edc1e183530a0a153c19680790c5a17441c585610f9a1f44069861f222214245c740798d9e151c03c9293080e27ea138c3530f960d5408a832d0786185413886cf09fa151c21887a917ae1af4532915714b91f5600589fa8f9702bc03047c9956a44b20f8cb29196e002c65341e983e207a473981f71e351f1677b81df1e051f0e8f4880a8e371c6c74347bf8a1a36ea3dec97923b226023dbc0af0f67369c03047a98a8e46c43d447af93ae0eb44cc47a98d8e0fd62038ac882cf0fd41d4816683d307c40f581e91d0113364cc800b13d9032e06584cc8f2b39f474286f11d051ce627f81190e7247521fcc347075e0fe2119d401177506a61f48233035106660cc927a873b381c1ce47858cca42620d4c1a90b3911163f984448e7b0c044f482fe8cb3280c94789f489bb13743ca464b8cb2192a01dc20700750f4619c83d08ca70cec3c2451b81b61cf215bc2bd056d00be0fb802e84671bb411940eb81ca035c28d80ea89db1d0415f813486f349a432941e583ca0de209ec51909d903e607c813c8f4f000c7ca459f8d9a167a3d2c1590f111e8e2568c8c8f430e8c5dc40bd902202f440d476f871a1dba3ccc0031f691e5626d815116b645023c8c39310150e6e1a4839a8ddf36fc6f886ee8ee31dc4512478f81664a1c04984e922410d460928351029506be1cc81ae8f0b04cc3eb833518e91e0609b8e788efb002c09041f19cf23d6c0f88f0e89e713cc508476f874a1dba1e8c6cf255d05de31882a307a205dc28c8b768ef3367c5264659873219623bbc9c51d051dce08b8ad88ee328ec00589a889e34cb44f24297852e31521fbc3f709e11dbe1d18b088ed3262414b8b6a8ecf39e47ab841d1eb51d969048bae8ec7152409047618fae181a340c681148d1d7e6cf8b268ebb153488984e30ad11d6e2a68bbd0ad11d563aa847c8eb3000c741475588f6137c3a8c5270ad11d266968c448e8f2ccc3288b088e37287403489908cf719ec4bc42738e3609ca3a1c57f0e851d162e082670c890a061408a368e8716243224273a19e3af420e90c682c709ac1399046824f049c0b1473f82b6492a28dc3ed07de146a39ec26725b11cc612d87568e5b175c5c64729847e08e2166c2770c22122411442ad84ee0ab40ee405580aa44ba15bc5bb056e02ac0d942c7858e02bc16647279ff2092482846bf8d7e25fa38dc71b2192107c75d471b8832106c75f46fd8dfa435a38cce8f1d82092474f46618cc243420e3c1c9038e15fc00681b28e0b071c0e480171a1d1c0e2c082ee8dfb3fd4124904c8cc3412c1248ff288bb0aa422e86608df32f3c89045f58bea0882377c81506511b9e1d080488d0f0a3c0bc808a8c4b18442324623849e435a01dc057006e039401d45cf849e3e1a01ac419006913d620a83fe805f107401742298b9e13d411445a5832e44cc31244378c4610b612b9338828b096c8d0406b8d0e45ea017c02f0b4a01ac9c4877280770514044842d086e00ea01ac45900690a061408a2484c7170413189ee8dbb1b742498a1a8dbb289424a8a128db316fc970414182822cba369c23f01651b465f190d88d9302ac69046c18922288a35fc9dd00d226ba35dc99d13b602e450446b393be02e450f46898016288a340cab300162aea33dcb6313211976543800b152119661c6899a8c9726741d289f68c6f152437c45d98bb2261222bc4570f5518a63148b39071a2caa314c399074a326230acac7149e002c56b41838006) (ReplayFast.packedGroup 6 0x128c01485930b0a19142a1826f024200440148203127909be0d18085094613242c283eb002a4dd421f81b30d16099211dc34705c908ce0578028846316644b9409b8b26163432d809a8407123c5aa41b588323b220c4c2531fc5055e158872b207e092c852413f877606947aa4135826a2c1c1cc8c2a826b0eb41cb8b2280ff045438e9157070a2a745f683fe80cf144403f8e2c805304fc09a81570052019c2678153155104fe014813f01fe25f4014811502ae019c0c493bf0465062609f89d481ff04542a7850b13760d5407f88b307d6052c10184ce82af06d44ca813f836a019c0ab813f026a2c0c92686c2827f06d40ab887910f600a409f93e5147d04fe0da81571606019c27f81b502ae04fc014854f24d22bcc03385570a8e1b0c137838708c61e820abc0670462151c9928be700ce055c0c44233836a20341198898831308c40da8067047606242a28a72847700a4267823102a600a4033854715524844992813516ce2f32118cda7005106d6621802883171c347c6417b8e1e3e320abc899075a062a07dc2eb0a761e5a033c06701f504160558aed025a1f7426240fb9832041407d8afe827f0454014410593a2230c4628917005103ee0058c0681ef121c1e88beb01ee06d42ef8647027d0316477911d02f5019e033802880db377c43f88250d7a48542ed8b4280cf0a7c20a83248053019c0148afd022e305a014c029182615340ad8171118222f4080890500c1019e0148c13118222f409a854d053e305c20a850100ce2bf405b91f302b647bc5f08a7702e22f54947839f01ee046c19c8231104a17cc2f59215182a1d0409f870709da0d4c20e83fa80cf055c014c0c500ce2bf45b08bd5005204d45e2838f0daa01b40418a76818b2f840368a77117622fc0148105026900a6030802900db01840338afd0e4202d446088bd1c2603145fd8121062615f46064067982e01849a0804d00ce03ec5ea4067913229dc36684fd0aae1354033831300da1ff20abc77d182d019e1a7806681f703ec57e83130242226c1d586d514ee055c60684850ffa13f460b415786260484055806706ee0cb41ac8bfb182e1d04247830881f7048405280ab118222f48f786f9178a2f540628333181900a60148a7680cf305c03383750e81019e08388bd1182019c5fd85eb0a0204840a38dab1826123c9e287d10f8e4a240ab8bd480cf31bc98485fd01f500a60148bfb00ce3034244823b15fa11ac5e2423b8156230445e873b178a0e1c3f2812080cf00a45fd85030156230445e83130242123c2ad87cd23ca019c57e873b0b5a0e1c8e08bd480cf0c4c992889b17c22f5416d83af1cba0d1c5ae823b27ad00a65f48c13062604846a38a7700ce0cd4606802909520a2a014cbe9182613fc6068c6d0fa21f1c3e787b50f9a1ee419b848501d202d4894802907e2134c21f85df182e09ec370433597d2304c1e68c1680cf2fa46098d4714ee0c4c05588c1117a019c03980810e82038c1a08c0d093a4eac2fe8afd004e1ce43ee833517a90d060908be91826351c53b84ff01021d0463687d10f8e305c13d834124c50a2e1458c14866f0b0c60a8bc50c9e0a4c22287d284f713f413d82c3074230544049201277a0e742468bfb079a303213dc6bd066e29dc05588c1117a13f42a3827b15fa1cec3668bc5070e1ff409087e509024eac6064337996a01f40ab810706aa01fc3a08bd5060603945fd8337024215cc71c427b8d7a151c8ea87cd23ca47a45ea827b1a6a2f821e6c0ab118222f42fe849d0fe21f443e383a10ab24eac0138afd0fba47a45ea43a189fa155c15e82c30e8230545e286c717aa0fe48f7815717c22bf43cd8a76873b130409041c18526070410a418b83162f2a16cc251048a413482986df20850ac6395824304a241ba14ec421053a40541258fd4853b091c129906e84e309c484a909d0cce427a138c2710ce219ac85042718f0a425a10acd130cde19d488041c18cda19dc87e4189a64e28fa0c3c187049a094c7ae41879e1e094478e417d9ea207dc73d4169813a4cac89b854082cf0fd456c40cb98fe314c0b38ba8802302bc008409b810a127410840798dba28643608a368023026c8f782d900f208545af816912f202c43ee80cb015220c42568027132600440d381c107c6373c9f08d4d00c105a616c8079042a0f340be8293056200442a681691476279451392350c9a209c3dd87f315260f3c5178da1073905a62ab800b0a0a0d04138816913bd05f616c807907ba0e1c04d9233079a04640588b5f042a15342ab818702b205f451d89e5144e0e8491a864d0c5e36844138a1d0fe6124433e8679053a177c23489c282fb056408c854d0aae002c2829265144a20a48d9817d0d66368450985e503121fe403043cd85b2026c5af855723de19ea16cc3cd05b2026c8f789aa879b0f3416c8a38879b151c16c809b00f24c9450183af101e0c3e08a806085b3026c8f78431023906de556932514a1026e1c5844f0136155c26689f481370e2c03c844f042a155c04d81b70cf61dc416c8a270cb21524317882323921bcc35e8d9d00c10b6619c850500f22bc49b8845f002106de2278079061e018204dc079089e08542a6855724d203dc21792470cf61dc48e0882323921ed42a6809b0a9218bc37986bd00c2141c8d4920309021cda04dd1c1104a)) (q (ReplayFast.packedGroup 6 0xa2203c23f0ae5101611f875287ff08fc5fa43fb847e453a1fcc23f23bd0fde11f8d7287eb08fc5f943f1847e46821f7c23f22a50fb611f913684cf099c014425b84b600a2130c261005102c6058802884bb0974014425584aa00a212bc2570051069e0d38028836708fc0d942c5847e0b12164c23f059108d611f823485770aec01442b5856a00a21f5c23f0c850fa611f864487c718ec01441b1836200a20a8c23f02a10cd61c18768834333ac0908c610b3e33fa09ec021015e1c2c09e81a1279a34120d0c04d03410cce8e682cf09c60cd20d0d3cd16a225940d082ce827b1c2c048d3cd00c100860578333015e28ec36688550a9a00440148a25001618d44d48bbf012202dc07684e3140200842b483810f12120409e43cf875e47ea057c0af19f60f0c2038d06815f0f3c01480af146d0f461c99396879f33641c1817a82132b6c4dd810917b509066b383cf048609046cd43cf9bd6091c6c94361977e0692112c13b1ea63c3c8ca822484770044321422782c2057411d4225848e3ce2028c011005208dc02880390c16000c3d38fa9134a0d845cc81f903c61d647988227044a207a1d1d0b10dbe435a1a6c24b2069068e0d1834d0496219c2979070869b40f481886df207102ce072872f016502b600880ac85ef05bc17b4187a1a23fcc127907e8277061c7c38f13049e3d4a033c06707464cb428c8c6480cf0d3409d4015802a019a082c01502090f3600a89048757005448b4109802a04220d4c0150351031e00a80c68753005437743a1802a0fda1cfc0150d910e7600a85a4871f005437c4385802a0fa203dc01500f5070e00a81c2816f005405b4377802a1ec208fc015023d0d9e00a8e1286b300542fb4355802a4e621a0c0150f250ce600a8ba481db005407640a7802a029a19bc01515090c9e00a9178857300543e042ab802a17ea0d0c01525a503de00a912c819700542ce4027802a009a03fc07f0a0a068401282ab19f60b0c15c8b4723de31fc62980cb02360ea42f780f710490ae600a89510d9a02ac15c8c7f1fce1af419b812085730b0c00880291cba329c3d28c5281ef0d4c07b42ab8342009419382ab18860482155c3c305721b0c1c3835516360e7c1558b24864f151c03f81a1004a226c44c83ad264a0e1c19c8341064e0d561a3852086830b0c62a433998d20aae6d3812080ff01fc090801501fe21b4155407f81fe00945639265104647240908015015603fc436801100521f046d38019154a01fc1c08620866f1f0400c8da700fd0aae48b8a4b075a2a1a0d0c663004a1c24008802901a318c4008866301a100961b38121002a0ccc19b8491002200a4319802515ea0d9c1558b5312d2190c3b183391a02128488490d109be0e042288cb3126606843648c890f2e4764223931286731244202857718c50aae19983370bca124400880290c6600941b385570d9a002c155864d161d0cde0128be906ce155c676812100162cf2199c36715ea34140128af506ce0cca19ac0db2241009600a80a501362efc57680250d910cce2ab812100162d42158c4910c6643da07bc77f242a1f1c19c80f685030bb41b940ff86aa041c0a380e30872004401480ff05020ac4196c4a513150a06008802906062cec154828103d90c261218dca834742740d190788563004404b860106ea1cca153c2a7201a091c83342a784a6092c7e8429f853e3fd43119080853f0a7c126825321390a7e80682511fbd0a2e1218e8a8503004499c417f988a31d40bf8cd084f70044209802884df00545e791128283147c0a04269802200a4118cf8d04233c7c1238f4e81bf00443ab40cd850228ac066848d144503365158a1e815b1e6401440a980063e8a04dc0d901ce1d6a042c54b0ad101e613481ed0051009600880290b2a065c0c985870c8a07b2011c0a90051007600a81972689005600a80cd0c72214400e827b04de02b200ec0150046211a00ac0cd0dca007400a84c90c9216ac011827b019a18e4118804d110e0a9c247828a803b16ac011827b01be220a00ac02304f602142c9858d0b0a18f400a809b0c0a00944908925126a12442f2862f21ee00748824025802a026c011827b019a02141f589bb1a9e153c31c84e30af208c4026885d110e220444a401d89421c4a00ac0cd07d626ec0668639004603343898d4f019a0fac00a858d0b0a0074284808700f2181425990fb21e63b4c20e88488047008c0668639053e08c2011c27b09fa004401480cd07d61c7435e82110046369c42140238022164c2c28645002200a40668085002a0fbc01283ed004600746d38d0927ae262a14fcc43019909ee06683eb1a9e18e427c89730a8e1c7435e829f126e18343e791c923f209ea14fc3eb019a1c7435e863912e6353c27c80110052084413dcda7123908461c091ba819b021406682111b020182108c7cb04f603342c2808507de164c1f680290c8a0a7c24f818f04221a4423980ac853f145413dc92d04f6033400884c717bd09ee49680cd0e0e0334042849f059d0336066892d04f602b2145c957022e222213dc96b12c609be27e82398c1a1f348f28203872e4992066c0cd040616ac118420390a203361018593002203342c2863f0e120044014808507de164c1f6802327ae08e40ab420380222f7a0d1c6df2145033603080850b56033400881a30586) (ReplayFast.packedGroup 6 0x5360d48274827f155c192809b0016003c03180751346052c5f280598aae002c07d8059027d052e2ab83250016003c0318075072e14c496b899e827f1b342ab8467175e367c587409b80c62f9404d410f945e263c4d5409b801e018c03a8557021e127c04d410f80c601d400785570136018c03a800f064a03ec06086eb0dda14ec0b0854d27e604fc23d86490d0a1c0403c8823032647241a08989021d04fe9f98acf1bfa0d04246810f870a06c403c410583620d02060c53b001e018c03a83250aae1a443538c8501f6030426f847701360a4c0059265020a20ac15a879d25020f4c19f8a3c81f70e1c8fd846c81831a9c884409b8cf628bc4d580c113c9003e119800f0097161c0c981970b2a0fa4209400f8a9a0294255910909b608cc2a8815100c605841e1807505d61534031816100ea02940b8839f0136012c255823306ba0c9407d869d0d2203640018613007202a40078ee281f715340b0817101f60ba41b683c481f715340b08171020202ac052910909c613841198be907860dcc1c383bf01f60bcc1788105021e120c19a8c4e821f0cd462e4105a4ca208c8e4898881f70ca41d4805d01d1026e1e1801d01f501d60b0854d0aa20d0c5df40638a9a0f0c031838b046612ac04d91090eba121c1dc81ed0209018e08784ab2352018c1cc838d164d018e0878063064a155c09f800b029601d4522414b9abe208c8e48325131208ca09fc10f095646a45a98325021e12ac5f491a9260e32cc1bf854902b214747c08d751f0611543d5410f80c60c940d7810f140604fc19281af14ea14740ac881124b615241bf88fb105e18dc1b482930d7a18ac1118d9d00f201247c08d7508ad04fe1928063035e26ac087c55700161b340878a450a920dfc3bc91c4821f0cfc2e580758aae002c3af814a80c7321496b80630d361a9c1c589c707862d7c0d283bb078a01d47cc8f7f0de23e5203ac2a905ea3fbc228405387860eec08391eb0a7e0694287854d027e3dfc7ca8f9304a202c419b811f0292014c02b8edd1b1a3ca2006c10f001a005c961896100ea2dd40a685d2863314a418d414b8d9a1d9493240898a721cfc09283510292052c01b808906320d921a1c38b014a12ac04d8aed046644243ad84db02d204440f6c587032616541f481ec864b048496b8324865f1b1406542e3871626aa169c3431d19097e3b0832f04be181a14dcd670536090c1258df6853737ac1228e3284bf194c55d40c182320302116c065004d075e0eb8d931b4609446cd41d783ae09341298df683af38cc1278dea8177370c6e486f11b6d027629b8535069a170c717406d8a4e15d201ac43907f62e4200ec035013a00741e1849f0aa2065c2a6818f06fa14ec29e8627013e097c119878713c6124c68a888d0d56132403680bb05c610842d8406d8d5601b42fc82d280db3214036822d0d7e0a6c79181d71e1d13262a68da0892700d42a8849f013a15340c7825686fb154424f8035013a15340c7825706f90f46064847686fb154424f8035013a15340c7801d0a8608cc44689e317224d6424f868b043a1dac13acc85046601b20c7c43902a213940c74035893e00d421c83f108f500d601a81ef893e032626f9108806b127c23c8035093e1d4201ac01d0aae141c28780350466124c2334035893e11f4064868b0d0a1a4428785070a1a192400e8233111a0e5c98383c309920efc0f780351eb23e0c77083cb04ea3dd438f8f2c83df0f0c7ab8f811dbe0f2c13a8f730e3e3caa01ac39707a23c3c7ae8f5b006a07bc1be43d187860a6c1e883490be913267aa8f951f263c547c88f8f053600d2249c9e507862c3c35c812088cf197452040c99b02141c030401d893e1d6c5df80c900390f7e1ef909682230444080802685ab119c24982d51d19124e12782511d1d119e7598e95049a3b021efc2531fb90f464da806d92f6264c4e1806d13790b561298eaa803b0404088801c85a70e1406585ff0d5508b673a8e7903a639ca0e2c1c504b900268ae877505a60b54004857b04590d9e049805d004d0d3e3ee81ce869b396c72c854080530b6c0144271941a124c5074215a2ce16fc1f441c183820854845824320ad0856128834c8383430c823824520f506de2e0844e825316dc09483b882cf09c40e08673042900860b38020834320943bf83d082cf056c2678ad2804329443b98ab90042155c0b3412d834204f2089cbbf025a44840818113012644ec02f8026834306dc4b28ad3024a0d3c5a891ef19aa01841b38579034234121a7c5570e12341408b8cd5069e2b5436141b7a54a151c2ab81150e122b640db8ab908ce1b0a0dbd1ef07be06da11fc557027908de11f8236816708fc0594029910a00a2263c23f1415131611f878e813308fc04c4169847e05a20d4c1a900510046008802889671cf401444ad847e1d0a246c23f25b1121e11f84dc88e708fc39640dd847e0372219c23f086511ae11f8732838f08fc0e34469847e1c12035c23f00d50e7611f839c8217042c0144143847e050a0dec23f0379063e11f818e82d708fc0b54463847e1d5a22fc23f09dd071611f81c4870b0e140144451928e00a20b2c23f02c9113e11f917a888f08fc4f742dd847e0b72222c23f16b510e611f932a886308fc9ad4155847e0552217c23f163d10866e78028814f029c0144337866e)))) (q (q (q (ReplayFast.packedGroup 6 0x214c69b8363051a3072034c193097a139426d843d0876101c034407b8046009a034c073014d017e2ca83e880a300441a981b280330044028801905860faa02ac43f000e0acc20682b88033015400c805107b63e3401f8d3d084a08440084055803201441ea8d151ca20064028801107d6345414984250351013e169824d009d014668a801900220d4c2528290809f0a2c7464019802200641f5402587ba006c1f040199a2a004402784ad0e0e1a6c34a801b004a06640288521003215541d983cd01d62bb40e784bd043e129402f401980a202ac29080a50022013c04c84ad0d361a5400d8025033200644e784a500aa035c10f805d069e052a02ac4710fba040402a886880a30044027801b0025013e68a804e804b16f4008809914de16f400883e90c3218742ca83eb055212dc621854f00a2006c01286950d36010425281710a66057c0ae892f00f611c40a5821e80a316f400883e90c3a0fac027c269139a1292012c011009e0144256802480ab0b841e04051809e00641188010804b006c02780110336006401285bd07d2186c30c8390804b006c012853d0a56006c008804f00aa1a6c17886950e0e006435e819b0c5607b404c809500fe0304247848502da058415c939d00a20d1c19c819f0a420bec034831d0436079c5d14051803602ac07f8011009e015434a91430e0e006422f837907ae0d4c0e480508183013c00c80550e0e1af4315807f01fe00440b0861503e2152428283811a761b3415086fa812b03fc060809516ae1524379881123ca476464683cf14ea32da04ac48f090a025429e80ab02ba0ae49ce8ce70a120ddc22140c182a633f45a58acb04f20e940b08caa80ab00441f5804e8033006400d80258026004200cc01b002209040cd804f01fe009405280c10d0a1a6c34a84ad013207b402f83d700320d4c1a382e9022a044436d83730376015411281c903d208f45b7405f8022026425680a501fe0f74181816f02da085402f40c18e9e013a02fc199099e044417e806900aa03a421f851300bd0156039851300a901a619086da80bf016c02f84f7063e1b6a00cc01b009e009400883d704761a1434a84ad01320c041138171276e00448a1835301fe0d1c1728019039a014607c805126e24f4a028c19d01e63f6c0b1824d0361013e03c801b80360f641ed80c08037006c01c801100a20afc0274051803600e400880510591013e71a8412806b11e423d840f0d22196a00dc01b0aa600e41ec83db0022065c21c809708c610b41f681610b020e4401a80ed1aa900d60088097003610e421b804f006a1a9c4b680dd0cfd014634e8412803700e41ec83db00a201a435182bf002205940c2827b085a16042318161012e10c41f684391a3e0e4416d8d5508d205bc00d8151033a35ea034c051009e00e400884af019a0c1a028c69d1c69013e38380390a9a004471a815904f500e61ec83db00720afc34e86a3009e004423582df056215fc2c08050809f0afc0c840399d6e01a40fd820b041a074418d83d907b600440c181ab05f200441e180031ef21e9c3ac8f3100723ea44d2830b009e173413f83450b6606fa0d5c0030f05060e03481ab04160f6c0c18147050a0af40c9801101ba03dc0b8854d1319060e03481fb07b20f6c0f0831b07b20a041ec831b002201a40fd82ed03050ac69db8324850b155c384406986360f641ed801105920fbc07f8025056e0cf423585c50e3a0fbc164829301c6039c21f8313056201a414286310f060bb41b98dcd17250a161648b7b00060a12034c341068601a43ac434399ca313431a828486830d04318878305da0dcc6e6828518590d0624a80691cfd0ac61f7843f0b0602bc3c182ed06e637345ca8ca10562329a189c0210bc60c4c5638ac114c60ac62f482b086270c4c55f891514c10a163d38039050a0364771431b911a0af40c841e185da0c8a0eacf791e620c6c0f081d5080e3c7219ec5c108d50cd67a28f83048e3c62192c28124d10c6e18d8f7883c33de479881e11d050c6e79881e31f510c46803825321ed0c1e78c8fa304a63e0a116c4e909ca12f411642e38cc20b8c12582531f9d0b8e831824720110ad6745824b1d290a9e2e0804503650a2683590db048e404a0acc46302c20562141c0ed177d09d615386fc846b0abc1e342318132224a050c439088a028411a42238c3a03ea0d8cfcd1ffe0a241418ee704da3f0a0d7c1af0496091c7fe41af9f9a094c82b41a98826089434e823082ef3e347da82531e3d05660b8803f085d053630e8640825704ac25b8509062216a436b83a106b20c1a0a5c19506cd04fe020851a81f71ca400840c58326010413386d90da6001c28484a507d60ec420684eb0a9e17041f4861b096e186407b854081830094225409b870605da03ac0b90ca20312031c16105d501661cc8562801f003c00ec7ad0121003e02c801d001e0c942ab8063001628bc0078557064a018c00589e5001e155c192806300160e6429892d71439018e00782e300b20074007806300ea268c0a5899680b30f0c031807502c20bac007806300ea0c9429d86eb0182026c09f849f27e6321407d805924ca20ac3ce833d02b22b3c19a8385029a01e20acc32500c601d404d813f093e321402c80fb24ca20ac3ce833d1046472429d93f301821bac23d868500f226240c9849f00ea) (ReplayFast.packedGroup 6 0x4c1c2a781508023142400b40058b0e017a001c3b70003000400c800500220f94068815706a60642000c0ad003600041ea80050032058400880a508620b9c0bb40018002006c00c800500220094001829d00ca10e41b7836b05ee0bea001c0ad003600941d782bd0032004415b81c705be064400140df82ea0342056c005002202b408540d181a2037c2e78ffa81bf053c10c40d1a112053c8524003800a0044001872501a102b600280110082006421787988037006400d40038006075200dc12b01be006c056412b82560014008815706a6001400880b302ed028629980a0816702cc11b414f84a206220a5c38706e606920a4c14908363aa41218eb48293424c121905e8287426c1219064823f050c0ba811f0d32404420f84191d9d019e03382af00c104fe002870a825700141f2412787e201e207dc735009203ec268412582ae099430b8744810b05b404241239df61e047a8411fa01643541239064821f0fc414e40d181a20b0c4e140d1803600440688bb6821700640bb41019f163ecc1288f60802f0ae4081801708550286295853902c2028207fc0e3058903ee270931081f31db473f40f38702240a075c0eb1cfe438c20e90e681d703ac763841f21c903ae20d81b4819b065c0f640c194b62b8c5cf889b170102f679882511e4502ce2c0846a808b068c02282d906120e8a022c86704a2090c8364005803601140028d6b1ada02cc04b8011017705bc0a840458166006c05e80bb008a0f7205dc0b3012e00441eb80fb0b2202ec23140bd803602cc0538010800b00440598463003602cc0028019002204ec022809707ba03ec2c880bb86d64efc434404580220f5c0228581046e49a41738b64800b05bc05980970022088c05b800502a102de6c282511aed02ce00d80110032262a053cd150275027631a8120812b2bb40938354805f3e047c48e7d1f0a3d4c0178eda80d31dbc09a4053851e321440980690d36014c044c193032e01e2029c053190a204c255845b0a1e15342a8810701124772029c053020e2f945af836080a7204c22d89c7190a127c147868f09560e2c2878557020e2f945af8095013a052440e805302421aec59a800b02fd014e1478c850d361a8403484ab0716198c029409d8a9a477429f8107051e321434d80690246047c19b80411fdd02562a691dd16be0d5a046c18707be0944126900880ff018442281090716284403f8039133a019c506895f113101fe50787b3140e27dc331884500fe204c50684fd0bda0e0405884c280ff152431786630072141403f8a0d04e24f0c3e787b523921bcc35e80610a9e0454046407f8aae0e2c279407b801e176203ac0410919019e1c5855700cd01ae38c82b504a6091c7534069990a1a9c1474067801e13ca032ce3d1b52094c7344033a1be4364866902b00663b1202cc7270511014600d82dc808b0104028403992fe00e44c2800d131a003c2a6802111e2193409888270fe6261c317867d09020e9a01cc97f105a004401c898d046a00840338983016e19ea01cc7b31322151c4bf814f130500360228039001a0e0c02c8065239e1af456d8060801b01642a38065264a045c0068a0280cb26641c986c31355003608b89f5022e03f41e18aeb0a8e1c542af806109f212042a78adb0d8a216400680b100f5016602c86c3017a151c4d58859264a0d2c5018b1505b61af451386f30dea18bc4f2810b147601d45178061024a04ac9664045808a01944c083930d862642032c38900c101161e185570e1a011403282a5140501962a380450d8631e41c392b9130501161da803993221b0c1cb897e80270984032859705da004c01c80450005019675b84b7094a0b04030401384c201040c985390a6e12f427284e906f6004c8ac80970b02009c223806501b2123201cc0451ace098425b8e0b1c660d8c1c18c95007239a2022c2610082064c8ac80970a460fdc2c084470459004e29c8537085a0dea004c4b70092165c17c80450012213c2cb82f305f20024034862b0a72149400981f503e6076c04e80bb0baa07f42d08d288027004c0d38011096e2e742cb82f305f2002403483cb1aed01a670886f11c3900260228013034e00442cb82ed05e612dc27384e900d20ca40048d6704ba38cc6fb8e1907962e740fa81f31cb2197c69140098b2e0bcc022801300d600246b8406b84ce37da004c59705da01a40098d77060a00241338e0a80130f2c1b180090f1901a602280130022165c17682f30a7214dc25b80691ace0dec1338e331bee386470583cb06c63252034c0450026069c008859705da0bcc12e8e331bee386470583cb00d2166c6e1406989ca136c38b874d0881011613080138b2e01140c984e509b6004c035829b111a025c03480db01ca08b422081ff080901ae2cb804509ca136c25884410876082c08380b28027165c27284db054e004c10682630881004e2cb82a705da0be40c984bb002638a471d8deb1c0a0f9c2d786b500d6101c25c82ab03fe346471b860f1b6e06340ee406b8b2e0bcc0098e1105f238ec2e08045032614dc29a852d09ca149426d8441087638bc2ae80e500d61b7c2628d3f08fe043a009c4e509b601fc220843b01ca2234009407f8b2e0a9c17682f3032614e429b84e509ce13a426d8407153612e430181ff087a4f7c09f8d6706f6090c6f28dfb1b5e)) (q (ReplayFast.packedGroup 6 0x45402d8067047e06c4011805300722efc4d581190135008e02d8859005226ac01186cb0daa27d40898060804700a44d5805b01622164011838f016a289c5df8283070e019c11f8bef145e031c0818060805301b4501805b00a600e40d88067047e07bc4f283f3052a27d419d89c3061e00a2036c1b100b6014c01c8067047e47fc3a5882b09e1016e02d806d0f66280a036c06d135628e40d891ff01a61f34463406d947206c402d84ff02820dfc4638a030f9a1f648f2879d13ca478c237839713ea270c52986cb0735016e51c800d0361007628b81b08027127c0368013003a019c02d8069a2122af411984df087211da02dc0e300f100d61708300803b007401a8abd00cd00d600e849f0aa2153403382332212063c2f89140803b127c8d4849f003a4c1c02184090f7d0076009806d00f2127c5688019003a1a8c348812b15a20064009806d00f2127c15d802307162e4403d853b0a7a021a009c54d032601b424f8551017e004c01a806904c21aac1c58655013e11d433f854300b637d407d801900f605840824069846600d60098193006a030c02081c301ee08aa01ac0750027019c01a80bf00da127c00986ab00d201040c9814501d20e5403883270ad2137c23c853b010d00d601a80bf00da127c00986ab00d2154403383950082051414d808b0a76032423c4001800203fa0a5c001029508d600083c88183000406040538002014a113c0010c9501fe000807e844b000412f4129800204a2111c001098d0886000876e826b000409a421b800212ca10cc0010e8d085e000874884270004340421180020b1a106c0010c51082e00085e083fb00041d341ef800211320f6c0010b61079e00086b883c3000457541dd800234320eac001058907360008b308393000466641c78002332a0dfc001199106d600089228363000450841ab800233420d4c001187906960008b328347000464a41a180022ada0cfc00119ad06760008ab28337000464d41998002324a0c6c0011541062e0008710831300041de4187800230ea0c2c00116e1060e0008c3e82ff0004620417b80022a0a0bac001166d05ae0008b3882cb000459a416380022c8a0afc00106b5056600083be82ab000466e40ed8002336a031c00119a900d61198066802701a424f803500260954000875b00c5004e000849f00d200d400985510eb605840aa82ea811700040c981b30b0205ac175853d02b100d629d86ed08f200d42b3406980d2127c04586910ad9022e24f875480d301b424f8731011600043ad8069077a0702045c0bf00da127c35586570caa069c07687350002006424f805304661d6c045807a81db064c204850d087601242e3832f0ded02fe03380bf1b4216ec24f84d70c120b0410980e8817f127c05f868b0ad902fe033849f018602fc2b484df08ee14f40c980ec82a7084c10b8303042e084c5a082fa80db01b434a801c810f0004175407b80020ef403480ea80db127c16786850d3a01b46fa849f0db201ec68a804f0e8a186c1e8407b800201b46fa86d90d0a1a7400c849f04ce021c049815303de11dc293853b0a7a08cc1c5817100f604442e4805d0ed62e242b883bd01d501ee0b2806d04660e2c342869d04ce054c043807b070a058c136830c80f700040298df502be088412f807b1cf5057e000815f06b5059624f868503de1d4423b4163892e08720afc2210b160d2400084bf06b5054e000819527821dac00788a0810f127c342875480db000424f803700da1a140af815300a6021a0a9c06d0d0a054c1f18df3114a310c2a14153893e057c01b8153091a37ca0afc0d70ea9021e04392d1082211f2036c49f00ce035c2b7806d0ad9054e64283f481e700041c180f282631a540ba412b80d60b8c20f8274821b0004160810d0e1a1ac2086c5f9073a0004386815681db04440b8407b800201ea04ac0010e19013e0278091887e006200ac0b3094a262c0008107080a0fbc0c982c501fe039c06c80150dd2025400c81a5076e03aa041c6d10d3609ca026c00118890066000804d003203b43858f8d070608cc048404d81da013400c810d010633c40a98ac3118e1f348f2813081db0064007808302550136000804d01da1c2c0af833302c5057e00080ed009a1c2c9e68b3d0032045c0af8f8c82c703b402689f90032155c09e8a13152a20448f2932d13b903b600c808301da057e00c837f194503b6000817b009b000400c800f01061c341528ca28033000400c854f19790066000804d02b6247c0b880ed070e000400c810d0d86330a026c001140a00045978001009a330a00cc00119760064597805315621ae46614019800228140008bbf123e00620acd39d064d04c60988c4e82a705848ed8ced0107054c5a6808282a7043427e823913b904ae09581418002062a095c38304662872086c10d02562cfa08dd1e30662046c0d0412b8002286465f8b4d19dd042e00082ca8107042c0418b3f0d8600040a040838216020c086c93f0255020e085810d18862afc3668083072e3122086c389021a33a20a7c00102f504ae67483ab1431042e0858b3d0002003c385833300c1042e000800f0e164f32068c383084502b634a86970035019683f8eab083641f202fc69b07d5013e1789143083e013c139402582c21a9200dd0cd1d8a106c86a401995da02940884017814a) (ReplayFast.packedGroup 6 0x1294014869f0d32058415d82c103c2021c2948537014a0004002821500aa047c00c402d81d60242015c2210269006e847841d2129005e7a98e7d03ee3e12004c017001200ac258806d01ce042c004802b002e12c403680e700360752015c009005610dc016868d0c1616d4227402d801200ac00b806d01ce1a4c085402b8056002400b802f00da039c0ea802d040210b42318589085e037401f81cf05b60bea015c009002e00bc03680e70192042c00b802b017e00ca017c009005e02d4085402f80120364073802d008607441028d151f0e00bc05b8ec30cce3af2017c02d0012039c021842d0c1e34547c3820503a2036400b8f89005e431c77790290cce1192021c05f1f1900be7c380d901ce3e0c1958eda805b00b40158009021600ac3a7402d9e2600247c380590492415401680e700a100b67c382490012005c035905500da412c35180a301b2042a015c01700121a7c34c806c803707ec0614017801a005c004801b05820fbc02180e700be38f471f810f053a1aa404b85b905de054200dc0430056006c1fe402b8012039c8d4814e803f4dc47bf40178012005c1f5869f0d320aca00bc6d9001210342058429084e0fac34e802d03960b0400640098012005c00384b70db2010c1f580cd003e00ac15986950c06101406f402b8012005c05386d8803f16fc17784eb081a03dc10a4017801200343a7800d001201d400c84a90f1600bc9ba806d04b2037a004c00d0012005c015873500da007c7c640098012006e7c68be90315002600b801b00121ab4355860300bd0026093801b002e02240208009005e01241f785c71866142430181e10d5601dc5f480a505de03dc229810d0a8100be03693750809006e00b801900561cd4017801a8057006416a808d00ca107c015829e802f019c254806903ae023c03c80df002e00ba034c06709521cd40178f8c80cf053c03384a70032031c09d40679f1a0a1c02f8067003e04ea033c4a70469019616a8f870116019200fc05f005e007c73e80db011206f402081ff00ce02941ba822d00423dbc7c38f53048a078409b807f01763cfa033cf5305323e1c1518633030d007e01780191f0e019400f8ebb1d7a116433a8297038d007e7c3801900ca093c00f80830119007e00c8f8700ca0914034801f07e2027a00fc0191f0e0194122806907e2017c01781ff00323e1c032824503a2007c0578067218e432c166902880d3412420d904a803f03a400f80691e7d00be00c805f1f0e198c01784ab002601b4032868b049e033c0338ff1003e03a2067c1d11f0e3a3c0ff801f016d00be331801900be07447c3802f0d421a2c032824f1cfa019c86390cb1fe218440ff902904ee08a4241848918a500be03680db0d1e00ba064c0510446037434f86930da240ac870829d00320a3404b849b019e3bc205fc0bf001a1a9c254805f043a1cd406440c78e6a031a064c019018f39f47c2841d1f0102fe05f800d00be087c10e86e700d902fe05f800c805b00b400c90d91d8a107c86a402d882a01b4331800d05760b041f790d91ff63b14016902a8187003407382c1057602d4331806d07de02fc86c8ec5205643547fd841f005b169c01681e4817f0b0402f40b79d323b0c75e86251ce102d63518f8c81631bc47ae40a78952003204ec2330019017e04e823300be02b405380e51f0608cc05584a503660fbc7c385c51f021c7422c8120815b0cb4148405f813a08cc02f8291094a182a02fc09d015a017c0c880b080bf065c119805f00da015436c40b1827608ca056c233080a0a4409d86950b6a053204fc09f0cea199c842409f813e41fa051d04906563baa04fc66921a5027607380e30156029411982111af235dc34e86a30c16054403687030859026e0838147002a06441738319248d022e046824f0107106c7f8407b9f063e0420c8f8480eb02b4041405d814205c42a7846306ba01d404e808b020201ec1b582e7078a051c02e81a080f701fc02482ff037a01ea045cf8705ea051c02e8f790796068203fcf0504a23bf203dc09d1f3e3a0c7d48f6b0372122c3414075813a3d72030c2510eed01763c182510411007e06b8029014a08cc06a805d00c2007c0b6807b1a66118c03a407b87da01d60e082ed05e60c8c0a5401f95de01d48af801f1b4e0b9c1fd8191028e0f140e881a10f06048c10582510cc63e2479382ad1cf901d6231898a80db10fc139801880c3029401482330312058403081710a52153c0ac818905b6021c39481910b220d244344061805206240b081590466029406a816f00c201b40c4836f131501b603680a3010d01b60f0854080c3139c14d819106d60d24097404b816e35aa014c0a501562bb4025826f00520f32025c04b0465016e2548018807317e4065402982b60444094401d84c207541f780e701c610fc00c801d0052106c7ce402984c207540738fa0803b09840ea80e31d01003602d807f071600340148998801b003403f83310726478c41287c70daa474c1c1811b05a201b2006c07f001a00e400e838b00a6047202dc07f003a016c00e838b00c21b0c6d3822680db01840998305022a0074945821a80cf106c7c1405b80b6014c01c833f0a9a019c09f81fd027a05e42b58f7d00320d242f284351f5d016e08b89a716c227fc04a82a48053045c00e40238a1a006200ec01d00c2))) (q (q (ReplayFast.packedGroup 6 0x561ae8014812704c4010407786ba01da048c66307d5023e33181fc800707b4001408586ba159203dc0fd000501e66d3800280e70fe4010406b86ba4652034c6ed0005017e375800280bb0dc4001405b8d42008202cc69b0041015e34a802080ab058400140518cc604fa01dc067080e00ea020cd1507f6027a00dc0090036090c020404380863d6a01dc6b10076037a025c0710221011e35780208083024402f80588027004c010403f80463d4a01dc5c108650006000803b0139000601f80011c6900fe0008021013a060421b87988077008c7b1401d803a00ec19a809c803b00ec00e803f0152136475b403f84c200767ac801d0046069a01dc03b1eb2008c04e403b886e3e9412b8d151f460c1c2588fa10cca00de0008020806301cc01040238062007401a80231316012c0f0806d001a028402e816f02d1008e00e8031006a00ec011807300da003402d8093018900d6148813b0c3a0fac1f480730b7e01b40274031803a00ec0188291027618741f583e90bfe00d2018c03b003a00dc0188041035a13d201bc03b1b06170402084f5007e090c01b403f9e86106420d8f47080e39da01dcf83007e09441218fa31b063d12018c03104a200de03d8407001100c60188f9f080e106c74140238b8200840a681b70cde3e241218f4a803b007404e8291027618741f4801d013a00fc09d80230b6a00d62df805100f6106402a4023803a027403f8081019a0a4409d83eb232a187409883e90b7a16fc048806b004e044401a401d813a064405640178a9a008c2b44005800a005c0e885bb08d6027200bc1d1013a007409d400583a2028c053801703d202ac117808f000a0214052803700ae065403c8097004e12f403480470075023e68a801703d2029c055822f0146001400b80a7015608bc052808e8157077c0e98f1a802f074425280af015602c4051801704b600140474017814e028c00b82f50f2a07dc7d486f11f5902be05580a303a20bcc0568473013e020c02e40ab814e02ac05980af04a202f40ef8fa8815f028c05380b101660bd405780ab05e61f1405a81df0de23cc205acfa91e5e3da412d8f4704d60d8c2d1879e8167074425240b185ce028a057cf3503be3eb2055cf2703be3e12053c0a31eb6029c79181d91e1e074425281d91e1e0bd47b080b11ea5029e6b58d6d0146074405280a7062e023c0c881e900ae011c68a803b8076027a046c08d0041029e7a980a303a21d340f484a505ea3d743788f60814b028c0e8831505ce1d340f440a383a20b5c25280a51eb63d440fc8e7903a2078c0518f22814b074405281f503be05f40518f24814b3ddc0f981db1d023cbc051c0570396175c041809f82ce1aac010408f83760dcc00140859f263c540f58f5480d307746bc8d6f06be000e0148069010a027c04a808f0146000c59688c70f9a13ec0c480210002423413e8c368147000c04788c70f9a479408b8203160d027e0428069001f003c0104085833602142ab802902c6002c0cc408580d2008404a80011f1a3d8c04e807f04a2037c1218fb5038a3d3a034c663027e0274331863107d63ed2031c54d00c500f601e807480c7008c03440038006018c0c68117155d018e0148a4480b7016c048401f80b60082001c09d00fe020400f806f010a033408480270fba068c0018c6a803f027400480f30212018c0d1400380060e0c04e400380520c14001801e811f00a40f8406980d215a2010c02900410036074800c80330064006405b80b60032036c06d001901ae035800c811b128c006408b89420032044c0e70019021e255800c810b038c006408381ca0032038c07100190206055800c80ff0294006406f80de0032000c001001900e60c9803880a301447c2403f807e3e0a03ec16f010901de059825a805300a41c54075882a0ff200cc49d003101ce301801880db020400c406b80e60062031c3830011008611f80af004213fc30687cd23ca018c0358b5904062c4a035c063015e008427f860d0f9a034c08b91ff1a0a369c65c4063815e008427f860d0f9a05540318e491b4e0832010c0af00d600845ac812d0f221b0a010c021022e25d40848d0480d702bc0b58155025a1f0a034c019094e0032033c07d001901962a88150809f3454027405f8ef6106420f8ea080b3418482e841b1d49006e21f801900b2017c00d8eae80bf106420f8eac80b310fc00c90951d62106c84840398b7600e42024055849a3c5a028cf1b049a3d6a021c4191ead00fe78c824d1eb100ce0a48008805f050c86a402d89320062015c557001e084a00ecd1501590046107815e800b081c2c74001800a1a9c35186910d3a0aec16080d900be000400e81971aca10b42c08010803b001434e82bb05821a4435186a701b2017c00083ef08250006000843f003200bc016819100560072017c001087e00640198191003a1dec125802e806710fc00c8311005e094c07c402f81c243c2016c02d083e106474882531d9900b60168253200a403c749832b1dd100b676a841b21e900ae20f84191d9a092c750401181560584970840305de00440b8400580520aec1608005031200ac862800101ce118c01781af07de1014016402f85820aec0028029031200ac0738001218a03cc34c805500321b640754005800a00bc3cc82ba805f001415d82c1032205da002cd150582) (ReplayFast.packedGroup 5 0x2740448034801702540058fb500220272002c0050139000e25a80028027025c00140118122000a007c90b000500360478002801718bc00140098922000a003c05100050016001809101a1000e001800f013a025401b801101bd000e04e8003000a00241c080788007001c0028037009200340088003003e016c00480610ecd000e0028003000e0124014803700fe01042028031001602ac0904011806e00ca006c049006e360c0508032800f00dc001809501bd000e00280090052008401b80870a9a0b3c8d48017001a02041c0807500aa05c4001813b00ae013a001c2ed000601a402f8745007200ec00d4005800e00dc0108005002a04ec0088023006e00840038005002a021c00991a90276101c22e809e804700dc0108007000a005404380290a9a46a403f856909b604ec203802b004601140b2802f0391008e2a68064802b021c2a6856909b600dc040807f059e46a40098551015a12b404c805704624e4400a80250196008c0b88541010a00f407882fd004e0174038822502e500f6025815e804705b401140258a9a154430c916700fa008e0128300802b15342b484db010215446c1833d0e8a029c0ae9166800b020c00a80070052008401b838100f2001400e802300fe030401b80ad00da01dc01e8042802b00dc01f4007806e02b404e807f01020054003806700de009c035807a800f00dc0568109000e011c06f809300b2013a023c4170679005604e808100fe00dc056804700ce01bc013813b002a01ea023c09d006e105c04d813a806b037c019cf8d1ec6090c1288f4f1b063ed2017c1e7033d008604e8021006e02b40178109030500be01081870c6a152401b817b005e05fc8ea80050f9e06143da8033090202342308449035100ce01b801d0046123c7ae8031006a3454054402f8042061c01480872352028c0264021805e027401481cd006e02b405281bf075a151c03f80810392025436684fd1132011c06f87fd033a1204084802100e601d401940a981020cf43ee80a7815a01fc062802700e2006a017c029006e0294057809d00fe029c00580950982123c3e687b923ca00bc04680a901ea0692017c073005d02be0528095008f00dc00f809d00fe037c0398157024a0cf401880468017002c0ba40ad819a0272055c48f003902a609c892b01720862053c0a501da1514053808d003e06ac10b84cb01dd029e052809500010296014808700a646a40158121033e028e0f381648143016402b801a8083010400d40778096054a005c1bf001603b2035c0ad00d601dc09d403b87fe027a010c03b0041025e3318400807300e40104087810e0082015c02b0041)) (q (ReplayFast.packedGroup 2 0x6000806300210006001800100120034009801c801b001c9e6819e80030034007809500320002008c00b0005003600680030012025400a801c801b1534045800c801f00b400b4003800a06d4001819d02120482001c00f0006045409040038a9a02740b8801100060152007c1bf005207340078186802b) (ReplayFast.packedGroup 1 0xa00a400080030022155c10940038006014c00540018052000c00080070016000c0f393cd02c9))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28796 : (runProg 6 (evenMask 217) (s28796,get4 s28796 0) p28796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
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
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4345 := (m.poolC true [21, 41] [16] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4347 := (m.poolC true [21, 41] [32] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 15] [40] 0 0 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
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
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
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
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6673 := (m.poolC false [51, 53] [40] 0 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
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
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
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
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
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
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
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
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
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
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h42 h62 h63 h64 h70 h78 h80 h87 h90 h94 h102 h124 h126 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u63 (R u45 (R u43 Z2394 43) 45) 63)
  have u49 := Z2488
  have u113 := Z2489
  have u61 := (R u63 (R u62 (R u45 Z3108 45) 62) 63)
  have good : Claims4 f s28796 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3859,(R Z7467 u64 64),(R u1 Z4 1)⟩,⟨Z1020,(R Z4855 u8 8),Z1020,Z1020⟩,⟨Z1781,(R Z5478 u124 124),Z1781,Z1781⟩,⟨Z2670,Z6488,Z2670,Z2670⟩⟩,⟨⟨Z186,Z4208,(R Z7655 u94 94),Z186⟩,⟨Z1160,(R Z4968 u87 87),Z1160,Z1160⟩,⟨Z2049,(R Z5683 u102 102),Z2049,Z2049⟩,⟨(R Z2866 u64 64),(R (R Z6774 u16 16) u80 80),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4513,Z7843,(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R u90 Z1358 90) u94 94),Z5218,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨(R u43 Z2250 43),(R (R Z5840 u42 42) u124 124),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R Z7182 u16 16) u80 80),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4739 u8 8),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u62 Z1528 62),Z5353,(R u62 Z1528 62),(R u62 Z1528 62)⟩,⟨(R u113 Z2507 113),(R (R Z6272 u16 16) u80 80),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3581,(R (R (R Z7363 u16 16) u80 80) u94 94),Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3881,Z7507,(R u65 Z29 65)⟩,⟨Z1041,(R (R (R Z4877 u8 8) u42 42) u102 102),Z1041,Z1041⟩,⟨Z1858,(R (R Z5524 u87 87) u102 102),Z1858,Z1858⟩,⟨(R u113 Z2719 113),(R Z6565 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4274,Z7682,(R u65 Z237 65)⟩,⟨Z1214,Z5002,Z1214,Z1214⟩,⟨Z2084,Z5720,Z2084,Z2084⟩,⟨Z2883,Z6811,Z2883,Z2883⟩⟩,⟨⟨(R u107 Z545 107),Z4556,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1399,Z5254,Z1399,Z1399⟩,⟨(R (R (R u45 Z2312 45) u47 47) u61 61),Z6012,(R (R (R u45 Z2312 45) u47 47) u61 61),(R (R (R u45 Z2312 45) u47 47) u61 61)⟩,⟨Z3335,(R (R Z7307 u16 16) u80 80),Z3335,Z3335⟩⟩,⟨⟨Z906,(R (R Z4776 u8 8) u102 102),Z906,Z906⟩,⟨Z1586,(R Z5379 u124 124),Z1586,Z1586⟩,⟨(R u49 Z2523 49),Z6332,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3633,(R (R Z7383 u16 16) u80 80),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4005 u8 8),Z7584,(R u70 (R u65 Z67 65) 70)⟩,⟨Z1096,(R Z4923 u87 87),Z1096,Z1096⟩,⟨Z1887,(R Z5546 u87 87),Z1887,Z1887⟩,⟨(R Z2783 u102 102),Z6608,(R Z2783 u102 102),(R Z2783 u102 102)⟩⟩,⟨⟨Z331,(R Z4348 u42 42),(R Z7765 u64 64),Z331⟩,⟨Z1246,Z5024,Z1246,Z1246⟩,⟨Z2202,Z5757,Z2202,Z2202⟩,⟨(R u62 Z2957 62),(R Z6852 u94 94),(R u62 Z2957 62),(R u62 Z2957 62)⟩⟩,⟨⟨(R Z590 u16 16),Z4604,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1433,Z5281,Z1433,Z1433⟩,⟨(R u109 Z2328 109),(R Z6136 u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3460,(R (R Z7324 u16 16) u80 80),Z3460,Z3460⟩⟩,⟨⟨Z970,(R Z4795 u8 8),Z970,Z970⟩,⟨(R (R Z1624 u87 87) u127 127),(R (R Z5423 u87 87) u102 102),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u113 Z2555 113),Z6384,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3716,(R Z7402 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4066 u87 87),Z7618,(R u65 Z128 65)⟩,⟨(R u70 Z1133 70),(R Z4946 u42 42),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨(R Z1967 u6 6),(R (R Z5573 u42 42) u87 87),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R (R Z2839 u87 87) u127 127),Z6684,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z389,(R Z4404 u87 87),(R (R Z7795 u64 64) u94 94),Z389⟩,⟨(R u90 Z1286 90),Z5197,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u107 Z2229 107),(R (R Z5790 u42 42) u102 102),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3073 u64 64),(R (R Z7062 u16 16) u80 80),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4675 u42 42),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1468,Z5318,Z1468,Z1468⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z6232 u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,⟨Z3506,(R (R Z7341 u16 16) u80 80),Z3506,Z3506⟩⟩,⟨⟨Z997,(R (R (R Z4820 u8 8) u42 42) u87 87),Z997,Z997⟩,⟨(R (R Z1674 u80 80) u94 94),(R Z5458 u42 42),(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨Z2636,Z6444,Z2636,Z2636⟩,⟨Z3793,Z7430,Z3793,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3863,Z7475,(R u1 Z12 1)⟩,⟨Z1026,(R Z4861 u8 8),Z1026,Z1026⟩,⟨(R u107 Z1815 107),(R Z5484 u102 102),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R Z2678 u124 124),Z6508,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z190,(R Z4224 u102 102),(R (R Z7659 u64 64) u94 94),Z190⟩,⟨Z1164,(R Z4972 u87 87),Z1164,Z1164⟩,⟨Z2054,(R (R Z5695 u42 42) u124 124),Z2054,Z2054⟩,⟨Z2870,Z6779,Z2870,Z2870⟩⟩,⟨⟨(R u78 Z498 78),Z4520,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1362,(R Z5225 u87 87),Z1362,Z1362⟩,⟨(R u107 Z2270 107),Z5960,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R (R Z3311 u124 124) u126 126) u127 127),Z7253,(R (R (R Z3311 u124 124) u126 126) u127 127),(R (R (R Z3311 u124 124) u126 126) u127 127)⟩⟩,⟨⟨Z776,(R Z4744 u8 8),Z776,Z776⟩,⟨Z1573,Z5359,Z1573,Z1573⟩,⟨(R u113 Z2511 113),(R (R Z6284 u16 16) u80 80),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3591,(R (R (R Z7367 u16 16) u80 80) u94 94),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3885,(R Z7532 u94 94),Z35⟩,⟨Z1064,(R (R Z4883 u8 8) u42 42),Z1064,Z1064⟩,⟨Z1866,(R (R Z5529 u87 87) u124 124),Z1866,Z1866⟩,⟨Z2731,(R Z6574 u94 94),Z2731,Z2731⟩⟩,⟨⟨(R u78 (R u70 Z281 70) 78),Z4300,(R Z7701 u94 94),(R u78 (R u70 Z281 70) 78)⟩,⟨Z1223,(R Z5006 u42 42),Z1223,Z1223⟩,⟨Z2094,(R Z5728 u102 102),Z2094,Z2094⟩,⟨Z2887,(R Z6817 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u107 Z554 107),(R Z4565 u42 42),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1410,Z5263,Z1410,Z1410⟩,⟨(R u109 Z2316 109),Z6022,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3357,(R (R Z7312 u16 16) u80 80),Z3357,Z3357⟩⟩,⟨⟨Z922,(R Z4780 u8 8),Z922,Z922⟩,⟨(R u63 Z1590 63),(R Z5392 u102 102),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨(R u49 Z2527 49),(R Z6346 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3641,(R (R Z7388 u16 16) u80 80),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4016 u8 8),(R Z7598 u94 94),(R u65 Z71 65)⟩,⟨Z1102,Z4928,Z1102,Z1102⟩,⟨(R u45 Z1892 45),(R (R Z5553 u42 42) u87 87),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2787,Z6624,Z2787,Z2787⟩⟩,⟨⟨Z344,(R Z4358 u124 124),(R Z7777 u94 94),Z344⟩,⟨(R Z1250 u87 87),(R Z5032 u102 102),(R Z1250 u87 87),(R Z1250 u87 87)⟩,⟨(R u43 Z2212 43),(R Z5763 u102 102),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2993 u124 124) u126 126),Z6858,(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4625 u42 42) u102 102),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u90 Z1441 90),(R Z5288 u102 102),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u62 (R u45 Z2337 45) 62),Z6152,(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,⟨Z3465,(R (R Z7328 u16 16) u80 80),Z3465,Z3465⟩⟩,⟨⟨(R Z984 u87 87),(R Z4804 u8 8),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨Z1630,(R Z5427 u87 87),Z1630,Z1630⟩,⟨Z2575,Z6394,Z2575,Z2575⟩,⟨Z3735,Z7413,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z161,Z4082,(R Z7626 u64 64),Z161⟩,⟨(R Z1143 u94 94),(R Z4952 u87 87),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z2018 u47 47),(R Z5655 u102 102),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2844,(R Z6698 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R Z404 u80 80),(R (R Z4412 u87 87) u124 124),Z7808,(R Z404 u80 80)⟩,⟨(R u90 Z1336 90),Z5203,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u107 Z2234 107),(R Z5802 u42 42),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3078 u64 64),Z7077,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u109 Z663 109),(R (R Z4682 u42 42) u124 124),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1490 u61 61),Z5323,(R Z1490 u61 61),(R Z1490 u61 61)⟩,⟨(R Z2483 u80 80),(R (R Z6244 u16 16) u80 80),(R Z2483 u80 80),(R Z2483 u80 80)⟩,⟨Z3524,(R (R Z7348 u16 16) u80 80),Z3524,Z3524⟩⟩,⟨⟨Z1001,(R Z4839 u8 8),Z1001,Z1001⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5464,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2647,Z6456,Z2647,Z2647⟩,⟨Z3817,Z7448,Z3817,Z3817⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R Z7482 u64 64),(R u65 Z21 65)⟩,⟨Z1030,(R (R Z4865 u8 8) u124 124),Z1030,Z1030⟩,⟨(R u107 Z1828 107),Z5490,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2682 49),(R Z6534 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z206 1),Z4236,Z7668,(R u1 Z206 1)⟩,⟨Z1174,(R (R Z4976 u87 87) u124 124),Z1174,Z1174⟩,⟨Z2061,Z5708,Z2061,Z2061⟩,⟨Z2875,Z6786,Z2875,Z2875⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4529 u42 42),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1384,(R Z5230 u87 87),Z1384,Z1384⟩,⟨(R u107 Z2277 107),Z5976,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R Z3315 u124 124) u127 127),(R (R Z7297 u16 16) u80 80),(R (R Z3315 u124 124) u127 127),(R (R Z3315 u124 124) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4748 u8 8) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,(R Z5365 u102 102),Z1578,Z1578⟩,⟨(R u113 Z2515 113),Z6300,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3602,(R (R Z7371 u16 16) u80 80),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3982 u8 8),Z7568,(R u1 Z43 1)⟩,⟨Z1076,(R (R Z4889 u8 8) u42 42),Z1076,Z1076⟩,⟨Z1876,(R (R Z5536 u42 42) u87 87),Z1876,Z1876⟩,⟨(R u62 Z2749 62),(R Z6584 u94 94),(R u62 Z2749 62),(R u62 Z2749 62)⟩⟩,⟨⟨(R u78 (R u70 Z290 70) 78),Z4330,(R Z7737 u94 94),(R u78 (R u70 Z290 70) 78)⟩,⟨Z1238,Z5012,Z1238,Z1238⟩,⟨Z2100,(R Z5739 u42 42),Z2100,Z2100⟩,⟨Z2892,Z6824,Z2892,Z2892⟩⟩,⟨⟨Z559,Z4572,Z559,Z559⟩,⟨Z1419,(R Z5269 u102 102),Z1419,Z1419⟩,⟨(R u109 Z2320 109),Z6112,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3412,(R (R Z7316 u16 16) u80 80),Z3412,Z3412⟩⟩,⟨⟨(R u90 Z927 90),(R Z4787 u8 8),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1601,(R Z5403 u42 42),Z1601,Z1601⟩,⟨(R u49 Z2531 49),Z6356,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3656,(R (R Z7392 u16 16) u80 80),Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4032 u8 8),(R Z7602 u94 94),(R u1 Z100 1)⟩,⟨Z1110,Z4933,Z1110,Z1110⟩,⟨(R u109 Z1931 109),(R (R (R Z5560 u42 42) u87 87) u102 102),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u63 Z2807 63),Z6648,(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨(R Z350 u87 87),(R Z4386 u87 87),(R Z7783 u94 94),(R Z350 u87 87)⟩,⟨Z1254,(R Z5042 u42 42),Z1254,Z1254⟩,⟨(R u43 Z2218 43),(R Z5771 u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u63 (R u43 Z3011 43) 63),Z6870,(R u63 (R u43 Z3011 43) 63),(R u63 (R u43 Z3011 43) 63)⟩⟩,⟨⟨(R Z617 u80 80),(R Z4630 u102 102),(R Z617 u80 80),(R Z617 u80 80)⟩,⟨Z1447,(R Z5299 u42 42),Z1447,Z1447⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6169 u16 16) u80 80),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3491,(R (R Z7333 u16 16) u80 80),Z3491,Z3491⟩⟩,⟨⟨Z989,(R Z4808 u8 8),Z989,Z989⟩,⟨(R (R Z1649 u16 16) u64 64),Z5445,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u113 Z2602 113),Z6412,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3760,Z7418,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z173,(R Z4100 u42 42),(R Z7643 u94 94),Z173⟩,⟨Z1152,Z4957,Z1152,Z1152⟩,⟨Z2032,(R Z5666 u42 42),Z2032,Z2032⟩,⟨Z2852,(R Z6739 u94 94),Z2852,Z2852⟩⟩,⟨⟨(R u65 Z440 65),Z4486,Z7819,(R u65 Z440 65)⟩,⟨(R u90 Z1343 90),Z5210,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2238 107),(R Z5811 u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u62 Z3176 62),(R (R Z7144 u64 64) u94 94),(R u62 Z3176 62),(R u62 Z3176 62)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z4696,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨Z1510,(R Z5330 u87 87),Z1510,Z1510⟩,⟨(R u49 Z2490 49),(R (R Z6254 u16 16) u80 80),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3546,(R (R Z7354 u16 16) u80 80),Z3546,Z3546⟩⟩,⟨⟨Z1005,(R Z4844 u8 8),Z1005,Z1005⟩,⟨Z1731,Z5468,Z1731,Z1731⟩,⟨Z2652,Z6466,Z2652,Z2652⟩,⟨Z3828,(R Z7454 u94 94),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3877,(R Z7492 u94 94),(R u65 Z25 65)⟩,⟨Z1036,(R Z4871 u8 8),Z1036,Z1036⟩,⟨Z1849,(R Z5500 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2712 113),Z6554,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4254,Z7675,(R u70 (R u65 Z227 65) 70)⟩,⟨Z1205,(R Z4994 u102 102),Z1205,Z1205⟩,⟨Z2080,Z5713,Z2080,Z2080⟩,⟨Z2879,(R Z6797 u94 94),Z2879,Z2879⟩⟩,⟨⟨(R u43 Z519 43),Z4536,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1393,Z5249,Z1393,Z1393⟩,⟨(R u45 Z2301 45),(R Z5994 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3323,(R (R Z7301 u16 16) u80 80),Z3323,Z3323⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4772 u8 8),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u63 Z1582 63),(R Z5370 u124 124),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨(R u113 Z2519 113),Z6312,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3616,(R (R Z7375 u16 16) u80 80),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3990 u8 8),Z7573,(R u65 Z63 65)⟩,⟨(R Z1091 u87 87),(R (R Z4895 u8 8) u124 124),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1882,(R Z5542 u87 87),Z1882,Z1882⟩,⟨Z2764,(R Z6592 u94 94),Z2764,Z2764⟩⟩,⟨⟨Z320,(R Z4340 u102 102),Z7754,Z320⟩,⟨Z1242,Z5017,Z1242,Z1242⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5747 u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2924 113),Z6844,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4592 u102 102),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1423,Z5273,Z1423,Z1423⟩,⟨(R u109 Z2324 109),Z6124,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3434,(R (R Z7320 u16 16) u80 80),Z3434,Z3434⟩⟩,⟨⟨Z957,(R (R Z4791 u8 8) u102 102),Z957,Z957⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z5419 u87 87),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u113 Z2551 113),(R Z6368 u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3680,(R (R (R Z7397 u16 16) u64 64) u80 80),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4038 u8 8) u124 124),Z7609,(R u65 Z118 65)⟩,⟨Z1125,Z4941,Z1125,Z1125⟩,⟨Z1955,(R Z5567 u87 87),Z1955,Z1955⟩,⟨(R Z2834 u127 127),Z6674,(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R u70 Z382 70),(R Z4396 u87 87),(R (R Z7790 u64 64) u94 94),(R u70 Z382 70)⟩,⟨(R Z1279 u26 26),(R Z5051 u124 124),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R (R u43 Z2225 43) u47 47),Z5779,(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨(R u107 Z3045 107),(R (R Z7056 u16 16) u80 80),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4652 u42 42),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1456,(R Z5307 u124 124),Z1456,Z1456⟩,⟨(R (R Z2456 u47 47) u64 64),Z6204,(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,⟨Z3498,(R (R Z7337 u16 16) u80 80),Z3498,Z3498⟩⟩,⟨⟨Z993,(R (R Z4815 u8 8) u87 87),Z993,Z993⟩,⟨Z1660,Z5450,Z1660,Z1660⟩,⟨(R u113 Z2616 113),Z6428,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3764,(R Z7425 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨Z178,Z4194,Z7648,Z178⟩,⟨Z1156,Z4961,Z1156,Z1156⟩,⟨Z2044,(R Z5674 u42 42),Z2044,Z2044⟩,⟨(R Z2861 u64 64),(R (R Z6767 u16 16) u80 80),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),Z4496,Z7834,(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨(R u90 Z1353 90),(R Z5214 u102 102),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2242,(R (R (R Z5825 u42 42) u102 102) u124 124),Z2242,Z2242⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7175 u16 16) u80 80),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R Z4734 u8 8),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R Z1516 u94 94),(R Z5335 u87 87),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2496 49),(R (R (R Z6260 u16 16) u80 80) u94 94),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3559,(R (R Z7358 u16 16) u80 80),Z3559,Z3559⟩⟩,⟨⟨Z1009,(R Z4850 u8 8),Z1009,Z1009⟩,⟨Z1772,Z5474,Z1772,Z1772⟩,⟨Z2661,Z6480,Z2661,Z2661⟩,⟨Z3842,(R Z7458 u94 94),Z3842,Z3842⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,Z7468,(R u1 Z5 1)⟩,⟨Z1021,(R (R Z4856 u8 8) u124 124),Z1021,Z1021⟩,⟨(R Z1782 u102 102),(R Z5481 u102 102),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2673,(R Z6492 u64 64),Z2673,Z2673⟩⟩,⟨⟨Z187,Z4216,(R Z7656 u94 94),Z187⟩,⟨Z1161,(R Z4969 u87 87),Z1161,Z1161⟩,⟨Z2050,(R Z5687 u42 42),Z2050,Z2050⟩,⟨Z2867,(R (R Z6775 u16 16) u80 80),Z2867,Z2867⟩⟩,⟨⟨(R u78 Z492 78),Z4514,Z7844,(R u78 Z492 78)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z5219 u124 124),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u43 Z2251 43),(R Z5853 u42 42),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R Z7183 u16 16) u80 80),(R (R u63 (R Z3236 u47 47) 63) u64 64),(R (R u63 (R Z3236 u47 47) 63) u64 64)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4740 u8 8),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u62 Z1534 62),(R Z5355 u102 102),(R u62 Z1534 62),(R u62 Z1534 62)⟩,⟨(R u113 Z2508 113),(R (R Z6276 u16 16) u80 80),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3582,(R (R (R Z7364 u16 16) u80 80) u94 94),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3882,Z7514,(R u65 Z30 65)⟩,⟨Z1042,(R (R Z4878 u8 8) u102 102),Z1042,Z1042⟩,⟨Z1861,(R Z5525 u87 87),Z1861,Z1861⟩,⟨(R u113 Z2720 113),(R Z6566 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4280,Z7683,(R u65 Z239 65)⟩,⟨Z1216,Z5003,Z1216,Z1216⟩,⟨Z2085,(R Z5722 u124 124),Z2085,Z2085⟩,⟨Z2884,Z6812,Z2884,Z2884⟩⟩,⟨⟨(R u107 Z547 107),(R Z4558 u102 102),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1407,Z5258,Z1407,Z1407⟩,⟨(R u109 Z2313 109),Z6014,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R (R Z7308 u16 16) u80 80),Z3337,Z3337⟩⟩,⟨⟨(R Z907 u26 26),(R Z4777 u8 8),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u63 Z1587 63),Z5383,(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨(R u49 Z2524 49),Z6334,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3635,(R (R Z7384 u16 16) u80 80),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4008 u8 8),(R Z7588 u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1097,Z4925,Z1097,Z1097⟩,⟨Z1888,(R Z5547 u87 87),Z1888,Z1888⟩,⟨(R (R Z2784 u102 102) u126 126),Z6612,(R (R Z2784 u102 102) u126 126),(R (R Z2784 u102 102) u126 126)⟩⟩,⟨⟨Z333,Z4350,(R Z7772 u94 94),Z333⟩,⟨Z1247,(R Z5026 u124 124),Z1247,Z1247⟩,⟨Z2203,(R Z5758 u124 124),Z2203,Z2203⟩,⟨(R (R Z2970 u26 26) u42 42),(R Z6853 u94 94),(R (R Z2970 u26 26) u42 42),(R (R Z2970 u26 26) u42 42)⟩⟩,⟨⟨(R Z591 u16 16),Z4608,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1434 u26 26),(R Z5282 u124 124),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨Z2329,Z6140,Z2329,Z2329⟩,⟨Z3462,(R (R Z7325 u16 16) u80 80),Z3462,Z3462⟩⟩,⟨⟨Z971,(R (R Z4796 u8 8) u124 124),Z971,Z971⟩,⟨Z1625,(R Z5424 u87 87),Z1625,Z1625⟩,⟨(R u113 Z2556 113),Z6386,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3719,Z7403,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4068 u87 87),Z7619,(R u65 Z130 65)⟩,⟨Z1134,Z4947,Z1134,Z1134⟩,⟨(R Z1969 u6 6),(R (R (R Z5574 u42 42) u87 87) u124 124),(R Z1969 u6 6),(R Z1969 u6 6)⟩,⟨Z2840,(R Z6688 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u70 Z391 70),(R Z4406 u87 87),Z7797,(R u70 Z391 70)⟩,⟨(R u90 Z1287 90),Z5198,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u107 Z2230 107),(R Z5791 u102 102),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3074 u64 64),(R (R Z7064 u16 16) u80 80),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4676 u42 42),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1471,(R Z5319 u102 102),Z1471,Z1471⟩,⟨Z2475,(R (R Z6236 u16 16) u80 80),Z2475,Z2475⟩,⟨Z3517,(R (R (R Z7342 u16 16) u64 64) u80 80),Z3517,Z3517⟩⟩,⟨⟨Z998,(R (R Z4822 u8 8) u87 87),Z998,Z998⟩,⟨(R (R Z1675 u80 80) u94 94),Z5459,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨Z2642,(R Z6448 u64 64),Z2642,Z2642⟩,⟨Z3799,(R Z7433 u64 64),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3864,(R Z7478 u64 64),(R u1 Z18 1)⟩,⟨Z1027,(R (R Z4862 u8 8) u42 42),Z1027,Z1027⟩,⟨(R u107 Z1818 107),(R (R Z5485 u102 102) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R Z2679 u124 124),Z6518,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z192,Z4228,Z7663,Z192⟩,⟨Z1166,(R (R Z4973 u42 42) u87 87),Z1166,Z1166⟩,⟨Z2055,Z5698,Z2055,Z2055⟩,⟨Z2871,Z6780,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z499 90),(R Z4522 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1365,(R Z5226 u87 87),Z1365,Z1365⟩,⟨(R u107 Z2272 107),Z5964,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R Z7293 u16 16) u80 80),(R (R (R Z3312 u124 124) u126 126) u127 127),(R (R (R Z3312 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4745 u8 8) u42 42),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1575,(R Z5360 u124 124),Z1575,Z1575⟩,⟨(R u113 Z2512 113),(R (R Z6288 u16 16) u80 80),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3596,(R (R (R Z7368 u16 16) u80 80) u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3886,(R (R Z7538 u64 64) u94 94),(R u1 Z37 1)⟩,⟨Z1065,(R Z4884 u8 8),Z1065,Z1065⟩,⟨Z1869,(R Z5532 u87 87),Z1869,Z1869⟩,⟨Z2734,(R Z6576 u94 94),Z2734,Z2734⟩⟩,⟨⟨(R u78 (R u70 Z284 70) 78),(R Z4314 u87 87),Z7708,(R u78 (R u70 Z284 70) 78)⟩,⟨(R Z1224 u8 8),Z5007,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z2095,(R (R Z5729 u102 102) u124 124),Z2095,Z2095⟩,⟨Z2889,(R Z6820 u94 94),Z2889,Z2889⟩⟩,⟨⟨(R u107 Z556 107),(R Z4566 u42 42),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1411,Z5264,Z1411,Z1411⟩,⟨(R u109 Z2317 109),Z6024,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3359,(R (R Z7313 u16 16) u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u90 Z923 90),(R (R Z4781 u8 8) u124 124),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R u63 Z1591 63),(R Z5393 u102 102),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u49 Z2528 49),(R Z6348 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3649,(R (R Z7389 u16 16) u80 80),Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4020 u8 8) u102 102),(R Z7599 u94 94),Z88⟩,⟨Z1104,(R Z4929 u102 102),Z1104,Z1104⟩,⟨(R u45 Z1899 45),(R Z5554 u87 87),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u63 Z2795 63),(R Z6626 u64 64),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨(R Z347 u87 87),(R Z4376 u87 87),(R Z7779 u94 94),(R Z347 u87 87)⟩,⟨(R Z1251 u87 87),(R (R Z5033 u102 102) u124 124),(R Z1251 u87 87),(R Z1251 u87 87)⟩,⟨(R u43 Z2213 43),(R Z5764 u102 102),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2999,(R Z6862 u64 64),Z2999,Z2999⟩⟩,⟨⟨(R Z614 u80 80),(R (R Z4626 u42 42) u102 102),(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u90 Z1442 90),(R (R Z5289 u102 102) u124 124),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 Z2356 109),Z6156,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3467,(R (R Z7329 u16 16) u80 80),Z3467,Z3467⟩⟩,⟨⟨(R Z985 u87 87),(R (R Z4805 u8 8) u102 102),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1636,(R (R Z5428 u87 87) u124 124),Z1636,Z1636⟩,⟨(R u49 Z2576 49),Z6396,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3756,(R Z7414 u94 94),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4084,Z7627,(R Z164 u8 8)⟩,⟨Z1149,Z4954,Z1149,Z1149⟩,⟨(R Z2020 u47 47),(R Z5657 u42 42),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2846,(R Z6700 u64 64),Z2846,Z2846⟩⟩,⟨⟨(R u1 Z414 1),Z4470,(R Z7811 u64 64),(R u1 Z414 1)⟩,⟨(R u90 Z1337 90),Z5204,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u107 Z2235 107),(R Z5803 u42 42),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u109 Z3150 109),(R Z7098 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4684 u42 42) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1503,(R Z5324 u124 124),Z1503,Z1503⟩,⟨(R Z2484 u80 80),(R (R Z6246 u16 16) u80 80),(R Z2484 u80 80),(R Z2484 u80 80)⟩,⟨Z3525,(R (R Z7349 u16 16) u80 80),Z3525,Z3525⟩⟩,⟨⟨Z1002,(R Z4840 u8 8),Z1002,Z1002⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5465 u102 102),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2648,(R Z6458 u94 94),Z2648,Z2648⟩,⟨Z3823,Z7449,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,Z7483,(R u65 Z22 65)⟩,⟨Z1031,(R (R Z4868 u8 8) u102 102),Z1031,Z1031⟩,⟨Z1833,(R Z5494 u42 42),Z1833,Z1833⟩,⟨(R u49 Z2688 49),(R Z6536 u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z4238,(R Z7672 u64 64),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1201,Z4991,Z1201,Z1201⟩,⟨Z2063,(R Z5709 u102 102),Z2063,Z2063⟩,⟨Z2876,Z6788,Z2876,Z2876⟩⟩,⟨⟨(R u78 Z503 78),(R Z4532 u42 42),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1385,(R Z5231 u87 87),Z1385,Z1385⟩,⟨(R Z2294 u124 124),Z5980,(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R (R Z3316 u124 124) u126 126),(R (R (R Z7298 u16 16) u80 80) u94 94),(R (R Z3316 u124 124) u126 126),(R (R Z3316 u124 124) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4768 u8 8),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u63 Z1579 63),(R Z5367 u42 42),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨(R u113 Z2516 113),Z6302,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3613,(R (R Z7372 u16 16) u80 80),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3984 u8 8),(R Z7569 u94 94),(R u1 Z44 1)⟩,⟨Z1077,(R (R Z4890 u8 8) u42 42),Z1077,Z1077⟩,⟨Z1879,(R Z5537 u87 87),Z1879,Z1879⟩,⟨Z2750,(R Z6586 u94 94),Z2750,Z2750⟩⟩,⟨⟨(R (R u70 Z296 70) u102 102),Z4332,Z7744,(R (R u70 Z296 70) u102 102)⟩,⟨Z1239,(R Z5013 u102 102),Z1239,Z1239⟩,⟨(R Z2101 u102 102),(R (R Z5740 u42 42) u124 124),(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2893,Z6825,Z2893,Z2893⟩⟩,⟨⟨Z565,Z4574,Z565,Z565⟩,⟨Z1420,Z5270,Z1420,Z1420⟩,⟨(R u109 Z2321 109),Z6116,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3417,(R (R Z7317 u16 16) u80 80),Z3417,Z3417⟩⟩,⟨⟨Z932,(R Z4788 u8 8),Z932,Z932⟩,⟨Z1604,(R Z5404 u42 42),Z1604,Z1604⟩,⟨(R u49 Z2532 49),Z6360,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3658,(R (R Z7393 u16 16) u80 80),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4033 u8 8),(R Z7603 u94 94),(R u65 Z115 65)⟩,⟨Z1113,Z4937,Z1113,Z1113⟩,⟨(R Z1939 u102 102),(R (R Z5561 u87 87) u102 102),(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2810,Z6660,Z2810,Z2810⟩⟩,⟨⟨(R Z351 u87 87),(R Z4388 u87 87),(R Z7784 u94 94),(R Z351 u87 87)⟩,⟨(R Z1275 u26 26),(R Z5043 u42 42),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R u43 Z2222 43),(R Z5774 u42 42),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u63 (R u43 Z3016 43) 63),(R Z6873 u64 64),(R u63 (R u43 Z3016 43) 63),(R u63 (R u43 Z3016 43) 63)⟩⟩,⟨⟨Z618,(R Z4632 u102 102),Z618,Z618⟩,⟨(R u90 Z1450 90),(R (R Z5300 u42 42) u124 124),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6180,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3493,(R (R (R Z7334 u16 16) u80 80) u94 94),Z3493,Z3493⟩⟩,⟨⟨Z990,(R Z4809 u8 8),Z990,Z990⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5446 u102 102),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2603 113),(R Z6416 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3761,Z7419,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z174,Z4104,Z7645,Z174⟩,⟨Z1153,(R Z4958 u102 102),Z1153,Z1153⟩,⟨Z2038,Z5668,Z2038,Z2038⟩,⟨Z2853,(R (R Z6764 u16 16) u80 80),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z446 65),Z4488,(R Z7822 u64 64),(R u65 Z446 65)⟩,⟨(R u90 Z1347 90),Z5211,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2239 107),(R (R Z5817 u42 42) u102 102),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7149,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z724,(R Z4700 u124 124),Z724,Z724⟩,⟨(R Z1513 u94 94),(R (R Z5332 u87 87) u102 102),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u49 Z2491 49),(R (R Z6256 u16 16) u80 80),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3547,(R (R Z7355 u16 16) u80 80),Z3547,Z3547⟩⟩,⟨⟨Z1006,(R Z4845 u8 8),Z1006,Z1006⟩,⟨Z1754,Z5469,Z1754,Z1754⟩,⟨Z2653,Z6468,Z2653,Z2653⟩,⟨Z3829,(R Z7455 u94 94),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3878,Z7493,(R u65 Z26 65)⟩,⟨Z1037,(R Z4872 u8 8),Z1037,Z1037⟩,⟨Z1850,(R Z5503 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2713 113),Z6560,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z231 65),Z4256,(R Z7677 u64 64),(R u65 Z231 65)⟩,⟨Z1206,(R Z4996 u42 42),Z1206,Z1206⟩,⟨Z2081,(R Z5714 u124 124),Z2081,Z2081⟩,⟨Z2880,Z6801,Z2880,Z2880⟩⟩,⟨⟨(R u43 Z522 43),Z4540,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1395,(R Z5250 u102 102),Z1395,Z1395⟩,⟨(R u45 Z2306 45),(R Z5996 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3324,(R (R Z7302 u16 16) u80 80),Z3324,Z3324⟩⟩,⟨⟨Z883,(R Z4773 u8 8),Z883,Z883⟩,⟨Z1583,(R Z5374 u102 102),Z1583,Z1583⟩,⟨(R u113 Z2520 113),(R Z6314 u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3618,(R (R (R Z7376 u16 16) u64 64) u80 80),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3992 u8 8),Z7574,(R u65 Z64 65)⟩,⟨Z1093,(R (R Z4898 u8 8) u124 124),Z1093,Z1093⟩,⟨Z1884,(R (R Z5543 u87 87) u102 102),Z1884,Z1884⟩,⟨Z2773,(R Z6594 u94 94),Z2773,Z2773⟩⟩,⟨⟨(R Z323 u8 8),(R Z4345 u42 42),Z7755,(R Z323 u8 8)⟩,⟨Z1243,(R Z5018 u124 124),Z1243,Z1243⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5753 u102 102),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2928 113),(R Z6849 u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4596,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1430,Z5278,Z1430,Z1430⟩,⟨(R u109 Z2325 109),Z6128,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3436,(R (R Z7321 u16 16) u80 80),Z3436,Z3436⟩⟩,⟨⟨Z959,(R Z4792 u8 8),Z959,Z959⟩,⟨(R Z1621 u127 127),(R Z5420 u87 87),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u113 Z2552 113),Z6372,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3684,Z7398,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4040 u8 8) u124 124),Z7612,(R u65 Z125 65)⟩,⟨(R u70 Z1127 70),Z4942,(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z1964,(R Z5568 u87 87),Z1964,Z1964⟩,⟨(R (R Z2835 u87 87) u127 127),Z6676,(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R u70 Z383 70),(R (R Z4398 u42 42) u87 87),(R Z7791 u94 94),(R u70 Z383 70)⟩,⟨(R u90 Z1281 90),Z5193,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨(R u107 Z2226 107),(R Z5780 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R (R Z7059 u16 16) u80 80) u94 94),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4656,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1464 u124 124),Z5315,(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨(R (R Z2457 u16 16) u47 47),Z6208,(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨Z3500,(R (R Z7338 u16 16) u80 80),Z3500,Z3500⟩⟩,⟨⟨Z994,(R (R Z4816 u8 8) u87 87),Z994,Z994⟩,⟨Z1669,Z5454,Z1669,Z1669⟩,⟨(R u113 Z2617 113),Z6432,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3765,Z7426,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z179,Z4196,(R Z7652 u94 94),Z179⟩,⟨Z1157,Z4962,Z1157,Z1157⟩,⟨Z2046,Z5675,Z2046,Z2046⟩,⟨(R Z2862 u64 64),(R (R Z6769 u16 16) u80 80),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨(R u78 Z486 78),Z4498,(R Z7836 u64 64),(R u78 Z486 78)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5215,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u43 Z2247 43),(R Z5828 u102 102),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R (R u62 Z3184 62) u64 64),(R (R Z7176 u16 16) u80 80),(R (R u62 Z3184 62) u64 64),(R (R u62 Z3184 62) u64 64)⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R Z4735 u8 8),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R Z1517 u94 94),(R Z5336 u87 87),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2499 49),(R (R Z6262 u16 16) u80 80),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3572,(R (R Z7359 u16 16) u80 80),Z3572,Z3572⟩⟩,⟨⟨Z1016,(R (R Z4851 u8 8) u102 102),Z1016,Z1016⟩,⟨(R Z1778 u102 102),(R Z5475 u42 42),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2664,Z6482,Z2664,Z2664⟩,⟨Z3847,(R (R Z7460 u64 64) u94 94),Z3847,Z3847⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3861,Z7469,(R u1 Z8 1)⟩,⟨Z1022,(R Z4859 u8 8),Z1022,Z1022⟩,⟨(R u43 Z1789 43),(R (R Z5482 u42 42) u102 102),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2675 u124 124),(R Z6498 u94 94),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z188,Z4218,(R Z7657 u94 94),Z188⟩,⟨Z1162,(R Z4970 u87 87),Z1162,Z1162⟩,⟨Z2051,(R Z5693 u42 42),Z2051,Z2051⟩,⟨Z2868,(R (R Z6777 u16 16) u80 80),Z2868,Z2868⟩⟩,⟨⟨(R u78 Z496 78),Z4515,(R Z7845 u64 64),(R u78 Z496 78)⟩,⟨Z1360,(R Z5223 u87 87),Z1360,Z1360⟩,⟨(R u43 Z2252 43),(R (R Z5857 u42 42) u124 124),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u63 (R (R Z3237 u47 47) u61 61) 63),(R (R Z7184 u16 16) u80 80),(R u63 (R (R Z3237 u47 47) u61 61) 63),(R u63 (R (R Z3237 u47 47) u61 61) 63)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4741 u8 8),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5357 u42 42),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u113 Z2509 113),(R (R Z6278 u16 16) u80 80),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3585,(R (R (R Z7365 u16 16) u80 80) u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,Z7526,(R u65 Z32 65)⟩,⟨Z1044,(R (R Z4879 u8 8) u102 102),Z1044,Z1044⟩,⟨Z1862,(R (R Z5526 u42 42) u87 87),Z1862,Z1862⟩,⟨(R u113 Z2725 113),(R Z6568 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 (R u70 Z275 70) 78),Z4293,(R Z7684 u64 64),(R u78 (R u70 Z275 70) 78)⟩,⟨Z1219,(R Z5004 u102 102),Z1219,Z1219⟩,⟨Z2092,(R (R Z5726 u42 42) u102 102),Z2092,Z2092⟩,⟨Z2885,Z6813,Z2885,Z2885⟩⟩,⟨⟨(R u107 Z548 107),(R Z4560 u102 102),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1408,(R Z5260 u102 102),Z1408,Z1408⟩,⟨(R u109 Z2314 109),Z6016,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,(R (R Z7310 u16 16) u80 80),Z3339,Z3339⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4778 u8 8) u42 42),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u63 Z1588 63),(R Z5384 u42 42),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u49 Z2525 49),Z6336,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3637,(R (R Z7385 u16 16) u80 80),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4010 u8 8),Z7593,(R u65 Z69 65)⟩,⟨Z1099,Z4926,Z1099,Z1099⟩,⟨Z1889,(R (R Z5548 u87 87) u124 124),Z1889,Z1889⟩,⟨(R (R Z2785 u102 102) u126 126),Z6616,(R (R Z2785 u102 102) u126 126),(R (R Z2785 u102 102) u126 126)⟩⟩,⟨⟨Z335,Z4352,(R (R Z7775 u64 64) u94 94),Z335⟩,⟨(R Z1248 u87 87),(R (R Z5030 u42 42) u102 102),(R Z1248 u87 87),(R Z1248 u87 87)⟩,⟨Z2204,(R Z5761 u102 102),Z2204,Z2204⟩,⟨(R u90 Z2982 90),(R (R Z6855 u64 64) u94 94),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z599,(R Z4612 u124 124),Z599,Z599⟩,⟨(R Z1435 u26 26),(R (R Z5286 u42 42) u102 102),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u45 Z2331 45),Z6144,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3463,(R (R Z7326 u16 16) u80 80),Z3463,Z3463⟩⟩,⟨⟨Z982,(R (R Z4799 u8 8) u87 87),Z982,Z982⟩,⟨Z1626,(R (R Z5425 u42 42) u87 87),Z1626,Z1626⟩,⟨(R u113 Z2557 113),Z6388,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3722,Z7406,Z3722,Z3722⟩⟩⟩,⟨⟨⟨Z139,Z4074,(R Z7622 u64 64),Z139⟩,⟨(R u70 Z1137 70),Z4948,(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨Z2006,Z5653,Z2006,Z2006⟩,⟨Z2841,Z6692,Z2841,Z2841⟩⟩,⟨⟨(R u70 Z392 70),(R Z4408 u87 87),Z7798,(R u70 Z392 70)⟩,⟨Z1306,Z5199,Z1306,Z1306⟩,⟨(R u107 Z2232 107),(R Z5792 u102 102),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z3075 u64 64),(R (R Z7065 u16 16) u80 80),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4678 u42 42),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1477,(R Z5321 u42 42),Z1477,Z1477⟩,⟨Z2478,(R (R Z6240 u16 16) u80 80),Z2478,Z2478⟩,⟨Z3519,(R (R (R Z7344 u16 16) u80 80) u94 94),Z3519,Z3519⟩⟩,⟨⟨Z999,(R (R (R Z4823 u8 8) u87 87) u124 124),Z999,Z999⟩,⟨(R (R Z1677 u80 80) u94 94),Z5460,(R (R Z1677 u80 80) u94 94),(R (R Z1677 u80 80) u94 94)⟩,⟨Z2645,Z6450,Z2645,Z2645⟩,⟨Z3800,(R Z7444 u94 94),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3866,Z7479,(R u65 Z19 65)⟩,⟨Z1028,(R Z4863 u8 8),Z1028,Z1028⟩,⟨(R u107 Z1819 107),(R Z5488 u42 42),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R Z2680 u124 124),Z6524,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z193,(R Z4230 u42 42),(R Z7666 u64 64),Z193⟩,⟨Z1167,(R Z4974 u87 87),Z1167,Z1167⟩,⟨Z2057,(R Z5699 u124 124),Z2057,Z2057⟩,⟨Z2873,Z6781,Z2873,Z2873⟩⟩,⟨⟨Z500,(R Z4524 u102 102),Z500,Z500⟩,⟨Z1371,(R Z5228 u87 87),Z1371,Z1371⟩,⟨(R u107 Z2273 107),(R (R Z5968 u16 16) u80 80),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R Z7294 u16 16) u80 80),(R (R (R Z3313 u124 124) u126 126) u127 127),(R (R (R Z3313 u124 124) u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4746 u8 8),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u63 Z1576 63),Z5363,(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u113 Z2513 113),(R (R (R Z6292 u16 16) u64 64) u80 80),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3598,(R (R (R (R Z7369 u16 16) u64 64) u80 80) u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3974 u8 8),Z7543,(R u1 Z38 1)⟩,⟨Z1067,(R Z4885 u8 8),Z1067,Z1067⟩,⟨Z1870,(R Z5533 u87 87),Z1870,Z1870⟩,⟨(R u62 Z2742 62),(R Z6580 u94 94),(R u62 Z2742 62),(R u62 Z2742 62)⟩⟩,⟨⟨(R u70 Z285 70),(R Z4316 u87 87),(R Z7722 u64 64),(R u70 Z285 70)⟩,⟨(R Z1226 u8 8),Z5008,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R Z2096 u102 102),(R Z5732 u42 42),(R Z2096 u102 102),(R Z2096 u102 102)⟩,⟨Z2890,Z6822,Z2890,Z2890⟩⟩,⟨⟨(R u107 Z557 107),(R Z4568 u42 42),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1413,(R Z5265 u124 124),Z1413,Z1413⟩,⟨(R u109 Z2318 109),(R Z6028 u64 64),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3385,(R (R Z7314 u16 16) u80 80),Z3385,Z3385⟩⟩,⟨⟨(R u90 Z924 90),(R Z4784 u8 8),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R u63 Z1592 63),(R Z5397 u42 42),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨(R u49 Z2529 49),Z6352,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3652,(R (R Z7390 u16 16) u80 80),Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4026 u8 8) u42 42),(R Z7600 u94 94),(R u1 Z89 1)⟩,⟨Z1106,(R Z4931 u42 42),Z1106,Z1106⟩,⟨(R u45 Z1904 45),(R Z5555 u87 87),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u63 Z2796 63),(R Z6628 u64 64),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨Z348,(R Z4380 u87 87),(R (R Z7781 u64 64) u94 94),Z348⟩,⟨(R Z1252 u87 87),(R Z5036 u42 42),(R Z1252 u87 87),(R Z1252 u87 87)⟩,⟨(R u43 Z2214 43),(R (R Z5765 u102 102) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u63 (R u43 Z3005 43) 63),Z6865,(R u63 (R u43 Z3005 43) 63),(R u63 (R u43 Z3005 43) 63)⟩⟩,⟨⟨Z615,(R (R Z4627 u42 42) u102 102),Z615,Z615⟩,⟨Z1444,(R Z5292 u42 42),Z1444,Z1444⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6160,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨Z3488,(R (R Z7330 u16 16) u80 80),Z3488,Z3488⟩⟩,⟨⟨Z986,(R Z4806 u8 8),Z986,Z986⟩,⟨(R Z1647 u64 64),Z5443,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u49 Z2579 49),(R Z6400 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3758,Z7415,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z165,(R Z4090 u102 102),Z7628,Z165⟩,⟨Z1150,Z4955,Z1150,Z1150⟩,⟨(R Z2021 u47 47),Z5658,(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2847,(R Z6708 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z434 65),Z4472,Z7812,(R u65 Z434 65)⟩,⟨(R u90 Z1341 90),(R Z5205 u124 124),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u107 Z2236 107),(R (R Z5804 u42 42) u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3151 109),(R Z7136 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u78 (R u70 Z702 70) 78),Z4693,(R u78 (R u70 Z702 70) 78),(R u78 (R u70 Z702 70) 78)⟩,⟨Z1505,(R Z5328 u87 87),Z1505,Z1505⟩,⟨(R Z2485 u80 80),(R (R Z6248 u16 16) u80 80),(R Z2485 u80 80),(R Z2485 u80 80)⟩,⟨Z3540,(R (R (R Z7352 u16 16) u64 64) u80 80),Z3540,Z3540⟩⟩,⟨⟨Z1003,(R (R Z4841 u8 8) u102 102),Z1003,Z1003⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5466,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2649,(R Z6460 u94 94),Z2649,Z2649⟩,⟨Z3825,(R Z7452 u64 64),Z3825,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3875,(R Z7485 u64 64),(R u65 Z23 65)⟩,⟨Z1032,(R Z4869 u8 8),Z1032,Z1032⟩,⟨Z1837,(R Z5495 u42 42),Z1837,Z1837⟩,⟨(R u49 Z2694 49),Z6540,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4240,Z7673,(R u70 (R u65 Z225 65) 70)⟩,⟨Z1202,Z4992,Z1202,Z1202⟩,⟨Z2066,(R Z5711 u42 42),Z2066,Z2066⟩,⟨Z2877,Z6789,Z2877,Z2877⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4533,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1388,Z5247,Z1388,Z1388⟩,⟨(R u45 Z2298 45),Z5984,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨Z3317,(R (R Z7299 u16 16) u80 80),Z3317,Z3317⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4769 u8 8),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1580,Z5368,Z1580,Z1580⟩,⟨(R u113 Z2517 113),Z6304,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3614,(R (R Z7373 u16 16) u80 80),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3986 u8 8),Z7570,(R u1 Z45 1)⟩,⟨(R Z1089 u87 87),(R (R (R Z4891 u8 8) u42 42) u124 124),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1880,(R Z5538 u87 87),Z1880,Z1880⟩,⟨(R u62 Z2754 62),(R Z6588 u94 94),(R u62 Z2754 62),(R u62 Z2754 62)⟩⟩,⟨⟨Z300,Z4334,Z7750,Z300⟩,⟨Z1240,Z5014,Z1240,Z1240⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5743,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u49 Z2902 49),(R Z6828 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z567,Z4576,Z567,Z567⟩,⟨Z1421,(R Z5271 u42 42),Z1421,Z1421⟩,⟨(R u109 Z2322 109),Z6120,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3418,(R (R Z7318 u16 16) u80 80),Z3418,Z3418⟩⟩,⟨⟨Z936,(R Z4789 u8 8),Z936,Z936⟩,⟨Z1610,(R (R Z5405 u42 42) u124 124),Z1610,Z1610⟩,⟨(R u113 Z2549 113),Z6364,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3672,(R (R (R Z7394 u16 16) u64 64) u80 80),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4034 u8 8),(R (R Z7604 u64 64) u94 94),(R u65 Z116 65)⟩,⟨Z1122,(R Z4938 u87 87),Z1122,Z1122⟩,⟨Z1944,(R (R Z5562 u87 87) u102 102),Z1944,Z1944⟩,⟨Z2816,Z6664,Z2816,Z2816⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4392 u87 87) u102 102),(R (R Z7786 u64 64) u94 94),(R Z352 u87 87)⟩,⟨(R Z1276 u26 26),Z5047,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨(R u43 Z2223 43),(R Z5775 u42 42),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u63 (R u43 Z3018 43) 63),Z6874,(R u63 (R u43 Z3018 43) 63),(R u63 (R u43 Z3018 43) 63)⟩⟩,⟨⟨(R u45 Z631 45),(R Z4636 u102 102),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u90 Z1451 90),Z5303,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6184,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3495,(R (R Z7335 u16 16) u80 80),Z3495,Z3495⟩⟩,⟨⟨Z991,(R (R Z4810 u8 8) u124 124),Z991,Z991⟩,⟨Z1656,(R Z5448 u42 42),Z1656,Z1656⟩,⟨(R u113 Z2605 113),Z6420,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3762,(R Z7422 u64 64),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z176,Z4108,Z7646,Z176⟩,⟨Z1154,Z4959,Z1154,Z1154⟩,⟨Z2041,(R Z5669 u124 124),Z2041,Z2041⟩,⟨Z2856,(R (R Z6765 u16 16) u80 80),Z2856,Z2856⟩⟩,⟨⟨Z455,(R Z4492 u42 42),Z7823,Z455⟩,⟨(R u90 Z1348 90),Z5212,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2240 107),(R (R Z5823 u42 42) u102 102),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R Z7172 u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R Z4710 u124 124),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R Z1514 u94 94),(R Z5333 u87 87),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2492 49),(R (R (R Z6257 u16 16) u80 80) u94 94),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3553,(R (R Z7356 u16 16) u80 80),Z3553,Z3553⟩⟩,⟨⟨Z1007,(R (R Z4846 u8 8) u124 124),Z1007,Z1007⟩,⟨(R Z1755 u42 42),(R Z5470 u124 124),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2654,Z6476,Z2654,Z2654⟩,⟨Z3830,(R Z7456 u94 94),Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3879,Z7502,(R u65 Z27 65)⟩,⟨Z1038,(R (R Z4873 u8 8) u124 124),Z1038,Z1038⟩,⟨Z1853,(R Z5521 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2714 113),Z6562,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4258 u87 87),Z7678,(R u65 Z232 65)⟩,⟨Z1208,Z4997,Z1208,Z1208⟩,⟨Z2082,(R Z5717 u102 102),Z2082,Z2082⟩,⟨Z2881,Z6806,Z2881,Z2881⟩⟩,⟨⟨(R u43 Z531 43),(R Z4544 u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1397,(R Z5252 u42 42),Z1397,Z1397⟩,⟨(R u45 Z2308 45),Z6000,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3326,(R (R Z7303 u16 16) u80 80),Z3326,Z3326⟩⟩,⟨⟨(R Z904 u26 26),(R Z4774 u8 8),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1584,(R Z5376 u42 42),Z1584,Z1584⟩,⟨(R u113 Z2521 113),(R Z6316 u94 94),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3619,(R (R Z7378 u16 16) u80 80),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z3996 u8 8) u87 87),Z7576,(R u65 Z65 65)⟩,⟨(R Z1094 u87 87),Z4921,(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1885,(R Z5544 u87 87),Z1885,Z1885⟩,⟨(R (R Z2781 u102 102) u126 126),(R (R Z6598 u64 64) u94 94),(R (R Z2781 u102 102) u126 126),(R (R Z2781 u102 102) u126 126)⟩⟩,⟨⟨Z328,(R Z4346 u42 42),Z7759,Z328⟩,⟨Z1244,Z5022,Z1244,Z1244⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5755 u42 42),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R Z6850 u94 94),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u16 16),(R Z4600 u42 42),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1431,(R Z5279 u42 42),Z1431,Z1431⟩,⟨(R u109 Z2326 109),Z6132,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3437,(R (R Z7322 u16 16) u80 80),Z3437,Z3437⟩⟩,⟨⟨Z960,(R (R Z4793 u8 8) u42 42),Z960,Z960⟩,⟨(R (R Z1622 u87 87) u127 127),(R Z5421 u87 87),(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u113 Z2553 113),Z6376,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3686,Z7399,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4056,Z7613,(R u65 Z126 65)⟩,⟨Z1128,Z4943,Z1128,Z1128⟩,⟨(R Z1965 u6 6),(R (R Z5569 u87 87) u124 124),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R (R Z2837 u87 87) u127 127),Z6680,(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨Z385,(R (R Z4400 u42 42) u87 87),(R Z7792 u94 94),Z385⟩,⟨(R u90 Z1283 90),(R Z5194 u87 87),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u107 Z2227 107),(R Z5783 u124 124),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3061,(R (R Z7060 u16 16) u80 80),Z3061,Z3061⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4664 u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1466,Z5316,Z1466,Z1466⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),Z6216,(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,⟨Z3503,(R (R Z7339 u16 16) u80 80),Z3503,Z3503⟩⟩,⟨⟨Z995,(R (R Z4817 u8 8) u87 87),Z995,Z995⟩,⟨(R (R Z1672 u80 80) u94 94),Z5455,(R (R Z1672 u80 80) u94 94),(R (R Z1672 u80 80) u94 94)⟩,⟨Z2626,Z6436,Z2626,Z2626⟩,⟨Z3773,Z7428,Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z184,(R Z4200 u87 87),(R Z7653 u94 94),Z184⟩,⟨Z1158,(R Z4963 u124 124),Z1158,Z1158⟩,⟨Z2047,(R (R Z5681 u42 42) u102 102),Z2047,Z2047⟩,⟨(R Z2864 u64 64),(R (R (R Z6770 u16 16) u80 80) u94 94),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u90 Z488 90),Z4500,Z7837,(R u90 Z488 90)⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z5216 u42 42),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u43 Z2248 43),(R (R Z5829 u102 102) u124 124),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R (R Z7179 u16 16) u80 80) u94 94),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3232 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z750 u47 47),(R Z4736 u8 8),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1521,(R (R Z5337 u87 87) u124 124),Z1521,Z1521⟩,⟨(R u49 Z2505 49),(R (R Z6264 u16 16) u80 80),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3574,(R (R (R Z7361 u16 16) u64 64) u80 80),Z3574,Z3574⟩⟩,⟨⟨Z1018,(R (R Z4853 u8 8) u42 42),Z1018,Z1018⟩,⟨(R Z1779 u102 102),Z5476,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2666,Z6484,Z2666,Z2666⟩,⟨Z3854,Z7464,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3862,Z7474,(R u1 Z9 1)⟩,⟨Z1023,(R (R Z4860 u8 8) u102 102),Z1023,Z1023⟩,⟨Z1807,(R Z5483 u102 102),Z1807,Z1807⟩,⟨(R Z2676 u124 124),Z6504,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z189,Z4220,(R Z7658 u94 94),Z189⟩,⟨Z1163,(R (R Z4971 u87 87) u102 102),Z1163,Z1163⟩,⟨Z2052,(R Z5694 u42 42),Z2052,Z2052⟩,⟨Z2869,(R (R (R Z6778 u16 16) u64 64) u80 80),Z2869,Z2869⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z4516,(R Z7851 u64 64),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1361,(R Z5224 u87 87),Z1361,Z1361⟩,⟨(R u107 Z2269 107),(R Z5863 u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3310,(R (R (R Z7187 u16 16) u64 64) u80 80),Z3310,Z3310⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4743 u8 8) u102 102),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1572,Z5358,Z1572,Z1572⟩,⟨(R u113 Z2510 113),(R (R Z6280 u16 16) u80 80),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3589,(R (R (R Z7366 u16 16) u80 80) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R Z7531 u94 94),(R u65 Z34 65)⟩,⟨Z1063,(R (R (R Z4880 u8 8) u102 102) u124 124),Z1063,Z1063⟩,⟨Z1864,(R Z5527 u87 87),Z1864,Z1864⟩,⟨(R u113 Z2726 113),(R Z6572 u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u70 Z276 70),Z4296,Z7693,(R u70 Z276 70)⟩,⟨(R Z1222 u8 8),Z5005,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨Z2093,(R Z5727 u102 102),Z2093,Z2093⟩,⟨Z2886,Z6814,Z2886,Z2886⟩⟩,⟨⟨(R u107 Z551 107),Z4564,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1409,(R Z5262 u42 42),Z1409,Z1409⟩,⟨(R u109 Z2315 109),Z6020,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,(R (R (R Z7311 u16 16) u80 80) u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u90 Z920 90),(R Z4779 u8 8),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1589,(R (R Z5391 u42 42) u102 102),Z1589,Z1589⟩,⟨(R u49 Z2526 49),Z6340,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3639,(R (R (R Z7387 u16 16) u64 64) u80 80),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4012 u8 8),(R Z7597 u94 94),(R u65 Z70 65)⟩,⟨Z1100,Z4927,Z1100,Z1100⟩,⟨Z1890,(R Z5552 u87 87),Z1890,Z1890⟩,⟨(R (R Z2786 u102 102) u126 126),Z6620,(R (R Z2786 u102 102) u126 126),(R (R Z2786 u102 102) u126 126)⟩⟩,⟨⟨Z341,Z4356,(R Z7776 u94 94),Z341⟩,⟨(R Z1249 u87 87),(R Z5031 u102 102),(R Z1249 u87 87),(R Z1249 u87 87)⟩,⟨Z2206,(R (R Z5762 u42 42) u102 102),Z2206,Z2206⟩,⟨(R u90 Z2992 90),Z6856,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R Z612 u80 80),(R Z4624 u102 102),(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u90 Z1440 90),(R Z5287 u102 102),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u62 (R u45 Z2332 45) 62),Z6148,(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,⟨Z3464,(R (R Z7327 u16 16) u80 80),Z3464,Z3464⟩⟩,⟨⟨(R Z983 u87 87),(R Z4803 u8 8),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1627,(R Z5426 u87 87),Z1627,Z1627⟩,⟨(R u113 Z2558 113),Z6392,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3733,Z7411,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,Z4078,Z7623,Z141⟩,⟨(R u70 Z1140 70),(R Z4949 u124 124),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R Z2017 u47 47),Z5654,(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2843,Z6696,Z2843,Z2843⟩⟩,⟨⟨(R u70 Z395 70),(R (R Z4410 u87 87) u124 124),Z7803,(R u70 Z395 70)⟩,⟨(R u90 Z1335 90),(R Z5202 u42 42),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u107 Z2233 107),(R Z5799 u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3077 u64 64),Z7074,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u109 Z660 109),(R Z4680 u42 42),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1489 u61 61),Z5322,(R Z1489 u61 61),(R Z1489 u61 61)⟩,⟨Z2482,(R (R Z6242 u16 16) u80 80),Z2482,Z2482⟩,⟨Z3521,(R (R Z7345 u16 16) u80 80),Z3521,Z3521⟩⟩,⟨⟨Z1000,(R Z4838 u8 8),Z1000,Z1000⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5461 u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2646,Z6454,Z2646,Z2646⟩,⟨Z3810,Z7447,Z3810,Z3810⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,Z7480,(R u65 Z20 65)⟩,⟨Z1029,(R Z4864 u8 8),Z1029,Z1029⟩,⟨(R u107 Z1827 107),Z5489,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2681,(R Z6532 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z194,(R Z4232 u42 42),Z7667,Z194⟩,⟨Z1168,(R Z4975 u87 87),Z1168,Z1168⟩,⟨Z2060,(R Z5702 u124 124),Z2060,Z2060⟩,⟨Z2874,(R Z6784 u94 94),Z2874,Z2874⟩⟩,⟨⟨(R u90 Z501 90),Z4528,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1383,(R (R Z5229 u42 42) u87 87),Z1383,Z1383⟩,⟨(R u107 Z2275 107),Z5972,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R Z3314 u126 126) u127 127),(R (R Z7295 u16 16) u80 80),(R (R Z3314 u126 126) u127 127),(R (R Z3314 u126 126) u127 127)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4747 u8 8),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1577,Z5364,Z1577,Z1577⟩,⟨(R u113 Z2514 113),Z6296,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3601,(R (R Z7370 u16 16) u80 80),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3976 u8 8),(R Z7545 u64 64),(R u1 Z39 1)⟩,⟨Z1068,(R (R Z4886 u8 8) u124 124),Z1068,Z1068⟩,⟨Z1875,(R Z5535 u87 87),Z1875,Z1875⟩,⟨(R u62 Z2748 62),(R Z6582 u94 94),(R u62 Z2748 62),(R u62 Z2748 62)⟩⟩,⟨⟨(R u78 (R u70 Z287 70) 78),Z4326,Z7723,(R u78 (R u70 Z287 70) 78)⟩,⟨(R Z1227 u8 8),(R Z5009 u124 124),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R Z2099 u102 102),(R Z5738 u42 42),(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2891,Z6823,Z2891,Z2891⟩⟩,⟨⟨(R u107 Z558 107),Z4570,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1418,Z5268,Z1418,Z1418⟩,⟨(R u109 Z2319 109),(R (R Z6108 u16 16) u80 80),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3388,(R (R Z7315 u16 16) u80 80),Z3388,Z3388⟩⟩,⟨⟨(R u90 Z926 90),(R (R Z4785 u8 8) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1599,Z5398,Z1599,Z1599⟩,⟨(R u49 Z2530 49),Z6354,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3654,(R (R (R Z7391 u16 16) u64 64) u80 80),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4028 u8 8) u42 42),(R Z7601 u94 94),(R u1 Z91 1)⟩,⟨Z1108,Z4932,Z1108,Z1108⟩,⟨(R u109 Z1930 109),(R (R Z5556 u87 87) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2797,Z6640,Z2797,Z2797⟩⟩,⟨⟨(R Z349 u87 87),(R Z4384 u87 87),(R Z7782 u94 94),(R Z349 u87 87)⟩,⟨Z1253,Z5038,Z1253,Z1253⟩,⟨(R u43 Z2217 43),(R Z5768 u42 42),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u43 Z3009 43),(R Z6868 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R Z616 u80 80),(R (R Z4628 u42 42) u102 102),(R Z616 u80 80),(R Z616 u80 80)⟩,⟨Z1445,(R Z5298 u42 42),Z1445,Z1445⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6168 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3489,(R (R (R Z7331 u16 16) u64 64) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z988 u87 87),(R (R Z4807 u8 8) u42 42),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5444,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2588 49),Z6404,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3759,Z7417,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z172,Z4096,(R Z7629 u64 64),Z172⟩,⟨Z1151,Z4956,Z1151,Z1151⟩,⟨(R Z2022 u47 47),(R Z5664 u102 102),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2850,(R Z6712 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z437 65),Z4474,Z7813,(R u65 Z437 65)⟩,⟨(R u90 Z1342 90),(R Z5208 u87 87),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2237 107),(R Z5808 u124 124),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3153 u126 126) u127 127),(R Z7138 u94 94),(R (R Z3153 u126 126) u127 127),(R (R Z3153 u126 126) u127 127)⟩⟩,⟨⟨(R u78 (R u70 Z715 70) 78),Z4694,(R u78 (R u70 Z715 70) 78),(R u78 (R u70 Z715 70) 78)⟩,⟨Z1507,(R Z5329 u87 87),Z1507,Z1507⟩,⟨(R Z2486 u80 80),(R (R Z6252 u16 16) u80 80),(R Z2486 u80 80),(R Z2486 u80 80)⟩,⟨Z3545,(R (R (R Z7353 u16 16) u80 80) u94 94),Z3545,Z3545⟩⟩,⟨⟨Z1004,(R (R Z4843 u8 8) u42 42),Z1004,Z1004⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5467 u42 42),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2651,Z6464,Z2651,Z2651⟩,⟨Z3826,(R Z7453 u94 94),Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3876,Z7489,(R u65 Z24 65)⟩,⟨Z1035,(R (R Z4870 u8 8) u42 42),Z1035,Z1035⟩,⟨Z1847,(R (R Z5496 u42 42) u124 124),Z1847,Z1847⟩,⟨(R u113 Z2708 113),Z6552,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4244 u124 124),Z7674,(R u70 (R u65 Z226 65) 70)⟩,⟨Z1203,Z4993,Z1203,Z1203⟩,⟨(R Z2072 u8 8),Z5712,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2878,Z6794,Z2878,Z2878⟩⟩,⟨⟨Z512,Z4534,Z512,Z512⟩,⟨Z1391,Z5248,Z1391,Z1391⟩,⟨(R u45 Z2299 45),Z5992,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3318,(R (R Z7300 u16 16) u80 80),Z3318,Z3318⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4770 u8 8) u87 87),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u63 Z1581 63),Z5369,(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨(R u113 Z2518 113),Z6310,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3615,(R (R Z7374 u16 16) u80 80),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z3988 u8 8),Z7572,(R u70 (R u65 Z62 65) 70)⟩,⟨(R Z1090 u87 87),(R Z4894 u8 8),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1881,(R (R Z5539 u87 87) u124 124),Z1881,Z1881⟩,⟨Z2757,(R Z6590 u94 94),Z2757,Z2757⟩⟩,⟨⟨Z317,Z4336,(R Z7753 u64 64),Z317⟩,⟨Z1241,(R Z5015 u42 42),Z1241,Z1241⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5744 u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2921 113),Z6843,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z579,(R Z4580 u124 124),Z579,Z579⟩,⟨Z1422,Z5272,Z1422,Z1422⟩,⟨(R u109 Z2323 109),Z6122,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3432,(R (R (R Z7319 u16 16) u64 64) u80 80),Z3432,Z3432⟩⟩,⟨⟨Z941,(R Z4790 u8 8),Z941,Z941⟩,⟨(R Z1619 u87 87),(R Z5412 u124 124),(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R u113 Z2550 113),(R Z6366 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3677,(R (R (R Z7396 u16 16) u64 64) u80 80),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4036 u8 8),Z7608,(R u65 Z117 65)⟩,⟨(R u70 Z1124 70),Z4940,(R u70 Z1124 70),(R u70 Z1124 70)⟩,⟨Z1949,(R (R (R Z5563 u87 87) u102 102) u124 124),Z1949,Z1949⟩,⟨Z2819,Z6673,Z2819,Z2819⟩⟩,⟨⟨(R u70 Z380 70),(R Z4394 u87 87),(R Z7787 u94 94),(R u70 Z380 70)⟩,⟨(R Z1278 u26 26),(R Z5048 u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2224 43),(R (R Z5776 u42 42) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3041 107),(R (R Z7054 u16 16) u80 80),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u45 Z633 45),(R (R Z4640 u102 102) u124 124),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u90 Z1453 90),(R Z5304 u124 124),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2435,Z6188,Z2435,Z2435⟩,⟨Z3496,(R (R Z7336 u16 16) u80 80),Z3496,Z3496⟩⟩,⟨⟨Z992,(R (R Z4814 u8 8) u87 87),Z992,Z992⟩,⟨Z1658,Z5449,Z1658,Z1658⟩,⟨(R u113 Z2614 113),Z6424,(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3763,Z7424,Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z177,(R Z4112 u124 124),Z7647,Z177⟩,⟨Z1155,(R Z4960 u42 42),Z1155,Z1155⟩,⟨Z2043,(R Z5672 u102 102),Z2043,Z2043⟩,⟨Z2859,(R (R Z6766 u16 16) u80 80),Z2859,Z2859⟩⟩,⟨⟨Z459,Z4494,Z7833,Z459⟩,⟨(R u90 Z1349 90),Z5213,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2241 107),(R (R Z5824 u42 42) u102 102),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7174 u16 16) u80 80),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R Z4712 u124 124),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R Z1515 u94 94),(R (R Z5334 u42 42) u87 87),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2495 49),(R (R (R Z6258 u16 16) u80 80) u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3557,(R (R Z7357 u16 16) u80 80),Z3557,Z3557⟩⟩,⟨⟨Z1008,(R Z4849 u8 8),Z1008,Z1008⟩,⟨Z1771,(R Z5473 u102 102),Z1771,Z1771⟩,⟨Z2660,Z6478,Z2660,Z2660⟩,⟨Z3831,(R Z7457 u94 94),Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R Z7503 u94 94),(R u65 Z28 65)⟩,⟨Z1040,(R (R Z4876 u8 8) u102 102),Z1040,Z1040⟩,⟨Z1856,(R Z5522 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2718 113),Z6564,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4260 u87 87),Z7679,(R u65 Z233 65)⟩,⟨Z1210,(R Z4999 u124 124),Z1210,Z1210⟩,⟨Z2083,(R Z5719 u42 42),Z2083,Z2083⟩,⟨Z2882,(R Z6809 u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u107 Z542 107),Z4554,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1398,Z5253,Z1398,Z1398⟩,⟨(R u45 Z2310 45),Z6008,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3328,(R (R (R Z7306 u16 16) u64 64) u80 80),Z3328,Z3328⟩⟩,⟨⟨(R Z905 u26 26),(R Z4775 u8 8),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u63 Z1585 63),Z5377,(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨Z2522,Z6320,Z2522,Z2522⟩,⟨Z3620,(R (R Z7379 u16 16) u80 80),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4004 u8 8),(R Z7577 u64 64),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1095,Z4922,Z1095,Z1095⟩,⟨Z1886,(R (R Z5545 u42 42) u87 87),Z1886,Z1886⟩,⟨(R Z2782 u126 126),(R (R Z6600 u64 64) u94 94),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z330,(R Z4347 u42 42),Z7763,Z330⟩,⟨Z1245,(R Z5023 u42 42),Z1245,Z1245⟩,⟨Z2201,Z5756,Z2201,Z2201⟩,⟨(R u62 Z2947 62),(R Z6851 u94 94),(R u62 Z2947 62),(R u62 Z2947 62)⟩⟩,⟨⟨Z589,Z4602,Z589,Z589⟩,⟨Z1432,Z5280,Z1432,Z1432⟩,⟨(R u109 Z2327 109),(R Z6134 u94 94),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3439,(R (R (R Z7323 u16 16) u80 80) u94 94),Z3439,Z3439⟩⟩,⟨⟨Z962,(R Z4794 u8 8),Z962,Z962⟩,⟨(R (R Z1623 u87 87) u127 127),(R Z5422 u87 87),(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u113 Z2554 113),Z6380,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3691,Z7401,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4062,(R Z7617 u64 64),(R u65 Z127 65)⟩,⟨(R u70 Z1131 70),(R Z4944 u102 102),(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨(R Z1966 u6 6),(R (R Z5572 u42 42) u87 87),(R Z1966 u6 6),(R Z1966 u6 6)⟩,⟨(R (R Z2838 u87 87) u127 127),Z6682,(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨Z386,(R Z4402 u87 87),(R (R Z7793 u64 64) u94 94),Z386⟩,⟨(R u90 Z1284 90),Z5196,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u107 Z2228 107),(R Z5789 u102 102),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3067,(R (R Z7061 u16 16) u80 80),Z3067,Z3067⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4673 u42 42),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1467,Z5317,Z1467,Z1467⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),Z6220,(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,⟨Z3505,(R (R Z7340 u16 16) u80 80),Z3505,Z3505⟩⟩,⟨⟨Z996,(R (R (R Z4818 u8 8) u87 87) u102 102),Z996,Z996⟩,⟨(R Z1673 u94 94),(R Z5456 u102 102),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨Z2628,Z6440,Z2628,Z2628⟩,⟨Z3774,Z7429,Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z185,Z4206,(R Z7654 u94 94),Z185⟩,⟨Z1159,(R Z4967 u87 87),Z1159,Z1159⟩,⟨Z2048,(R Z5682 u102 102),Z2048,Z2048⟩,⟨(R Z2865 u64 64),(R (R Z6773 u16 16) u80 80),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z489,(R Z4504 u124 124),(R Z7841 u64 64),Z489⟩,⟨(R (R u90 Z1356 90) u94 94),Z5217,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨(R u43 Z2249 43),(R Z5839 u42 42),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R Z7180 u16 16) u80 80),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64),(R (R u63 (R (R Z3234 u47 47) u61 61) 63) u64 64)⟩⟩,⟨⟨Z767,(R (R Z4737 u8 8) u87 87),Z767,Z767⟩,⟨(R u62 Z1523 62),Z5352,(R u62 Z1523 62),(R u62 Z1523 62)⟩,⟨(R u113 Z2506 113),(R (R Z6269 u16 16) u80 80),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3575,(R (R (R Z7362 u16 16) u80 80) u94 94),Z3575,Z3575⟩⟩,⟨⟨Z1019,(R Z4854 u8 8),Z1019,Z1019⟩,⟨(R Z1780 u102 102),Z5477,(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2667,Z6486,Z2667,Z2667⟩,⟨Z3858,Z7465,Z3858,Z3858⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28796 ok28796)
