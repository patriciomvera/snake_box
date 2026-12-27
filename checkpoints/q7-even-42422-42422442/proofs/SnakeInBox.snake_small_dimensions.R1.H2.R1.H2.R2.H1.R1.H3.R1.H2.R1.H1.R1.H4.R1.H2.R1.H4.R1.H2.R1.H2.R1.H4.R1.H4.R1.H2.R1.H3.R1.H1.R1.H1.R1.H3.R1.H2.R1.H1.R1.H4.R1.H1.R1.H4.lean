import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s34358 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408207) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906349197) (lf 7379562407478526738462) (lf 15906349197) (lf 15906349197)) (node (lf 130306155323533) (lf 104464342736958) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 8781695110963702595632) (lf 1941613) (lf 1941613))) (node (node (lf 5167489035) (lf 3441021) (lf 5167489035) (lf 5167489035)) (node (lf 11363716797751741530132) (lf 9371846801737359360040) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 102762089264516544363790356) (lf 1071944681774759950) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 132507057856689)) (node (node (lf 10671546515) (lf 918841538581725238) (lf 10671546515) (lf 10671546515)) (node (lf 139101174472885) (lf 864791189650931766) (lf 139101174472885) (lf 139101174472885)) (node (lf 6510321741) (lf 104463537258516) (lf 6510321741) (lf 6510321741)) (lf 13872496542763149099064)) (node (node (lf 3691323431) (lf 1135020368882270286) (lf 3691323431) (lf 3691323431)) (node (lf 1026932878649893058) (lf 9298276011418640646208) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 16443613413) (lf 936838887815708708) (lf 16443613413) (lf 16443613413)) (lf 3408153))) (node (node (node (lf 1409359877) (lf 3539287) (lf 1409359877) (lf 1409359877)) (node (lf 7449485327) (lf 8265060166213724373022) (lf 7449485327) (lf 7449485327)) (node (lf 131405666967755) (lf 6124949611188743929864) (lf 131405666967755) (lf 131405666967755)) (node (lf 16980517101) (lf 134153036005432) (lf 16980517101) (lf 16980517101))) (node (node (lf 927828394254614662) (lf 878300893987373086) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1098981675319459988) (lf 819754093865517108) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1777875) (lf 8781695092272004923406) (lf 1777875) (lf 1777875)) (lf 68727597867109)) (node (node (lf 10671579275) (lf 918839888039215168) (lf 10671579275) (lf 10671579275)) (node (lf 4228309023) (lf 8855364996966898057270) (lf 4228309023) (lf 4228309023)) (node (lf 778271) (lf 11409817642) (lf 778271) (lf 778271)) (lf 17114816755)) (node (node (lf 31339370061863) (lf 138546787287107) (lf 31339370061863) (lf 31339370061863)) (node (lf 57729259986953) (lf 9372062992111659581512) (lf 57729259986953) (lf 57729259986953)) (node (lf 15503777959) (lf 103365233541158) (lf 15503777959) (lf 15503777959)) (lf 3195173))) (node (node (node (lf 13221798021) (lf 3195235) (lf 13221798021) (lf 13221798021)) (node (lf 1450153) (lf 9298167906335885885470) (lf 1450153) (lf 1450153)) (node (lf 62127843418185) (lf 846767998537875464) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735783) (lf 15973449838) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027202701) (lf 1134996726899245086) (lf 14027202701) (lf 14027202701)) (node (lf 1107989974220161190) (lf 8265042163909842763828) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 6510288969) (lf 90169885884436) (lf 6510288969) (lf 6510288969)) (lf 1135043461982863588)) (node (node (lf 105014166282383) (lf 1116998268757762112) (lf 105014166282383) (lf 105014166282383)) (node (lf 139650863194270) (lf 7600959383852160712768) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976446263456) (lf 1540256) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 1139544861982818492)) (node (node (lf 97318121824421) (lf 1144046259834699888) (lf 97318121824421) (lf 97318121824421)) (node (lf 128107132035209) (lf 1117005965339295822) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 96768432144426) (lf 136904835915977) (lf 136904835915977)) (lf 3522869))) (node (node (node (lf 11342520453) (lf 3178869) (lf 11342520453) (lf 11342520453)) (node (lf 819754100241744018) (lf 819747496795750440) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 132506252353741) (lf 6124958620587021942796) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129722695761) (lf 134155988795496) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 172051) (lf 864790088998453300) (lf 172051) (lf 172051)) (node (lf 66524816023605) (lf 1116991671688134708) (lf 66524816023605) (lf 66524816023605)) (node (lf 12765696389844770111562) (lf 801722101290909716) (lf 12765696389844770111562) (lf 12765696389844770111562)) (lf 16712130791)) (node (node (lf 417827) (lf 1144024269602144328) (lf 417827) (lf 417827)) (node (lf 106115624304800) (lf 8855365002464456196160) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990851) (lf 747687701855387684) (lf 1990851) (lf 1990851)) (lf 3285391)) (node (node (lf 876587) (lf 7600869293167915466782) (lf 876587) (lf 876587)) (node (lf 13893197963) (lf 1135043453861691476) (lf 13893197963) (lf 13893197963)) (node (lf 9150666052579047833768) (lf 936845484885475376) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473729)))) (node (node (node (node (lf 1335429) (lf 3539279) (lf 1335429) (lf 1335429)) (node (lf 1062952877965000844) (lf 8265006123018195828766) (lf 1062952877965000844) (lf 1062952877965000844)) (node (lf 8117504253868195217548) (lf 90165523972132) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 68727060930637) (lf 11945836594) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13758472331) (lf 3383707) (lf 13758472331) (lf 13758472331)) (node (lf 99517816152213) (lf 1008898681950863400) (lf 99517816152213) (lf 99517816152213)) (node (lf 778329) (lf 846770197963816974) (lf 778329) (lf 778329)) (lf 1085498367919390896)) (node (node (lf 12282159239) (lf 100061195821110) (lf 12282159239) (lf 12282159239)) (node (lf 1564735) (lf 9298023804341949300790) (lf 1564735) (lf 1564735)) (node (lf 8389369941) (lf 8707800032884510294036) (lf 8389369941) (lf 8389369941)) (lf 1121531563521933528)) (node (node (lf 100616656707719) (lf 123151745450051) (lf 100616656707719) (lf 100616656707719)) (node (lf 1026932878448541828) (lf 8265060189303468556360) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16443547813) (lf 1044938478649671716) (lf 16443547813) (lf 16443547813)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3473755) (lf 2483134469) (lf 2483134469)) (node (lf 7449436175) (lf 9371864810638310735902) (lf 7449436175) (lf 7449436175)) (node (lf 8191291231262545068174) (lf 639585917635510280) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167116) (lf 15570108472) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 14026924173) (lf 878307491057238046) (lf 14026924173) (lf 14026924173)) (node (lf 65424767508531) (lf 9297978767246163886132) (lf 65424767508531) (lf 65424767508531)) (node (lf 1728711) (lf 801728704534691860) (lf 1728711) (lf 1728711)) (lf 68727329300565)) (node (node (lf 19059671060) (lf 105558753935395) (lf 19059671060) (lf 19059671060)) (node (lf 8523341855) (lf 1135007169977679926) (lf 8523341855) (lf 8523341855)) (node (lf 1826975) (lf 1071953479075741744) (lf 1826975) (lf 1826975)) (lf 14020088513050675347548)) (node (node (lf 57728185999399) (lf 139651063988308) (lf 57728185999399) (lf 57728185999399)) (node (lf 57729796874249) (lf 1008918473160163404) (lf 57729796874249) (lf 57729796874249)) (node (lf 62129454243913) (lf 11140530214) (lf 62129454243913) (lf 62129454243913)) (lf 3162407))) (node (node (node (lf 11208302727) (lf 3309929) (lf 11208302727) (lf 11208302727)) (node (lf 1974449) (lf 9372026940224896368670) (lf 1974449) (lf 1974449)) (node (lf 123709085573325) (lf 846773496096096264) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773452495) (lf 134153170223166) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027202721) (lf 864783498371137576) (lf 14027202721) (lf 14027202721)) (node (lf 9076653868811560468630) (lf 7600977391653600460852) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729161) (lf 7231871355800711905300) (lf 729161) (lf 729161)) (lf 1135041812513980596)) (node (node (lf 8191210140627843104918) (lf 1144019869408149568) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 35738356228145) (lf 9150485886046581620800) (lf 35738356228145) (lf 35738356228145)) (node (lf 1892581) (lf 936856485370658884) (lf 1892581) (lf 1892581)) (lf 14093884496544365527102)) (node (node (lf 128104984289447) (lf 6641584558137745408030) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560262138234951729288) (lf 9298167932724164952142) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132506789388489) (lf 855787294702420010) (lf 132506789388489) (lf 132506789388489)) (lf 3506487))) (node (node (node (lf 900812293645844612) (lf 3375481) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1089971177395601554) (lf 9297978760649094119464) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 15101206729) (lf 8781397853597086302220) (lf 15101206729) (lf 15101206729)) (lf 13577312605488510992464)) (node (node (lf 5704687637) (lf 107214463991860) (lf 5704687637) (lf 5704687637)) (node (lf 66524816023593) (lf 9150593965840568942644) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056413) (lf 97866467393556) (lf 2056413) (lf 2056413)) (lf 17114783975)) (node (node (lf 1466531) (lf 112155823800387) (lf 1466531) (lf 1466531)) (node (lf 565315) (lf 1008911876090396736) (lf 565315) (lf 565315)) (node (lf 7315726437) (lf 91270471270436) (lf 7315726437) (lf 7315726437)) (lf 3514795)) (node (node (lf 11879669901) (lf 9150395795362336374814) (lf 11879669901) (lf 11879669901)) (node (lf 44535388921869) (lf 9298240000213807661152) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742795) (lf 11811618864) (lf 7315742795) (lf 7315742795)) (lf 3195205)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (node (lf 4228259883) (lf 9371810767442782191646) (lf 4228259883) (lf 4228259883)) (node (lf 8707854109071898083468) (lf 130856045215854) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507057873101) (lf 104465550524466) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1171471) (lf 3506559) (lf 1171471) (lf 1171471)) (node (lf 134702859460773) (lf 8855446054063609479208) (lf 134702859460773) (lf 134702859460773)) (node (lf 680007) (lf 846774596010393614) (lf 680007) (lf 680007)) (lf 16577896691)) (node (node (lf 3825377289) (lf 1008906378532118582) (lf 3825377289) (lf 3825377289)) (node (lf 8523358271) (lf 8855337975369133785142) (lf 8523358271) (lf 8523358271)) (node (lf 1024093) (lf 130851816718356) (lf 1024093) (lf 1024093)) (lf 8523849851)) (node (node (lf 1035920284480454790) (lf 131948912214083) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 15503794375) (lf 1080973869248577608) (lf 15503794375) (lf 15503794375)) (node (lf 16040927463) (lf 127554355527716) (lf 16040927463) (lf 16040927463)) (lf 3522845))) (node (node (node (lf 10000343173) (lf 3375457) (lf 10000343173) (lf 10000343173)) (node (lf 11142328850567661961230) (lf 9371873817837565493278) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 1712209) (lf 10738532360) (lf 1712209) (lf 1712209)) (node (lf 8523751535) (lf 936856487249707076) (lf 8523751535) (lf 8523751535))) (node (node (lf 11879587983) (lf 86867056025630) (lf 11879587983) (lf 11879587983)) (node (lf 93696104730989123407855638) (lf 7600923348458071916596) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1630359) (lf 1062937482922655764) (lf 1630359) (lf 1630359)) (lf 112434676543674628493180980)) (node (node (lf 1302559) (lf 1008911876090232867) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 9298167919530025418806) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457348696) (lf 11946688562) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 14020088513050675347548)) (node (node (lf 57727649128485) (lf 1135030259721961507) (lf 57727649128485) (lf 57727649128485)) (node (lf 99135754527527676485861384) (lf 1144026463994544204) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129453998121) (lf 104464745218086) (lf 62129453998121) (lf 62129453998121)) (lf 3244337))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 16174817457) (lf 6715425583125804515368) (lf 16174817457) (lf 16174817457)) (node (lf 132505178595529) (lf 9127264264) (lf 132505178595529) (lf 132505178595529)) (node (lf 1144046262788374734) (lf 127556503011396) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 936845490254889096) (lf 1008898686447255592) (lf 936845490254889096) (lf 936845490254889096)) (node (lf 66524279136309) (lf 9150503893848021368884) (lf 66524279136309) (lf 66524279136309)) (node (lf 16711885001) (lf 6567806583544469602324) (lf 16711885001) (lf 16711885001)) (lf 8121147495)) (node (node (lf 12953329823) (lf 109962102210632) (lf 12953329823) (lf 12953329823)) (node (lf 175926223028272) (lf 918839882737614912) (lf 175926223028272) (lf 175926223028272)) (node (lf 1876131) (lf 1071971071261786192) (lf 1876131) (lf 1876131)) (lf 140204578824383)) (node (node (lf 128104447385737) (lf 756691604454309918) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 9372081009808703979598) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803273) (lf 114360618450986) (lf 136905372803273) (lf 136905372803273)) (lf 3359035))) (node (node (node (lf 5033271307) (lf 3473785) (lf 5033271307) (lf 5033271307)) (node (lf 64325255864371) (lf 7600923341861002149928) (lf 64325255864371) (lf 64325255864371)) (node (lf 696403) (lf 12617613324) (lf 696403) (lf 696403)) (lf 13577312605488242360368)) (node (node (lf 12080816274) (lf 1116999922052169780) (lf 12080816274) (lf 12080816274)) (node (lf 4228276267) (lf 9298239976024551850036) (lf 4228276267) (lf 4228276267)) (node (lf 2056403) (lf 1044916484390191124) (lf 2056403) (lf 2056403)) (lf 66528440393833)) (node (node (lf 11342749829) (lf 1080976073842098252) (lf 11342749829) (lf 11342749829)) (node (lf 1663171) (lf 1144019866924777536) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 8560081973902582349860) (lf 7315693637) (lf 7315693637)) (lf 3227913)) (node (node (lf 15906201765) (lf 7527091324072197799966) (lf 15906201765) (lf 15906201765)) (node (lf 59928820162629) (lf 9372081019704308629600) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040960235) (lf 1044938479454978096) (lf 16040960235) (lf 16040960235)) (lf 3408201)))) (node (node (node (node (lf 1335443) (lf 3408215) (lf 1335443) (lf 1335443)) (node (lf 3288653839) (lf 9150485867354883948574) (lf 3288653839) (lf 3288653839)) (node (lf 100948774286038799349235726) (lf 14966833214) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091621) (lf 114361826410552) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706443) (lf 136352529055779) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675319574692) (lf 9298275998224501112872) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 974919) (lf 1071960074937548814) (lf 974919) (lf 974919)) (lf 9224480056519836713138)) (node (node (lf 10330573028832359645192) (lf 1135014320695902262) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 4362592287) (lf 8855355989767643299894) (lf 4362592287) (lf 4362592287)) (node (lf 138553499295948) (lf 11141382182) (lf 138553499295948) (lf 138553499295948)) (lf 1007723)) (node (node (lf 26940786663461) (lf 136347495596099) (lf 26940786663461) (lf 26940786663461)) (node (lf 8486430125394151096454) (lf 8855446071655795523656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 7674638259462424887334) (lf 16577847527) (lf 16577847527)) (lf 3473695))) (node (node (node (lf 11074117765) (lf 3490145) (lf 11074117765) (lf 11074117765)) (node (lf 7583834161) (lf 1134993975838146590) (lf 7583834161) (lf 7583834161)) (node (lf 53331750412361) (lf 8560027915313891016712) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927759) (lf 1071971073140834384) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879424137) (lf 1008895937332641822) (lf 11879424137) (lf 11879424137)) (node (lf 105015642841239) (lf 9150449850652492824628) (lf 105015642841239) (lf 105015642841239)) (node (lf 6510288981) (lf 738671706507608084) (lf 6510288981) (lf 6510288981)) (lf 139104933028069)) (node (node (lf 10551960982613777367054) (lf 1080969474624847936) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 140200551833759) (lf 9372026953419035902006) (lf 140200551833759) (lf 140200551833759)) (node (lf 1013431976714764496) (lf 127554087092280) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548161054703804)) (node (node (lf 31339370061833) (lf 1144037461594194016) (lf 31339370061833) (lf 31339370061833)) (node (lf 128107132035269) (lf 9372062994310682837068) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 127554489745446) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3277107))) (node (node (node (lf 2751537159) (lf 3441009) (lf 2751537159) (lf 2751537159)) (node (lf 7717969971) (lf 9150395800859894513704) (lf 7717969971) (lf 7717969971)) (node (lf 16174948559) (lf 12617580552) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 9003074071839315427408) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12013707411) (lf 1144006675268616232) (lf 12013707411) (lf 12013707411)) (node (lf 3825655849) (lf 9298086853637220974644) (lf 3825655849) (lf 3825655849)) (node (lf 1007709) (lf 846773496901402644) (lf 1007709) (lf 1007709)) (lf 8523800631)) (node (node (lf 123158188531870) (lf 1008916280780783688) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691421857) (lf 9298077853035035983936) (lf 106115691421857) (lf 106115691421857)) (node (lf 1892515) (lf 15839002732) (lf 1892515) (lf 1892515)) (lf 1148555359906676926)) (node (node (lf 1044931881915957384) (lf 9371702681051725103134) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 13893214411) (lf 1144037459110920276) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 846774598292095024) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3350935))) (node (node (node (lf 11476885643) (lf 3219847) (lf 11476885643) (lf 11476885643)) (node (lf 31339638464533) (lf 9150449844055423057960) (lf 31339638464533) (lf 31339638464533)) (node (lf 1990867) (lf 6493920524759159963662) (lf 1990867) (lf 1990867)) (lf 132507192074449)) (node (node (lf 1237015) (lf 1144021519816441908) (lf 1237015) (lf 1237015)) (node (lf 172631513350186) (lf 9372080995515052818484) (lf 172631513350186) (lf 172631513350186)) (node (lf 2056347) (lf 1071960075340202004) (lf 2056347) (lf 2056347)) (lf 13872496543863466164280)) (node (node (lf 12148056197) (lf 113260637093966) (lf 12148056197) (lf 12148056197)) (node (lf 97926681115943859833552900) (lf 9371954901322555981888) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15906709733) (lf 9002812838871671652388) (lf 15906709733) (lf 15906709733)) (lf 3244301)) (node (node (lf 15906250917) (lf 8855256897381701435422) (lf 15906250917) (lf 15906250917)) (node (lf 100344827939109294114947140) (lf 9372081032898448162936) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 104465416306736) (lf 16040943819) (lf 16040943819)) (lf 3375437))))) (node (node (node (node (node (lf 1106053) (lf 3440975) (lf 1106053) (lf 1106053)) (node (lf 846773498378748044) (lf 7527136360068471586846) (lf 846773498378748044) (lf 846773498378748044)) (node (lf 130306960629957) (lf 114359947386960) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930667) (lf 103366038847538) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5167489029) (lf 3506557) (lf 5167489029) (lf 5167489029)) (node (lf 103915996995749) (lf 918826688598081576) (lf 103915996995749) (lf 103915996995749)) (node (lf 102762974726248130400632852) (lf 6494001589552452780046) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 1085498367919587536)) (node (node (lf 12282159251) (lf 927848737836482614) (lf 12282159251) (lf 12282159251)) (node (lf 16980123837) (lf 8265006136212335362102) (lf 16980123837) (lf 16980123837)) (node (lf 8389402717) (lf 7674728321559367811092) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933528)) (node (node (lf 3691307015) (lf 1144027568137027662) (lf 3691307015) (lf 3691307015)) (node (lf 918844288368394372) (lf 9372062987713613070400) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15906676933) (lf 1044925280483213348) (lf 15906676933) (lf 15906676933)) (lf 3424537))) (node (node (node (lf 2483101701) (lf 3359067) (lf 2483101701) (lf 2483101701)) (node (lf 4228210727) (lf 8855355976573503766558) (lf 4228210727) (lf 4228210727)) (node (lf 131405666967695) (lf 6493884492663606050824) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177933) (lf 1540152) (lf 16175177933) (lf 16175177933))) (node (node (lf 9597722761) (lf 819744752982736926) (lf 9597722761) (lf 9597722761)) (node (lf 1499191) (lf 8264961099116549947444) (lf 1499191) (lf 1499191)) (node (lf 1777863) (lf 127552879132686) (lf 1777863) (lf 1777863)) (lf 68727597867093)) (node (node (lf 86871821664394) (lf 918841539252813888) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341879) (lf 1008906378532257846) (lf 8523341879) (lf 8523341879)) (node (lf 1843423) (lf 103365905481776) (lf 1843423) (lf 1843423)) (lf 17114816747)) (node (node (lf 26940786663433) (lf 138551552344148) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729796874309) (lf 9372081006510169096264) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266164902) (lf 855775192826708006) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 16174686377) (lf 9371954882630858309662) (lf 16174686377) (lf 16174686377)) (node (lf 62128917192781) (lf 8560036922513145774088) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192058063) (lf 16376103028) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 11879587977) (lf 1135014319085289502) (lf 11879587977) (lf 11879587977)) (node (lf 1107989974220161174) (lf 8855337974269622157364) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8120967257) (lf 6494001592850987663380) (lf 8120967257) (lf 8120967257)) (lf 9298276040563618513076)) (node (node (lf 105014032031887) (lf 1116999922857476160) (lf 105014032031887) (lf 105014032031887)) (node (lf 1144019871287656606) (lf 900825484228100160) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 843877) (lf 936853186835775550) (lf 843877) (lf 843877)) (lf 2089087)) (node (node (lf 92919941079177) (lf 1135043458626453624) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443769540) (lf 1135020364117213262) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136904835915945) (lf 846774597889441834) (lf 136904835915945) (lf 136904835915945)) (lf 3359031))) (node (node (node (lf 13490004101) (lf 3309941) (lf 13490004101) (lf 13490004101)) (node (lf 1089971177462849698) (lf 8264961092519480180776) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 15101206733) (lf 8781289767206029213708) (lf 15101206733) (lf 15101206733)) (node (lf 62129722695729) (lf 134156257230956) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 172037) (lf 878307492533633076) (lf 172037) (lf 172037)) (node (lf 3825639465) (lf 1135006070466052148) (lf 3825639465) (lf 3825639465)) (node (lf 1827037) (lf 846774596413046804) (lf 1827037) (lf 1827037)) (lf 16712130743)) (node (node (lf 1351843) (lf 927853686511222860) (lf 1351843) (lf 1351843)) (node (lf 106115624206496) (lf 9150512907644345892928) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990819) (lf 846768000416923684) (lf 1990819) (lf 1990819)) (lf 3293443)) (node (node (lf 128654337392778) (lf 810734799982854174) (lf 128654337392778) (lf 128654337392778)) (node (lf 8634004080183119200394) (lf 1144050653250650196) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 9150666052578913616040) (lf 1044931877552980016) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3506497)))) (node (node (node (node (lf 1597573) (lf 3375445) (lf 1597573) (lf 1597573)) (node (lf 1062952877562298508) (lf 8855301933377975222302) (lf 1062952877562298508) (lf 1062952877562298508)) (node (lf 8707800064226900869260) (lf 103365904850992) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 13429734148749317144652) (lf 1071960077353467954) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1155205) (lf 3408255) (lf 1155205) (lf 1155205)) (node (lf 134702322573477) (lf 1116985074618368040) (lf 134702322573477) (lf 134702322573477)) (node (lf 729159) (lf 792711603501269006) (lf 729159) (lf 729159)) (lf 1085498367650955440)) (node (node (lf 819742003734659206) (lf 107214598209590) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 4362592311) (lf 9371810780636921724982) (lf 4362592311) (lf 4362592311)) (node (lf 761941) (lf 8781587009179482718228) (lf 761941) (lf 761941)) (lf 136905708339416)) (node (node (lf 127005875314855) (lf 123158389325908) (lf 127005875314855) (lf 127005875314855)) (node (lf 1630279) (lf 9371864833728054919240) (lf 1630279) (lf 1630279)) (node (lf 15369543845) (lf 1098981674178215972) (lf 15369543845) (lf 15369543845)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3490139) (lf 4630618117) (lf 4630618117)) (node (lf 4228177935) (lf 927828390294700062) (lf 4228177935) (lf 4228177935)) (node (lf 8781650092566125297806) (lf 6124985639985762959368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1957999) (lf 16375513144) (lf 1957999) (lf 1957999))) (node (node (lf 10805698697) (lf 900827138461597726) (lf 10805698697) (lf 10805698697)) (node (lf 65425170178103) (lf 9371765743541136310324) (lf 65425170178103) (lf 65425170178103)) (node (lf 1728663) (lf 87970862792724) (lf 1728663) (lf 1728663)) (lf 68727329169461)) (node (node (lf 19059671052) (lf 105564055699520) (lf 19059671052) (lf 19059671052)) (node (lf 4228309023) (lf 1144014369366638646) (lf 4228309023) (lf 4228309023)) (node (lf 1843297) (lf 11812470832) (lf 1843297) (lf 1843297)) (lf 1711436586065756268)) (node (node (lf 57727112241161) (lf 1080987068958376032) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877828) (lf 1080976068271833164) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642341) (lf 882808892198256678) (lf 66528037642341) (lf 66528037642341)) (lf 3359023))) (node (node (node (lf 13355786375) (lf 3342697) (lf 13355786375) (lf 13355786375)) (node (lf 12953460905) (lf 9298275992726942973982) (lf 12953460905) (lf 12953460905)) (node (lf 132505178595533) (lf 8560081958509419560968) (lf 132505178595533) (lf 132505178595533)) (node (lf 9372026984762366017742) (lf 8560226106682844512324) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 792721504878035080) (lf 878307491728326696) (lf 792721504878035080) (lf 792721504878035080)) (node (lf 35737953558581) (lf 918833285667848244) (lf 35737953558581) (lf 35737953558581)) (node (lf 991321) (lf 8707610881700160389140) (lf 991321) (lf 991321)) (lf 1135043461982748852)) (node (node (lf 8191210140627843104910) (lf 1144021520621748288) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1441187619047669808) (lf 9298059838636526469184) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 1071964474192019524) (lf 1925349) (lf 1925349)) (lf 14093884494345342271550)) (node (node (lf 128104447402121) (lf 6715371534432717832222) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262142083443769480) (lf 9371954909019137376334) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789388457) (lf 1071960076816597034) (lf 132506789388457) (lf 132506789388457)) (lf 3522871))) (node (node (node (lf 1138699) (lf 3408249) (lf 1138699) (lf 1138699)) (node (lf 1482805) (lf 9371765736944066543656) (lf 1482805) (lf 1482805)) (node (lf 16174948553) (lf 792710503989641228) (lf 16174948553) (lf 16174948553)) (lf 13577312605488510992432)) (node (node (lf 5704687637) (lf 1008905283517022260) (lf 5704687637) (lf 5704687637)) (node (lf 8120705081) (lf 9298167918430513791028) (lf 8120705081) (lf 8120705081)) (node (lf 1810587) (lf 103364025581588) (lf 1810587) (lf 1810587)) (lf 17114783927)) (node (node (lf 10773348927599102173218) (lf 112163272949836) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 614467) (lf 1080969471202066496) (lf 614467) (lf 614467)) (node (lf 7047258181) (lf 792723698129174564) (lf 7047258181) (lf 7047258181)) (lf 3547567)) (node (node (lf 15906250923) (lf 9297969747952281223198) (lf 15906250923) (lf 15906250923)) (node (lf 59928551710789) (lf 9372026976508780085344) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 855787295105073200) (lf 7315742763) (lf 7315742763)) (lf 3227973)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (node (lf 3288686607) (lf 900806792530427934) (lf 3288686607) (lf 3288686607)) (node (lf 1695823) (lf 1540179) (lf 1695823) (lf 1695823)) (node (lf 16175177963) (lf 134152364916786) (lf 16175177963) (lf 16175177963))) (node (node (lf 5301723147) (lf 3539327) (lf 5301723147) (lf 5301723147)) (node (lf 134702859460757) (lf 9150593959243499175976) (lf 134702859460757) (lf 134702859460757)) (node (lf 974931) (lf 103363622928398) (lf 974931) (lf 974931)) (lf 16443662515)) (node (node (lf 1261038683465875464) (lf 1008913531129298998) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 4362592311) (lf 9298059833138968330294) (lf 4362592311) (lf 4362592311)) (node (lf 15101305037) (lf 134150351650836) (lf 15101305037) (lf 15101305037)) (lf 8389615723)) (node (node (lf 8486322021408760414342) (lf 131954482479188) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490512007) (lf 1117002666804412488) (lf 13490512007) (lf 13490512007)) (node (lf 16577798375) (lf 130852890460196) (lf 16577798375) (lf 16577798375)) (lf 3359007))) (node (node (node (lf 11074084997) (lf 3408225) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 1008893184392724510) (lf 1450033) (lf 1450033)) (node (lf 44535523156041) (lf 6125057697579801018376) (lf 44535523156041) (lf 44535523156041)) (node (lf 7584211023) (lf 1044942878306795588) (lf 7584211023) (lf 7584211023))) (node (node (lf 14027071631) (lf 89620801552414) (lf 14027071631) (lf 14027071631)) (node (lf 93696104703966975552176150) (lf 864790090139303988) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 2023575) (lf 1071944682177413140) (lf 2023575) (lf 2023575)) (lf 139104933028083)) (node (node (lf 1288081172555022350) (lf 1008911880586788928) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 106115691372703) (lf 9371954895824997842998) (lf 106115691372703) (lf 106115691372703)) (node (lf 1585320401457315920) (lf 12617777208) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1711436585663037532)) (node (node (lf 31338833158153) (lf 1135030262339436640) (lf 31338833158153) (lf 31338833158153)) (node (lf 128106595147973) (lf 9298167931624653324364) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 8781587019075087368230) (lf 66527500509225) (lf 66527500509225)) (lf 3309873))) (node (node (node (lf 13356032135) (lf 3309933) (lf 13356032135) (lf 13356032135)) (node (lf 1466419) (lf 7084360464600666636328) (lf 1466419) (lf 1466419)) (node (lf 14027448521) (lf 882808890184990728) (lf 14027448521) (lf 14027448521)) (node (lf 1144046262788341966) (lf 129755526299716) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 936845490254872712) (lf 1008913530189774888) (lf 936845490254872712) (lf 936845490254872712)) (node (lf 35737953558569) (lf 9298077846437966217268) (lf 35737953558569) (lf 35737953558569)) (node (lf 136354476007624) (lf 93468420816916) (lf 136354476007624) (lf 136354476007624)) (lf 8121147447)) (node (node (lf 15100813471) (lf 109956800512067) (lf 15100813471) (lf 15100813471)) (node (lf 1441187619047669808) (lf 8265060184905422045248) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925351) (lf 13959954512) (lf 1925351) (lf 1925351)) (lf 140204310388927)) (node (node (lf 792726454291169416) (lf 8264898036627138740254) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7181295691) (lf 1080987063388209236) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803241) (lf 8781695107665167712298) (lf 136905372803241) (lf 136905372803241)) (lf 3391803))) (node (node (node (lf 9597722763) (lf 3506553) (lf 9597722763) (lf 9597722763)) (node (lf 29140480991253) (lf 864783493069537320) (lf 29140480991253) (lf 29140480991253)) (node (lf 680003) (lf 107761535320076) (lf 680003) (lf 680003)) (lf 13577312604388730732592)) (node (node (lf 98966046916740) (lf 1135006073083625524) (lf 98966046916740) (lf 98966046916740)) (node (lf 8254906419) (lf 9372026952319524274228) (lf 8254906419) (lf 8254906419)) (node (lf 1728667) (lf 1071938082557067284) (lf 1728667) (lf 1728667)) (lf 66528440393785)) (node (node (lf 15369314469) (lf 1117004870861127756) (lf 15369314469) (lf 15369314469)) (node (lf 1613893) (lf 8855446067257749012544) (lf 1613893) (lf 1613893)) (node (lf 7315693605) (lf 96768029491236) (lf 7315693605) (lf 7315693605)) (lf 3293449)) (node (node (lf 15906349227) (lf 7600878300367170224158) (lf 15906349227) (lf 15906349227)) (node (lf 44535388872717) (lf 9298276037806919712880) (lf 44535388872717) (lf 44535388872717)) (node (lf 16846266603) (lf 1071960077219250224) (lf 16846266603) (lf 16846266603)) (lf 3424585)))) (node (node (node (node (lf 1597587) (lf 3424599) (lf 1597587) (lf 1597587)) (node (lf 7449485351) (lf 9298059819944828796958) (lf 7449485351) (lf 7449485351)) (node (lf 100949364644900102929465358) (lf 13154017348) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057823949) (lf 127555966140472) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480967) (lf 756691601501478942) (lf 10671480967) (lf 10671480967)) (node (lf 1098981675319574676) (lf 9372062974519473537064) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 581655) (lf 12617629710) (lf 581655) (lf 581655)) (lf 2007157)) (node (node (lf 1261056277933637640) (lf 1144021519950659638) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 8523358271) (lf 9150503894947532996662) (lf 8523358271) (lf 8523358271)) (node (lf 794719) (lf 93469226237994) (lf 794719) (lf 794719)) (lf 17114833147)) (node (node (lf 31338833174565) (lf 136352529055828) (lf 31338833174565) (lf 31338833174565)) (node (lf 1646665) (lf 9150593976835685220424) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 8560081975002093977638) (lf 16040911047) (lf 16040911047)) (lf 3490079))) (node (node (node (lf 13221601413) (lf 3514795) (lf 13221601413) (lf 13221601413)) (node (lf 62126769446953) (lf 1144001175227105310) (lf 62126769446953) (lf 62126769446953)) (node (lf 62127843434569) (lf 90169080578056) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523735119) (lf 13960183888) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026907785) (lf 1008913529518686238) (lf 14026907785) (lf 14026907785)) (node (lf 135802505322675) (lf 9298023803242437673012) (lf 135802505322675) (lf 135802505322675)) (node (lf 5973385289) (lf 846766899831537684) (lf 5973385289) (lf 5973385289)) (lf 139104933028021)) (node (node (lf 88521357615255) (lf 1080971125838446656) (lf 88521357615255) (lf 88521357615255)) (node (lf 105565935550622) (lf 9298276005921082507318) (lf 105565935550622) (lf 105565935550622)) (node (lf 8302034753247350751392) (lf 130852622024760) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548161054572732)) (node (node (lf 57728186064937) (lf 1144037463741677664) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906181) (lf 9372081008709192351820) (lf 128107668906181) (lf 128107668906181)) (node (lf 108807751488355205353373736) (lf 8781713119864653971494) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309875))) (node (node (node (lf 4899282953) (lf 3457393) (lf 4899282953) (lf 4899282953)) (node (lf 92487031301390908245950482) (lf 9297969753449839362088) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 123709085556937) (lf 104462731952136) (lf 123709085556937) (lf 123709085556937)) (node (lf 62129856946225) (lf 129756331606096) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12013756563) (lf 819754099167117364) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136297) (lf 9371873829932193398836) (lf 66524279136297) (lf 66524279136297)) (node (lf 680011) (lf 8707655917696434176020) (lf 680011) (lf 680011)) (lf 7986798647)) (node (node (lf 303139) (lf 1080973874818842696) (lf 303139) (lf 303139)) (node (lf 106115691323553) (lf 9371864829330008408128) (lf 106115691323553) (lf 106115691323553)) (node (lf 1990891) (lf 15973220462) (lf 1990891) (lf 1990891)) (lf 1148553160883421374)) (node (node (lf 1044931881915941000) (lf 6715425577628246376478) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 15772262603) (lf 1117024657037197396) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063144) (lf 97868346441776) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3375425))) (node (node (node (lf 13624500363) (lf 3375485) (lf 13624500363) (lf 13624500363)) (node (lf 64325255864357) (lf 9298023796645367906344) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728659) (lf 666610813934665742) (lf 1728659) (lf 1728659)) (lf 132507192074417)) (node (node (lf 253975) (lf 864791194952532022) (lf 253975) (lf 253975)) (node (lf 172631513251882) (lf 7379562420672666271798) (lf 172631513251882) (lf 172631513251882)) (node (lf 9224371956932425629850) (lf 1098981673104474132) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496543863466033208)) (node (node (lf 15369412773) (lf 113262784577614) (lf 15369412773) (lf 15369412773)) (node (lf 125907840344261) (lf 9150666030031676768320) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443580645) (lf 97867541135396) (lf 16443580645) (lf 16443580645)) (lf 3293453)) (node (node (lf 12684927117) (lf 9150404802561591132190) (lf 12684927117) (lf 12684927117)) (node (lf 100344237589254090412032012) (lf 78070896066574) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 8707800048277673082928) (lf 16040943787) (lf 16040943787)) (lf 3391821))))) (node (node (node (node (node (lf 1138821) (lf 3457359) (lf 1138821) (lf 1138821)) (node (lf 1062952877965000868) (lf 7600923336363444011038) (lf 1062952877965000868) (lf 1062952877965000868)) (node (lf 130305886822541) (lf 130852622024787) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792478797) (lf 855781789896474674) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1207006482449645572) (lf 3539325) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 103915996995733) (lf 8265060171711282511912) (lf 103915996995733) (lf 103915996995733)) (node (lf 102762974708232082422267924) (lf 747675607227482126) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1085498367919587504)) (node (node (lf 10671546503) (lf 100061195714595) (lf 10671546503) (lf 10671546503)) (node (lf 16980091061) (lf 8855301946572114755638) (lf 16980091061) (lf 16980091061)) (node (lf 794717) (lf 107762072190996) (lf 794717) (lf 794717)) (lf 136905708437736)) (node (node (lf 6912663591) (lf 123151745450019) (lf 6912663591) (lf 6912663591)) (node (lf 8412634141899923931268) (lf 9372081002112122585152) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906676901) (lf 1098968476816965668) (lf 15906676901) (lf 15906676901)) (lf 3490073))) (node (node (node (lf 4630585349) (lf 3391835) (lf 4630585349) (lf 4630585349)) (node (lf 2886000655) (lf 9150503881753393463326) (lf 2886000655) (lf 2886000655)) (node (lf 131405532684431) (lf 6124958618387998687240) (lf 131405532684431) (lf 131405532684431)) (node (lf 16980484325) (lf 12751192120) (lf 16980484325) (lf 16980484325))) (node (node (lf 10805698701) (lf 878301993499017246) (lf 10805698701) (lf 10805698701)) (node (lf 34638441930803) (lf 8855256909476329340980) (lf 34638441930803) (lf 34638441930803)) (node (lf 2023641) (lf 8781713106670514438158) (lf 2023641) (lf 2023641)) (lf 68727597867061)) (node (node (lf 19059081228) (lf 927847087293972544) (lf 19059081228) (lf 19059081228)) (node (lf 516127) (lf 1080963973643927606) (lf 516127) (lf 516127)) (node (lf 1827023) (lf 855780696961564720) (lf 1827023) (lf 1827023)) (lf 1144052860663513322)) (node (node (lf 57727649128487) (lf 139646433132579) (lf 57727649128487) (lf 57727649128487)) (node (lf 44535120437257) (lf 927853679062138956) (lf 44535120437257) (lf 44535120437257)) (node (lf 1908841) (lf 936839987327336486) (lf 1908841) (lf 1908841)) (lf 3309861))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 1581233) (lf 9150666011339979096094) (lf 1581233) (lf 1581233)) (node (lf 62128917192777) (lf 91268592222216) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 8781587032269226901566) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14027071625) (lf 1144021518340046878) (lf 14027071625) (lf 14027071625)) (node (lf 1107986125593821334) (lf 9298059832039456702516) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 794713) (lf 6567788569145960087572) (lf 794713) (lf 794713)) (lf 1135043461982863540)) (node (node (lf 105014031999119) (lf 1135012670153392192) (lf 105014031999119) (lf 105014031999119)) (node (lf 139650796011678) (lf 8265042170506912530496) (lf 139650796011678) (lf 139650796011678)) (node (lf 942183) (lf 1071961175657136190) (lf 942183) (lf 942183)) (lf 14093884496544902529118)) (node (node (lf 128104447402149) (lf 1144050657881211000) (lf 128104447402149) (lf 128104447402149)) (node (lf 7969930299079227113608) (lf 1144027563506171982) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 128108608430249) (lf 103365501976618) (lf 128108608430249) (lf 128108608430249)) (lf 3408183))) (node (node (node (lf 110512261111941) (lf 3342709) (lf 110512261111941) (lf 110512261111941)) (node (lf 8929043885775664726162) (lf 8855256902879259574312) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16174948557) (lf 8707529812508821061644) (lf 16174948557) (lf 16174948557)) (lf 62129722499121)) (node (node (lf 434197) (lf 927848737702264884) (lf 434197) (lf 434197)) (node (lf 8120639541) (lf 1144013269855010868) (lf 8120639541) (lf 8120639541)) (node (lf 1810643) (lf 7010564470111323176980) (lf 1810643) (lf 1810643)) (lf 17114783987)) (node (node (lf 1368227) (lf 112155823800355) (lf 1368227) (lf 1368227)) (node (lf 106115489988768) (lf 9298086860234290741312) (lf 106115489988768) (lf 106115489988768)) (node (lf 8929278100447367282850) (lf 7674593222366639472676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326211)) (node (node (lf 11879669925) (lf 8264952079822667284510) (lf 11879669925) (lf 11879669925)) (node (lf 1679437) (lf 1144052852273938516) (lf 1679437) (lf 1679437)) (node (lf 1925227) (lf 1062946276330897456) (lf 1925227) (lf 1925227)) (lf 3522881)))) (node (node (node (node (lf 1138823) (lf 3391829) (lf 1138823) (lf 1138823)) (node (lf 1062952877964951692) (lf 9150449838557864919070) (lf 1062952877964951692) (lf 1062952877964951692)) (node (lf 8707854109071898132620) (lf 114354779979832) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 13429788193594314408012) (lf 1098981675117740082) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 13758472325) (lf 3441023) (lf 13758472325) (lf 13758472325)) (node (lf 134702322573461) (lf 1134999473396285480) (lf 134702322573461) (lf 134702322573461)) (node (lf 974937) (lf 846773496498749454) (lf 974937) (lf 974937)) (lf 1085497268139327664)) (node (node (lf 1543675913) (lf 1008906378532012067) (lf 1543675913) (lf 1543675913)) (node (lf 532543) (lf 900819986669961270) (lf 532543) (lf 532543)) (node (lf 8389369933) (lf 127553281785876) (lf 8389369933) (lf 8389369933)) (lf 136905574121688)) (node (node (lf 819747502366670982) (lf 131948912214051) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302198343) (lf 927851480038883400) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 12617809956) (lf 7449944167) (lf 7449944167)) (lf 3440925))) (node (node (node (lf 4630814725) (lf 3539291) (lf 4630814725) (lf 4630814725)) (node (lf 7449403407) (lf 8265069173412979130398) (lf 7449403407) (lf 7449403407)) (node (lf 8781650092566125265038) (lf 666607515399782408) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211051) (lf 936853188714823742) (lf 7584211051) (lf 7584211051))) (node (node (lf 11879440521) (lf 918841536971112478) (lf 11879440521) (lf 11879440521)) (node (lf 93694038668630720082395158) (lf 7379562419573154644020) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1827015) (lf 855771900063236116) (lf 1827015) (lf 1827015)) (lf 112434676557187077582389300)) (node (node (lf 156136825323532) (lf 105558753960000) (lf 156136825323532) (lf 156136825323532)) (node (lf 8523341879) (lf 8855446061760190873654) (lf 8523341879) (lf 8523341879)) (node (lf 12986944728738600517712) (lf 97867272749106) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065756252)) (node (node (lf 31339370061861) (lf 1117015863829921888) (lf 31339370061861) (lf 31339370061861)) (node (lf 99135164195684672269221896) (lf 1117004865827668044) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66528037642313) (lf 1044938478783889446) (lf 66528037642313) (lf 66528037642313)) (lf 3178801))) (node (node (node (lf 11208351879) (lf 3391851) (lf 11208351879) (lf 11208351879)) (node (lf 132504104607913) (lf 9372062969021915398174) (lf 132504104607913) (lf 132504104607913)) (node (lf 14027448525) (lf 96766150443016) (lf 14027448525) (lf 14027448525)) (node (lf 1144046262788374758) (lf 8707800059272789360708) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 936845489046913160) (lf 92369916166184) (lf 936845489046913160) (lf 936845489046913160)) (node (lf 31339772813353) (lf 8265060178308352278580) (lf 31339772813353) (lf 31339772813353)) (node (lf 15101272265) (lf 8781397857995132813332) (lf 15101272265) (lf 15101272265)) (lf 2023543)) (node (node (lf 8191210140627843072142) (lf 918844288233209928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1441187619047669808) (lf 9371846814931498893376) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 13154648132) (lf 1990885) (lf 1990885)) (lf 115457101795695841518534718)) (node (node (lf 97318121808009) (lf 7084306415907579953182) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443753096) (lf 9372026966613175435342) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899593) (lf 12617859114) (lf 136904835899593) (lf 136904835899593)) (lf 3211577))) (node (node (node (lf 1006739467) (lf 3424633) (lf 1006739467) (lf 1006739467)) (node (lf 31339638579237) (lf 7379562412976084877352) (lf 31339638579237) (lf 31339638579237)) (node (lf 16175079633) (lf 96766418878476) (lf 16175079633) (lf 16175079633)) (lf 111225344864161882050265136)) (node (node (lf 98966046916740) (lf 1008913530995081268) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120639529) (lf 9371954894725486215220) (lf 8120639529) (lf 8120639529)) (node (lf 2056415) (lf 882786895388934164) (lf 2056415) (lf 2056415)) (lf 16577781943)) (node (node (lf 10773348921001831055364) (lf 1008918477656555596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 1614019) (lf 1116998268757901376) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 7010555471708161441828) (lf 7047258149) (lf 7047258149)) (lf 3178761)) (node (node (lf 12684976293) (lf 7084369466302363254814) (lf 12684976293) (lf 12684976293)) (node (lf 42336231399437) (lf 9298276029010826690656) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 882808892869345328) (lf 7181262891) (lf 7181262891)) (lf 3293509)))) (node (node (node (node (lf 1204363) (lf 3539285) (lf 1204363) (lf 1204363)) (node (lf 7449485355) (lf 8265042151815214858270) (lf 7449485355) (lf 7449485355)) (node (lf 61028197556295) (lf 1728700) (lf 61028197556295) (lf 61028197556295)) (node (lf 16980484331) (lf 104466221613112) (lf 16980484331) (lf 16980484331))) (node (node (lf 5301854223) (lf 107212987195422) (lf 5301854223) (lf 5301854223)) (node (lf 134702322458773) (lf 9298167911833444024360) (lf 134702322458773) (lf 134702322458773)) (node (lf 679959) (lf 9529917454) (lf 679959) (lf 679959)) (lf 16577880243)) (node (node (lf 1261056275651919880) (lf 1116999922186387510) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 35738356211743) (lf 918834385179476022) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980386013) (lf 855775199403425830) (lf 16980386013) (lf 16980386013)) (lf 1024123)) (node (node (lf 1035927981061849222) (lf 136347495596067) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 15503843527) (lf 1135017065582329928) (lf 15503843527) (lf 15503843527)) (node (lf 15638257863) (lf 134151425392676) (lf 15638257863) (lf 15638257863)) (lf 3408159))) (node (node (node (lf 13221568645) (lf 3440993) (lf 13221568645) (lf 13221568645)) (node (lf 4362477609) (lf 1080950779504394270) (lf 4362477609) (lf 4362477609)) (node (lf 53331750412365) (lf 6493992579054663139336) (lf 53331750412365) (lf 53331750412365)) (node (lf 8523735147) (lf 13154877508) (lf 8523735147) (lf 8523735147))) (node (node (lf 14027202703) (lf 86867056287774) (lf 14027202703) (lf 14027202703)) (node (lf 93696104730989123407757334) (lf 8265006135112823734324) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9076798002143725928598) (lf 10738630676) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 136905641320629)) (node (node (lf 1288081174635470870) (lf 1008911876090257472) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 140200686117047) (lf 9150666024534118629430) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709890961569) (lf 104464342564920) (lf 123709890961569) (lf 123709890961569)) (lf 139104664527069)) (node (node (lf 57728185999397) (lf 1135030259721961539) (lf 57728185999397) (lf 57728185999397)) (node (lf 128107132035271) (lf 9371954907919625748556) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 114360350015526) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3326257))) (node (node (node (lf 7305658333200028598407) (lf 3342701) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 3691421747) (lf 810740297540993064) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353743) (lf 936852085713534984) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144045712696983758) (lf 8781695128555888640080) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1543675923) (lf 1116999921246863400) (lf 1543675923) (lf 1543675923)) (node (lf 4362543159) (lf 927840484922605620) (lf 4362543159) (lf 4362543159)) (node (lf 778333) (lf 6567833605142233874452) (lf 778333) (lf 778333)) (lf 8523800691)) (node (node (lf 123708011454623) (lf 109964249694280) (lf 123708011454623) (lf 123708011454623)) (node (lf 175926222979120) (lf 8855355995265201438784) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990887) (lf 1071984265401319528) (lf 1990887) (lf 1990887)) (lf 1148555360443678942)) (node (node (lf 1044931881915957412) (lf 9150341752166807830558) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 7181262859) (lf 1117015860944044116) (lf 7181262859) (lf 7181262859)) (node (lf 132506789159081) (lf 127554758180906) (lf 132506789159081) (lf 132506789159081)) (lf 3506491))) (node (node (node (lf 11476770955) (lf 3539321) (lf 11476770955) (lf 11476770955)) (node (lf 64324987412517) (lf 8265006128515753967656) (lf 64324987412517) (lf 64324987412517)) (node (lf 942163) (lf 114358605185036) (lf 942163) (lf 942163)) (lf 132507192107241)) (node (node (lf 98966046916740) (lf 1135014320561684532) (lf 98966046916740) (lf 98966046916740)) (node (lf 172627486720042) (lf 9298276004821570879540) (lf 172627486720042) (lf 172627486720042)) (node (lf 2056395) (lf 1098959680723943444) (lf 2056395) (lf 2056395)) (lf 66528306077753)) (node (node (lf 99517145063557) (lf 1135019269370642508) (lf 99517145063557) (lf 99517145063557)) (node (lf 46734412161093) (lf 9150593972437638709312) (lf 46734412161093) (lf 46734412161093)) (node (lf 7852564549) (lf 801730897383931940) (lf 7852564549) (lf 7852564549)) (lf 3326217)) (node (node (lf 15906201741) (lf 819741999237611550) (lf 15906201741) (lf 15906201741)) (node (lf 59928820162573) (lf 9372063014101892137072) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 12617908272) (lf 15906726059) (lf 15906726059)) (lf 3457353)))) (node (node (node (node (lf 7158066364012550996100) (lf 3473751) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 4228259855) (lf 9371846796239801221150) (lf 4228259855) (lf 4228259855)) (node (lf 100949364644900102929432590) (lf 13959323728) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175177957) (lf 129754989428792) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892706439) (lf 756691603313459230) (lf 13892706439) (lf 13892706439)) (node (lf 1098977826827436180) (lf 7084369478396991160372) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 974871) (lf 8781505941087655018510) (lf 974871) (lf 974871)) (lf 68727597867123)) (node (node (lf 1261056277933621256) (lf 900825489529700416) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 69823350956063) (lf 927841584434233398) (lf 69823350956063) (lf 69823350956063)) (node (lf 778319) (lf 855777398426681386) (lf 778319) (lf 778319)) (lf 16980599027)) (node (node (lf 22542605918217) (lf 138546787287075) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259987013) (lf 9298167929425630068808) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 8781442903887011250214) (lf 16040911015) (lf 16040911015)) (lf 3522847))) (node (node (node (lf 11074183301) (lf 3539297) (lf 11074183301) (lf 11074183301)) (node (lf 1369155863667154984) (lf 8855446048566051340318) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192783) (lf 6494001586253917896712) (lf 62128917192783) (lf 62128917192783)) (node (lf 140203907735787) (lf 15570796648) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 11879587981) (lf 1080971123556745246) (lf 11879587981) (lf 11879587981)) (node (lf 105015642742935) (lf 9371810779537410097204) (lf 105015642742935) (lf 105015642742935)) (node (lf 8120901717) (lf 8707601874500905631764) (lf 8120901717) (lf 8120901717)) (lf 136905641205941)) (node (node (lf 105014166282395) (lf 1116998268757737507) (lf 105014166282395) (lf 105014166282395)) (node (lf 139650863194294) (lf 9372080996614564446262) (lf 139650863194294) (lf 139650863194294)) (node (lf 1013431976714764448) (lf 1310776) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548160517701820)) (node (node (lf 57727649128457) (lf 1117024662070427760) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 1008919572671791182) (lf 128106595131529) (lf 128106595131529)) (node (lf 136905372803303) (lf 846773498377797674) (lf 136905372803303) (lf 136905372803303)) (lf 3326259))) (node (node (node (lf 9740205152082650513412) (lf 3482023) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 100617462112403) (lf 9371756729744811786280) (lf 100617462112403) (lf 100617462112403)) (node (lf 132505178579145) (lf 8560172030501967134728) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129856913457) (lf 130855843250256) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 878301994975412276) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 1008905279020630068) (lf 8120639543) (lf 8120639543)) (node (lf 1007699) (lf 8781442893991406600212) (lf 1007699) (lf 1007699)) (lf 16712130803)) (node (node (lf 319523) (lf 1117002671837872200) (lf 319523) (lf 319523)) (node (lf 869299194305052832) (lf 927847081992372288) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925315) (lf 16375873652) (lf 1925315) (lf 1925315)) (lf 9408965512754617893054)) (node (node (lf 1400875) (lf 7084360459103108497438) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 1135039055815114836) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 103365904629808) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408193))) (node (node (node (lf 7453250302387237781643) (lf 3391869) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 64325255864341) (lf 9371810772940340330536) (lf 64325255864341) (lf 64325255864341)) (node (lf 64327135043605) (lf 8781316789903305113614) (lf 64327135043605) (lf 64327135043605)) (lf 132507191877809)) (node (node (lf 450583) (lf 878307492667850806) (lf 450583) (lf 450583)) (node (lf 1414197357364789290) (lf 7527136373262611120182) (lf 1414197357364789290) (lf 1414197357364789290)) (node (lf 1810525) (lf 12617678868) (lf 1810525) (lf 1810525)) (lf 113643491687329514818043960)) (node (node (lf 8412526037914533249156) (lf 1008919579315667022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 112713432342661) (lf 9298239982621621616704) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638241477) (lf 103365099323428) (lf 15638241477) (lf 15638241477)) (lf 3326221)) (node (node (lf 15906349221) (lf 9297978755151535980574) (lf 15906349221) (lf 15906349221)) (node (lf 100344827939109294114947084) (lf 103363623149582) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 8781587024572645507120) (lf 16846250155) (lf 16846250155)) (lf 3457357))))) (node (node (node (node (node (lf 1204357) (lf 3490127) (lf 1204357) (lf 1204357)) (node (lf 1062946280492531852) (lf 864777995511398430) (lf 1062946280492531852) (lf 1062946280492531852)) (node (lf 8707854109071898132676) (lf 1310803) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68727060930661) (lf 1098976173398360114) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1155211) (lf 3359103) (lf 1155211) (lf 1155211)) (node (lf 134702859460787) (lf 9371864816135868874792) (lf 134702859460787) (lf 134702859460787)) (node (lf 729171) (lf 8707610878401625505806) (lf 729171) (lf 729171)) (lf 8892402629997261095088)) (node (node (lf 12282224791) (lf 100066497560630) (lf 12282224791) (lf 12282224791)) (node (lf 138551351550132) (lf 9150449851752004452406) (lf 138551351550132) (lf 138551351550132)) (node (lf 6241820749) (lf 8560226080294565445652) (lf 6241820749) (lf 6241820749)) (lf 136905708437720)) (node (node (lf 88859811120682653817520134) (lf 123156241842260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1026930679425286276) (lf 918844280784126024) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 11006312484) (lf 16443547845) (lf 16443547845)) (lf 3522841))) (node (node (node (lf 1409392645) (lf 3440987) (lf 1409392645) (lf 1409392645)) (node (lf 4228210703) (lf 9298077834343338311710) (lf 4228210703) (lf 4228210703)) (node (lf 8781650092566125297862) (lf 6493893499862860808200) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484301) (lf 13153894456) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879440525) (lf 864780749256523806) (lf 11879440525) (lf 11879440525)) (node (lf 31339772796967) (lf 9150404814656219037748) (lf 31339772796967) (lf 31339772796967)) (node (lf 1777815) (lf 738678309751390228) (lf 1777815) (lf 1777815)) (lf 66528305913909)) (node (node (lf 156136825323532) (lf 927848738507571264) (lf 156136825323532) (lf 156136825323532)) (node (lf 1040447) (lf 1116992771199762486) (lf 1040447) (lf 1040447)) (node (lf 2089183) (lf 1062946279820984368) (lf 2089183) (lf 2089183)) (lf 2072701)) (node (node (lf 31338833174537) (lf 139646433132611) (lf 31338833174537) (lf 31338833174537)) (node (lf 57729259970569) (lf 9298086866831360507980) (lf 57729259970569) (lf 57729259970569)) (node (lf 66528037642343) (lf 1044926379994841126) (lf 66528037642343) (lf 66528037642343)) (lf 3326245))) (node (node (node (lf 9597689991) (lf 3228009) (lf 9597689991) (lf 9597689991)) (node (lf 16174817457) (lf 9298239963929923944478) (lf 16174817457) (lf 16174817457)) (node (lf 114912858317001) (lf 792708304966385672) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203773485263) (lf 127556100358206) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027202697) (lf 810740302842593320) (lf 14027202697) (lf 14027202697)) (node (lf 1107989974220062870) (lf 9371846808334429126708) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 8120901705) (lf 747678905762365460) (lf 8120901705) (lf 8120901705)) (lf 1117027414004498612)) (node (node (lf 8191075032088930599054) (lf 1135014321366990912) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1581121) (lf 8855337980866691924032) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 12751994942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902398014)) (node (node (lf 97318121824393) (lf 1144052856904466556) (lf 97318121824393) (lf 97318121824393)) (node (lf 8560226109437932765320) (lf 9150593980134220103758) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136905372803301) (lf 11408965674) (lf 136905372803301) (lf 136905372803301)) (lf 3424567))) (node (node (node (lf 13490266249) (lf 3252619) (lf 13490266249) (lf 13490266249)) (node (lf 1089970077883973778) (lf 9150404808059149271080) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 132506252353737) (lf 6494001588452941152268) (lf 132506252353737) (lf 132506252353737)) (lf 62129454063665)) (node (node (lf 696341) (lf 98966985932852) (lf 696341) (lf 696341)) (node (lf 4362543145) (lf 8855446060660679245876) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 9002812830075578630164) (lf 1810635) (lf 1810635)) (lf 16577880247)) (node (node (lf 1400995) (lf 112161125466188) (lf 1400995) (lf 1400995)) (node (lf 1597507) (lf 9371873836529263165504) (lf 1597507) (lf 1597507)) (node (lf 1876069) (lf 8560036937906308562980) (lf 1876069) (lf 1876069)) (lf 3350935)) (node (node (lf 12685025451) (lf 8855247890182446678046) (lf 12685025451) (lf 12685025451)) (node (lf 44535388921925) (lf 9150666047623862812768) (lf 44535388921925) (lf 44535388921925)) (node (lf 7449976939) (lf 1071953475719856176) (lf 7449976939) (lf 7449976939)) (lf 3547567)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (node (lf 3288686631) (lf 9298023791147809767454) (lf 3288686631) (lf 3288686631)) (node (lf 8707854107422429315212) (lf 107764756668484) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 12617924658) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1679501) (lf 3473791) (lf 1679501) (lf 1679501)) (node (lf 103915996881045) (lf 1144006672785244200) (lf 103915996881045) (lf 103915996881045)) (node (lf 729111) (lf 96766553096206) (lf 729111) (lf 729111)) (lf 7852679219)) (node (node (lf 3825393673) (lf 1008906383028650038) (lf 3825393673) (lf 3825393673)) (node (lf 4362592287) (lf 8265042165009354391606) (lf 4362592287) (lf 4362592287)) (node (lf 761933) (lf 129752305074196) (lf 761933) (lf 761933)) (lf 2056315)) (node (node (lf 1035927981128999074) (lf 131952334995540) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 13893181639) (lf 1008916274136907848) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 104464611000356) (lf 7047274535) (lf 7047274535)) (lf 3490077))) (node (node (node (lf 9463472261) (lf 3318163) (lf 9463472261) (lf 9463472261)) (node (lf 7449600015) (lf 9150512888952648220702) (lf 7449600015) (lf 7449600015)) (node (lf 8781650092016033906830) (lf 87970057486344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 12752224318) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 14026924169) (lf 927848736225869854) (lf 14026924169) (lf 14026924169)) (node (lf 93696104730989123407855654) (lf 7527136372163099492404) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2023623) (lf 1044923084413141012) (lf 2023623) (lf 2023623)) (lf 112434528969722038816768052)) (node (node (lf 156136825323532) (lf 107215269298240) (lf 156136825323532) (lf 156136825323532)) (node (lf 69823216672799) (lf 9150593966940080570422) (lf 69823216672799) (lf 69823216672799)) (node (lf 12986944728738600517712) (lf 1071954578587369522) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065690716)) (node (node (lf 26940786647049) (lf 1117015865977405536) (lf 26940786647049) (lf 26940786647049)) (node (lf 99135754527527676485877768) (lf 1135019264605585484) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642281) (lf 12617826342) (lf 66528037642281) (lf 66528037642281)) (lf 3211569))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 16174686377) (lf 9372080983420424912926) (lf 16174686377) (lf 16174686377)) (node (lf 123709085573321) (lf 1044909887320424456) (lf 123709085573321) (lf 123709085573321)) (node (lf 1080995317913796814) (lf 114362363281476) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 936845490254889100) (lf 107213658685480) (lf 936845490254889100) (lf 936845490254889100)) (node (lf 3825655861) (lf 8855355988668131672116) (lf 3825655861) (lf 3825655861)) (node (lf 16711950553) (lf 91269397528596) (lf 16711950553) (lf 16711950553)) (lf 8523817079)) (node (node (lf 8191210140077751713934) (lf 927851487487967304) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 175926223028280) (lf 7600977398250670227520) (lf 175926223028280) (lf 175926223028280)) (node (lf 1876163) (lf 1044949473497514064) (lf 1876163) (lf 1876163)) (lf 140204578889967)) (node (node (lf 128104984289445) (lf 7379454321087469649950) (lf 128104984289445) (lf 128104984289445)) (node (lf 1663051) (lf 9372062995410194464846) (lf 1663051) (lf 1663051)) (node (lf 136904835899561) (lf 8781587021274110623786) (lf 136904835899561) (lf 136904835899561)) (lf 3227961))) (node (node (node (lf 2885787659) (lf 3449251) (lf 2885787659) (lf 2885787659)) (node (lf 31339638579221) (lf 7527136365566029725736) (lf 31339638579221) (lf 31339638579221)) (node (lf 8855446076609906966728) (lf 103363488710668) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 13577312605488510795824)) (node (node (lf 10000416900) (lf 1116991674574110772) (lf 10000416900) (lf 10000416900)) (node (lf 94300641436780481776877608) (lf 9150666023434607001652) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1728715) (lf 936830091722686484) (lf 1728715) (lf 1728715)) (lf 2039929)) (node (node (lf 12148088997) (lf 1008918479804039244) (lf 12148088997) (lf 12148088997)) (node (lf 1630403) (lf 1135012667535818816) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 7674638258362913259556) (lf 7852630117) (lf 7852630117)) (lf 3211529)) (node (node (lf 11476967565) (lf 7379517371482252951582) (lf 11476967565) (lf 11476967565)) (node (lf 59928551710733) (lf 9372063005305799114848) (lf 59928551710733) (lf 59928551710733)) (node (lf 109412288176133265261412394) (lf 936852088397889584) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3342661)))) (node (node (node (node (lf 1597579) (lf 3359063) (lf 1597579) (lf 1597579)) (node (lf 4228259879) (lf 8855337962174994251806) (lf 4228259879) (lf 4228259879)) (node (lf 100949364644900102929465414) (lf 1827004) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726093) (lf 107764756545592) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671480971) (lf 13086916643) (lf 10671480971) (lf 10671480971)) (node (lf 846776247694688404) (lf 9371954888128416448552) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 778311) (lf 855787292823371790) (lf 778311) (lf 778311)) (lf 16846315699)) (node (node (lf 1261056277933637652) (lf 1135007172595253302) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 69823350956087) (lf 8265060179407863906358) (lf 69823350956087) (lf 69823350956087)) (node (lf 16980353229) (lf 1071947981517602854) (lf 16980353229) (lf 16980353229)) (lf 1040507)) (node (node (lf 1384489) (lf 136350381572180) (lf 1384489) (lf 1384489)) (node (lf 13893165191) (lf 1144024264971288648) (lf 13893165191) (lf 13893165191)) (node (lf 15638257831) (lf 792724797640802342) (lf 15638257831) (lf 15638257831)) (lf 3440927))) (node (node (node (lf 10000375941) (lf 3473761) (lf 10000375941) (lf 10000375941)) (node (lf 7583703081) (lf 1116979577060229150) (lf 7583703081) (lf 7583703081)) (node (lf 62127843434573) (lf 738665109437841416) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826438291535) (lf 1044949475376562256) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 10805682313) (lf 107212987596830) (lf 10805682313) (lf 10805682313)) (node (lf 105015642841255) (lf 8855301945472603127860) (lf 105015642841255) (lf 105015642841255)) (node (lf 1777753) (lf 6567779561946705330196) (lf 1777753) (lf 1777753)) (lf 139104664576181)) (node (node (lf 1288081174635470862) (lf 1008913531800387648) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 140200686117023) (lf 9298239977124063477814) (lf 140200686117023) (lf 140200686117023)) (node (lf 123709622460577) (lf 114359947362360) (lf 123709622460577) (lf 123709622460577)) (lf 1139548161054703836)) (node (node (lf 57727112224777) (lf 1135030264486920288) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147913) (lf 9372026965513663807564) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807456308923179341512744) (lf 8781695105466144456742) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162419))) (node (node (node (lf 1122313) (lf 3375473) (lf 1122313) (lf 1122313)) (node (lf 3691405331) (lf 8264952085320225423400) (lf 3691405331) (lf 3691405331)) (node (lf 15101206735) (lf 1044938476770623496) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 127557308317776) (lf 1974385) (lf 1974385))) (node (node (lf 3422724115) (lf 1135014319756378152) (lf 3422724115) (lf 3422724115)) (node (lf 66524816023607) (lf 8855364995867386429492) (lf 66524816023607) (lf 66524816023607)) (node (lf 761931) (lf 792714902036152340) (lf 761931) (lf 761931)) (lf 8523800679)) (node (node (lf 15101075617) (lf 1008916278633300040) (lf 15101075617) (lf 15101075617)) (node (lf 106115691421873) (lf 9150503900445091135552) (lf 106115691421873) (lf 106115691421873)) (node (lf 1892547) (lf 15570567272) (lf 1892547) (lf 1892547)) (lf 1148555360443547838)) (node (node (lf 8560081976655523119240) (lf 9297915704756752678942) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 99740291179273090748661770) (lf 1135030259721961556) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136904835670185) (lf 130853293113386) (lf 136904835670185) (lf 136904835670185)) (lf 3522875))) (node (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 64324987412501) (lf 8855301938875533361192) (lf 64324987412501) (lf 64324987412501)) (node (lf 1728707) (lf 129751768203276) (lf 1728707) (lf 1728707)) (lf 132507192107217)) (node (node (lf 12080816260) (lf 1144013272338382900) (lf 12080816260) (lf 12080816260)) (node (lf 172631513350194) (lf 9372062981116543303732) (lf 172631513350194) (lf 172631513350194)) (node (lf 1663131) (lf 9932570644) (lf 1663131) (lf 1663131)) (lf 13872496543863466164312)) (node (node (lf 125906229469349) (lf 1144026468625399884) (lf 125906229469349) (lf 125906229469349)) (node (lf 97926681079912863791333380) (lf 9298167925027583557696) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 846774597486788644) (lf 6778560549) (lf 6778560549)) (lf 3195149)) (node (node (lf 12685025445) (lf 8264961087021922041886) (lf 12685025445) (lf 12685025445)) (node (lf 59928551661581) (lf 9372081028500401651824) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 8781505959779352690736) (lf 16846282987) (lf 16846282987)) (lf 3260747)))) (node (node (node (node (lf 872488965) (lf 3490135) (lf 872488965) (lf 872488965)) (node (lf 7449600049) (lf 918821191039942686) (lf 7449600049) (lf 7449600049)) (node (lf 100949364644899552838074382) (lf 1071984262045827155) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091597) (lf 130854501072952) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892837519) (lf 810737553727979550) (lf 13892837519) (lf 13892837519)) (node (lf 9002857884217955877012) (lf 7600878312461798129716) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 103367511432038938879508502) (lf 114358739402766) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 68727329415253)) (node (node (lf 10671579283) (lf 900827140743299136) (lf 10671579283) (lf 10671579283)) (node (lf 516151) (lf 8265069186607118663734) (lf 516151) (lf 516151)) (node (lf 1040479) (lf 1071950180540858410) (lf 1040479) (lf 1040479)) (lf 16980599019)) (node (node (lf 57727112241189) (lf 138549404860500) (lf 57727112241189) (lf 57727112241189)) (node (lf 40136939708425) (lf 9371954905720602493000) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577781927) (lf 96768163708966) (lf 16577781927) (lf 16577781927)) (lf 3178789))) (node (node (node (lf 13221666949) (lf 3162467) (lf 13221666949) (lf 13221666949)) (node (lf 12953460905) (lf 9150593953745941037086) (lf 12953460905) (lf 12953460905)) (node (lf 53331750395977) (lf 747672308692598792) (lf 53331750395977) (lf 53331750395977)) (node (lf 132507192090831) (lf 15839232108) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14027071629) (lf 1116999920575774750) (lf 14027071629) (lf 14027071629)) (node (lf 855784546461073558) (lf 900818887158333492) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 729173) (lf 9002749779680795328532) (lf 729173) (lf 729173)) (lf 139104664461493)) (node (node (lf 105014166282391) (lf 1116998271643877440) (lf 105014166282391) (lf 105014166282391)) (node (lf 1144019871287656606) (lf 7527172407557188288576) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1013431976714698912) (lf 104466222415934) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 9335178535360133824700)) (node (node (lf 57728185999369) (lf 1135039060579942512) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668971721) (lf 1080977167783460942) (lf 128107668971721) (lf 128107668971721)) (node (lf 132506789404841) (lf 7674638261661448142890) (lf 132506789404841) (lf 132506789404841)) (lf 3424565))) (node (node (node (lf 11342520455) (lf 3506545) (lf 11342520455) (lf 11342520455)) (node (lf 133602945179827) (lf 7084369471799921393704) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027432137) (lf 127552476479496) (lf 14027432137) (lf 14027432137)) (node (lf 62129856716849) (lf 130857453863016) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1220629) (lf 864790095440904244) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 1080962874132299828) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 96766955749396) (lf 1007691) (lf 1007691)) (lf 17114800375)) (node (node (lf 352291) (lf 1135017070347386952) (lf 352291) (lf 352291)) (node (lf 106115624304816) (lf 8265069192104676802624) (lf 106115624304816) (lf 106115624304816)) (node (lf 1925283) (lf 6494001601647080685604) (lf 1925283) (lf 1925283)) (lf 3162371)) (node (node (lf 352267) (lf 7527082316872943042590) (lf 352267) (lf 352267)) (node (lf 15772278987) (lf 1144046255204073556) (lf 15772278987) (lf 15772278987)) (node (lf 9150634525732254580904) (lf 855780690384846896) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440961))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 64324987297813) (lf 8265042157312772997160) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400632900) (lf 1062937482520002574) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 132507057856721)) (node (node (lf 3691241495) (lf 900827140072210486) (lf 3691241495) (lf 3691241495)) (node (lf 12953559221) (lf 7600923349557583544374) (lf 12953559221) (lf 12953559221)) (node (lf 6510321749) (lf 8781505944386189901844) (lf 6510321749) (lf 6510321749)) (lf 13872496543862660726840)) (node (node (lf 1368103) (lf 1117005970372755534) (lf 1368103) (lf 1368103)) (node (lf 125907571875973) (lf 9372026958916594040896) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241445) (lf 855774093315080228) (lf 15638241445) (lf 15638241445)) (lf 3375385)) (node (node (lf 15906152589) (lf 9371765731446508404766) (lf 15906152589) (lf 15906152589)) (node (lf 130306960662733) (lf 10738098232) (lf 130306960662733) (lf 130306960662733)) (node (lf 15772246187) (lf 114361021104176) (lf 15772246187) (lf 15772246187)) (lf 3359055))))))
set_option maxRecDepth 524288 in
private def p34358 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb5c28d84c30a0a14c441c883b0fc63f56185834e9fa7095417b4fd1898e16b437f4fcf8a3e0cc479a452d898211142964fcd8b2e17727e5c45908593f2628984610a713c562e38f150ac93f1e07281289f8b126c08a4fb58a3e1b647da4f158c1e1c7c39b4ee78e220ca40948ee71e293d063888f411cd13cf62828f3c9f871c5c7dd4fc184a60b0a7bbc7db0fc6222441d879310723ddc09a4fbf863a147c318823906a21f6c4448793110e04d424e874a9f770c4428f8fba9f7b3cf407d883d026a1e763f3879c9f7720c441c888910761f4444387e305f21d247dcc21506a13ede28984630a753e9616a8fa49f6b0cb43a34fb389f21cea7d8c86f0f8d3ebe28284c51e7a045c7d6c8351f5721bc3c14e638c12398a7d4c6e10dba15927a0ce7b1e813e9e43f887d0e5d3e9638b8f389ea30c6c7c74f439ea21f6a79cc3171e723d0a778cef1110d3e3e28f85051f1d3e8e32284269f43149c19b814909f21d5a7a7c51b0a5e20c444480fb064a3d3a7afcf5f0f253e7e39187210ac93e7623c87210d313e6e2bc85dc9f3308a46f94f97813e10a27cac23906a93e4e41d88389f2303641304f8f898a3d542984f8d81ce142c0944f8b822e3e260948f879dfa1e027c2c0fb1dd604d27c1ce7f022d3e0627f8e6d106621fc3c58f7c9eff03ec7944f7d81ce04a27bdc5150e753c1e2e38f069ef31e4c44487db06a121962c8857910c93dde24785309eeb08e46fa4f738d363d9a7b8c6b50d7a15927b7c23906a53d9636f85270d661ae438d8f649edb148419281349ed7039c786c4711e191e6e3cd82f710761f527b4c83310fe21f47b3c7150e593d963aa8f638c7a19042b24f61859e0ac27acc51f1eb13d7e44488309e2b147c78a4f5d8a520ccc7adc10702913d66298883111123c563c988871e293c5e2888f169eaf048404b81469e3712fc2388f1a8f971f9c3e54f55869e3d4e41c883b0fc53d464448f4f8f2604d27a6c4d10ba21c2a406cf1d10193d2e4188f499112221a7a3c5d10d193d1628b861f0e793d0e28f86d9062e1d1a7a0c51f0db20cbc3a34f17863a3c5a79fc5d10d153cf626285309e771d1c79cc88711123cde3ed834e9e6b18c43a44f338e2a148407f825506420bdc3e9887f0f2a04d2788c5231e213cc611c83509e5f0e3c1e54f2d9d1e1cb2795c87f10f93ca6290830f02693c9e440880f09053c961d88f23901a21fc3f8480f90de203a790c4710972120c2dd8e6c9e3f21f478ec87f11153c6e24181171e33203443f87809e2f147c3888eed10fa21fc3ca888b1e2b04d424e87469e27203443f87949e23133c77d4f0f8a1611c434d84bf01ce3c36241880f10de1e340944f0b8b221d52784c72d0a623a3e747887c9e0f1b7c29385bd0aca1c8c31e87549e0b1acc35c85649e0720ec3cd4f018dc61c1a77fce9102513bf643f878a9df7145429e4ef989661c1a77bc839107621ca77ac31509aa0d3c779c7931de322243ed4eef8a4e1b7c3ab4eed8e221cb2775c1291dd31e4c773c8890f1105b6016816c9dcb0bac265811a8b4316842cf84b49dc717ec3264ee18dd61d5a423c1650b42211a06dc55b0abe036c1334edf90e61e1641d87849d8315e42ed47a19d821e8276ec4d109690a360b4828c9db7165c0e48ec29d5f128c2528eae9db31644326428d81b20a3475c4ed78dc63b5626885d70e111fb641787ec9da7164c2b24ed182d2154c2ad8195001e09a2767c30f0616276a766c169001a00540ca855504d13a6e2bd85dc90cb19d42ee484780a6064a3b3c03f1d351c363b388648e0b1c14252870c8f6f219c423477790f21dda3afc75f00011e1e43b87b68ed71dac3c34ecb89ea103239cc73909d21d021c4c36d07113b2602984b49d8f16442ee4ec58b22176a761c04d03213b0643c87ae9d7f06340c7800d0aa6078a42ac76710a91ea643b87a89d7b058c020858b02f9213e427860a908b151c3b38844809f0dbc02784250b360e623dcc109058d1d863b087b89d770db4020858b070910461b680410b160e1a205c41109ce102a3bdc82f0ef51fae43387ea8f47219c3d14eb98d26099a75bc8890f253ad6349828b0d8d3ace03b85f503c53ac61a9886d10de1f7a757c5230a6e1d5427a84269d5b21c43fac85d0fe93aae29184cd08d214ea2f1c0130006161c1c345e18bc615242f04ea9834a066461c4ea78a46133c29e4ea58a4611241ec84289d1714947454ea387760ecc25a4ea18bf6193a74fce990c953a7673c814f079b048400e439387220e4c0ca43c7879a128c1e34e9b86da161c1c44e998bf217dc27d45bb906616e643f880c8a8716ec2a185b89d2f048403e4e958a1612040938e93901e21bc3c64e918f163a3e43f883287f70f441fd480787c210ba3b4c769100d3a362668523089e3a242738538888f14941c783d9088e10a2745c38f08593a261c78523089e10a2743c52308b6144c29c4e858d2e099a741cc3d188e06a462546538bf6078a328c6530aa61942740c11b1cff1e4c444877e9cfb1d1c73dc79b1076224273cc101023e053a73bc57b0bb139d6170834e89ab148426a4e738c2a18942b24e7184aa0ac2737c4cb05ba1bea26ac3151cd11226238848909aa120a736c51b097213fc2984e6b9cd62c1c1678ab89cd70b7c16a8aa69cd303fc09a4e67898a14b2732c15b02d9) (ReplayFast.packedGroup 6 0x1a6206ec47b01b9064e0b28192832b05940ca453f8a4614fa29ec5230a7914ee291853a8a73148c29c419182ca06420c7c165031d06360b2818c87c70dc41f1438386da0e0a1c2c36d070910a629284288a83148c2a0439986de0e620f1c16703c510ae292842a884f1494213442d8a4a10b2217c525085d1d76293875c8eab149c3aa47598a4e1d62133c16904cd09a60b4826884cb05a4132426182d20982131c16904c50536294814c828f14a40a341498a5205220a5c52902951d5e29387568eb7149c3ad5103899a440a895c71b1ddd44a619a901e9f3b1b947ce4edb82ca3b6a743c4cd1d0d39e62948e78a24f169438251258e461c843208f071ee21c120a7c529029d448e1c784530795448607e8e67898a146c08d8fad1ccd447e1ec840ca23b134488dc5d10e0544667fb86faa22f0ce4271511580ae0462889c0fd05693c2e3748f0aa2231c6c770510f8302369284ec0e92139183e3078ff2a21b164c2ef47418c321afc3a0510b8a4a0e3c25a5109865a3f6a883c27d04fe35f2882cffd0f293d5e2948f569e4f1aac79351038a46144c22d853aa0ab146c16c905490fb21fc43e878b8a223d9a298c5110a3614c4419887f0f1644062888128a113144c29184630a71420e35590828fe719c484487f29e4f11c42888f26a1ff204c4414fc98a463f2287ec57f0bb93c9e39680eb1e4d43ee383870b0d6a3c1a87ccf2307553cf628d8f3ca1ef132c351901b200a1bf287ac0970136007280dc4cb0a22406a867c4cb05da016c2d990ce8f2721a444487931fc1420e2889082a1e7146c29850f18d463c2638a8f08a06b03ec81a50ef864e3f6a876c6cf0e22144435286fb10d621fc43e872ca1d721ac37b50e98a4203ec09a50e78872422a872c4450ce1438e1868350a1c3132402d8e809f7712e47dd50df8e3e1c742b250dd90de1fca240c47101ce04a47498480a0eb41d438250db80b60b9c86b50d99f5a044a866c61921991e0e3c1886f0fbe0d3a3c8c7e70f21435e28580e721ab3e2408950d3898a3eea868c5151fb1433e849811aa19b183c2b250cb8a2a3fba864c6b70d7e3d8a80cc51f0e2e4062863c6ff10d2221e444851f110e1d1a82cc5231df50b4e16990589f77141428d87171f7614c2862cef70dfd430e44488871f6943062678515213542fe28d8f3d106222244438f358e2e3cd285ec0e70a0a146c77f8e66a177187c39c50b98dc642de35d87069e6b0c9c28f8f349f6b1c5c7da4f1d8db242c481587d39e3a1f4a85ac5050e2e42ce1948f599eb2123c2468e7ca1631c5c1918fd29fb3148c0a98fd8a15f149c32287550eb21bac19d4f978a520e3c2298f96a15b0b6c855c6d30dfd42a6419887f0f1604aa770c52906723b82853c07f07f942962948645013e1d542578fcaa0571c5c28f902aa147023400e50a188e212027c5c4c91f15427e072850b213b1a9c78d509b8a4611b429c50998a16425e0738f1aa12b42441a550178a42405a849c49d0dfd4246094908f9dfa1f723e3c79710de1f1c825508d86ea3942845c38d075d422643788589e1b142c786508785a608ec1a950858e16165425a508381d63c32840c6df0e0d41fe1ba83aaa0fb03ac094507b89d61cfa3b1c001105e1d8a83cc5051f7b14847de507781f6045a83ac6750e7139a6290832f1cd141ce0df8c3aa0e301fc0934fe18a423f827d1c38f1f45204e41d8812a0df1dfc3ffc8890ffd41b635d873a823b41a43384113823a123c089506b865a412a834cf4910ad419e3818f9d1e0d419626c8128a0c7045c830cfab0fbd417e247848d0569417623884bd01d61a9c285848286ab1f941aa505b862e0d3a82cc23506260d2a42dc85d10b53be62538ef8a0af145c30f8736a0ab03f47d750538a2e1cda828c5af0dfd413e11a831b06a53f8e25f8fe29d07366c0df8e82a09b145c39e504b83020ad2824c4511d15411e07e82b30356046a81ac7150d9e40d2820c30f05d64102822c6fb05830b0443e5043861e410607d8ef3869e3bcc7944e759cea408481fcf2b0fb940f628880e520773f1c7c38116a07303ec81bc717206b0ca473ec51f1cf940ce28f871705d64062818c4cb0a2211c407386a3090640be80286fa9e77147c79d501b88e2039c80d502d8d4a3c22815c3270e8d40a61ec84fa90730c3441c883b0fc63cc27edc51b0a061c447ed502781d6142c3538f0c858321fc43542bf857e12cc16050258f1e20ec44150238a16039c07d8f1aa0431c54352872c9cfb39f409a501f8dd63f962938fe4a03b11c480dc6a309053d6e2888f5aa0331b3c1888f3aa02f04d480acef306a5404e7788350a023146c7ef883910761f8c807c2eb201b0c341a74f5b897a1a8c7b544e389d6138c7ad500b8d463d9a804c87f0f1604a2803c5231fb140162dc886aa00709441b24f098a36130c2818f08a0030ac47ffc2f70f8a3ff643f87d29ff711c41ba847e8f8722243e14ff990d61bea702c2551c093fde7a488689feb0e3440bc889102e127a7f9c6e50dd215927f8cf5306a53fbe2918467099a14e23f2c7e70fc93fb6447880590ba20127f5c61f1fd311942064fe781ce1a8c78d4fe58e361d5a7f1c0e7022d3d06290832f1e813f861958e689ce31b4c1688e709fbf130c28285309fbb146c369871706463f6e3a38f4b0a613f66236853e9faf)) (q (ReplayFast.packedGroup 6 0x1bf2922c3730811490e27f852ea4831914213523f9ebe39b291eceb723a1458607d86d922c148b638d86df22561d541ac90810e161cf435c86b30b2248b291dc5cf0e09442636c9108a4731aac7b352378b223e7a91ac7570eb6420438587230e4216442bd8564a4673e7c3aa52318d9e40aa917c581245b17c42b2522b86563892914c2ed0b5e1c02913c5d70e15489641892239d6e3f2a910c1af1bd1487e3f787a6a43b19243238564a4271d543ab862b0612484c20e521b873212d290cc0eb19f9485e28383fb22e611fa802c47f200a1bda90ac715103d484e404879d026d1fde3fb8872a3d347a4099521182661e6431988050839483e2c383808faf0bdc3eb8884a41b3e4c879520b871e109a904c883240f3e4c89852058c8a1d52307c6190c1d480e1e8881ea403187c232868ca3ff0e3489b517189fe12e421f837522e147f60268194a37b46f439f484f8a8e213a8fdc5e9103d47e636f870aa1f71b7c87d51f78e3647d636f8754a3e7037c88051f18db2459a8f7c5cf0ac91b2e1c686caa3db162c1c451eb900a20da8f4c49b0831479e218852ea3cb169437b51e386121d5a8f0c4cd08ce15028efc5131d4d47767d69120a3b71a6c3c551d981fa0b747f151d7867205228eac805111e1d2a792c3750a0e3c9485051d3a05e120a8e8c32921d1473e01d8384a39b147c07e86d90fee22443a251cb864e1d228e4c4171fda1d128e3c4b3029147162289192a387174c3824fc587620ebc23e8fc4a383142407486ab090546fe08386eb06720b0a8dec4f5081d46ee03f840ea3731bac19c875ca36f1c448d5c6cf235546d634d8706a3671d5c3aa83090c5604e420d91b1900a1e628d7c7110e8946b61728117093a1bea8d5c62f0e8946a628a853882273c6408951a78dce097c34c51a589be1d1243ec87d1115468626591a0a347144c7f751a185ca43b28cfc711233b1b3c3a24edfa3223b7c855519ba03620543c891009e473c8c23f51998e2e465e3678746a32b18ec3a550ab85ba42aa8c9c38f0851464607e82dd0235463e1c684189e430424790518d9e0604e28c5c69b1e1946262678538a30f03ec099518581ce42828c1c4ff0d4639b48c0c5bb08fd45fe28290f310623adc099517b80ce45ea8becf4b21e545ee26885d7224545e641990f2a2ef3fb420b517586ea42841fc91738ffa20428b8d0a10b7220cc29750f98a0e0dd487c90a0a2df2084448485f882e19a43b4c76910bd45b62828128a2d7040400e51698d9e459e3888746a01320cc2829008a2cb02441c6841c8d9718cc20e46c58d9615343624ff9897e1a8c28484831e3616e424e8ff8a2c7133c2a051618e2e0c8473e47a19cca1e8411e515f87a210628aec10101b9456e79183aca2b3205c40551578b3a06528aace990c9d454e38d87589fbf143c0738fe306ea3f7a8a8c7631051453e8748f031122206e318874a8de71bcc40d514d8dd61d5a8a5c4cd0a713db675b8f6ca2930e8440b51478cb2105a849cfab1056132c8498fe2a28b132c073901b1e3204528a1c0ab00c221ba3dcc1890f7144fe89f86f6a2831a6c737513f89320eaa89eceb710620dda89dc64522731c6c3aa513787a2105a89ac289038a0b12890c505226142be257870aa0d70f64214505b8c620cb43a550478c0210327efcf1921413f7626885d7079212bc3844fcb81f63db27d7c5130a713e8e31784169f0b175c1e34f778e223f3a7b5c57d070105de0bb817507113d3e1c783c2825f3bf40974f4385b24482790c10300393c5621b86090ff30fe420b87ff0ff13b9e16c90469d7f16f478a4ea9a14a42ba74ec5111dcd3a5628d8fae9113146c7a1487f8a423e1243cc50b1ed521de28d8f7690df14a474e486d88e23a52433c6d920d521762628f4e90a313fc790484d85ae416a425c4c31fb9210e2888fc6908311447d1483f8a4a3f2a0b6c57702d920ee2888eec905f146c7ef47e782ce3afa299c1a31d5104de290813686ef146c299425b82c2096a1b4c36906ed0de61b48378890b11c4242416b82b605aa20cc51d0831120e238848288ff11c423f47478a3e1d1a099c521026504e629081388e93147c3a447458a3e1d123a6c51f0e99107e28e841e883b147420e44178a3a105a20dc51d08351f5e3f387d68f831f9c3e04821907620823fbc83b0fed1e3e41d878e8ee3219c3b847cf90ce1f3a413c879104d1fa643c87e8905b21e442847fd90ba1ff240cc86f103120ae437886c8f7f21bc3df45ef90fe17ba40ec87f10391fee43f87fa903f222440f47d191121f423d5c8890f551f663ec884a8fdf1f643f74773905e1dca2a3c8770a8d1d7e43b875e8bdf21342f74547907e151a414c8430a8d209e420854689c320b4270482590521382411c82709c1208641584e0903f208c270481d904a138224fc81d093d206e410849e9033206c24f47f7903e127a3b2c819093d0f5e3fb83d680031d9400050378d9e40da0c3c15d030d14b628d852ca26703fc09ac521026944c6262852f8a3614ba3a5c51f0e9539be3698e6e9e17149c7854fb78a463eda897c157200d3e460b48f909df7149c77d4ec382ca3b0a759c1671d653ad62c48eb49d7305a475c439382ca0e4a896c59d1d41201e29288069d0b05a4742465382ce194a0bec16302f90e061b68380870f0db41c3469988f2) (q (ReplayFast.packedGroup 6 0x4e4e245849b272314bc7af8134a71f041c199815102994e3621e862f27161d1424684990a5e47ac20b538b911e22444028f93082e122c29753898a0a3d5487948d3935626bc48988d30b5e4e1e16d81811b4d4e160f1820298734e146c18d67034e30e29c2d385033606cc6215385989e06746d3536790b620da61ec5830b0e1ce261acc35036206940de8c32986b30d40db819f187930d69b38c34a70700c403453818542036413450998d3642629bfc005002a03ba9bec003001e03ba9bdc6751d814de64d785ad12b14dde11f835ea61717ec9855375a6ea4ddc4ad844312994dde222843f12e14dd64d58959087625f29b9c90b1fc222da9b8c30326df09141af536d85b643129b5d26d0bb54da61788d20a58f4b1c37f53678356357a862c4c30b5e431487953658a0a496c7e353638a0a21fa703c9e904aa27ea6bccae904aa2cba6bac50501ca435265bcd751c0e35e413e8cb69c0f09ec13c8ce69aeb381c670827f1ae94d8604f864ea3fb16748fe535f898643ca26bc41b09ae14ba9aec7590eb61ba47cf535b8a0214ba9acc33721e94d5e28084430a5d4d560b2816303ad4d4e18f8e2ea6a3155c2ae864ea69f152c32750c39e7a430c418534d887244829a5c45d0c3e1a32636cdff017e31b20aec15d02c20aca9a4c4db082d4d1e281852e8f271e4c737412f825e1e529a2c4cb022d4d0e26f8416a68320ac7e8533f9ce61cf299ecf8722014cee23585d507953fde38886fb1fee1d1299cce79020a053c43784f7072e10a2082c4b1020a10a499bc3e100394cd6216842b09624cce27b814e9a47348c10782f89a3f084c1108d1ea6630cb48bbc63b071a0f448bb874ca1eb4c7487a83cda63a05340a5810507994cbe7f9875aa65b018402f801ca3bb47747f14ff981ce3fe2995c4c521e54ca621e92a0a64f01dc329523fa47e44ca77bce6f1dee3cf24f0c397013a10a24efc9df086a2782428c0e710a14c9611682b4a647156c36352d580ce4b52990cfb514754c7e36c8fdaa63b047c0808148a637487c1b4515d823e457298cc6fb05821cca78dc0e51e354a4e25c85050f2a3adc77e85b910624a4a98bc5170c4e1cf23e0d05d01d609543e048498b6e01743b98848a62b03f49575313823e13ea988c3d108354c3e102930d841a4c2e03a81e2a61341742dc886b102a1dac07586a7235b132c8d6530781ca33f2425c50510953e0e310873c9ce303941958f828f9339c43e48fe0a58318bc3a54f1b8a163c6a8bac0fd258145ae082916a9f4711041e8838d1f45451e22083d1228e45d2973c51325cd4c1659d86ab154d4c0e07384bf1f054c0622b853ea5ff1b1468952fd8c662f128e3d1c70a7a4bee25284a71f411fde3fb86fea5f3133423483caa38f13ac2748337238e4bde19b8756a5eb039465a4ff58a3a3fd2817c6a3205d4aee28992baa1ef1b4c87b52f388d2019c26683caa5e313342348540a5df1a8c6ae52ed81ce32d2975c5ad1aad425e28580fd212d4ba6300872ea5cf118c29f52e58c124b8e38a872ea05f40bc23f4e7181fe39c28acc38d22b1494e07492528f933c0c3e45255812a495409c52e18d4a3c22738c3211ce14b7e2819044a5bb20844414f8381fe3e0c89952db8e461d723bcc7a30ef14b6625f9082a5af080c759820ca5ab175423583c6a52f1b4c3678b3ca08b1a9482244898d4a1a8c56e44858c4208321d0d297022d0e76238839d101620542dc88170ed621ac08c83a10df90efe3108204873f03ec7c190e8873b11c42448485073e04643bf876b102e21d41ce439f873e0e9c40b88690df90ed61df83b5096916562ca859309694b4e25f84cb098a2f528b9c5890d8d0ff628383fd22e6120a936c57b24d94a86950852ea5a314a42938344a59f03f408b52cd8d4e141c8e952cb86ea4282964c6cf0da62caa963cef70a5d4b1636786d316654b0e265882b1f561bfc24e8116a58303ec4fd52538a12494a90bc375242d4afe22a853ea57b08fc10647cb8f96224a95dc4610a7d4ae673792b79fee3ed2822d0452041446636991191f694ad6288812a91130c5407f8889069d4ace92483c2a5630b3c81e5299a53220ca957c0e51d294ab635f8738a5571ef442a860aa5530c9c17b52a7886a2172927c0e5249d4a96192887ea5471b8c7a652a1910e20c294fc78f0fa94a7628b861f080d03de0738cf681e303dc00380f08f8320543e08280a4d33f8c9348780a537039c74a52999dfa3f1a94bcfab106a39b294ad1eb08394a4e850852f07e6049a948c831251f3d24815528d89a217441e1525381fa1aac92951258dbe1d5c892875aa5173c1c38252898b2e0652943c465019916ee2dd901aa50b1b3c941c331229d4a063c58f2b0f2949fe1938e24a4fb133c780527b903e1e2240dce691e06224419786d9103549e625d9174a4ef039c285832f10fd48b628a84cf245949d618f8e24a4e703ec81b4eff9dfe39b2938c077003949be35d8704a4db15e439c466b845e19aa930c0e724c149ae41992699dfa3e32933c32520f1499628592639dfe3cf2930c2dd1ff1497e073925da202496e7488f3ca4b3039c2859257864221fa92ad1b10839494e1678f1aa4a3139c29c468186021aec1af86810e71493e1678116a49b20ac737524b889610aa340c6810e09492601a8388a48f0dc427d439d873a) (ReplayFast.packedGroup 6 0xe0475d80350afa076aa5ac6770ea952ce02d8c5ea96320644114c3d987a0e02a57c2e505ba2aa29b5cf0b26d552b60f1854b0aa6176aa55c03d02f952a603381d882bf057c0b082fca94f05bc1505381a7020a62a52c18d031e01442d054a380f6078aa50c05f0312074aa4fc16302ce080aa4ec2ed05ba2982a4dc25305f54af60b792bca03b12f480e54998b0a05f2a4bc5530c5152562fa81e2a9270cd48a654918a96156c36054578da6515aa47c2ed1a7952361f5881e82070afc163810304cd5226a448204a9170754a2881daa913152c986548780760e22a36d48128d9521615d82b90969520e375875aa90315342ad8628a8ff12f42638b8ea7170f4421a863b27161d2aa3ec43526b551ee1288362a8f3180410454779d7a0f1aa3ac58902f951ce07d903717e151c617282ed14ad49369268880a8df1164215546d8b021b02a35c2dd0da620ac7d88e6f056251a634d82530535519e38d873ca8cb081438f930c87230e442d15463848e0d7aa30c6a30d4a2a82a2fc33506bd4a8619392a0a8bb184c2b2545b866a0d82a2cc16f03a9515e3678b38a8ab027c0a55453871e02628c0c43f06ea4604297509d85ca4272a28c04903294c8e2a59322a89f058c14b46f985ba0b9455242c185821be2966c239061a18cc1a6867110b61f8284ed2cd093a42729ebc2390d9e18c418d93d6a89b18cc988544ba07e0d42797c4cd089e3cbaa24d1b10831511e18790169cb33964684847d1c994276283909ca88b0c748744e7f861e03ec8748e7f1dc91ca637b82c10e51510e1e8838d284d16fe2df85cb1f3d510636986cf161550fea1f86a50d462acaa1fcabb0d4e2dbaa1ec36f08ee12d2a1dc087011600720bbc17703b550e62a585530bbd50de0b481650589507e187941ea86b0f2c1e2857d071150ce238850710393c8e98887690ce11c0679183aa8df31be42468700a86318bc3a5942f9fda4c42a16c2a1052e1a4c13448a59146229400e542b9182230c00e542988a6464aa13c6cf0e2e18bc8e4485f8c1216b422083d1071a217a817c50d06ea40ba966c4cb01d24b32a12c4570a76128c2538429284713dc0a354218a0e4b2aa0fc30b062227fa9ddc16527754db6369936c9fef1b3c7fb52e58a1a4b92927c0fd249d48a626592289dbf132c76f4f2589763c9287cc4bb21f11bf626586fca6ef0bfc9bb505b8db2416a157c27d055d460e25c9182a157132c8555191899646421ebc36b07ad4dee1809416a3af16449bd42bd80a20af28e0c4cf2101210608391d68d2f12fc8e0416d8a4e21020adc15b02d91a5634a855b0aaa193c34b875ca38f05548e3541d8a2a4622a0dc7170622465a141c25305f607741048283040d3f9e2888fe6a8330b5c77a522da45a3c429fec2f70faa3ff4781888b27f94cde216842b072e4cda9d1c52d088a20dc42d86728eb31ba43728f9f1ec61d6220bc439071a105a3fcc3d10ff13c561e8850d1e294e3615082970d261b0237ec6d305ba1bf270ec3d12745385e38b938c98df387463783f71c2d505e35d8738a82b131425f898aa82702840675411a82223a435188f4a8231a9c35289a2a81f0644162540d91163cac39453ef86e215741b7855708ae4fbaa05c36d06e2144c2318406a8130db41b785570a9e133423483c3078a019c2ed54078d463982a02c24528070bfc1b250ffa1fe1caaa00c72509f54ffe25d84c713354fbe3268426997f32dc67a826d197d4de6326842e986b4de44d54533986a4fbc2998d67035e310a9fec3290e8e4fee24e8134a7f30c0c9fbc24506c94fd6232929c92c710c4946929d12c610d421f894e92c7258c21c894ca53b0db41b8929ca7e711641b8836f24814fc631083050e714fbe61a8c4b1ae206746cd528d86da0dbc94650a989fe42a49215299a53244829f6c107058d4fae0b7823f03b54fa64918375125d4f9e4bb896106ea26a29f2c2eb26894f8e0b78298813302641f084288be74e7c31485f30ea94f8677e8f2b20ca1cc28a3c38d0a1e13241ba80e7214243e440587ff228d3d3e2288f4ea7bf18ac2d28684a3df170c8f74879897e21e291ac5910bee1592399c4cf0dbe48d2395c72b09b21cca9eec79d1126465295bc4cb256e42aa9edca7914e61a8c53d53d9970618ec5b153d786a63bc43a54c19868e149c294834118314f562cb818ea79b1ddc04241cb83964f329e9c7730f494c0e16c9302a7a3281c1ba8a00a79f0c8450853cd8b2e01240c953cb970a18ec5b253c98b3a063a026c04d03194eee2cb93baa78f01240c853c5809206329e1c0492783165c0c853bf818a1a2a9dec32713b130661868c18a77706440098564a77327341948a7c9eb30c3c38b85031eb14ede1a082c2a76b0c3c83c50b38a221c5485953b3861a4ec619283271421071e0e38049275f16740c84187808a061a2dbc31b063227622c6c58d0b6d4eae2fd93aaa75b1c2c38385bd1ee1490e25c9242a757167432a53a98b3a3b0a157c2791b150ab6157849d05594e9e0118e648fdf00a473247758fde1dd29d2c63b0e914e8e1c6843908314e86319843d083512ce4b5896700390af625987550eae167415e819484cb1a4c132539f8be218a29cec643072a109a1c3c3bd0afa00d41c3539b8af216043815399898210e4297534789824d1a9cbc4c106ed4e5622c82490d0d)))) (q (q (ReplayFast.packedGroup 6 0x115cac6514f969a2d1c3678b4d2ab2453aac6d03716cd1bce26580fb00e6145475590072082148438d8efb2ade14fc60384a50612115c3aa90e90c561e543cb87990f3a16e47d588052b1a2cfc5a88b4f0a16039c7f1838d0de6120aac6c4cb2b1a47fc5ae80e7284156365a381891681529e18294a69d531c6c75443b1875612641d881110dfd562e820926716a62da428792a581ce4a92ac4c3ed2865549603382412a49561e2208fa30c5e0f441c688032392137440c47598eb21d5aac2d03716fd560e81b8b70ab0306245ae557f888a110c59f557d88722d82abdc583071155e617282ed14a54196832834e807b036401e80f49cef3c2ca748e770e6d55dea1d80caa72f11149cb544785d6511a43bc87706a155d62228376aae7128c214513583b244d40e9539790624e5a872c5ad21c9483690687e2a18f1b3c86355398a2e023c3139538aae305a40b282c8a0cb1f7477e9064a02f08e480b50078a2a401aab7cefb094a3f92ab6c0e5073d549622f9524aad70c2480f55698e36415a756cead1fa1559e2748756aabb19446ad554584920a0aa9bc62304920832965c331026d42761c684330759412e07f832b20951f1e07f832b0f8e3f82794c0952a6d01ce8208f2924ce2ddc97380729d130c941cf4d49806e03ba039cf2920823a241768a7b05ba2c245ac926716ee2dbc84e8abb2a8a2df407d81312aba09040398b4b296e0dd42208d4880e70904a5084cd00ce03440698073011654340504e899e5241049338b7716b22dbc073954516fa132c07d8fe325961dfc5a58eb70ffe3aac09984e701223a240c48b64aabb115c5b28b59064a5352aa2cf292082499c5bb8b59099603ec2368b6f01ce427455d955d1fc60454176805714f6093c0bb80d3169601fcaa2555d8a1e1dfc3c08eb71dfa04cc093809100fe09240674f29aaba4b9c794521188760e3404a92109e533d6c79490411eda2d42794cf2920823d6c5b55565a20255867c390768e531c443678728aabf05bc120820caab7132c16e86d30fed3db607d92e51eda21ea794d5611e524104aad846d0262557ca8d853f094a558e274950e9e533ca4ab0d2bb2ab9557e7ad903516e15576933904123c73d6c5b44f29a082556c2368f5b0a422d4481a871516e23ca437587950a7e43a427491e2aab7499c8208b532082499caad5025a04a1cbaaadc5110996148438a8d3d1f961e543cb8efd1e563ca486e92b522021e2c397843108d60fdc08886f507622d129b4c7951f9541ae226906a9a634da4698555986622d32aabc435012a4c42aaac5ad0b6629daaa9c3211f79496e92d92b4aaa310fc5a1501da2d2203480e554f9f264e62740c0fb1d0204ca0bbc0670baa4b5412781769f7b140c7de554d8b5a2c3a882d10505f14896281922526554b2e22092caaa9700d40694eb18d463ac2817c4c7205d552623280d2aa8f0d44847812aaa8b0dd44365543a11e0d3aa23c0fb288d405e18a80ff202d55062a38860aa7f0d046a3553d84a60bdaa9dc46508153ca62888efd1e5604ac39783ef07ea300c40e40d581aa035c7944f31861e3cc2a9cc3d9089a1032a9bc6330ed154d6441878f256954ce3ef8f6e88ff0dd423f91feaa6308e47bccf7902693abe757864508aa139c2748427095e1d528ffc43323fd3ca63cd8f28aa5f130c43a501d8a124072a96c08f081554ae2848f66aa53200c20e552785d60e7aa92c08f01a53cc643b8f30a8971c54a25872c90eb140c87947698ce21da420e435586aa21d2a91c319026d5486812812aaa3f11ac346551d868e0c1c6a0551b88da1502758c4411d61457e21a915ea9a716bc2d68a6c88ff534c23f551986ea11fa758c50706ea16b4758551782de0a7a23fc4bd0a0e11fa244d50b09122baaa8ac58307013ac62638eb0aa27025420c55118e36543e19d8756aa1b0e3c2299434aa1709ac24486a717ad1afe35f86b70ac9542678585d8a00b12f48025019812a484a170c2e1203141fe220907ea27f13342278538a14f08141018601214d3ac623f88110b721fd4435913e8df73ac437d55078bfe0f8aa82c5ad2155540e266838f089e0f12a5fc6a5297d540617282dd15394b2e28385ad259643e42dc849910d63f42959c44f071e13349598f2ea9ff16b455654fd9a923dac6a74eaf8c8a115495f8eaf0a7153ee90e8754a9f3124440e54f79ec61d52a7ac6eb0ea953ce40e8794a9e3115c4f054efa06e2af2a76c6d305ae1beaa75c06729d315e42ec54a182de0904a5054e7847237e2914c69b2451539611a823915214e3615085812719538e351872c813b027400e54e1866245a2a6fc6d309961f6c3ef87c310563eac1588e6f04ee045a745c4531d1553762d684410ce1536e38d8f82831310dc04a944c813b3c840c4805f013a53661cb8054a9af077410154d5886e025409c91b12899534e4028810904b201441254d187a21ffc40f94cf892244da361c30f06522de22b1c5510ac61b0aa66c05b0235532e30e8589040d53266be8e0304e633aa3ebc7d71ecd531e0ca83950b3a10baa62c59d03b1530e2a785570bb5525e2a49496a80315842ae8371280153062a785570bb152fe3518ae4a6f3155c1b7855d06e24de2a5ec5510ab2176a8e9c4bd23a552ee16382bf0dce099aa5cc23f06c947b602091eca11b16b484654b78706) (ReplayFast.packedGroup 6 0x142c83e47ef8ae61fba3a0c5152969183e38d85152be21cf43a086b70c1e53da3a2c7ff1e9244dc24c8744aceb1b8c161567385b61f1ab38c443226159be0788cfcacdb3cd4b35cf1f25c959a616e8fd0accf4ad417c966580fe535a92ac38d24a93a3e747935aacc7598444850ef89861b3c877525d81ca4972b30cf931e79597e28895eaa8c70c0ca31565d85ca039467b565b8e2a0bdab2cce2506ae37a2165c2cb069d595e31094169f2b20f43f28f949fb70c6c3888503098a58b48798fdb106220cc41e86d70daa3d2479587e50e921cbc396834f0c6a15bc16f9541aa821abab2ac1070dd60ce4b29c30d2bf94ff63ca87990e1b20744028491083d09de3c580df04a61a6c14e40d58e2a0c3c78b8e9d0a224ff491e80d504ee587c347887b0f7a56d4386856f0d5d52d6a5a941caca30b5c7ea564f8e223ce29ebc2eb27ad593607880e51a01592e79a96499126591e3f29636ac8b014c0c854b58e361b7ca5a8f650e6d590e26791f8ac8308a417c563f9e0e1c848fa511581be4452b1ec78b2c771a6c8e0563983ba081a906c503098a4834b0b52df8da64b7ab1bc23921c51f5e38a87d6ac6b1c5412a87d6a2fb130c8be941aac6718c49fd56318e761c14383859321bd58be07e82dd022d3ce616a8f38ac5b1b3c1758f3aa077039416f903aac571b3c38b9176ac5318ec8e4461b8c361592b13c6bd2c4b15e43825623886a4d6caf48830ac431b7c3ad56138b2e3b0a706c3f1074a0da26c5c62308150ef61de96129aef383465d8d8b04ee35da706ce0d19c609d467d4e0d84fe09cc706561f8d1e096ab0ecd411a8e0d5c695561b820e1074b0cc4f9029d585e16a8fd4a59f0b54967561582a64bc2b09c57d0bbd452e234914aac230cdc9b8516fa2de4e92b07c11f028d578630485110e223e8c7d388008227044c768544988ae57829c9c095063204dc9c99448a86310dca184d319a62351ab06d60d04f209cc704560d99ee09b4674419d833a06bc6cf54979b1a33f41398e0ea58f31641d38e34a3ab10dc8ea4ec1a92e3b0268dc6530d111ea6287851117651e1e26192c68a8b054c75541878f521e1c0c3854504b50bc669a8d1b05e234b2b05c8831f26490a723cdf91b6206940d181991c8e316c6c796098066581e2bf817c8d271a4c13154ab852a52aab02c0432c07007c02e560180ee078a1d7c48f09360ebaaffc15323c157f64188f798fa23f0417b48878e220c747bc8351093a221aafdc7ff1e92106aafcc5092b9d57de1998360abeb19148fb55f380da0212024c049038601a26b5cd6b1b0606946b04cb9997209dc6c2521b8b42486aaf8c71b1ef557be1a382eb1cd557b636c82b4abd7039443f5417860a505aaf4c51d0a02480aaf3cd131c5609e46ca55e5868e01ca7b7c3131edd46961869388882b124420a881c883b1bac3ae441b883a106c24c91a4abc71bac0f185fd0ea93ee63a48fb905f1578604f942502a6139c27584292bbf12c40a355dd8af2177a7f6c74b1fda107aaedc8311e9220f43f287c305d61b3c07e8317056a1d2c10d8352abb30e9c1b455d784c2098c0078555032956e6adc905aabab11b48b152df89864b7aae9c0e7073d3d7e7f08f5f2a5d574628290f2ab9f039c43f55cd9eca55a2a51c5cd0b823e7a26bc79909ae2014245841ca27b44f4874547f85be410aa26c437289950960a99424a843130ca3f4ed1897650822ffc5ff29453b3615b8ecd1da2078a469d4c311a50e76264839c9f8b13247e253e18a224f828bbc43322ed4cc636c9330820b040408252b181fa4ac27efc4bf1fbd451e21b91469ed3140c7b4887485170a2c34986c8a15f128c85755cb8b3a3b8a18ac315063a2caaacec0952b39572616f82cf1611571e2e9870a910f221c3ed53fb9d6e3d249fd874aab8b1b8438555c3906244c2ae0d1ef03b556fe1b8836d081d56d6388872e8d5b55043565595812a56d28c6d18d2749222616a8888a31b224404a918c90cf0b644334139887a025431984d7027155f6aca957d168d56562229594ab7b140c27f8be0ab771d244488f0321d156e690388909e87016c7a155b786624e92713ce27074e38a2a29c45328a556d618c8138a043140c81055b387ba01f2ad8c623081a102c1ed94a3041608241218ebca48f11dc92355af8b36193aad6c5ad0cd156ae2a785610d8d513e0b4944eab5311341ec842aab4f189c39f5461a8c22ca43538aa8a4970f6492550298a4a40a28f4c7ff1d6e137c8f455a585da4312ad1c05727d556863509150ab3f01fc823559d8eaa1d5c315830909ae04daacdc6eb066a1d6a37ec5a50df9135e3cc8eb7100a20c426b524188b24902accc0bf017a1a32acbc395107d3fae28b8feaaafb1114abe4f29871a08dc7945595887a2d02ac9c63b23fd475631791d5226d564601f83c4a71714049c5558fa3d614baac6cf9d1ec5431e38b90c6a15b16bc856504b8da60b6c825558b8e363d12864c71b2ad243243aa407380e64b9caac448381ce120a84fc0fb213d5616073916cab07189c04783052abd427e172909eaab34104aac92a58a164a92aacd26716d153f60738ab2a887002400c80eca29f499c5a246f38882510a039c0732b16401c82086f3229e2d6c9428b54a29f562c8208073200e145475586f3229e03ecac1958506ea11042d694fd228e)) (q (ReplayFast.packedGroup 6 0x2ac1b252398a06582c91c56fb85fe0a6ab7cc0fd05ba4d147d6935e90fb45a4351887c9e971c5c8cb8f4b26bd5bde16780e51955397e31186889bab00cc0344ca39baa397c1148ca2a513074c94481daadeb0b547b756f38472404ab78c24f0ba61a32b77c88f2ddb20148ff56eb85aa49a272bc4571cad5ba616a9042adcf145484d84a52a2139de38d8e76adcb16b496656e382a63c42b70c4cf21715b7e0788cf6a6870e3421d862f268646728e9c0e50a16474a582c19b1bc51ab635b8b048aeb5a7c8c285750d5957de18095f6adbb133cae3c6e32b8d5b6e0aa95f6adb30c946a3514981fa1b4c855914923213d8607e82551ec15b5e30091ba9d233a4409253fb84424feab6ac4cf2b8d53e638886cf086e0f448db862f29f24722b69c62f284e467296ed2dd25c9509ea1394f9a9f2222ab68c513089214fab67c2eb1a79404e8098748ad9b0bac7fc56cb81ce3b428adc50b0992456c8c256c982a65752b63c71126271b641969176a12f133c23385d11e9a1c142579096a4930ce4a41521b902e202ca8c516d822204a2858c16502c6075284bc3c30796161c9244ee99d92486a380c4bb06ea10cc1c687009bc30b5484b4da5a2da3ba409a447b88f64c4a3e9c6d90e2e42c43e9874c9b031b842de870a9adf1b8436e922e9acb35946f08da5033236026b2d6c71ade06846b256c7833606b46cc522f8d1a48bc34556c59f0e0452433c0fd10cd4c561679314ad87155437696c184ce0b0ab5fc25102a20d8ab5ec3292bd51f0635382d10f815aee16e9096ad730b54b5bc0fd24d15ad6a6a84370936484a2b5c0250ad5495621d9254a953092ca54410b8026006c085943cad670cd416355d38dbe1344a51870a8363369c0d88d96a46f1b7cb1092370ead5296192965e809f013c0a743838a4e4f24a5284f123e903ce01880f2807f00fc1c1534b897e574a7ffc5d126951ba6262924e855b3ffc156459f831e4f242cf875a879b063c9e486e9227106360c7804d031a155c00183cca48f005c00d8123248d1146228920a9e4b016c0738f24ad5f15542ef530182ae4c0278ccf1902315ab60a88840ab9f142cae7503d81f640f2b53c63b16695a7624690009d3f13ec38d8e9ead3715f48e746f58cc21bd41d481bf0a853f360e48fccad1711f46a65661803e0fcc2b555338ee60172961c313243f0b547aa508fa43e58da833d067201f423cb1b4bbbacc2132c5dd8a290632549a5ddc30d05d6403c5dd96a7176a14542a290d12cc22e2c5db85ad258654cab30c0e71761537e07e94dea01f403c2dc901b1761403e3ee900eac730b7c95748778a0a21da948c77b0109487eb3087e2a13b1f9480650679f1a2ec2227c4cd089e49449055009a43e056a59bcedb0e092cd6b598ed0965b1804b1c4b2586063e0a590c84109f246e258cc7170e912c4636f9066960b1c748d34aa582b201ca4fcd69d13f12996948935e93f32cdc8048b2d0a2a27e458281572d56452c82c853f25ce2cd458884b7164a10c422b8b190a162c84768837507a20e34405881121f21ffc3fa87fd0b66106484e83fb14ca024402b807f0496032a4fccb3720122cb428a914b16222a944fc815325ce2c9458c8b39ad363b42552c31920122cb459b85152d162ce48a58b1109920e7ca9382df166a2a94b54c6bb23815a2e8048b2d166e5a2c4fc80fb063a04d43ca87971dfa3eac9f28b35283a118c58c850f02515a2e3a19009165a51240a9968aa9ef0c7483c5009a0123cf259bcb37164a039c25f94f70a622cb2a7bd4f72d522cd2a7bd6ad0a262c642748b2501ce5abcb5a8b3925e2458c58884571da22c84a7b880aad6b039c8fa92f122c618ac58884571da22c84b59c80b2d631ffc8ff56af964a055c0a996af16095ab659296a9166a5aac58296ad02a65abeaec89f8ad5b5aa47538b34ad57055c75356a9964a039c8cd8b36ad4f0bac7aa56a582a20d92b51c24502a20d72b50c2eb23495a7e2858482ad3b039c592569b902a5a663c88f8cad2f142c0738126ad2b175c1e55693899e05542a056918dbe3b52b47c15520b149ee28f850b08e23e3438b927aad1b1e2477e8f4910661d1c24690f2ad171944590863b1ab55a267399416ad0f0c7409587891d6e3d24b42c135093a459a90bc4c70d46485aa95c6a31042220ca95559f8256567c39756838bf20f8ab40c4d10bb953ee26886df21021c2c35e86b5294653eab3fc4d10e1559f62be8702acf7134488555d98a160c3cae751bd895e0f128cac4f709d6117c1be808d0811377e19391949b47145c31391bc879713441e54d7f9afe368c0cc8ddea77b0c949de54ab8b1252aa6e7c6df2ace3a9a15fc16902ca0afa2b5c56b2bb136ce6e782251b6559e62bc8628acef58fc3415593846e0bb46ee4fcf86623f3c73d813482270b9c073805b0225436686c90f2a3a71a9c17291d2a9ef1ffcac94f559eaa3cf28d6c0e50d4a46b2a5ad5af29ee27aaa08d411296956bead78a4b0d5628daad7c6a50d4e28e2a7bc6a313c550fea1f8b8116da1aac55c54b5933623c435589c29d3312d474c95ae9de70c743888f3b093a3bca76ec5dd0bb61b8c76e5477817a029c0a3536b813e4e3a883ce430dea38f2710c71b26d533ae67591071c414ab629383350dd612d427887568c331864956453388d61744a3b8532a0fb) (q (ReplayFast.packedGroup 6 0x6544118d3b1a5e0a9c68b4823864e1c5c4899663274918de282850b131512ce26780d501ea246c4be84b30c6e22dcb4991c72d1e5c3421888af1352242cb0a933112a918de07a891b01aa25f40ab84b30a0e11c407a891b07a2133c28e800b0036005c009905922c618dca1580e70e2a208c4078ed108d222aa31bc0f501aa246c4be84b30016006c07784cf20b2471c457850708e20f441f2851d0aba153c07384e110461e444078ed10c6e18a460c4d0f8c5e0c8c36c874c9833039c28384bf230a04b41fb8d0e8c6f18dc880895e92fb133c454897d1246054c7db497d925e006c00580ef07ca039c2ae854f02a65b2478886291276251c21b8609228e3424234891e9237035407a84b312361454a0e897d125e452c236891f228e24ea4bec1571e21246e48d813102ae5aacaea92f109d23064457897d138d306626785230dbe524c08549c7935227048a3896092fb0f4428e91d10f2a1e64a19880513263e8c4aa491b928e14741e893690e2a50cc49744b381aa002c00d80170026258c48d80ef25da12ca4b1c4cf2111246e0ab892292071b7cab148af8e2e1c544e348978a26103a44ac31102751f5607a84390862258c946895e8e4b2554b5c88fe8c6f119c94640d58faa035407a4461899e3f221e9c46b251904ee38b862f0e91035609d8131061e3dfca3f879d1126410caec907905aa03544d4898b0e2e148c267897d1206042a06ad04305aa576437780d5135104ee392813b07a626a438b846121a6262a1e9c6ef06ce12fc7c680e70f1a3bf47d58833259e3cf431b871707a518de4dd891b020e51121e9c51d1f1a1e242858471103e0f4c77e87dd0f1a203c7a487d1097e0c443a4815f0e8e0d3c31b86d50ae91c9609d86ef06ce22544628717062222dc25f850b10f23e3493d87890f1a3bf41e987d11e92203c3ee82f70e920d3c34786370aeb0b7c2ba413b827622dc38a836708c2262c44b8fdb13511186267970d13523ce4485413b8016006c07787150a1212fc23885610aba1c9c392851d1f1a039c3c4878d1dfa1e447a4881f1f5620cc44283d1259e3cf43978601115e04ec4dd8311274904ee38a897d0a521c9c1b6837108ee133cb8589011236144c20383110e925004230862b027525f636686e312360c443a3413b899e5c64b85813b13f2246c3178cb2915f22b445d8c190a26491a3eac7d5115e25f44198f3d1176249c45b497d9dfa3e3445b497b81ce056465a48af861e51fc457897b2bb241e44c5497b8dbe149c267810b2bb2240e4d190b911d122be7bf87951e5658f41878fbd1efe1e5477e8f8d13151f5607a890312f625f43ea8f8d01ce142c77e88af10660ce4736912b136d260e19c912a8fab25f44bd80f5120625fc3ea85090dbe039c457810706720b0c1298981861a596a4bfc78f1f1925f607a96b9120525ee07a8903124f58ec43c49038dbe240c26797192e16242c16a8fd50fba3cac493963d1345249e895813f1e21240e4c594151206268c38d912b1dc20c2448582d52711240e4c594150dbe483443a890b1062041cb858ee106721ffc26884f9290625540a7862b08724592457d263122503d607a892712fa466c4c1897b12fe133c36f9713115e5c2c48182d51faa48fc3ee497ba83622bc8cd898301ea249cb83897b13025c24830c4cb2ca24184967497b81ea249c1758ff912f5506e26580f5124e0baca0d89812e0e559283bcf8920ed506e098919b130625f4291884aa337506c3c4919aa88b1b8cb8c541b92fa03d44938f49288a22bc38b831128363ed43a3897f12061b34267970aa88b3adc07a9445124d3c9e25f8f2692fb25f4b6d8f3cae13444448156db906648fe77e919b9f1a25ea841c461253932fe23085130c46101a425c51511c90e8632791b881eb03d44c083a112fe32fc48186d305ba40c44bd40f5909625f4291851501ea260c4a7d1c711cb1c6c92340f5874225fc425897d099632fc48180fd05ba145407a88e506021b4c00d856104d2002c28f83232e0e0e7c45781551d5625ec077894f073a1a6c14d484b997e240c1d0897f2106212c4c15083997e240cb089371115e0c2491f897a997f0e844bf8cbf12fa141484189812252260c532c6cf14c9420e65f897d074225fc878897a9b0b0bfc95e4cbf81ea23941d0897f12f632fc4c083012252260c93996db115d32feb8383a1233625fa07ac0f512f509ce65b8cbf04de09cc6c240f581ea260438a83a112fe12f479340f5874209acad5897f0d4e002c00d80f501d60c0c67d43a18742240c8419709115e44a44c1971511ca25ecb8dc50b2d795c6629184cf28795c261d089032e2a158400d8333020e099cb3a560983a25822841c3a1120625ecb8a88e51302153c2b086c924fa25f425cc4b921055c163648ef8874325ec1d0897d0a16133c151971511ca12fc929924f13021dfcb478eb7115e5c24b8295ea87435c54472897b097203a407e82cf07415c5e19b8360ae2b5c444579713a54a25ea67fc631064e33fab88c15128095c3e0a893f8ae1b1b8cb85c529020e50f2b84d1291fc2240ab83c0e712f55c164c1832f120513b627884ed0969439e26090e6ae07023403180d2ae0318cc5b3503d89960b9481e5561aac20492a2ec61d28b95bfe26787029e2b0e341ba8f14adfb1414862849d1d290a2e2c4828aac17) (ReplayFast.packedGroup 6 0x34be4cd8d29a01e3e3268fc7150a3a0f4496e497da982256c4de84c70016006c175899301de142c0738d290902435c4b883a5074e118c68348ff81aa212c0c988ff138240cc4de48ff8326035407a88ff138a592444a48ff832623fc8199041118923fe425855d0aae192c07a88ff01aa53044b085ad02a6355a47fc62f02a6356a425c19301aa03d447f897d109634bc9ff90831aaa347c8198d29135135564bb903312e5212e2918d2f21a2212a697c46d1a5e35544b5899b0a260bac7ec9043116d3556aec88c31eb625cc69d88be918725d44618d3b82a64b9a697d3ff0866347c69490411aa6054c45b4d298a1e317268fc50f27fe266c62ec3750901307e78f95b492fb23fc0c980d512ba25547ad95d912be434445548ff8326035407a897d12b2257441788311d6e23fc62e88aa91ff25644ae850522fa2584417883d0fca594447f86eb2222041c19c895f0e2a594a4bec19301aa03d460f84c1087225f41e8850128fa20c441e87ff0fca38748ff80910c56347cb5089c52c2e24549c98d17117d347ea3e88311e921c5c18887470926588a4bec0f501aa064c60f84390982347c694897312ea14148d2917d05ae2eec480871b0dd644444be4d2986da32e268fc4c10e2a140c9a388331dfa3cac397860106da4ad403f953b234a0bac4b94c1f86da307c4b78cb988ca023c6c54c1f81aa03d40c9843307a20e3460f88bb2a263286404879d18bb0254a914c1f935e0bac60f909d1011307e81989bb08660f441c691ff083218ac0488c1f1a2e244a60fc2eb0da60c2cb2880fd0fb61f0c99243a1a22226da0c9c3a101aa064c49b8c1f1152232c4a182ed01f6317448f94092196251c7f3892e98bb250c465800b0aae153c009839b0b66016c2ef806918bd307e0a988cb12860db400585570a9e004cb0a92e7123e177c03493e90b66016c62e48fd871a10cc1e896288327035407a8193183e141447e4c1f928610f421a893b12464fd465c48fd9286252c367871709864a820c9c0d51286130c1d088cb01ea064c49d843d0b5e1414297883505da424c4974193832622a460f89428327232c4a185570026328448f846b05da347c9fa9111124623f40c98435221d347e4a18cb9928e43c44974ca19196250c21c85b31942251c9a3883521ba016c8734ca18a9e155c1cd85df1196250c2d98013222223f40c99386993320c475b8787812a461a1d0c0f506da0dc41d0893b25aa247c3c3893708da326449193f50a26502c4a384090c02144438a807f2a6a1cba64cc3e5086611b41b693e91c9d1e1e3c3893a983f2a94039478786da4b5464c43a18aba005c0f180d51286132c65c83a111fa1b4c16e878701fa250c47e86d30cae03d42ae8557002606543278c1e8f0f195c06a894301ea502449b843d0a0a1e1a60fc6330cae1474a60891f1ba636dc60f838d0876089440c9528874332e432b80d501ea157400b855707420e6c21d94c103c6193c3198dd31caa09047008213194202cc6aa4aa58a5605621d0c65701aa250c265891f2812347c1d08aa51151347e07a80d50cae502449b843d0aba250c2ab894b0c961c5c317919d1cba224422f8f9326b6248a1d0c0d50cae502449b855d1286155c49790f1128e1c6c1d04cb98cae03544a180f506da15742ab85a50b5a247ca048067126e0f1c21e845f125e248c27f924307a220c470b87ff129632e447e864f10ba4e8445480911a2f0ce4b0d4cb981fa0b748ee4cb78e5a3cac8754cad86723b84083961899031344913497dab3a22b246ec71b0a4e145c92348a18c4e4dea411c0df196d12ce2629180822f071438240d5896603d4411863701aa26ec08b912110663bf409480e71351045e21c843d12c20f4c4e040d581aa158400d81171142099c4be48a181aa045c19a959b26a21f5612882a585fe0d7a134c55d0aae51ec32741178966035407a800b003603bc640855d0aae045c0738269066e5884b5f864e84d31b7c293810b26e6134475b895510624d3208bc00b003603bc2b0826919d212cc06a86370016006c07794150faa04a448580fd0f121e3475b8fab26e6045c19b8151054a32b23eac4b301aa1f54005801b01de3204a0a8cb911ba0c7c07e8da511420cdc0a88cac9973006c2b082691e1a32de34d96fa9903155c00989131316039c6408cf7054e06546674c9d866e5afa640c01b0ac209a467447d5896603540058561003609ac13380ed12fa03943ea891b122525f636f85610a9e0cd489497050585246e12a8ce88fab03d425980d50c6e3f1c94c878d087210f47d5880f0dd2246c34b87d513f244a44df491b93260f4c4aa427384e632dc13882751971035641180d512960354259893701ea320448f83d31e7a20cc77e891b128e4d448fb491ba202039c49748238966035407a8717104624dc262891b1152327447e86d9064618dc994931f12761f544be4c9d926e5c342688c99923e320621c897c983320c4a3e497da17a24ba48dc0d5104612cc49b8329098a3ef48748eb70f3a20c444980f5027639b41bb87d51325208e3a185570aba195400b80f50c760c9c25980131046028448d897d193a0d6464c497d8aba005c0f18dd7042609146fb83591be5246e31d855d002e078c6408d1f048a34a2411c63b064e054441183331a89208e0a8863b0ac2006c2ab801304d2))))) (q (q (q (ReplayFast.packedGroup 6 0x43413484c30a0a064c21e852f106220cc75b8f491dfa0ba40099585135258448949372802709a428280f5021a004c2618193087a14bc4198f2b1dfa03542ab854f0d521c54810878b0d461cbc474860105fe4ad403f92bd0bb613fc2d78e3c8d5314147be89a28b530bb4b7e44ff91ae43c446743a18a4e13fa174c7172355064e009810d01ea09a417488bd032658442d489c08327004c0c9826885d3130c85a95d1138220c475b8fe113f244a40c9c9bf03263c22134c6a9002609a408680f50016157400d855705d226fc425899301de192c4e080e70c763442174cf5b132509a607a810d05d2004c2ae855704d2192c4d486cf0c5e40e46ad8155116d09a6134810d05d2212c4d1426981ea0ba41b683710e4e14441d082690f2a3bf4795879f256a4b94300807f112e25aa134c10d238e4dcc19a959b02ae09a21d0c7150a2214744d491b729f2222c4b585130e490ba67ad800b003603bc00980d501ea0ba407394092982257c2d6843b228e341c231897485d3002c00d80ef0026043406a80f50aba155c425864b05d222542668e872d1e0e844564895a982039c6868d110b5a18bc4b042e99096142c1e8843705d250244e3484b8a2a148c4a746a98aba004c4d5810d01ea002c00d855710961aa432589bb0d9e18bc077898b01ce474c476830119f11c96288836d06e23bf4795812b2dae1cba174c51d0e2e5b4a009c2e900261c94425c9b71eb6262a392c10d05d2004c07a93f512de1aa44dd86cf0e2e0f4428e898b2866222c6ef46a9ac224dc489488bb0612244c16e934b1315004e08680f509861aa49fa872526e244a4184801321d21e5c75b8fab106251f448091d912d5004eb0884c3115a004c7d6947c8e4b4fd41288505098616a44bb843528fa4a6441888f91d6e0c0439288c5107305448014725a1d20c241af45a98a0a16a2354cf3d1066141441c8725086a1aa241ccefd06da04ac03f953b0c021e7e7958efd0252039c97189a28e4b25d4878896a8d5314144198efd1f8e0db426186a911ea20d47d5882b1062094428e82ff0e4a57a4457945f123238ec8a4846b12bd1c9628288331dfa3f1c1b684c30d5223d417f8c128d533cac77e85050e2a4ad4b11872f07ee306a2d4c6cf26be20c47a48dde8027002c00d80170026584489488b723b2229227fd61111c90ba608680f50016006c174815725e24b9c897846d200e13ac27e854101de129c27f896b1eb6230a27fc15709fe22dc4aa89a3238e3d740a4871513524b24184917689ff0f4428e847109fe257c38a952a89ff0db4219837501ce340a174c10d02ae0ba21d0d27312ed0ba6086825105d204c400b801308da504a174c00b0036043407791e1026203542b0854f048e11b480386c105d207ec17f826706c609cc18495cf11d10ba608682470016005c00994b900d20284068419393261a8c4df410d85d204340c985a9074213fc1d086a88de31a8c65b46a98d52262c4859615283222da354c2eb24d23d6c07e89192196244a27fc82f106620f477e87e52ca23e3448543a1a0220db41b784ff0a4e1bac23583a1099a50f4b8583c501f2015c17592691cfe22da1d0c4ff131657647ad83a1117513fe27f846b06da0dbc26683c500ae0bac81990d7135116a60c982e90b5220bc4198efd1f1a20bc41e87e52c6e264a2d4c0d503260434a0489ab1a52262a27fd03313750ba606a82e9135e0d9e7c0899a85d3043426680d501ea064c4cd84bf05d2432c4de8f8d01ce57643c4878d117e3d247d592cf122a5c2c375889513890ba606a810d01ea266c4e185090e2a11c428e836d06e23e343c48791103e22141e889730a26116c9748406851f14448808791110a3d9a086c72510960a3c9ba846f03260d9ca1080d5298203d428e836d05d2256c4d5899312e20e34238924309fe45c41ba9181106220d472586f121ba205c08683ac85d31c94425828f03260d9c07a82e90c6603549ba846f298216a42d693511ca916ee9ab91eb23fd16a69ba846f12b225544a6924310621ffc07a93110aba005c2ab801303c6193c18681891b663914455833903290ba69ba846f01ea0db42ae85570c963974727862f27cd0a3e0c98725051e212c1b3851705d2262c4c989550b5a0db41b8882f0a0a20cc77e812b0b7646ea174c19310961c9407a85a912b20ba44ad45bb8c0208e49d145a9851e064c42587250b5234a44d545a98a2e03d421c90a900fe189cadf436781aa03d44d789bd13360ba621e883924850a3e39280d51096530407a83670b760a3c4d7889912ba56f44e1899b087a4d1c38a9239106623c477e8f2b1ece1cbc354869f0c060ba42d885a90cb223542a3816f0f3e05ac9a88d9285d30db4728847d22010a3e2b0854f0e4a035442586c129820a3c61a89b7280e262a147c5610a9e1c9407a80d50326212c2dd86c129820db421e88ff12be268c2d692431ca2398441a847d2822437468690e71c7a015c1b6828f1c4e0ba446b897d8482076a47fc0f501aa064c42587250b7610f4a108503107214ba2ddc95b137a26ac4df8993087216ec921472581aa212c0c980f511fe1c944be8d2f1b4a16b44af96cd12a936961758da513463e34849878c9b4b0bacb66895508764b32392c97d1a5e148ca6085150e36491c77087249b1703f4aad472585d61c946aac5ad1c51) (ReplayFast.packedGroup 6 0x2b1456c8fd90e3613e44208aa915ea0b5c5788d3388765b925fecdb700ee1c6c4f5830f1587573c57140779b6e2b0c03b920d05aa03f49348adc80ef36dc5fe830d15861c6c1a38307154601dc79e4ac38e360d1c1838ac305d6388a561cbfd1b6e1c6c1a383070e461c3c5618aa71cd60c4c70a87511c3e36cc6994ac397fa36dc38d8347060e1c3c2748ea7099e369c7008ac29b4f13a475384cf0dbe0c3427885271c5e369c09f81411bed380627484cf0a723a9c5fe8db70e360d1c183872308c603246fa8e011c823b3c6d34e018cae196c32e8e3f2cf238f2561c5390a22426c231846908ae032470089e713f22b5c5678ac30a423f841e887950f323ff440e880505f2302c10a91fe9ae3594c79e4bfd9ae22ff203bcf5300ed2ff61868bfd1b6e380c4f495f915c1380e6db8e030a223cac805904113c5380e186871b068e0c1c3ee8077869e01dc1a84e01861e279a6c9c1591a812ff6186871b068e0c1c7178d931b6e1c6c1a383070e1e13a419c8159099e14e484d80c908ae118c0598f7513ce2b5c567852121d2144404a83d10f2a2ff440e4df79bee390464d822d1b5d37de2d089149be71b7c26791c10af61c2a6f1c26f19f9375e880929f2cb5374e2cd83989b871a943558b269b7747f46d7497581ca25d26dbc71b068e0c1c16f8e2286931c2c267815880ef1c8c1a48da71c82085411080771b99369e3a88e2e9a6737741868d33069602c43ed8da7192536ce10a82211b8a58046494da78fa259026d2c0fb2421366e927848d1ec1364e38d951c99233244b008dc29b071f443ed4d718e360c3419c8347060e38ba03bc1e300ee326a6b5c31d2d09359e12a8e029ac303c490c45e78ae2196c2f383f70c151dee3bd87ba9abf16740c88d4b801a194a697c1c3278d34360a08158806b00d4abd40bb818e02ec1034d0781ce2b7a5dccbb916b533ae1738a58997715242a5864c996f12ec7fd4c77895e1d4c2134c758e561cbc351850d175131ce273842697772eec6398e4f07ea394a5ddcbbb1cb60fcc63b4bbb87e20fdc63a4bb997762ee2659c33b29ea0d02157cceb055e32ec13d8cfa994b2d2c1ba8b6e990f144c28a939e98d31b9c7694c63856e575a630c0d901dd0e061c0920f2cf9313e90e91f698971a8ca8c44978a1657aa20ac4970829311e0a8935882b74fd4864402d805a056a621c4cb2c5d30d628895b4954b04c45524c3188be5c0a380c5070e011f4e19187d2983312fc8c24b05a7ea57324e3c5711c1915de16892de8967140425943798aee0de24e2c6df2dfd270e25f969e809300cc02447a98a0a1ea24e0d379002526fe9f78012937b027ca12407b80f6541a4d5d3f3002526a607e946a92ef147cac349758996549a4b9c51d29a125c616894de92df10dc791495d8a0e49e24adc08f2a6d25562609574929f019c99d494d85d655e248cc5151f050de60168378854f0a9c7084915a5a206540288ec8839734f469581b9122a072c61849159a5634f40d08d18920311747a348ff8a0a4e420adc5772636056a3bcc8ff0ef21fba47fc02907ea021247ccd8303563582478c8f111f23a0c0dd81b9188523e64788c3f1b2e06f46d348f191e223e40d181a5189d23e64788c470356378a478c1a10352069c62541b1836223c46b581a1035235c20d8c8f9036206b40da8d9a91f335846af81bb1acd23c60cc819f160915ce2b993a691d323a46dd8221190d23a610d821919492396472821b0432318a472cc690442318246ec1072975235e26285051e7a20cc41e8f2b0fca235c5948f670d364694b1b82eb05ce27e459391c314c1235e2828f3d10663bf47e38aa1107a1f9426291a52c6e0bac4fc9657164d2356047862308ca32e434383870199136612a832101fe0b3caf5839f09b25a72467c78920f92316198918c918703ec7e748bf897a11c428e838d243522f62529138915f1a8c7fb48ad900622349a148178da603f440b48a5abb620ba44cc63b233d225e1e8851d2865225604780f49097055caea479f82ae4bc2241c4bf0a161e542dc963b09051aa628981531d4d192e26296f51ea64d5a27fd5fb2b8511de21a8501091a126429791eb226d0f2626091ff0ffe30621d0c4d107850dde26883c884d3025496541238b62422a086c84311d103d61b6837108c6144c20440d58a0a1e1c75b88312655004e07a80d500260e844de8477135e10f40868269024622fcb0889c50c5e13141bb88311e9257ec7da8091271e245223bc0f501aa004c1d089bd021a09a409188bf2c222714317855d0aae192cb478155099a25744cd836d1a960dd49738972824709a408680d500260e844de80f5024626bc282843d226242d441889c51d6e44a427f4123802e006c098812304d2043406a8013074226f407a800b06e211dc2ab85230a2a212c4cd80ef1d3e2714073862f02ae32ca1d0c2690026043406a80f50d520e844e291d11d6e20c43cf89af0a2a44ba3cfc4c5224251f4218929d12e50e8609888dd10960e844b989af09fa4a9a354c01301aa22fc00980d5021a09a435489150e4b0ccc0a884e31eba13e459246a981aa004c08682692c2227140a88f1d11e20d9e123940284d3035400989c3021a03d41b389af04d2266a27fcfe1122909a623885110e2a147407391010f12207c1e889730327055c973401381ea)) (q (ReplayFast.packedGroup 6 0x27da0f9c0e50e42098c387833703e6095496c8b2283e7339466a831f16461a5c108880b0fa20bea085c4e91d4e0d64085410d80ee07cc8e3833709f203c40868add01ce340418f96ad1545043603b83b10dbe07cc1268337154e1614288872309f213d438784e9098a3cf45fe88331dfa3cacac2810d02563d9c3978acb00fe1a6c30088f509a2528c38148f5881e104410396011df2053a1d8c1f3049a01dc8e3858509ea1c3c27489e70a22131479e8bfd106620d447a8efd1e5620ac86e812902565614397807f15c21804207840d06e610c422f8abf0b5a0ec24f3cae91eb62b72126c077238e09342c2851115ce3cf44198efd1a0e04a20f9c1f3049a01dc2c289e702ae316c4f28f3d10663bf4ac289e298b7055c690922518b534ae042877b8ef6587a62dc1570a2213d438784e9064a3f2c712887f0f2a04447958c5b25ca1cbc05b80c5208e2b32690d22515cd279e0f989bd00ed07ce553824d00ee161438783090ea2279c6958d791a82356c32d8d5903e608546904d798a220d647118e410cbe196c71d872f018a220c62c878f22d9279e6bc89e69a5734ac1ac8df49af31444683887e99cf0c7c19289da821359646c7826d1c21040e39086eb0206566c2ce8191001e0424b604af18a2254843c54aa7848a01da085c4cf0a4e1b7c3998ba7021523d65688f5b159509366738aa700ee093447a8af1238e161407288430f1a203c34b8d79262a2c9a6bccd79165e0c7c6eb4ce7954e01dc12688f5238e1614387902d2612132c9588b22954f01dc12688f515e20cdc2c280f119ce2a9c18f8ae101ce3402673cf5b198a2a82668c7210e463d8c9974cc585ba49d2578c077049a1614390870f11ea098c6738af12886210c3c4878d0fa2203c34b890701ca059c0b282551fa633141118cd095e301dc12683372c4219140098af099cf01dc12683372c4219140098af100ee093419b96210c8223d40b2816311b6091c67388c70ba6522a673c31f05b235fa126c0770e42093413185850a2203c46738da7294a039448d8db3a5b227d26d3cda7064a26ac12387210e361c3c87495cf0f2a239c77e8ffd1e0e04ac17c807f03ba1c14a6586c89b4f26ac390889f13c63c1c787870499cf1c6c27486c519ce369c4ed89e313d20b7435180e719e9369e6d38aa724b22b826d3cf5b15423d7c8978adc99cf1c84131871b0502039481e84d9164e370c43c42818d8a56bc0728ce719ea0b94703424d80ee0cd415f80772b3619044d583350dd61c841408109049a06440814c919bea326c10c8dae8f7f1a943558a8a897329547ad8a58849b01dcacd87211ec60cd412685bf192218740b9868d018a076a140c9ab09720a043df94a50b091efe25c858509d21efc7f78da7254a2b826d3cf5b064a41e456e47bf897201dcacd86450c8213a43df912f09a51efe19a86eb09e2149c9568ee907320b240078e848503161414089e91eb6278a25cc0772b361c847b18641066a1bac391871b2cea3c1c74281030e0a003c2c0828b03220934ae096f1018a3242140c0770b0a12e419a86eb0d4a039417288430f1a1efc7e08280897301dc274912f0b0a28fc25c8a36855b0c7c0c082ac9acf188c047840c85830b043c54d1d9b0e09bc6bd4bfd88863a3c972407780ee34745fe4d4583160b1a692d25d0b093476072871b060e59ba671c25501ca03c46714bfd97fa2ad47c08ab297fb01dc5fe86df099e2acc8da88789a2b210c3c68fab105646b25fec71b0b0a01dc68a80f101ca2ff268acab91eb62aca648c23f06c52e9e390871b24fa37cc3644b1188723d0a578c72111ea098c19b96211ec61c8c27c8151188e09440a592fb2c022c4404594ca91eb13e4b5648cf85ca03a43538cf48f37488c405475b8f3643a23a7ce0b1bb208541108c908b0b23d4467858501ca1d3c38d8ba70eb6290426c8b31066a58845788bec8eb7055c3a7959b119e161438d84e91d4e14f407886c5094a12dc3ad83091a2a0b941678b3a9a2b03941cf95af19e92e9e46785850e9e01dc38d8b770e36283c07d84e91a2a2e04b1084cf22960c2429c909b169657ac231845716fa143c9088ba69a2b0394578c4cb05ca3a22467c74f0b0a01dc38d88cf060e492438d872104c62c24ae48d66919f471c2c2874f26ca0cdc38d96211a291d3e47a871b15e2161468e8bd70e3626cc4db874f0ea21c8427c84bf20fa233c43c878d1d6e1a6c7d58fcb249e29045988107029e1c1408192350b9e4ea268ec71b11ea2bc42c28d1597da132c8138bd695e31614072875100ee1c6c0788af102ae3452578c4e901e21614072875100ee1c6c7538af117f934564a289470e662ff63628307287e33ea47ad3650b0b1c6c47a8077157613e42c289eb0e460544b56814b1552580418f8d1d048a349410a820f1a8a47f468a4af182ae26f2561c50510b926f612283628b0b0c942c248f58e3601dc55d8309066e27ac2c2c71b158501de38d8347060e36dc03b89bd15d616149da89ea8b0b1c6c2c2908f15e1161638d8bfd15ea161419c8aa905aa03f49348ae28b0b1c6c18688f50e4223cc783872309f234fcb108f630b0a053c73c84a7020e0984588869b10f22b8a2c2c0b301620294b00868d0b0a080a5fec71b0e1e20bc41e87e52ca2595455449bd9b6e01dc38d84e917fa054c2a289bd1d4e) (q (ReplayFast.packedGroup 6 0x2f522f2c2511c4e0c0c0b180070c321ab431080170bce1ce434d937b06be0c240a88157225216942f2868908ca11ac306871f0e7b2f645d48bbd2c562e3a38fc9c310163adc8748a2d14421c0450a460d978e18345ea8701173517961288e270606058c00386190d5a188400b85e700261ce434d937b02a2055c8948591246a195439e8f450bf613f40b7820900fe029438f8bc717aa28fc2f287950f0d1c7e38f89c3102a1e44b4b471f97b22ea45198bbd15121e1c28f8717012a0f44176879517f6207200bc4590d1a1a242c8863f0aca005c1b7837103c6385c05282088bcf389c0ab80070c424dec96983030e721a6c128835f06121ab430c816302a244a400985e71e8a119490092350d11179e28285e71e961c7c5d88bc5254e28ea38fc9c3101616e475b883321d228c4a3e8a288bcf141430685e717822f3c51791d101ce4a4a306cbad045a28922f3d47d086a20cc2f2885d146d17962dc89c2845b270c78990e880d710fc47f40079c4e0c0c31087390b12001cacc8087011605f42e9858902fa07140b195ab26463ad47908c690589001e1288e270c42061c181873902a2055c104806b1d7a52aca3a8003000a001c3a780b308d63ae411686530d0908b615183030c4210c410483470cae1c9c33c81e30aa6179438f943903222c9437784fd045a179c306877d0f5a01b461181a718cd1eb664181a7184d1df6645806d18d518363be860d1852068c642477d83720684610806d1849179e3d687cf01ca179a306c06d11c908b6116877d0c1a179e11e87af105a179c472477d8c1a1df461681a3198d1df60dc81a11855183663c8cd6845b08b43be8c791bca1834635477d91d2239430681b903423102306ccdd0efa2154637860c845b1eb411687cf998637723d6ca5710ba2722116c23d0f621ebc3e78777045a0394177474f84a239120c3c0c52c121a32035c2a31c4e0c0c1288621041217fc7f581970e7244a41a386571c8a02cc23584591d76392434281c50ba603c49918eb503c601ac66c823d0f5a1ebc3bb882d045a23942f38027010a23a43a783f701ae09bc62981871b55179e2f3821b043231f22f3cccb1992179c666422d845a3374472422d98f6331c1168cf299bb009c637808499b331e46458d97045a379a661ccd904de376263cc0f11caa330c63c822d19b939560888c489c9317ec33c94c50ca9391606693270d11389e18190029c3b3ae41624e1788b210a270ac0e509b138468618aa09c1b027ca374e0b80f2051a703c0f125d9381619495ce9c071b8c77c82c69a3b17c433a8ed89983583468e8cc09c031a6c78045958b2a177a6fbd5e704ff09fc13d827d198109fe67b827f1b0d36c68828fe09b1f0b9407284cb2ac1176e2bf85da9a631b7cb3f4a998b225a0245ec8bd20b129ae176934a94cf03ec26288fe8f7f037ca344103a80a040a25cc6eb020e0b1c59093a902990d86812910086af318444642a7864e21f2081c10306ae35020f3c5172b4d04261688e04820708fc119836103ee0c0c0f38a6b054e237425c8103277a0422081c10322990426b2c8d8f021209ec13c8e49051a340225cd6d913910a9e1b087bf118e294452c84b9063e4c740c696591b62098415347bf8f7e299c25c931d04c234c23dfc3610f7e2a6418f82d12cb11efe36287bf1ab929ae11f8d471ad629ac37188dd277a040c3ab48dda63a041c0a688dd2d863b0a6e1c10b292529ae193831f14d536de4e9832b14c535ae36f810b0ead213e2b7884e8bd30c748b386d50dae124c388851f0a223c5c6b596870f2a3cac40e8c350bd215bc1f7884e9b4f59ac7da4d8385a243b24eacda713a6226e44d89ca939f140c9728443241122761858fd31b060b2a44dc503098a03f444d89d5113a44244ec489d898a1b7c4e880e72b0a21e43c68efd0d363eac40788330e0e0454850852f09a20e944e7489b81fa140c38a889b113a1b4ca978f0905ba20c441988350d3a1a8474a87c30fa23bf4795882b1f56038407192b50e5e42ac8c8831f05f20ad403785eb008a36ce2c791509b4f369c5318f8114c1369e19095532b9e2a226cac4d51d6e1f6cb1b4d79847227e225cc6ef1af212e452d4d799af235fc81e89ca9aff0b4428886d3099641126bcc9d70f9229a26acccb90822256a692c6890d1a19041de4d218006092c0ba92889a273d9434b4ce58e2647ec3974ce3a0d219a266ac5111f124f92630cfab1352037c6214c5b861e0c2c4fd46ff965e49945934355965e39b459342d785ae0d5437f4ba784da09c46ca4aa7abca28ca47ac0f118c20a6244fc30d063e0c944f6469789a21b7c88d4585a3de1c122b8c45522c50da6075907d1d263b42015c57100560da21d8c3b114be0b7453c43b185aa0bac53340a1a50e034c0a080a0850315b40db8e64849b145c20641cf8afe073c2ee421189a20f120f9c33702a25152086c0e51a25042e03b810b021a0cd415f410d821601dc08688db063e07cc4758f3d10663bf4ac288e683e7471c44f95cf11cd0436085944302c615440b487210e361b24139410b82163494086410b821a1614a528077021603c4086871b01ca07cc8e38ba72b5e4bfa0f9c10d00ee042c2c284f925b25ab4519410b81e2043455380770b0a07cc390826301e201dc2c2871b238e0a046d9810b19c507ce0f98a3324a6) (ReplayFast.packedGroup 6 0x52fc349c2ff0d23055c6a04643a89228ea299c43317891216911887a86f310ec1768ead02450b860cf8c3e855f0bfc987427b89b64722132d1c909b64732091c4c900b6048a0c3c6310c662f420bec2e907a2509a079c15125cd0346319885e813b40241bc401188b2027c2f28187002209ec068824f01e605f404e8265265a0abc33a809f0bca4cb412781da855f093c04f8459019a1794045933684cb093c0b3848504ca02dc1014265849e4d542e986210ac5027622c809f0bca09ec068824f013a05f60b181ff265a033204ec0d1049e09ec04f85e502fa041c04e81d503a619d49968693107d027604f817d01a2093c2f2845902ca4cb404e808b019905f6068824f013e04fc13d85e502fa059499681db0cea20fc1cb819482fb093c0ea81d30b4a174c02b932d11b63b7c47740d1813e04fc13d801102a2061c2f284592892092406880f3055e191433a93c905c205f413288c711fe229483a86b321990abe0a8853284cb0abc48b8265299114ce22c809f085613d499a90a5067903ce07680f3006e03320bec16302fa5262068c01102a209ec124809f027e512406885330c8a19d447b82e103224f1c00194990f5914ce083809f027e1164294842b209220fc34584ef094612bc1cb85790b2a14cc383413f8c86565a068c1870022054413d8249027e027c08385e508b25124487883f1c2e191433a84f7029e253417080d111b248bc3488e1c81a31c140688e22929b064415b800301da5264a4b490f830e092404f85e508b20e5c08384af286e0074299819102fa0abc079890e82fb00cc487413f802209ec1248151013e1164294861d02fa4cd42159049107e1a2c09f84ef09ea128c2578397072a165485287070a66027c19e93348a673ae4a07417d8c3a1884a2486450c8619d429982e103224f1c001817d0f5914ce47b8a7524ba29ea170c1b111e200cca4c427b8022061c13d853304921164344894d013e116406689570c7e0b824abc0392c0d2536061894c8a6709ec0088187049e14cc4a6c0b72c120832299c24f0a6616260b2816303a514ce127809f08b209ec2f28533038a243a299c24f08b2061c344863f261d12160b481631aed0f8e10c8c7a85c30924987427b88b20924346402f98b236340db8e3c8023027c22c802f0021052e782873881a30b7c13d4011813e061c00884b11c2e13d427b81070bce052c1ec84e7095618fc29483e28023116404f85e50b12179c3228187028e13dc7cb8e17095e0534008824f286e0d9419e4011802201a40688251286e0cf20c3c09f030e121422c85e50a660b842c4802f8492034401780ce92370b547c7491785be0b3c52f490f813e0334045943b020a536247fca5b14ba2944b278a52914b296452e8a5114a6229452b4187890a14cc170809f0bca116418382490c42061c99c93350116194c0668033040d061e24283070c42092429982e1013e1164a24813f0f9e23fc0fd8187019923fe19e8653060e188412485e5040e02dc045943b01da02741cb8055056e33043d688f794ba294c8698a568f9f188412484590d1114ce754830685c312143e782e10a6523ce26290d88a67059c0b183070492188410342e182c6059405e80b703a6512404782e111be4d9449942e191b2059417388f311d626e44b682e10a1e03944d690d50a66016c4ab48f385ce3d449b288f691b3232446c90d311a11f3e242809f0f9e12c40838e1709ee0cf40a547cf813e051c0a684f7067a385c349c4af286d121604f85e508b209440a880d1019e00bc2c485e70c8a12122f3c09f08b210ac41f84f72bbd162604f801d020a508c4f0448588b2027c0a88251019e034401780ed26d609840039449090a162447588db218623da2c4c0e5123649744874485922e23cc072891a87c713ec1f1864520060cf213dc94d19d62ae213ac2751c1235ec13d8e12877f1534b57412785ba2a82003c251060612141df81630c4208240458739000e4fe40a880bf0bce029434485e528c6049ca3a86bf0c7a0d12093c251060612141df81630c4208249fc85e70e72162405285e521be2c9427e959928c60c2405f815102ae023c03f800702de5bc40e2869301e21b1c3e7869111d20d149028e3b024e277c4f24127a5a63f2c75b883121e6049a474cde31c1d09d65d38d8704ea38aa424c0450b1e2122472cc9b0426372c1108c888bcb0dc42f2485590aa370464782251b3d215664d882d842637323e7cdc7192a08946d447ad8f5a361c6b981b918751eb63d68c51035a31323d6c1b324411df61b78371084e004a39ecdb70e791d3e4fa931513c51cf6544934b13a51c7e2838cb6890b001c181825106ca05441af86210e72059c1a289ab1eca12140f785890e3e078c7f9800d000a44e48ab86410d7e061c0be8e450cf2076238fc3030c421ce42c482510c7a4c8c3448685227205bc235910c890b0c0c3108251090a4c3405f863d0d11183634485910d19179e05f95990b221a222f2c36f1c2e004a003c0071c4e0c0c1288621090a081404380bf1a35134e2698ee888ff002400c80ef289d049e87487951dfa5a5c09380e515b9005e19283271485001e713815102ae0c0c894825102c6001c30c86ad06be0c24310873926f61a6c00b85e70bca4804a8f86850c5618344e1880b1d6e43a451f8a2d144211fc50a460d8e7a)))) (q (q (ReplayFast.packedGroup 6 0xc7c093c1271c4925ae9b28ae48aef25ac2bb89c50aee001c4ef8b29165643bc59349df8a564b4c128800711ee054479e90c301fa20c45f18be50f861f4418f82dd0da61c5415a82ff1a4523de28290f310623adc7a48fe1264115de29592d3000e14144ba88f7193a15dc87988311d6e3f844e4d3651541271612884650c4632e40478d8505fe08246928e4492d7001c4b6897512d62a845728ae30dbe042caa989ada5ee278a4bad3651c2125b617f884c92d74c545948b2b294a1b7c08592f70e9d186e08591f48c23184430d49698c622f6a4b3d2070fc525965958f591651255e7df8be48b3717ec2cd865486a335e41a8494d9dfa3cac095872f00fe51e22bbca3913ea28dc2bb89e2923735bc382490f9d7e1c12480cb6f15664b845b648ff89f23b82269c6eb020e14a4623936b2d5a465427984d291ef2f8c57292e117c91a0618086bb1df21a02477c089214508be26280fb20f245fc477821d045e439458648ef898a03ec8bf87870122111c58e48c79fc228e2452c317123521dea4e90c514c1217e4fa924f13c521361288cb90c46256c4808410903303c459396f715c10d3640c8b51069a2ec413d90d31751206640c8a1f02a22132340c6e321721a0435d937b0e0a0d7c16384d12c4e3f32426c34d176209ec5d48505109a29945d6484d9032287c4268b150666041c13d8ba9098a0d345d887172cea094c42f8baf10ea20c43e892a890bf041c19986e3058e59d47ae811f029a57dc1b18eb9166d213613d8ba9069a430c5d8481984f62ea41a688c68eb70cc4b194585864a1d6a1a6c34d143e09ec5d48585244a2eba3e4c283053516161a68a1f10ee2d448948b1526e20c248998eb7106203fc13d8ba912d6259c2628585175a23bc5d58139174a4c548908acb088a53ec5c34585869a287c43b8b5122522c549b8830922663adc418827b105e2ea21a6c34d175a16145a882eb04f62ea426191a48b0b161458a834d175a0cdc6624585820e1bac0a88fa0869b25ac4b386df069a2d4419b96210eae13e439187210f92041c0a782c71ad616749d48f710b091f2613d8ba9069a2d44b088baf0a060cdc36f875712d6259c58a8d6b224a574c5d58b87088a3d0c9bb8a82869b09ec5d4834d25862c5226dd1251ad50d3619c912b175e1c5436f827b1752041c6b8427b8f92136c5a8827b2d9e2eb213dc7c904f62ebc26d8b51069a287c267853d114a2ec488b8b15102f0b5469e47c9869a054c50f44db89b62eac1a68a1f238e2ec431887c9289219423e4c34d143e05546ad44db869a287c13d8baf02a651247ec96152baa11b45d284eb170e2eb42a0838d098e129c0a481470612024426d8b51102e217c58a44db869a287c13d8baf238e3d745d892c9162a1c4431d91cd09b63fb21a6c7c915060d345a8815725e22e1c40c8bad2baa458c5d5843108ae16c47948ba490331f24541834d16a2055ca4747c9869a2d44125815706c60c241a68b5102ae09ec5d7965f280a2b2a3c9c7152ccd09ee3e48a1f069a2d4413d8007175509ee3e48a1f069a2d4407d87931762147c28a930102ae5aac8a58ba520b22eb45c3862f08760e3425b86cf115a206426e827a8f931f24b718bac8f9321343e490d11755213617582dd05ca2d4458a8acb02aa57da3e4c79317621b3c28a94490a8a2e945c3934111591e4e4b58967109a471c9169129143e2eb458a87930f921a6c56583012be1213638d8b5111ee287c7708b15102f205c5d8884d121e2eba426c6d9062e23dc50f9449174a5b8c8688bad1756213477892c0902f23dc50f815311fe2ebc77d96e3096e13345d68817170d23fe47f88f7143e58542648b8690bf23dc50f815310be2ec419c8917861a351a487c8f7114a287a47fc8f7143e054c97888f7143e054c42f8bb106261444a248ba5170e205c5d695d522c62eac218823905aa512c966869b0b4a271240bc8f7143e51245d2838d0a3a054cb2887db180e205a47bc34d175221dc463d0b5176121de1a68ba9118e2eac18c823910ed23be4b5896723ee57d4689862b174a2e1c04a843909ad231e1a68ba912d6259c47784c5175a3dfc75b883110ea2ebc6898b87069a2ea44778bad01f647dcafa862b174a025421c84d72b290d364b5834d175641045d68967118e2ec43a08baf099e144418695eb21f62b2a463c34d12ca25a418e88c7175e236e8748e7b0bd1231e1a68bab208243045d6434d918e0d345d848c791ee231c4438bae869b365458a834d11b62eba47bd161162923be1a38aa500e50d364b58967203e1c6c184834d17561d045d6897512320c14565434d9efe3adc3ed8239288e2eb4b708acb05be0d3246dc31901f6597c56588db2a622eaa46dc96b12ce41045d688d9899e43ea463d033175a5b8456580f101ca0b7c67b48878472221a42fc85f0c5618c431d8bab0bce2e92452c85f289218ec5d2485f8e22217c5d48153063640cc8098bad047257545d5485f8e223cf44188f4906361d22321d54f112114ee22b8bdf2da22ec42a084cd172e11046a9448597ca1c5428884851762144c1ec84490a76128c7528091289228ec8c387951dfa3cacacf448597ca217c95f8bdf25ca1214321485f914a217c5f148a588ae458a42fc51317622f9442f87150a223d9c43d848514760554a248bc50a3a0f44603881e90bf) (ReplayFast.packedGroup 6 0x1bacb108d6b1dc25acc9bb84f92752053a050c6eb0a4e1c6cab4913b01421d5a485c33509b5242647f88408bc7259cb1b43dd846a2a2a050c62308ca09240478cb9049a21dc34684ef07ba028475185e2920f2f9485a8a38920b091c17f88f79ffa1b32463c411040d226e17f894c90ef11943118cb9070e1a32431c28305391f2651b8a3b2066281a3dfc96b216a278a3ddd2910f751d8617f86cc8e7f231c59446cd9e563bf438a86cc8e5b2c9c7f08a368e4b27e47f08a348d9b440439687bf14ba0bea269c8f713ea42d45954127aa7a0a6a000c34d0002049c26986811e7a20f43f288331e563bf44188eb70a0a3f2c3669637140e041c19c872516de04ac38a872f00fe180477084e909ea13e420688410166053a392c6811e7a20c475b8fcb107a1f943669637140e0ce49b28ab3106a20ac38d912b16da145c31383052b061cfc9148a728d9b3cf44188eb71f961bac51a8b6b020e0ce41868f552bfa0bac38a8bdb22562f72340cf3d107a1f944188f490d0258dc79a8b708d032f7c8698b6a89a70004093834d0d0244a437585050a56056c9b28f3d106220cc75b8efd1e563f2c36681072d660cd437581072ae24dac00984d28d9b278c51b8a3514721c5495a872f00fe18046c282ff13a20914ac9415b866a056a340d3651e7a20c475b8f491f960afc199837b0d021b345f1937705fe2a3c368c2ed1c451b3679a902b0d9e2f6a340cf3d10623d2475b8fcb057e0ccc08388330fa21414b3a82530d02112c31a82fb03ba0bfc122894c8c6b2f7479a8be488971c5c38a8be486f725ac79a8ade857f28ec79a8a3482b735ac17f936e824f00041a68127057e277c79e88311d6e13143758fcb08960dec18691a505d6265c51b815b020e0ce45f087152bf90dee2258f3d10623adc7e588351f5620ac4198f2b1dfa1f4437585051256281c5b6815b020e0ce45b7812b0e2a1cbc03f860106f60b0c121828286f724ac4978a73219e2d0c22e840b06f6184619c8cd11dc115de2b787152cb60be4b0f81e12555112e9b284c515c25a8455942bf8a560afc96983d79e7a141411783d727123f0c1758be287af2dc47a58b6c857f0afc151834d08963cf44198efd0a0a04a407080df1e5620c43e884c504d6146c11783d716e22f949c487150e5a596c173869b04a62a3c0b7829c87af3d243e8871720561d2417c93a505ee124c36a863503be096c40f876107ad112e371851727ea15da15fc96b26ca3cf47e18ab2824f049c22586eb22520cd4acd87570c8a190427484f50e42004c15f86111e7a20c44198eb71dfa32747e58a39256a01fc7f4444b9e7a20cc77e88311e921f4475b844b1f961b4408383330e4a1b345f18be50e2a3c2488092b50d36037c03f82470c460bfc3e446cd8a0a0c9c8158f4b0d9a2f84411c2c304a6596a368ca3b246228da225c50512d64d945328ae0824f049c9b28f3d10623d244b6896b0e2e0c9c3a493a50c562b5422582471cbd15de85c86ad0d76129ca1b890e845f0c341938b70824f0cd4a418d6b057e19140099124800314141a685770002235c518826b1e7a03f44188833106a1f0c3e88f2b10563eac9618929125a2dac18f812716da3bdc16e86d32cd242ac8c88c4326da0ac415a85ab0b4e00840708259030604e435887150e5e0be430181df22a104e6a998862824f1bbc1a685770002235c79e88331e563bf441887d1218628c41358505063e487c5b8812716de1c5488092b50e5a1cbcb2d82f901c615bc12c81df0d5e4a4443141278a2e1c6c35d86270e6d0006282852b0a3604e4969882326ca3cf44188833106a20dc75b8efd1e563eac42d81271212241459389f9154208bc4fa961116521c5488092b50e5a1cbc350869d01c6038403f86010c0636145308877293a127424986d10236207c422805900e20002093c13910463cf44188eb710663cac77e9365063e287c44d8337024e0bfc9a94127824e2b8244dcfe10a0a231c4f18a37146a1c5495a872f26da01fc3008d851135208e4ba8f3d10623d2441189f910bb3cd459548239e7a20d47d5882b10621f0c28280fd21862f7c5f1936d063e0b7436990ab23222a3c15a85a500ae05fc63081d90466596209cc5050272242c48389f926ca3cf4550883110663adc7a48efd1e563f2c79a89f516560cdcb0886df0eae2ca4274870f09ea1c84ae992b50e5e3d9c03f86010d36103c17f8411270104e641186df26ca3cf44188eb71fc226b452c831f0dbe4d9479e88311d6e3f844d688331e563bf43e8850505fe11fc42e8138935b042c4d64a5d83ba2532411c50512ea131479e90c311ee20c441987d11dfa3cac18f970f17ca596c7b3910104a6208a42ed65b1ece094c34d91f3053504e618f80fd098a268c5ee8a5b1472217409c8445178653ec5ca4a5b85fe0544b8b4a598a2e1c6c180906c943f145c181862728cd15de1a6857711ae277c50f92c31e7a20cc79588310fa21f0c07e86570a0a0d34494892d16da0c7c77b82dd0da61a6c15a82b12ad2061412c8b6f0e2a1cbc17c81e1109d294e98a8ae11fae2aca518d36525862aca516c8d7143f430c9618b7092eb25d44b549df88ca188c65c808f04923d1c3468411070e2726722820691af235c58045778aee0d323a7c9c90a564b4c28290f310623adc4ba896b1fc24d943a78ae1066e)) (q (ReplayFast.packedGroup 6 0x216c4188eb7098a1aec9bd83010e0a18042d2825109a647dc31590750e4a110c3344251a252595c15f415ba6ca13141a68bfd0ec2094456f41178e7e056c483410d89ce13d439d40f380ca03cc04e834d021a5c3c519410d8a1e04345918fe122c21e543cc8bd91dfa216c36f91f71f8e18ac56e94170d7642dcb2b86010e0a13445e985a5171e1104334410d8a1e44a45ec91d1247a1e743c488931f8e2b74b2b8f3517a503ce03280f316462f5c04e834d0a1e04345e98247022e28cc13c8bd9135a2b7417f86cd06cd09e619b87d51ad5045e38a83211b623ccc7f081dd15ba226c3ca410d9316261c04e834d25ca369c43d8bd91d6e3f8451981510eb103ce0328bd71316261c04e834d01e62f4c4858bd9021a03c456e827901ca045c74e824706c60ccc519410d8a1e258c51991d1120a1e52079c09d069a4b9443d8eb70ffe21c451991d102b62f62032c065021a03cc39680070e9e3cf49b288311e920dea3a7d1290e9d1cb69b28ae281e703cc032810d0e5a1eb2474cb2921862f923d6c007013a0d342808be114ca2f92396c0f300ca043439680071346267c79e88311d6e1cfc19b835b048e152c30e817b055d1cb619a87d481e7019408680f31e7a20c47a4863506021eb415fcf3d10623d244a69079057d03ce79e88351f5620ac4188eb725a603cc47483012c224dc4396830920f231844fa48e997c22f7459490ab215a46442d295a3151903ce89492672e2228e2032c10d17ae01940038bd280cb2f5403280f12cba2b72032cbd5060223a45ec8a5d00ca091454180f291d30c04b089371225228cc184896d16451eb612296a4821b0434969809d11d226a4128c2510e2a146c1a6850d24ba3cf44198efd1e564ad439783f507ee0fbc40e8c1d180e306c23580c5296e47b43d68a54935302743b0834c91d302741a6876117fa497456f47618a1a3cf441888330fa209143b04489a51e1e22086cbd50e4e027424488e9146604344b18b2305ba0bfc711410d821a2f524b1c3330fa923a638a834d207a488c56e878910f64ad463a824705fe01fc1fb8601041a47b471a4489869a14343938bd30c124b9443d87ff244628cc0a8887116460b74a02848890e34dac9c78bbd109b0244a2647598dbe4bec19b92f72c4235ac39187588feb0f3c12647598dbe420438585911ee1197e36c82648913132c3698489263113660c08a88821b03c456e86c50912043204ec09d25ce055c04e43798e2e0ca4add41938536082406f9070813b0de404e8d4081e70ccc1ae409d81e60de41f28001013a21345e940f386f20f94000819317b202745e98bd514ba091c07990bb0d364ae41b08b2281e7297407986cd06c30ccc1af419383260f94000809d17a60de44c5898709b2242c1b044d9ab160f9400089c501e50de61f2800106f20bfc07892f515b90de604e83e500022f4c1ac87d5022f0c0c078811715b90d6e668875886af23a44f142e981e24bd208ec5ad0c5e0474174409d83260f94000809d06060bfc0788add01ca045c1ab8b23135a095426c8a33066e4c741308ce886af0bfc1ab8dc317b10d5e18182ff15ba045c0728bd70cae468474e8bd514661b8c08383331eba4c740a682c301b65b0c9b08cfe822f03945eb8359051e33dc34d950b04fe0b3c1718bd516462a2408b8e02820737d41ad8e2e813b02749738157013b02741f2800102060d5a1b0c3e500020d5e59183e50002287c5eb8e23059e0b6456e8a89047e023c1b04103813a040c0ab945a820702740ad833507ca00045ea835706ba523c081435787ca000404e8a1f02b62f5c07992d317aa195c0a88a33011e09141b08a890b5e0bb41ab8ddd0582386cab2845f0d36037c70c82a10cbe05ec7628e1e86c3144438a816f1b0a28c430080df06c10d5e5ea8a890bc20bb470d40f397aa03c4362848915ba039467d409d87ca0004079896314b20d5c5958bd917c6132c16e86d307ca26a488196d1172e2f14b3485ad0a3a10ec1c6837910e2362c54787f502de0eac04e8c089353055451d832112db3f84630879686af0f9400080f312c6296403283571a7a500ca5c8103293a0b64593435782aa0d5c8b080fb206e2c9a1abc9f512da28dc191835680cb2f549698b2305ba4adc7da9119064616942d685af111a1a6c5c78a8902de4fac4d4806511e929664b180f307ca00044508a5923be2f645918bd71f6a0c8c445888d1ffa3cac7d8965b0f16094c34d829902de219c5444a5981e622844b183e50002055c5ec86cd96462f5c7da851111163ff4366835b14b1258e32b83e50002258c1228a8306ba0c241998b1517b214ec51d80fb22062f143199255172d2c5612283e50002258c541835d06664b9c52e4acb83ba51e2545c6011b0923de15f8a391116144447b4a5d94ba2f52541c15702a22f545ec8a5da4e628ca518c2a114620a5a4b1c0f307ca00044508963048a112c5ec8bd714ba0d7419988c314652976288824502a228cc19490e911ee1e5252cc3271c5d28c612985110d360a2c3c5887b11061f443c782fb2cca04aa4d6cbd91e3a2c8a079c0f1260e03ca474ca3b1472468451b40f387ca000456e8ae50a2603ccb5589e324e62b8213ec0f1260d09e67118cfd11d209f413c8e43051636324bacaa1157e2b5407f921092db4c844fa494d864a0afa487c107066a) (q (ReplayFast.packedGroup 6 0xe344348d8b0ffe4d2212bc6d305ba1c5407e831f2002096412b851110f6220c44087c30fa21e3c41582b505f204a47378183030a07840ef80e32b41056e0328b6f16d6056c0a994492c2a4b9c5ae8b4301a20d320adc0650a222c0418f87150da60b74503833b21d21f1c3ca879714e63cac41582410e5e42ac3318df8809f0194027852b00024b4c0ad95d1107a1f94206845bac6e2f72206c04f000210344e78bda881b0194027800102b60bac2958189a5a646920adcb6b139e2dba027c065009e06242068bd517c22f6c3a1888702b61f22206c065009e062420693d717b91036032804f03121c4418d962c83132dbc5b48b6d206a281c0adc153289258549738533069905260c491b10f0d013e027806508b605245f084ed17b50526032804f08b610345ec815b2c2a054c0a4440d80ca16142e48bdd17ae0bac0a991170819172603285850672143c38a84ed17a60bac0a99449177e0c34806851d07a2300441087e28b0b16142769041147116162e48a3489db4b94b23888488b72dac5b78b6916e24b9443d8eb70ffe3f2c50381070672054ca24814d109a2d72027c34d00ca013c5b78bdd17ae2f8482082eb0a2628e4206d4490a8a2f0c6998b94809f01941a68585081a2db45ed8bd517c628dc2898339009e054ca24854517822e4c186843b1a8510362c2834d081a2f6469d8a3a881b1614206404f92120ce408386eb08b614dc770924909f2013c276440d8a221c54032834d0e1a1cb44c78993146a2f4c175815306722104289846321ea13dc046900d081a18d43ee472d80ca0d3438682a30a220c3411c87152c6e39d4aa3944b0fb61f743e88efd2cb60be4880872581ae587c0ef80e30f751c36495892f16d62da4503851308c651242a28153020e210419c8b2116ba2d0c27b814d21ea18ac1c685ad087602440468769081208ccaa5458580ca16145b68bdb0dcf0c3c366c0fb2a6116160328585208240f455945858a221c54151826b064a16147e5887f01ae1e540718efd1ffa3cac09582f90f16077c69546358c023e9a2e4d04116d5157e0328b6917aa0564553453b8dce0b0a269c443087e2e421d7c5d306f705bca454379886a10dc5e943678c3a1724346409d813a18ec3188bbe82932f9429d837a813b4bf45ef40658292019404e4155915a25dc41590dd075e043c7e8406580ca05549fc409d8292001c04e40f39116223c40e8805299d0276032809d01e60d321abc5590abe193a079c51502ae5aac978930101e60d5c5e0927314550d5e38b851f0a1e0f441ab91d1180e53ca1abca35146e1bcc50940f38a2a4c040ab92f12d5603cc5e08bc5177e2e34128ce7725d503ce0ab851526024bc4b558251117a44a49b8862b06120d5c8ff8803101220ac3ce90e901e628d4a828a3686af2e4450980fb29a9094651d8bdf1b4a2e5a0a4c065013a0d3412891c702aa0d5c8f0814917ca2e5422595d528922f842698bc2829309441ab837902925b24032414980ca02741a6815528923f6423684eb0a823d7425384b7028e052404883090e22143c2428b1d1782360c1b38ad4890b147c1e8863b274a222c386888e86f30194128815506ae47848e3809d069a143c5cb8715090a2f1428e83d1071a10ccaea8be302aa47848e38b9709923f6423684eb183a3d7440e8b2b259203f43b2435780ca09440aa91c7013a0d341ab8ea709d63d741bc8bdd16522f947da888f100a471c5f2815528924bc43188bc323fe2e521bcd69308620d341bc871102aa3a9c2758f5d238e5124978863513f22efc9898b908c6b369c9728f1f10b90de60aa91c70a1e2f7c38a848525ca2f1413cc27910f50d5e0328251238e0de41ab8bdd17c22ca45f29297256e03f416e8fb5064616942d785ad111a2a345ca8fb1056a05fca544357813a0d341ab91c728921c4428f809d069a143c31a8bdb13f2515c5df91a101fa0b747da832307a22b7c445888d1ffa20747d882f9056a091417f820f181518d628f850f1b4e2c9ca7c8b1c8a671c44b368bdb177e2e44269c6cf11f90dee5f18bdf178a03445cb437980ca09440aa833309c6471c04e834d06f22f745f08be5289215145e186f317290de60328251013a0d341ab809d069a5c44b368bdb23422b7a1abc155238e143c5ef86090e2a12143978bc510f610dc13cc63312e5091e1238dc305fe517a128c06504a2212c13c43018dbe4e6c2f9427984f20944032815722c6115c9788d4105fe03c465a80e51a0e25d44f1427980ca09444258278857f1c5c461427984f209443a1806502ae458c22b940501e2194465a8d5b01ca18c4683427984a201940ab96ab09d25014a4980f125ea2b92128c09d069a094413c850f057e1a4c032425184a201940ab94050d8a20646ae8d3d05ba5182128c251013a0d34032912f02ae11b497884e91aa6524c2428533172d094604e834d0a1e094413c82bf060209143a188f7206a25a41bc430184f202741a6850f05fe0afe3a18357206a5af45704279947249cc5f0425180ca02741a6815b02ae516c04e834d02b60bfc6e1415b97ca2f7c7b68a3a822f28ec7f08b2a81e727d43c38b1c80cb03cc03281172e1e02740ad872d04a2296c47442519e7a20c47a48333121e1f5431a4117813a056c1a68f3d10623adc9b2811704a21efc4f1912919ce41e2128cf3d106e) (ReplayFast.packedGroup 6 0x207c24a8493030646fc580418385ba0c7c15a8183030a4542117c04f21a201940b5804f16de14440328b6f0e2a3abc5ae851d16da132c23681531fb2585495d911716860d34580838d07a210cc07e86d305ba3034a58416b80ca2db4265816b07ae2da20b5c06516da013c03290d116e21c5c11786cf16de14448d09169111622347fe8f2b1f620be47b3872f03ba1a74350860102d6041c2a3455f81c215da2a3d44904922d742428b4322ee0d3465c808f118d12160a98545220613ac1a68147012212120b5c1e1156608bc5b8892d12520cf458080fd05ba219c95b95ed14e6163c107824302de21146b687a702d5035e45888b51472035c4fa447785be55b2206d42f233d0de68198be484af095c81989a5134e035c5f243538d42211213cc9851312035c5eb425197aa28dca7b8be281e70f4421b850f0c62147c79a871701e5062622185e282b7026c02a413984f24b92027c15b02722f6c027903317bd013e128815b02722f6c02781890e363b844fc90612ca2039468387df105639bc34d83052be109460ad813917b6410451a413984a206240ad813905aa0b5e0a98d3c827304e4128815b05aa405c51b429fa3fe0d3209cc25102b6013c36984cb05aa03f43939651061641843ed87df12e2038c11c87c310563eac16b86fb056a0ac48568fd11dca16ac0c1825902721ac2128c15b009e094459386e7146e4444b258be284a3056c0c4804f053e14542a2815306a6095c1288b0c86a7512428a854505d644449eb8b971a662f1214fc15b05d60624027806506f210341a682eb04720a7c17585150e36407c8a594f5061218ac1a987db0fc23adc42d90e929ba284a206c15b0312013c03282eb0a2a118c1638e87235239dc2528fe5061208e41a987db1d6e43a46aa8a1286f3410c4fa42c785d60a7e82187c88313056c969818917b65a845e941898312056c14f82c70c962f52163c04f02b64b4c14f81890c961b4c16a80fd0a1e5944185906120761f6c3ef80df15ba1f0c41582b11cde42b4129869b15120c14a8b418982b606248478bd48313056c027818904620bac819896b060a388a118d03317b106260ad80650a660b1c14f804f04620bac0c44231820e1bac19c95710e3646e4287898b047258dc18687dd1dfa3f1c56e86ad060a08c469f8deb177a03241bc8e2c858f056c969855f1e7a20c475b96a11efe28da14fc15b00022f541758989130a013c393829f164603f43699651061641843ed87df12e2038c07087c30fa220ac7d582b1056a39bc855919104b2169c2d580450d6221843af854703be1c6417c429f8002056c5ea903317b20bac8218a332222013a0adc29f00ca056c5808b6b16da013c03284770a2a0b1c503854502a651242e48b4316ba2dc4206862b117911de1a682c71a76281a163c5150da63f843cb882b229659a45a1429f80ca2db40ad8b0105ba1b4c07e8b6b009e2da42828f3d1dee4db49578e9510621a6c5398ab301be1f0c182816f053e094c18f82b082b701945b6804f02b614540328b6b058e2dc43679039140e11dc2e4834c82fb1c5c28f817c8b9351242a28b5d0de62d0a23bc06516e21b3c81c8a070a2a2dac0a9944908c615145ae809d0ca22d0c1eac43b1aa10b1e032892f12561c6c80f8ee1061232cc50380fb21d21e5477e82c7069a143ca6a8fc716ba2acc3248647060a1afcaf842c780ca03ec7438b43242254e45ae415b80ca2db40278b690d0201945b480011e7a20cc3fd9365156614140ad871b237218ac19c81070dd60c143568b6b088624bc495823116ba11dc1e895a514e605bc12082c7225a429a118c71b060a027c3248647029e39cc35f907a82b701945b48f3d10623adc049cfcb140d013e027815b01262f845ed8999132a2c9c0aec0fd05aa144438a830b1faa22743ed87dd0f861f44795965b05f21e2c39782590bd6181c35788610a8e1b6c0c282b48127056c0278093131a26445ee89f901af1b4c07e851105d61c547ea830b20c240043ed87dd0fbe038c07082590f861f4477e8f2b10563eac15a82f9256a1e2c39790ab2322011403786a10bd636ca049c15b009e035c594815d0da603f44d0899d05d6132c185965120c225c43ed87df01c603843d587c310563eac15a82b129da59a48559191008a09645ca85a50b4e16ac02b86b11e5e21845e185470ebe07843168093047208c20aed2c317ad035e0ad804f00ca057406b4257a0662caa0aec2eb09960f5407e86d304ae054c7b7823906261f6c3ee87df05ae1bec3e187d11e563eac2d385ab0b5e16b434e815d056a310c8c8818301c601743b785c922064b941a645c992a61c5417c81e1104d095e1758ef50da603f428884cb113e22c445a8cd50e2a3f5412b823920021bec07180e10fb61cbc16b82590d421f0c3e886030b4e0ad417c88290306077c3b143d58a221c5418682392c6e39d4aa3944b0fb61f743e88efd1e56596c17c812925ca1c9206bc04f02b60bac06b8f951e79035e17584cb164626144c480fd0da63dbc11c83130fb61f743ef86fb05ae1f0c7d586a10d3a169c2d785ad056a0ac462191910306035c071805d0eda151c3af86030e26078431683d50bdd1616299964f25862f62299c8d71645056e0328b6b16de056c5b489cf0001056e0328b6d009e056a206c51d0da60b742d6843b1fa2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x354c58d87150105192e2dc8ed08c73112488f41838486060a31ad5d9149518b6b7589fa8c1f1d5c27c88410162053a1aacb3b05aa0d52163c2c7007e4b4c31a4355ad6e2cea163c03f058e0ce41aa42c7807e4b4c28580e70c1e1bac08391110586094c31682c717d918d6aec850b147e18b693590f28c331a6c428460f807e0d561aa80e705aa1bfa1aacf8d24d23bf407e883306a9181e04f93331f2d07260e486058dd60ce49f64603a27218547f9455f991a3e646de43e38ca64c9c705403f924e00fa149c9cb13de044c4f84077890643a201fc347052603c401f813112f500fe1498d6b007e0ce41a381591c0d00fe149803f0abe039c25f918b068e01dc8fa8d6b0e0a470c33d93d507c60b7c17382d514a10f8e07380f11956335c663814107c5157e078834702b2039c65582df05aa276a149c03f0abe180c1a3813102b20a4a2d3c5772515157e01f85a70abe180e4d58f0f0bdf15dc2e3c7050b7a171c7838f9f234d157e36f83472a220cec2af85eb935644922d3c03f0b4e178e36f8107067255c492484db0c8a004a2d3c03f0b4e595c01f45cba4d621d22d3c9ab1e1e169a2e4cf2d10e916ae0b28163049e07522d3c6df1e9a1c148e185770b8e58fc91b958d0612094c2d396b914d2436c58945a781ce375a2bbc169001200640b1856781de0a722afc8b9118248344514555a736145435c87368833155420c455b9f3e47d22a3c60110c508c679582308a6f1f6c1694495a36a3c32242ccdf1f22376a23ec9d515290c4e26786df020e0ce4b8695710e650a4e19d8916807f00fc18996e302a65124b0a8dcf0672133c8448ea709d247d42728dcf0dbe0e042a083471a9a0a4c23e8d5d1a820c1c35e8291190e1c2c78585dd08ef3a8448a8241017702ec0e94293996a03c46a08293238111d626887028833156c32743dd8c4e414a189c313007d0f5e84896f486f3027cad443138626094607384bf1f1a0c341284353813e41aa1a8c5b10ce10c4e19c912b0dbe34a47c080e7020e2fa416bc2c304a60b1a091c43b02450b1e1868dd6807f00fcaec82c7099e42246948a22858f57646948f81147909e61e880952426126c8d94277812a5ad2117d6b913f900fe11783e50dbe039caec803f1e22133ca0e846908ae03241c096b904ee42e40788cdf1a0a08e41ba8a1684ef27e44f9914713dd00fe073912b07ca0d1c0ac8cb501e20cec85c84d1007e35341ba8f811429096e221866e84af0b543c192ce84a31e3477e8fab0fba4b3c1a8422f9f0257641178d29148d08be0738d29147a58ec14740d790f61cba041c3f10e5d020602780810106035c51b822f063241e45ea8f7f1d6e1f6c3ca8f2b1ffa3bf44cd899728fe438c57083dd02de08c40ef8be08463596c13b9100845f035c0408083146e3dfc3ce88930632266c4cb89951332013c32b806517c609442f48be10a2a426c25b847715c20d0431083051232186469f90df0a6e092430641df860a183a06bc08300ca035c0ac84cb01020bac03991a51465035e0408083009e019406b82c6830718742e5868c81af3abc1758065061a035c38d851521965b9ca7a909b0c56129c050834d1e6e05ae75b87ff1efe28ac8ff8a1281af0c34175834f01ae1f6c9118a3881af144406b82eb0cae0d3c3ed87dd0fa23bf47958843025204ac070807f0e2a1e2c39782f9049211b4300857703ba2eec1f291ed040d035e151941901ad020e040804f00ca020c186816b25a62f541eb818322220616961853283072f545f0920d10ea1c54299810706721bacafe416b82d62f8c0c190d117c1060e28887151d5e2f0428e846d02a6546c7ec96152576129c2758b93069a051c1c683d10866024420c8c03104905ae868830d0cae2f84b278b27020e144438b9449178218ec9d284851116223c5c98efd1ffa3cac402910110861e2c39791ff0abd020e0278081010605ac0c1911100ca14cc0408313009e3f5c26582eb1faa1f7c4b8882b15ba53b434d93f08307019426582eb030614cc08383390dd60c348d2834f17ae1f6c38a8f7883073f5c13c416b85d60b5a041c2eb09960c3404193890461020e868830d05d6195c1bc8083069e14443ee8efd1e56112c95a872f07ea11b40a98d3681070de4288825705460bac1a787db0fba1f4477e8f2b08961e2c73a81290abe1cba040c04f00ca2db40408065140e132c7e58eb71062020c5b8816b03062da4000947d1d522d720c1c71b00ca281c757851521965b9c5ae909b16861bac04a84a7071a484c21980a1069905ae032808316e2281c7e58eb710621e5c7d887951ffa3bf41928521125a24a45b78511207a54bc38a92b52202596c17c8b6900fe038c07081dd03c2077c7578b5d012a05ac151818503060d320c2c799100a1e54795879d07a2138424884750832107c12d83f50c721ef41a98730830709248d18cb90c46231a0b5ca0701f624b4494892f12560cec580835b0da609642b38182810701949398a0681030194027816b045e2da40008b6d010244445808a53063e0b7436980fd0a0a132c7548b5d086a51f47338831106a015c3e1882b056a05fc0c08a7327e209240b7869b0dfa075a040c5050a362db4496892916de2404784952f0e2a1a74350883110661f0c3e88efd1e56092495a91010e5e01fc1f780830102038430086050506) (ReplayFast.packedGroup 6 0xa4e8958339068e0d34299850f05264b0c5e983d715b90a4e1a3853325860d1c29983050e7613641634195930e26ac8fa90a50c56190431e8bbd1ee247fc8e1880905262a220c2c15d0a5200fc1a381850bc60c2c08583071ad654748fa90a5028204f43208195193514661128dcc832b0c1c60a851909f65a0c03d800d1b9a0654276c2251b5d0c2e2f183470a6626ac96182d517ae403418587db0fba1f44795965b0f16094c34d8f9d0b4d0f5e07283d688b710a4009418582ba00fc1a686df09da061408383390586094c79e8831107a1f443f2898108b506161a3818489db00fc5e984ed17ad096e304825a82bb1aa44ef803f02ba0f941a3800117a61bccb1b912b0e360c343ed87df06721f0c7d585331b3618b456e415d807e0f9437983e502b9185e30b938482bb1b7c01f834700022f4c4c489850df658dc186815d0fb614cc3e881070672208a0aec03f02b91bee0008bd68de700045ec411386e6044a373c7170e491b7631089190486519230fc62f1669101e2198d64807f1bfc01f42d38a3a480a089c3cf080d00fe089803f0a160d1c25f8f8d09023bf41b987dd2c6e438c5fa8235153632e496a82d3177114deb078010868713ac7d942d386ea2e82149c7e505a5095e31184650492256c65c86870ba21042117cfa9275906be37086dd28b9058675b853682270d0c0b0803f022657641a390c102b206bc188953e835f4304373872d0c3e06ba089d5d9007e0d0c0b0822f04ae1b8c3798293099e118484b91b502250a4e7c082928de7039c01f834302c208bc12b86e3068e174cb6e88790d361c2425393b704a63e0437d8a4084af1b8c5278f8d097e21e477e869b1066447443a8a1d0e5a436cb6e89d8845f0584117803f0dce0d0c32b88791f02593c34d86f303f611848e182568dcf5ae44ff41139386203c440883b1436275c0898a2685270d1c0ac89d301ce21e41738cab0d364df488e8a152706016c617425784ae0a4a279c4f3029d0ebe12183ae86d32ccc0c08a9682c30d0cb64816083f7118484b4161868600fc0b0850b01ce3bfc1b441afacae03c478786e3097e039c28591c3223a3e3424086e71dfa45c44198ac7150214bc16f8d7507e60fc431082490e72319466d81fb035e32f2373ca8721b62e2a30fcf0f0c3e145c25f850b20ae13d47c684811dfa0dcc41991e7080d0da637386fd1e1e0da4b2b80f10c421b8c25f80e70a1644748e1875f24f612041f583e707da0dcc6588e59017e31923afcb8921b62a121b4d6570dfa12fc28596b915462c5c93d848106d20f441b98b0f163e17442688f4e8dfb12fc285848106e632e2373d6b910f22ccc34d86e3223a470c37345cb81ce33f20b0c03f0686172c7dd81608aeb4a444294161807e0d0c2e58161136a26c42ba41618a3e195c285847101ce12fc43c869f06363e340b0927a8df70c446eb46f390f21a7c25f851f0a1611c4488890d06223e3493d84810f121e447a488850df9172e37d96b9097e172c25f850b16661b8c240887906e61a6c88e8b9f06ea32e45da43438de60d0c26796b913f217b67008878868717b4379803f0ebe507478880c9068603c4073823919bd0d0e1a396e106860c34788941d0192539a24ac4bf0dc612523afc6f32dc617b2093c305024d1d668b089f88de734a401f86f30dff0c6c38b86fe824f1c5c188812702511d3e2d082c48e7f023c6d1473b8d7609040b794a711ea4df4398c0612511049e06f81268e5b5764521470d860a4f8a2bacf8d24f60c4438b88790f121e3477e87d11e92203c3ee82f90aea0bda37fc6ff1f191ac618887111ffa3cac17c8b2d1869168625a85a12c891a3e78e8aea8bdb1ac43868f8d06221c5c93d88790f121e3477e836b0fa23d2440787dd05f20bdc0af85758bda1a3c25f850b0e8e0d3c36b85748e4b4e9444b888a82c312043c487911bae0dac7a4888502c21bf68b38c3519ca1b5c1f5884e8d631bf4267803f0a161c945fb95d9097e293c240944902a62f447db906706ea10dc5d18651030e1ac2392c6fd099e00fc28584710e4a1c54aec8f8d097e29243c48791090251240a98885179a3edc397851d291a2eda392c6fd007e133c28584bf2bb21c547c684810f220dcc44292e50e5e180439281531f6e419a392ca290e27118ca9646fd8dfa1c3469490d317d11c363888f8d06221bfe3c48efd0fa23d243ee8fb88dfb00fc69486f28df73e045f846f39f022faa373cb9f21b62a5a35cc7071d361c2a18bc18b03a9095e18b82568d6311a46a846af8c620c6c38896f284af039c25f82568d4318c418d96f28d3b1754a8f466f82163b8213bc757061209da31ac645209118b6182931686ab05bc16bc79504633bf47fe8230858f0f346d740a1871a10cc87c4083812a0e3421d9212807f12fc04182c7007e142c16b8eaf06aa18b431a85152196407c84d8309094e573c0508a1918ba2892316c50b08e23e343c4878d1d6e203c7bf8c19145e0dcc38a851d103e0f3c1e88cbf14490d560418251058d0b5e16b803f1f1a1e2477e8eb70fba3dfcb1b8a4485af020c01f911105ae34a45f942d78106041c19c80e70dd60b5a128c1531211020e01f80832bde03de07880f68107020c01f917518b6573c3164083858e00fc12896b91f1a1e4444288790d36142c25f848127e2054c23692e706aa)) (q (ReplayFast.packedGroup 6 0x571c84b87070d3604ac18e8290825728e44e8883b05ce40fc8274125822e0d1c8608239024a1a6c78b8b290db20b543e38a8d0486174c4d1899f08da57546b78348824b08ec59486d905aa1f1c8e18a8c822f133c09281172b8e04ac54783191efe08d417390148257133c84d84e902c2045c3718125025626ac8fa875706120a4c3158eaf08c20d3484b81948527190431e8eaf099e571c230834d0d7a1ad47b8909723f24eec0b18979119a254433c867b080d045e09290c1099e0a4c5f28b2b022e3ccc5728d81075d0a4e1a384cf1206426a0b0c4cf1e02470c8e08117822e2cac0b08a8e824b133c84d84e908c20d3486088b7116628e451d86df1d5e47d43ab8a2b0c5618f4320830907a242047b880f113c60b7c07281250fba0a4c1a595c7046a2742092c69b08c20d3477e93e1024a0fd42368cee852727d44f182df0fba1e0440087c50696217c82f848b0432107a148cf17151a2e5407d90e905ce438211dcef32dd2470c1738a60847327d4b278a38831314443eb416b811e0332041c12702ba00fc0b58189099e507437196e10a2a04ac8a5908908ae0d3411c808315be08ec5c8408381060a4418e95eb15aa18bc0ca429195ca2e5c11dc0fb01ca0b7c7c540838e360c64af58082847328d44f180e505be08e414e8a3a8473407c18482392129065687495eb0f322afcb768ad481072afc0418ad4831300fc0ae812702d606242678347025608ec18a833f032a0c14717423bad520c3c0cad6e9052221fa0c4c4cf21120d34a0e84570a2a452c4fa8a35142628ac07e84c9031228ec36c89768313284c26491f72d5218ac42f906f23fd05ae01f815d024e06240b58319032a255c5ee41958d9a26444c688db17bd05ae0c483192c7605ac3668bdc82d70c640b54189946a28e40c486af14750626288830d047258eca25416ba50243a2095c4fd0a1e14e4231834c824f04ac093815d007e06240b59657032a0c2ca7b8ae4832b0004282912b2bea0c2400995eb05250626b2b819482d7595c56e8a3303122f6418e80e505be57ac1cf816b0a1e1324119834d1ffe2e3a0c4d5f5031232845de4189930e262c8fb95f51a262c143158bbd053e2e3a093c12b02ba00fc0c4844b024e141479883128313112c0008505031228d20cac34702b20eb20b5d0e905be4052093c127089606549da816b146a28ec4e883110475049e225819502d6141400086bb1dae134c89888331dfa20c43e88eb71efe1aec0938a3a82d71ab428286bb23ee1c6c840862b0e0a12dc26880010aee3c2c269852f106205ac23b854f2d1105ae0b5800088ef141462788b71e62264a11dcf3d04760b9c7f84195889611dc0ca831520f10656000850513ea28d40ca8a3a88ef0d1c0ac912b0612112c282800108ee41e44fa8a3513a2110c4b3908688ef000489583090d765a442698a67102e27d2225c44b17a628cc7df8bd8889744ac1848bd30d9a28ca1f4c4651acd0f5e219918e869f0c24af5412b82ba04ac1a743ad81e24bd44f1434f868e0564a8e431395be0c2e07d96388257057401f830b062604ac1a793b514710d3e9da88b7116222cc45a8f3d1fb620cc51d8f2b23b6171a189c12b14662f5c1878511130a26244c3898b0cae43a43ca879d1e56224c2f48bd91ee6171a185c03f02ba0c2c00093b5069e28e2185c03f02ba28cc5eb830f21d2410c1738795151205bc118412b868e14cc18583130002141428d83470dbe543c38783ad09aa1e5475b879d1dfa20c409595d12262121c1f484e0875b483451c439982f6081a1a7c9cf14690c6e7b891c286270c4c4b289f4862722244528a3a861728ccb748b2285230394550427b8c8a47d20aec03f02ba0a4435496e32d92054ca24874304f6194404e8c050616592c5ee430b8a1e147c38886af177e0c441e8916e852300fc148815c813316f41cc40118132004214ec31b20ca0a72148d0d30e2e0c441488add01ca0b7c14ecf3b069e1274246906285231c5c3508bd30522595c5eb42918e2e0d1c7d285330d422f4c188898713161b8c288824905220d3414e82e7151205dc2e9816f171e07540c582cb177a027c22c823111161d2431586870856184ca2e84f51ee2469a165c63b2dde4e9214ec7170d422f4c188851f201a3cec3ed84931e920b4c40f8749177a0f3c3158e0c852309241888717011e32e4148888b0e924e943158bbd013e2352148c6b11e9a10420cac4432b710616371870882bb0614b64803f02ba06545ef834d28922f1421b96e317ca143c22592e510f602744b9419582a65124b7196c90626585436f8ea709d21d5427284cf0a82373ca8e8d4123821af4148870b0be6164423b86b8830b00fc0c2819517b20d1c14e96570d010b1e21f8f42832b061401f8195053b25ac5ec4195830a00fc0ae81950f520d1c3798be517b2146c2258f3d098a16144188833106a1b8c08382490fa23bf479590dd256a04a43c5872f00fe037c34d860107ea0fdc1f7911d0506207c5cb82c3053a1244184816f07560eb49c481bf151d065601f818517ca1bcc5ec89cf17bd06160ae803f032a0612149d5f523ee18ac4738ad51a260f2455f4195a2560ce41a38533069a0a4c4d58195258657d48fb862b22560c2456e8987177a0b2c68987db2d622e3a0cad12b06720d1c299871b0d761a5c9618195171d) (q (ReplayFast.packedGroup 6 0x16442bf85de8ef307542ce948a8edb3c8416247698e463e7c997818b0675168e25184a50b4648ca3b3cb5516d62d1c8b88b728ecb146464d476387361dc4b01468f9db61a3a2c6c0ab1a810f061e0858c815f02bc31c476184324c9c64d475f841e37321ddc3bb1b991d163b38cfc8deb02c46a046398432326a2c6c6790e89161e0598d4087e312449d486391be90eee1078dae876719642c6402d9b1a10c40168e3500760fc4017969b07760ecca1a43f198b215cc3d387d9290e15f42c38e3d1c861bd4711402d9b1a31641d283f1005a06cc71147458b22074487e473b8dfe38ea2c1c583239d1cc60528d408e5b030c6a047198442390237fc0c91a811bf631c8dcc8df701fc71f820d07ee3aec71a46f39606060453a46f188463a82376d4e514ea08dc5b946cd96a62da41ba8b448d8705046a046b19a96455a357d2c71c791a9e28a94668bfb17f4b0046a1842a373234ec0b119351a3e1148c9a8903083c109821509011a0628695b48cbf280c3048a0e8c730854720462d8d9e1c443784613807e0ca4939887f0a1e2d5a2f6c03f0a1e14445ac45e9807e2d5c5bd8b49228e2d8a2f1d3d11405044e238831502261382096c0e708e21444972887b1106207c3c78813025a0fb418a45a7807e282c6d38a028b1303c4a7e8cfc8aef068c6b444d5841e333a081c1031a810a3619893dd04d109c65a3837516a9027604e828d04e20ca4269d5cf00c912de7759186891349cc5f64271851a02741388aed096e122457c44b7896e019443c95cf0d3649f41908aaa896f2bdc7ad806484e30a3425b827117e2529404e44b789a612dc93e869b10f2019225bc06510f2122425b44d381ca162403284bf20fa1e347d5924f167a0c0cb37428d813a00fc269828d156a2da43618496851b00fc1468e0515650a3626a80f10aee039401f85a7283a430422b828c8b4f00fcb8d8b6e89ab03ec01f84d52e360202269c09d007e2de455e85a71706134c5c28515283a43048a5845708c62dfc5b88b4d16ce451c5ad44d3807e134c55e45a781ca03ec01f82e51a2a363c9a28b8500fe1dfc3c085151d6e3bf4094850f16b6189c31c878716cd15de198965e89ab53bc55c41fd82ae4fe204ec09d091207f225cc2dd15d112461098c9a89130c0c2dd42e385ba276a138c303092107f601f81fd156a00fc55e8ab30a16039c13884cf10f204a434d87891e923ed47808a9c84e300fc55e8ab301ce142c55c86cf091204a20fec09d03fa00fc5bc80e516d212e45ba84d505c629d41388b5f2a7245ec5a98b39168909c601f8b7916d21c5c19393a511163ff42dc82f704e2270a24acb4716aa2d8438b88fc851b194413f8d1082fb10dc0be41fd83fa09f213fc6310c762d820fec28d007e07f45088a070972283426785ec83fb0a3407284d505ca1254b7180f105ca0b8c083851501ca00fc53c8943127e020438b84bf1e1a3e3434d827f04e21e240b981fd0fa21cdc17b90df0612123224ac03f17062dc4267849489ab0394b6f428d867a0a34193964c851b039401f8b0b059e09542d3409d813a135414689e50aee0ccc0838aeb15da1c442f185e92cea094c193818905ee1a6c7fe888b1e6a470c57345e993ce2baa2f1c33302a223722bbcaeb15462bb47da888b1dfa440423bc0e700c90a3604e84d50aee178c5208bf108ee1b8c19981070586094c07287170bd20c9c17b8ffd11163cd45f48d01051a470a2f4c477152a0b8c199927e8bc7162404e45cb80fe2b2a2ded3271c81000e00181710e61169e67b8f911c1115de04e84d50b4e2fb42bb8bf08b4f34542d38bee89ab055c26a45bb80ca03c42e545a78e223c9c0324589a5b201922c2c6310c762b5a2bbc4b900c903de07b80648a673d2468744d59c0e019225cc6cf23a5027625c809d007e2ad45bb8b790e223c9c5b442658876099204ec03f013a27745078a110e223c9c503409d899e00fc04e8abb157a1444388944902a63edcb648ab1155e2adc06bc4370c5e18243a280d684cb132436c8264813b133c01f80e509aa03c404e8b6f2892054c7db96c916ca2d645be84370c5e451c5a584690ca2342a04ec0f109aa03943888f2728925b241838651013a33e226cc4c90e2200fc31795e1071a197c57e42658c5e0e3413244d5807e2e14269d2d916e112e601f8081287e21e225bc6ab0d4e2fe2248cd6100c912363768d44891705bc12181d6810705bc1828082890339046dd8c9a88ef1a3c598444b8026027c2f289c083c31c640f082f8876b0ed42ec44078492023caa443d78a16143c1a643ad8b720e661b98314823b10ec08e434ba41e545439b434981ce2ce2041c8f5294d00fe041803f061a0bacaa18f8c868f188c43b808f1391020e0418080847308e43cc433f900a44da18ec24f0d390c6619c84b880db01b43bc42938a160a4a140c023050100ae1fb802a862b142c60c4313804a271a041c6ef01050c46320863d0c8a004c2b2430f8b125702185c77d2ced0b7e0cb8e46853f13042dd429d85ba43da0c6c16503190a4e25f8480852310cc90b423b8dde52d211cc80502c108d664d82191be900fe01f80830101065631991fe82c30f441eb415d8c3a0e62095ce1f1b8a08a46494127848255da08bc09f1d15020e01f815d024e045c0414125a1be246208bc461099e430408b81250dc6) (ReplayFast.packedGroup 6 0x195c6fa8c59007e008433b86751c7638f41d48e2303b60d940f880a51b9a31c400f806f047a1ec43d787b70fd61ddc2a19661010a441c71a811107ca1d120e1c0511bea316464d8719193637d40e18e3d032e195c01f80210cee38ec1d481ff1b9a07d46389605042b1dcc3d9823c83ff326c1098df48387008433a83f080bb03ec262917e80a3088c02e8c5900a238f46fa802103fe390432e81bd007e08546e681f1038636320ffc3c106bd01766fa8c9b0e3237d464d8223004217c42ce821d0426193402e8e2e80a3088c0ff8e4100a210966fa80211d661a82028ce4100a2326a1f8c0511c8107fe6fa802106be347419a86b10902373202ecdcd066a1ac2011c0212c060174638802303fe3632111c3f1004207ac1118dcc87e30fc46d78df50042083c7598dcc87e336bc6488c9b004207ac28c43c18be21674326833523f9087e3d5821e80a7014c21f843516810ee67d48f0503c90ece25184af27350e9e23c872100521d5a1cdc03f16f50c4e16e8b0284df00fc5ba42118be21644432864f084a08420eac1d503a61644a7540298a4e1d4401442298dbe11d210fce3718aa0e9c71841e5a1be1a6473941c38ada1d7a0e0c03f1265063e080960e815f0dbc1b8845a808b15e40224075884e31dc1ca923280a72d142198b5e808b3fcc022402d8b025892015c6250c0500860108e3f007e00ac01681e51bea014c0cb81c5038638f462c866300ea07bc638823d0f621ebc3b88777264e326c00f96052be60e6c18940759c7e00b40108053038a38f42b4802b03ca37d433181c318b2065c01f8e4100ea0d941108c9b016608f471d87b107521edc1d94075805a008402981c51c7a390471f802b03ca1a146fa86631c4600fc5b980751936087c7178ecd1c1e05bc55b826f26c61b0c5054053804200ac6af8021005a00ac720805319363b0c2a9960080eb3904029c1e500a308846fa402d805a00ac10680750ca600b46fa820d1c820884057402d848200840158d5f048a3904010802b007e38fc028802d0cb218c471e8a7d27824f5400695e2805b00fc1248a76805738fc60b8c15004200ac32b802d00a637d43318e3d038a08a2029c02d0056195c71f8c17182a00840e08229077238f2016c02d040901466c68051004100b66e68e3f0056008410580531c82071c04780c1005a38ea029c6590d1e38f2015cdcd007e38fc010802b00a6065c0c781c1038637d462c8365044a326c0528c7100de007c11e87af0eee02141fa80b31c75014e0298dcd00420fc46fa42298afe06461e093d4831f0814029c2450055014671181b3036a0142015c0210056014c0e08225015e0822029c02b04820812015cdcd004200ac6fa805327521242029c02b0dfa37d2028ce3d27863162015c58d004208a42ce81c70322063c02980511c46316401f8c17182a092453b802b0b1d08a61148dcc8b1f06fc71e42299c823504114869c8b1b3634102820b1c4600fc1248a77036602e462c404d809a15f69e4855f91ca157a2b9c32716f10f062cb93c100a61eea015c57f1db900866d780211bea00ac01083bb877637d2111cdaf0466088c08143b98cc21cea189c3e50df508964168df4815f1cc464d402184820082035c4c100d501162df8754805313ec03c8652804b1c6c98b4021805236bc0108e3d004a16346fa402b8432086c2de8c9a804b37d40d28025043639043968760804b316471f85691bea198c3bf4021805236bc0128df51c7e00fc112802118b200ac0228a772c1618e2022c6650cb638ec1e08e408057008462c8df50d6e0832010c0251bea089471f80af004238ec10d8e410f5a0e6c1dc8e350e5a31c43df8775005500860228225007e1994548821b047a39043d887ad0ee21d8c1cd805d00423a4479e40af9c7e37d41128d8d040a02bc2b9839b0f4a1fb410d8e410b223b1c2be8e35062638ec3788638815f011471f8d8d004615cca9987a4804b37d471f8657004a1bbc0578e3d0b1e15a40d285b50fb21ed46fa81a5007e08f2057cdf51c7e00fc0578c590ede1e843b0c76104111e866fa86b7814618e2057c5d1044a195c10d8e410cf238ec11e87b10f461fac2b983131b1a104471a40258d6e1a3401280af1be900966fa86b71c7a069471f85690d1a195c62c87a12a3e119475d8e35258e00923d0cc591c7e15a46fa877f807e36343afc0230f411ade6fa8e3f007e1adc3af8c590b1b08642c68c9a8edf37d405786888ebf195c022821b1c8208f43d887a30ae636343bf876318e21cb60f7875e8d6f37d4112c1a11c45029e0199474804b0094424406d8d6e0c42014c0a71b5e31c43968249048a38fc0148d8d007e29dc53a81e51b9a01bc1128c9b015a02d462c8e3b003e1f141fa93cd0edd00a601f80290fde1e94122877314ee29d43e28c59015a031c64d806d1c751f16022805d088a1cea3dfc0452c051cb66d787bf0e5a31623dfc1a71c451ef62748eca849b3d1427a824c8ecb00fc53b41e9807e2dca053c1e9014e1d946d747bb80a23b723d6c57f1d8d1e9e2c886510c9a32ec2fc91931d8d067e857969483371e9c0cf8e1b033636223d5c7ab1c660ea462947ab87460e9462b419f8f4e06a40cf8d7c8f4f36b46b181b51b411e1e2fd8ea128a6078a117c163045d1e0e006800500d116662c885990e151e062bf8ec48eff)))) (q (q (ReplayFast.packedGroup 6 0x13a425287550c56184c80d88150ed6187c16e80fd053a04642d280570d1a0804069461f95fe2cd457d4613807e198c59a8b4a8ad3044c01f830516b23d6c1a6453390f2573c1959304884b1b1407888ce8773068c757801311b10e76ab58afc858b0e2c4a7428586b2458c33c870a85030dd428386768177458c22b92f10226133c0d196430dbe3a9c27487550cf20c0478584e51b9e242448a8ea10c9e152c2ee824102de02ea074c06501e203a41ce41a38c3e0bfc0d14225a41e3dac38241a38a56027418281a2838714548a541a3807e070c0898b5b03462dc4140803f099e08942b4887916721a6c5a687070e0a1b8c2eb8b0b05b229f2140c03f03862dc401f81c3058a2dfc0898b5b289258545b391471699070e29581c30139085601f8b391695070e14081c3007e08542488b6f1e822c0210ac1a30502070c2128113050a00fc10a95cf0771109608981fb007e10942488b4312562c0449780fb1cd21324309879714e63eac26cc2d92999109601f80e7084a109c07e9277114e22a423a8fdf05b2184c4e64427807e2ce457d4285807e197414295ce884b00fc57e92771405070e14081a302260b14a24961502a6458c218803f09b2070c5ae8b4316de57845b541c389b200fc07384250e221a0430481c3084e21ec57d853316811a0625f84710a3e00fc4fc8271168e2d8436c80fd22b20c5226cc03f16aa2cfc5ac84d9169d14f653d82d916110b16b6481a28503068c16286e3099e1c1c34d88790346124401f8b6f0dc6133c383869b022617b41408eec858b068c37184cf0e0e0a1c2918107058a5124b0a81531dd2139429e461388da174c12791c31ade5b520d1c1a30a560bfc04e41a3834600fc5b681a3007e2e0c0898b5701ce184c50694492c2a2d8c5a493d916690e762198375166a340c3158f6b2a2a1a0a153c03f08ea427c55641a38a560274182852b013a0bfc0d1803f0739068e295809d05fe068c1538080834700fc5b78113007e2d6401f80e703465124b0a86632d4e2d2a33bc38d0ff110962128b7c8ccb132c07282e5073d161e65a968b1ab90e762c38b848227044c84484cf08c60204313808f0f7a3c3c1ee43478a3a0e72089d089099e4b9c0a9815708c6144c74386650cee0d1c01f8113141919de84484cf01023d6c3324667807e2e02332d2e702ae054c84484cf0cba4a940404663807e2d92330c03f16f9197601f8a0e868f092465c8411068d168e3b485a28cb3133c38542bda83e0af231cc71104c918b657d8aad168603f41678f1a8c3f14ac04e46039eb616fe4f594af042d16f607d851885270dcc14945b58c224924656860503064ea22d3cb5b23322d5a059c5090165163e5ad8fb515f9163602482c48b0f1c543778081005e220c409901a8adb16940c24139886e144438a813884371a8c10d456981ce2dc22a1c4bf01ce045228cc4bf1f1a039cb6244ed807e2482248c03f140d11d601f8a0088b72abc1728b56884f1434768895d101e137c440872e884b2e145b78b4b16ca187c5ac442190f61caa201c8ef08150ffe16e89f882271484027871502250a0643d88831d6e1e3c874812901ce0a045b843f1aa0239aa1e0c2ed05b22c1a1dcca110b4e27b21daca7900e627321d4ced71699044e238850b01ce044c09482010f121e3440f880f079e0cbe9228314824716c43f9812285872db45a48b6303b62d5a13fc27f2e010af610a93cf16150a16507832f16110a061948a06842b0ca410a423da87e1b140788cf4846b085c5074225842e2842111c7591415086e87f901a842f03ec9344215864627b2108c0e7267a3f8a089c1131ef904b628f812c841f1b4c88941ff850a0b0a0edc6331e29070e304868082271e343c8880f0225068e1538e05141d044634d92b8816714341a640439e3e00be28494e28053281431d8a10804712f4316402180521bd462c80b31c76044471e83a90052326c021802103f23634017828127a6008a088c02900a200842bc8c9b182e30540f58dcd032213b2059c6ff005101461208029805237d400f8c59007e01440598daf275239040888e3d037a197453b411180a200a405996131b5d02ce02880291bea007c62c803f034629dc0598e3d0cce161c71d40b3803e00fc0148c591bea068c4648a7514ee232c02880210af2161c71d821b088610f47208a6f14e217c42c891d707b215941088fa9041e347420183a71b9901460148df5003e316401f8c9b1922014471e81bd14ee19747208d5f1059014601480210af2324460a8c17032100a605980511c7637d471e8667003e00fc62c83a9168e0f1c1b98b73005200840cf839b02222d8421a8b55009e460c3138b7c822338ec6fa8e3d0cce00fc04f8a0b154a3502059c029004202cc0e28eb30e62080a059c0291bea007c6d782171c5e34346a040518b0e00a60148c9b004208940f881da8053326c6fa87191936007c01082351b5e0714014822503ea0332014ce231b1a05942c880210be215e46fa803f182e305411295cb225a108410e8e2f1d9a00a43a887531c1e0ffc15e826d273e0ed439a83b90532238a00fc24518b237d400f81b91c45007e00f80510446044464d83652752584c059868a822301446fa8c590e32010c32b803f004219dc33a8e3b1c7a0ea410a8022803f007c72084250385007e0e1819700a2) (ReplayFast.packedGroup 6 0x2dba071cf3d10663bf4ac282c3160229cc1638b4280df0b0c5fe8b6a80b305ac0ae8a7917021c5405d8b7507822c1c07e84c50a06250449e90551e7a038c0708831106620d43e187d11dfa3cac7d5831f03020ab417c81e1256a1e2c397811b056a0964037856f00b21b6c8a8416b85fe05ac375815d0176071415581c916d22ddc2848287017628245b482a3032e09ac0ac80e72b9e21e410b85bd02520c2434d82ef0f1a061476b87cd101e129c5a287e9062a3b440ff856b195d08c68e185ab23f21ad435e89ab062208c20e4c1c9050f05ac15581c5237e0a1c38242c3ab0a0002155c16f02ba02ec5ba8241055507160e282c305b50b8e35a91a685b702ec5048b7705af05bc19282d71f950b0e05d81c502ba2dd449985cf0b8624dc7cf8ee102d507160e281c982de0a9c12082c2838b05ac19c81070c0a46fc0e4848d038a0a1c9248ee1195a1c8c15591c326c10aae0ae82c3170108c62d191f482d70bfc11880bb160605ac50480bb16ee3f84190835482d702ec118816b05531a6c43c8b6882d708c405d8b6902ba2dd436f8ed5168a2c0c5bb80e701fa02ec28c8b390552015c5a98b5f013e1134120816a85531c540738471099203f410891010f121f447fa82a905560bda161c7150a0a3cf441888330fa23bf47959101256a1e2c39780df00fe1a6c2a3423185fe08c414ecf3d10663bf47c68b6e846305bc17f8f3d10663bf41188f8d063e2c020aec03f053902a62da92490cfa16d49248cad0c2202a4993815c853b0bfc14e80bb23c62dda153d2670cb90a763778505098643cc4198efd2b0a02020d5c6d3063e464407e90ab05ba015c15a85a502fe06ac53d81d782de09040eb428586d611cc90a4277807e2dda11ac2352201072e926878a837734f4b0e81cb0376355a11ec2db1c5108ee2868d1e842b027c1a984b10299068e0d888d0826343a44fb41199e7a20cc77e958500c9044e4e180648177068c08980bb124e0192089c0bb0606085405d81a30262042ca498065238e044c08c8a4a8227068c05d81310216524c10a8065238e04640894215834602ec098810b29261b1403291c701e2085446785be842b02ec032815725dd04c617f80ba82330b8c299411393d2494c4fd40bb81d2068c08980bb0232145410a941d2dc6452c22b8130843700fc11d413182620f5c6b583090dbe00fc10d95eb0477282c2488a05228e11d210ac119034602ec07481130429086e085803f156e2abc4ee82771561085628a914b021600fc02780f101ce086c23384cb054e08541ba823b07e20d2c676423ba03e0c24813823a842b00fc10a8a02847700fcae789dc843714548a58e770a46054c12894491df622f41f884a1094e33c47ab821b2d0613ec08f826119c2095455b94ff157108d67c38c42843727e457d85ad160d046618380bb860a044c074803f034602ec08c821b099e590c5b5892f12560d340a48b5d08ae14e427491f51e16191c7b891c0843703a402741198176044c08c81a3124e00fc5ab95cf069216f47c683091692015c3c684cd229611a440784e9062a1d5c1b991bc817703a410d804f0176124210dc11901d200fc0d18113046a133c36f830104360e0405d8a0b0bc6197c729421b8346044c01f80e9023208d4b218471043617b4b0a85cd0b8222a4453865d0ab648dc07383090e2a44046eb88790f12094c34d82d31f3a4874502423596f62834333961528920b0a10dc119007e044c5018b570177054c05d4131924e0d3208cc0e90dde013c08c81a3022604c428a914b042a039c10b95cf05ba0c2480f8426842b00fc10b95cf05ba0e72098c1190346044c14e8f5b026200fc11a80e72b9e0b7410a83091612452c375956682331bbc074804f022600fc08c80e914160c1401f865d0cbe086a08cd61503460944a2480e902260c1414e81190476182410d423b807e198c8a38b4a823300fc5be83ff13f22d845a386a301ce1b4c07e834681d308ec14281a30232042c11e94930606471c757811300ca14cc3cf846d144a27a451780e914310a1611e81190346133c36f8d6b050a186a11dc1a3023208f4181810b2926471c032823b05c7427c301423b8dde1b14078823b0dde039c21282e319e908f608c803f03460eac287823d077202042488ab3069e35aa1dcc23d077204640d18467099e426c28a830688cf00fc55c8a0d092e21e410b8309287e407c735423d8756068c08c81132d9208f404043b98dde02041d5811903460ee401f8467213e0d248658aac8773044c0d18119007e0eac377823d2612277211ec0f101ce042c01f8ee107e208f428a90cb0c421cdc34d920f19da0dd431643ab8232068c7578013007e044c27683ab16ae1d0418343ab82260d3408c8113007e2abc17281a30216085c5018ee10f822bf208cc2ff03463abc01f8113060a0464b2183b90b4a17442768945123a2494495838d06ea10cc25d8715112e1fc41d54119807e044c08c8b5703463abc5b183d10a3a0c1433385ed01021c54238969909c10466089830503460464040829d08cf3abc009803f2b9e085c1a48f5b06120bb44a28b4b06b629ec2338182853b00fc100cf5b16b1046604084710ad2044c01f83050bda068c75781190cba281480d851d07a24854405411981ce12f401f830503463abc2368fd902a60944a8d82492c2a)) (q (ReplayFast.packedGroup 6 0x9e013811900de01c40548f3d106a3eac01f842516162e0c042d1d90101009e037811900e20164135833d26a6009a038c071222201bc0388085023202a604082491e7a20cc2dc8efd106a20c431080590a0a146c01f847110a2039cb4b83150d3601fc1b9820d0e7e05bc0548b83177229f41f9917107ee0bb45a6909311e611ac0de8dfa81533d2438b881f07da0c9c2d3408580de01c408c844b00b2102c39c86271e7a20cc2dc86ad007e020416180e7062a2dfc4a48b83177216a41ba8e7314fa2d342e2816f04820c5a038c2a300de046402c826b004e01c40428119007e251c3758107067255c4054408580de497c040407184d6016408c806f0546009c295811a804f3cf44198f2b10623d2426285050a36021432b80e10e2a496c298878b004e1cbc609856f073a33941f780710aea182a070c03f0cce48c45c240859e7a20cc7958efd10623d243e884c50a0a14ac28d803f07521c5492d85310f16009c3978c131a820084070839d00e2030c1f780850ef60bea1d4cb7d1e6a2e1208dc021121202ac656406f823201bc08d83a8884b3cf44188f4921863cd44fc43a99e7a20dc42d86bb2cae016401f82c307521c6c8fb81e7282e18ac300842501ce2dac0008443224e19a2212cf3d106e216c35d803f23ee18ac29590810e0a13442d287672afe19a21d4cf3d106a3eac41985b91dfa20c47a484c5007e28b458580e72d2e0c5407e9055022a01fc1b98a7d00ae368c7ee858f22e22d3208dc06f1306046479e883710b620d47d590dd106616e477e86bb2cae016401f82c316fe2dc442880e72d2e0c5403f83731b462d6c22183f7023645c41d48a7c823708dc08d842716990b0e79e88311e9200fc1618f3516d50b0e38b8f3d106616e477e88311e92141428d803f08e25a5c18a881d00fe0dcc1f68da31e6a2d52037c06f084a046402c84451e7a20cc7958efd10621f44282851b007e1c5492d925f0e5e0b0c58083e507ee0fbc18f8249073a1e4c8f68c0e884b01bc08c803f08ce251c2128b850e2e3cf44188f490a0a146c01f902b064e124c3a493a5103e18ac5b283cf1c19119e79e88331e5620c43e884c50a0a1c5492d878b0a6201fc34d872f01be1804aa2829a888b00fc58480fd1e7a20d47d584c516de2144073929b0d36045429e805702de0a8414ed37d04824a22037c119007e01bc14e44278ce613442b6442586720d1c892440b8d3621440274405807e297c2d48b0687ff15f442a43b19c460b9e17383b084bf097c29d43f180b220e20bdc0590a9605ec1f5c61d261d01366d087e700990f9e38a8277232d0f5e34d80df04a60a6a1e0d01b00c90ee695a87150e5e01fc54542fba56a1c5439785cb05f50eae34d80df05410e76288921484ff195c13f431385d60c4a1c0c4bb20fd0dae02c942c820b02bc0824363815e4ce2140c4330501083e16e820e85cf0b9c1e0434fabde0fc21a5c05901390d1e02c847e864302ec801431180ca1242183c0bb12310a6e02c829a85430164150429980b20a6214bc059052d0c1602c830685ff10142c142f7817657c202fc05f22850bbe02c8c60824b02ec09240e981d21b7216dc6e121090b1e02c938c856b02ec71742ad899e1552155c24910ed00de02c8179054200dc1014277911608c677e8ffd1e56064e38880592cb63bb4ada82f904a61a6c30081dd0325067e2eb819e83ff0f940ff8f3c83c327e48ec8b7a80b30c1405d805903c20bfc13b4211864e1c5c3a68ddf0c56179c5e440598422078402c8119042d084601f82ff03c20c9c5b787170a0a08c20f0c03f0422016405d81e105fe2de2154c03f126d0a9e01f8b02834705940d14211807e0784108865701760bfc5b480bb007e24c449a85110a3e11c443c869f1f1a1e243c687911e9248544078885062a56d467283eb109e1b5c8154285807e28420afc56f02bd078601f805903c2072492f8b7083c313147b4850310ea20cc79595b50ade20c47a487d10e2a146c135828524be057e193902b03c246640af86d50dae5502143c0611a4108c6b46958483770d8c18481ba8423016405d821104620bfc01f8b78850700fc504425994420dd450a42318176084417f81e90462222c79a4231807e02ec77e8f8d16d1084602c82ff00de084410bc03f1709084617f806f217e19820ffc8331dfa0b0a037c03f00de07262818f3d10663bf423b8128838b0bb482841818d7a48ea0b5c5d30461016601f805882bb059c938886e81270c846d8405985fe057405d805901262dd4499893702d60aa42e3416b8176024c0b58a09064a02ecae78b6882d702ec0498b770e2a2dcc02c816b237e0c642888b691f1a1e243c687910fa2203c442831525ca1cbc1b98b530c02023c20580c90505038e28185c881270164375815d0302038c5c08947128a17bc0548f4d0125038e0c080590dd605ac0e28f4d01c626ac2f780938d36024c43c91212aa20002049c83110663adc77e95850125071628181810a3605745b684712b0a1e243c68efd242a203c419831522420dcc1f38cb916ad06060c0806f054d060602c816b01c7038c302411b80b611142d88fc481c749249d48cac80b302ec02c816b16ee02ec5818a7505b203f41088b6880b301640b5811b0dbe140c0378f4d01c501be2628f3d10663bf4ac2806e823729ec584905501ce) (q (ReplayFast.packedGroup 6 0x4b49fb8157051e09341788a21148659b451e42f18f520914178423186524744118879485e3005c87487951e5608c45da92e517d50a3e08c812d27ee055c01b86df051e288451e86091c7e00b42f9428f848a00dc1af83350dbe046409693f702ae1ea4178801f030217cc14742f1848a0d7c1848df52bd62a8c38a80938902024a16bc4410b623c92096d3f702ae16ec08c82d7030e4fdc0ab85bb02320b5c0ab8017048a0194096810285af023c122835f066a0b5c0b7801e85af08d400a815fa6fe0daa00fc24508fa388c00f8df5278a057a163c75b272d061e520818717e108d630b820c830f0afc5f4412d8a1608c44458f351c0a28f2081c0652b9e0bc2069c3bd21d100de0c38245020608d416b815706ba0194184803701a604b45258bf3057e2fe2096c7152b9e2914526812d1449034e047910308c6033c06982c725ad0b5e08c824517da28fc5f7923d23a20ca4288878910f61e547fe8192858f011c0bc8068806f091401b4235846a1a4c0c342358206061c122835f0612046411a824502320bec52182c706aa43a2163c119048a2a5cac98bea846b51cc520403782de00dca48930f058e51b49bf808f2709040e0c38693046a04645f68a3f05ae2f9c0818a92846b08d4122945e82070c9411b8102846b061c349811905fa08d44fb8b310a221c5414786010e5e21ec75b825b21d108d60b782ef046a290217ec119030e1a4c368847c85df0cac1778fe085cb094c12e82fd2876535a0c3c24d030e09141b281571b86046455184b91c45061e1268187048a0d940ab8dc302320b020c3c24d048a0d940ab8dc3023234541728187148111de2e181d888e7189454c4467823226ea222c303137639cc6c2807f00ca00dcb4b8e930225109e894809c884b437c99f423f82de08fc1818d8504064b5c30a880703c510360138b3282271a6c08941c580563c2c3bc41978996071208dc1971c42046a15dca8506ea29fa15cc71f075645c2151c11905462baa084cb3117da07fc084403782de08fc15080d926fe23d46a48037292a361215bc2a1053223d415d82b9056e00c489a4405a9161764a74948887ef170cae2428f8e2a05bc02c823f1b0a081403f81dd15e24ad434d878905321f44a4d418982de0a3c06f8188851f375c14782530d360a6211ac2350756072a0c4c29705421a6c129818885df0bbc3cb43f387e60fdc55184b924550fde68a82c087e727dc18f83ef8a2228fc4f289f70d4a58d21f6caa30656279206cc2a101b20a6216fc59f04b60b7a1f5c2ed1bd10f9e01981b087833adc19893fb259506ce6c88e290366317a1dec0fb0f2e3eac2a143a986960d7213bc2771f69068ea5e81a2870f046423e42fb8a220f9a179c6d32ce50bc608c8a428587152c0b983ea85832cbc70a8a3e85472cc470a8a40853b1a940e582c12a9a27e212dc31f064a27da0d2ce15166106666fa801f1b5e06640d28d8d2c1238f2126c119013908f6013809c83ff0c7c59841f3885210ac1ca8ee2833b07fc0f9819d0aed08ee25e88ae83ff07cc61d8199188907ce626819d1ae5079e9b3825a83c3219c19687cb23e107260138a928357046454941a18c7610320c3d03d099639c4598415f834236ba094cf4d0ba2246a08dc5af047904564068f3481432cd49ef80a08203534caaa8b4681c739e41334027a6ca038c0138f3d10663bf428281c90251038e9b280270202038c19b8d6b193a054498e961104c207fc08a81f3013e13dc090814d1f2e12c4217865302362bbc37c82f082373cf441a882b02362aa457a95051589046e79e88330b7213141e08bfd15a104560ff8101004e05440718337263a098464e8f3d106635ac26296110236057c08a8aef159e1be438a8bff2c45057e282851b15ea2b4ca5783d11a5a34d45ff82f310390456b0884c502360cdc79e88330b7235ac1e0811515a1046e56c8ad717fa2b2208ac23b090e2ff2080c0270cde038e9b280e3004e04040c38f3d10623d2408a8717007e0c9c9d28749156218ac3e740e3a6ca040401381871e7a20cc79588311e921f442628505007e238455d871101c61cbc92f815e82034d94013811503560544008800702363cf44188f49098a0c9c58c863b15b2442454f401188b2078425881010021078604f8f570a6d072601f94fc837b145c1a984a92051061e01f8186822b009c08a803f037a4d9455b41bd807e42fc0c3d36515790456b87811502a2009c9b586511e7a356c4198efd030e4d942c28af2830f061c42186310c662b6a0d5c33302a226f208ac027022a3cf441a8fab098a493c861811b83922be208acf3d10663bf4013850513f242fc7e38aaa81c3092402c8623011e32e4232868d0c1a082405483bd1c8901c6310808f049901be12480590c46023c65c84651ab2547c10483871c89009e01380e100e201bc08c811501021c6c79e88351f5620cc2dc87fb1dfa0164282803f10a2039c18a969723b21a6c03f81e715fa0fcc1f693f103c210140b782410152429c30a803f01ce45c457d840500ce078c0069288822b0384038806f023200fc58380fd1e7a20d47d584c501022144073869b20aa045453c8057294e05bc14e40e180de04640388f3d106a3eac41588310f8600fc070866703562c22070cf3d10663cac02c85050e2a496c03f872f0c020ec4054c0592abd) (ReplayFast.packedGroup 6 0x4c2ae854f0176115ca0e80af0efa18a48b180a501624c9c1044007802626ac2f284590896024400384611096507401f8923129622a44a3892f0a3e461c3888065825e1e52003c9ab089600fc003812900d6019408c8e05117501ae49b88a9066203ec859806a825300fc4d58467129501ae4a3806b27ea248a003c03f1356112c1e9891f12b222ac4b080072166257a08dc4011f5d040e2748fee812756dc73d813680df00fc5a9401f804e24ca00bc03f1271004601f88de801f004401b800f000e091408c8017136626dc00f82a507e2046c1848a41173a43a43ca85b900ca01bc0738ed11765013626484d8803f046400b8037001e001c00f824717e20044b8884891481007e08c8037002e003c00381ff17da2cc43698011048a007c5208151193a2fc4108888d1f624adc10788670b4a05fca2c8a94803f04640078007006e005c5988bed05de004200bc1190022016401b800f048a007c1239711002e0a94951830900ca356411281030a22016411882591c69005e00780370022046400f82472e2214441228017009a0bec1188a3e809b00dc00880590a22290c5f790e91c461e541768efd1e560ee454b401f801e004402683f100b2046401b80070252007a026c5110232004402c8037001e09140498c9d2d460c240268b2f04ee2fba026c01100b2024cb518309048a0bec08c800f193a00dc962801100b25a8c1848245081a03f416e87150396400434d8253053205bc1b4804c8127046401b8011048a01640988a3f165e1c540498df48263096c02c86d103122752094c00f00220164801824502de174c9f58779277d046e007824508d604a207bc05902de256c0bb4011801e046c0078011048e0932008c119006e00444f283ed2b9e2b72008c119006e003c003824501ee04c45208151193a00441d48bf117920ccc31d87d3166104c61268119001e001c01b80f7048e069207bc0f7001e046e64e824c81ef093408c8037001e091c07b41138662407207bc25b026100de00781570641003e12280370606003c1af80f702261aec0b78083056e0a1a089c0370232109c01b80f7037600dc0078065048a0c0c1af830927f205440fe8119143e1b7c640811313ca27dc5108a15059e03f47ef411381ce125c0c690e881ef091401b8303001e0d7c18493f902a207f408c80f72252019408d88a126f649bc35690b90c4a18549dd8d1d09a2044c874934b01a61e542dc8315057606e402d81a7173e2e643188d9c823700dc0d180f7806e03dc0dd4113947a274c51082d7142903de01b93f902a207f408c8303048a0f3408980f70332274a089c00f0dbe00dc8fb937b24de11cc85b40f7848a00dc181835f061207f408c8065092e4d2c52b82d91545003e01b81fd02320c0c122800f22520d8407b8be717de0afc51f40f7823600dc1818245001e0d8489480f703fa046400b818b038a00dc181824506c207f408c88b911761c5c8cc888b1ffa16e40d581130e19071608d9273031506ae0b794a105c9062e07b816f001e528401b95830d5a0c0c1228361225207f408c89b913762fac5218bb51f9611140a487950aa6062c5e585b9055e07541ca8113047e0364a1d411b806e0c0c122800f06c244a40fe8119023606ac9398a3c8357046401b81fd0606091400783612252046c0d5927313a506ae01b8303048a003c1b081fd023244a400b85af09960bb4863411b806e07f408c824517d62a5c11b83ea801f00dc0fe811902362cbc0078bef1f6a0c8c4488f0321d25c3c51f400f823200dc0fe8b2f2c22003c51f825b00ca4c0c0d5411b806e046c0ddc303048a4fe41af81510689046e01b81fd02320c0cb08825b00ca003c08d81bb1479003e07b8037068e4fe438d8303048a05bc0079289018a02ac05b8067015e36140e28404801f003c9be836a82370194b08811b13ee29ac531411bac22046c16e873c837729ac54840f7806e03dc0d1d129049903de01b81fd023203dc574809d2c220b0207bc03703fa046404e80652c224dc418480f70f8219944fb40f7954612e407b418d95822b34084c64b0f2900de08c8109069600da084c03700b2370c0c6803700b202ec0d18151066e4c746b582610232042457541a3831a00dc02c80bb0545063601b80591b8600dc02c810b0176063436f8d6b25ee0c2408c813109a62792098c51103461e2cb1a887b1d6e04c20d1c6ab00c9063601b8059017609140c681a302a20cdc98e800301da04640dd88eb11da43d20ddd31d04c206ec87a8371002626bc4898f9705a20a720ddc1630ac609ca0d1c03700b202ec0d1830906b204641f785112bd62a8c25c8d3c834700dc02c80bb02320fca0c6c03700b2042c05d82450376054419b818d042a046446981a3188e0724103828f006623c20e4c1c914c635fc52b428f8f02176c2c9875c840f09140d894c31d82311c002808b295a081a10ac33702a200dc02c80bb048a085400981190346311c61885e1051e072452b94710539068e0b181a2851f0f9c47841bb806e016405d8245070e06ec1ac811905bd06ee01b80bb070e09140dd4037848a5a9401b4187846e0d42097c5b91dfa5a5cac48314825b04bc8744037823204b49fb8157006e0a3c5208bb317d2061c4db89b3048a0d7c7e58149066a1e545e48b310b72385457594fb00ca5b2c5ce428f8232))))) (q (q (q (ReplayFast.packedGroup 6 0x2772044c1ff02b60072028c02700a20c14112805100b2042c05d80e10a52145c08984191dc20a9c056912b04c607b4313808f03ee0f7434d809b0112029c09e80f122ba032c0b1808c8197033422f8411081e13bc8aa85910b3a23c423b8a891bc229d204dc22500a2016408580ad03ee038408984191dc2098c89580bb02c6026c04b91fd028203c48ae801d006605c461887ad11e202d601f8a74815b0894028805902160384089841922e60f72053c163031e032c046c20f014d014609080e100a207c42f8864f03f216741dd40519a760384028808d028a05041f18021015a028c104405181c2089469d8cad048a4f242ce8d2f00a1023604b8653011a02940588208811b026c0b1808d03824c740208209016a0622090c225089a0f644f09449013e32b4a63824482270f6422689e1044a145c38d81bd0242044a122c03f193636bc10c86f3048237d2112c0e1044a091422683d906a63e5c1ca864d0be21044a964245844a03843284225801e34ec070810f007e009c5bc822506963902112c62b0c5e0de45af41c983921c12111c02716d10386047824901c2119415580cc8113022409095b281c3188c0704119807e009c5bb40e19972104418e80970136058c65c8041003a088c208858b011e092428b8ebd00b2046410480e1223a095c2fd82248447088c311824907d232e404783db1d7a0164b0082088447188c127846504461a1c0b781d1011e101c0a0824522a608f2111c16f08ca188c127860d0c4611941118173049e027c0b186550d1a0854b048141080d091608495b08447025c04d85f90bee044a08cc29505164572089c52908f6058c00e824500821022087c10f023209ca087c03f0226088c50590b5021d088e013810e825b00fc5b5410f821e00fc13981e916fe02740968b7d2dc25b8c111427187323e12096cb6b099e09d40a98a0b04e22d54289846301f6039c288871106622314874812d16c21e5403f83d90b720cba13ac7111f6e2d541388a0b28922d84193872484e31c4428f812f0f2a4742087c10f04e607a4138803f0736054c505927316fd09c60f4851504e63aac1cd8073007e282c5bf827128921b3c047849484e30e6c03985151d56282c5bf94490d9e013c238850b0a3e125438b902b08c6222c40e86270fe9043e13981e90cc20e6c0878113807e2dfa087c6cf02264bc49738073009e1a8c13a9449007e2d541388b4716c240c445f838d021e10cc8ad4275942e282c51182eb205d044e0a9804f007e039c0898a0a84e700dc0f4c00f03d109b625184b1095e1d3a046c08d038109ae2fd8198800f001c212415d800e05720f2c00703c90116003804480eb001c03a422f800e08ba12dc00726b90966003876c849b001c2ad4247800e0c6a092c0070249049e0038126835f001c0d7402b800e00aa122c00711dd052e003814a847f001cac6405f800e017a118c00709b508960038fa8842b001c1ad4211800e5172107c0072659081e00386be83ff001c8b541df800e077a0fec007061d079e003943a83ab001c79041cb800e48d20e4c00723dd071600387328383001c87a41bb800e48720dcc00721f506ce0038f708357001c78241a7800e3fca0d2c00710dd068e0038e728333001c2b2401d800e00720c6d1690f96083a0c5c1b3031606d40db8c50831741cc6c34189800e100a0b2c26b04ea3e446fb415184d60272098c03f140504a6abe8b4516be10ec5b94109801e0c12076c0bb1ef500c601895908023003c01f88df002214ac0b18019001205a426280ed01ca009c28288a702b232a4653826d20ed004600880ae81eb1bac0b281690672041c1644011801e00440b181690012006407680bb292d02be00781c080d715249a74013807e2ad2005c0070e7200b428a84cf2c61001e01f800b000e003c4a34007802602bc05d800701021a8c34889428027002c003801306e2003c03580f5007e251c4a1892f12461a8c259891f021205b40a841098016003c01f8947000e250c49786a301ea248c2b0854f0d8215743148e63127503d61f280af00d6003c0058007007e00044a386a3128502be003800f001615842a786c1060a390a035c00f0551002e00380af007e002c4d781191285002e01f80af00d6002c00782a91152252c41788311d6e1d6c965893b01221792057c00b137e145403593f5219600fc05740ef83c6082a035c00b0895006e18487570dd6227a005c00f007e1c6c009800b1246145c00d80f5089201aa00dc0130a4a0aa40139246801700fc49789ab000e004c1b6800b0036042409482a9004e03bc0ac840b0b0d04a628a913e821324ec003894306da155c2a785d9211a247a057c01308aa02bc048912f124624bc48f88a9230e039c084406b8a7e02fc05280ae800f003c00388950026001c22680af01220dbc1a98130800f04a403582a9000e00fc49d8923125e110c0139243115220c475b81890eb6252a0c4c027115244ac18490e882a3252c4a38027216622a2094c06b002604a40578091013e04c601f8151055104a6094806b055218dc00380130862114c0988091013e00fc0a8c05d115104c6154801306e20dbc217862b026208cc01f893b1246247c4a381e70a5904c62a7855d0c5200fc49d8923123e251c30484c9004e349c63f88a9043a44f2094c06b0552009c0ac406b800e) (ReplayFast.packedGroup 6 0x17c416b80b50392020c1718002863b003c19d421f8e22024a009c013043d051600981448637004c6c940dd80260372077c01301dd092e009824a8337004c0cd431780264132187c0130d5d0c360098da28617004ca6d43058026256a005c01300150c0e009949e846b004c11a4275802609d2180c01307fd01c60098070821b004c086412b802604aa012c01300490bf6009848085f7004c1a1414b8026052a178c01311e908260098208841b004c10642ef8026562a174c01318790b96009930e85c3004c93642df8026362216dc0131c690b460098dec8593004c60842c3802638e2160c0131c3d08160098204857f004c67e42038026080a15dc0131be10ade0098e1a855f004c6f742ad80263122155c013192d0aa60098dc8854b004c71e42a38026326a14bc0131c450a56009855e8517009c5a24289807e009c5af42678b6e4ee212cc0131c5d091e0098e408463004c6e6411d95f62c1c57f811d161508b601f8027156900860098020843700fc49f420b807e0c7c07041fd802621520eac0131be9074e27a91b8839f004c6d741cb80260ec20e2c0131c7d03b638d8f0f01d907060098e3a837f004c39c41b78026350205dc01318b101de04a8e8080b301dc61c805905c230da02cc1b711f1004e02c80e500250166007803f017606fc02c823d0cde009c5818013059e5b7a016c02d090906fe00781be81b7009c0f4407980f2036a0dfc01300b202ec0ac82e8800f02ec060926d000d06e6289853e836b133c1fb41a5acf613bca1441758af6072a01ec2890079057e0f1865325b501de61c81b500ed0426028841d0449032e22180ca80bf0c342b9402d89aa334a00ec16f00b20904125802d2c020072016c24100b2080c00e80a500bd00760b780590482092c00e810902be00b435d89830006020a0afc5d30c8242c4123402d805a4e7a084c16f00b20904047949f046a00340028015021218140af4109a2ae0ce408381a480bf017c99391fd02de016412081d30146080a02fc0f513060ce48df810703820424118931d00be053404f869504ce05d4120824b03f906a601386f281b7036c0f141a7807e2db20a2c08b0289067e01f8b5681d7005c55d80bb16de1b14a1f80eb01e233ea0c8c3271705001e28a84cf01760fdc00586b3000d03be2ee8f9b01dd055e21d8d4e82430e2c3fb411b8be2069a049c331012503e6671874a81df152c07740dda92e0a5c13b40c18dc6196205ec4d10e060e440d9407d804e29d203bc1a9037e30ca035c0bd0a8100e6236868c806f02ec3534017806e133c0dc908901820c0403e91c10dbe02ec00b961502a6512475384e923ea106403586c9003a1c2c0b7811a803b092c9874017899e06e484480c1060201f48e080170dbe02ec090807708ae14e427384e909d653c48fa86490c8e06cc078833b261e0a2c07c82090072021c00e81d501b903e6987878703de4c9c06684290962163203bc1210612133c0dc908901820c0403e91c1002e02ec293807709d213c4387872302163a9c29c914b036602fc16d820901f207740ab91050269055e10d813080ef00fc26781b921120304180807d23821a6c05d91f5083201ac36480770262282c50283110cbe086c1e8843701ce12fc1fe84691a1201fc14a820c80ef048418484cf2112470434d807702ae08b41a64077837201dc0964157807e048418490e90f32120c40295808243005c0e240c1899e470400b86df01761c6c28a82ad23ee1acc2cc800680fb133c84481b900fa0c0478880c9283901f605d86a72382005c0dc86df099e02ec29380c122c614e40ab80c3016202f40a984e509ce13a42758eef23ea073ca14841900d61b24385819f0322048403e820b051605e412c833a839f1b7c06084cf0a7213a48fa81b91be61c2c1208ec6818306e436f84cf01760304064846908ae3a9c27491f5083201ac38585990242073c105429d900a107a13eca0b269604b2125c5fb0be2081208dc1b9017647d476388650f5a522200bc1b9099e02ec0b181670022005c74396a90602082c10280bd25e1005e008816702c606e426780bb2d52005ca4f820502360c0200bc0bb099e06e400896a9049600fc48e8263002e059c0b180090aa24224180838509da082c495860908820dd40608e4c84c700fc4a2424b8ab21b7c12586b8837309f42678263037109f605d827d04ed0a3e418818e84730cc411c4287a5e6056213dc2dd1611019603290e884ef00fc00780130b1101d613d84f50c8a1164920830b076601d2107c46b1e7d063e280967080c33d5c0c7820e80bf018402f81c084db12b413640038482000a13ac243058501c6232807084e7170c18b404d81fa0132135c43b0d9504860b3812084c70d1c008422f8a9a08ba091c43b0245079631281e484b71b941d3407580ea096a089c3750225024e04a8092847308e409b4257879e50ca122cb4d16962d2480e8b4283ef00fc5a041ed807e2d220dec5131fde02ec6ac4189812a12da0b8c4e72ae5056e22a813c828b05c4106413d885a10ac25192508253009c5ba41218b2209aa089c4331c9d03860138b02808b19d402240cb88822d12000c03f00022da2056c51d27f9029e01f8128811b16c46dc401380b202ec046800f002502862848eec811b499c046409b87a2257430080a0811b009c0078059007e)) (q (ReplayFast.packedGroup 6 0x75417e8221043208c412386b1039d00f600782eb00790156007801d0416096200ec0150cde01543758339020e183c05a86eb0672041c02c801d033a1e0c0af8203014602dc0a6401d80b2005407a8157003a50e42cb95dd05c9007602c80b5003a0aec16f81ad056d016600e801501ea055c302805928720efc2cb857f0331016605a800b009252ca00ec00b002a03d40ab801d0b6602d4337805581ea041c19c825f091a1bac3dc91bf04ba0574121816f0422081200ec00f007e04a200ac03f003a0904007801d002a036c00580b50b6201540d481cf0fce4f249ea8ca280ab02d411980db020e0ce468b86050632053c31593af019213dc4f0812303cd007606d8059001e0054004811901b6007411680550c02182417181d50cb6023c10680511a2e0b0416780e080b302d411b81d480ab003c0e2822d002a0154007824103d607e405a80591a2e04ac16680e080b321940cd81c70315015600781c5045a0054004811900aa0384105825500b207740f882f502ca1f4434d842080b30a5418081fd0be205cc2ce9451055d0156007810b020e0ce48df814f01c601e4a40808f0212080a00ec0090232036c00e802d0389007600a800900aa007436f80db0302091c2f9863306f2079a02ac00f025232b414b803d85ba0382016c6010c1202a404782e2802b027c00780910012046438a80db0016029c0f3863304d620043ff8ffd1e56215c0c3807d0a2204e439782e30c02003c04b8241011e08d4104805103ba17f48dc820b05f10026004803f03da1bbc00a80550e36002c06d85ad005a189c18b402d801e0ba472880270d99005638d82e12a110026007871b1dc207b402a803f0252002406d86df23ea3bbc315802500b2191c32481ab02960794129801503f207c401e8061003a08b463180e500590186007871b1dc202d41e681a9046e367a00ac00f0e3600fc02a812923ea07b4315802500b2191c00486490296036c36f81ab03ca0bec17180cb1dc2018432981eb0d620054130801d016a1e0c0ce4061813e021c030807f011607fc0a39477017e31b464f82131ba10186007805503da036c38d8ee10016080c12080b5079a06a4077808c80b3003c0f380db00160ba4171846f053e044c5b44055801e07b400b808100aa512469d85e880ab003c01f82f7006e16040f680170a2a39dc888871b0a4e002c0a994491a7655bc77d88bd0c2a128425184a706ae10643278f570d8e1674b4184fb023e050c02a806105ce555469c40559eae022402a8179024e016405a41eda1a2009c0f6424584921a220f6c00f05de0ba401f86cd05b5079e00782888347090410640bb80b6073c9e280ba82fb17fc14a4173801e080c104817300a218a2043c09f010e0f8474b415d82ba00140af400b807e002a0abc0f1067217aa06cc00f0679035e0b794a104e603640f381a30419002e0078b43001e05f459f826705a62804a24815702a6002c5a5851101ce07b45a68711064e0914aea80d7168d07b6007847102fa2cfc13382d3140251240ab83d10a3a002c5a5801703da406c1ce880a85a7003c9528b428313039c288925682fb003c0058b4b04ce144c231817d08ea2d0c16983730312023c204418981ce14441ec818902ad0b4e007817d08ea09ee3cd831482fb34ec133400b801e099c295800b168621e434d82f70139002e0078b43001e099c48e817d00162d220bec00f02fa4a9423a417d801e142c13390d1289234ec5a38157167e05f45a6825104f60bda005c6bb00150a2e328824684f71a6cb5d8afa84cf003c145914f08e907de12780b482af003c0fb4155801e09ea05ac03f01690406880878b07ae596a05ac00f020201f44e6926701690406007803f04ce145417f8101139a055453b846d231249cc53c4155801e00fc0ab8a6f04ce14540aa8a79283a452c22b8a7314da451c5384155801e0bfc01f8101250a2732080c00f007e055c53782670a2a0bfcb7190d12892151453c876514e229b408086cf099610dc0aa4157801e099c28a803f037a118c3b2941d14f20b4c4e6944902a615145388a6d0bc204040ab42d3801e0bfc01f826708c6507453c86cf037a4a0c3b24267801e0bfc01f8a7b0e22099c0de851308c61d9429f815311862732133c00f007e29ec17f8a6f061e099c8b1800f007e29cc53d871127b60ed4a248a7108e21444169880b1385099e007803f14e629ec17f87110e86147c0a989cd04ce0192187c00f05fe00fc234845708da29b453895e10ec90bfe00782ff064200fc53e830f0eca005c53c81010bc2003c5368a6f0882005c53c8a731d620dd453d82f705d21a6c725870108ae29c2190c00f007e29f41878a6d05fe29bc7578a71086629cc073831b8492026a187c00f007e0c3c0e18a7a861f003c01f8a7d002e29e47ad8a7285ff3a1c007803f14fa003c01f801714f206f408085e105490b461ba82e905b50abe14582ff061e008433f82f0855b0abc15683a505a10c3e17f830f0515046600781188517003c14542f185b602ec1d281c0857f003c18d40f184ee03c407282be83671a5c320863d03650b8e007802700dd0b5e00793ca85430bc4150421b801e00fcabf40a7801e029a0b4c17f0915006600783408013003c0b480090032058c008821b0d76159a103c649040d07260078b69126647dc38d94170d76) (q (ReplayFast.packedGroup 6 0x28ca814063801602ac0de851509fa3abc295944900d602942b8804100aa04c4121821906220dd436786a3200a02742d9806280d702ac27384550852128c03584550156139c21584290962128c31f9449273a139401a8eaf0a461a3400c8269023a593413b411d82c615fc0cc822f02de1652007c00f023909a600793b28397003c0e5422d801e08b2065c00f0195017e007805e81d7003c07541a9801e06a2000c00f0001099e007827c84c7003c1434261801e098a070c00f01c1085e007821684bf003c1734223801e088a098c00f026109760078282825b003c0964051801e014212ac00f2761006e007801a80df003c037416b801e05aa127c00f054d090e0078284846b003c3304233801e198a118c00f2ab10866007865c8427003c6524211801e0af2105c00f08b50816007834e8403003c13f4029801e00a20ffc00f09d907f6007831280a7003c02941f9801e0e6a0fbc00f0dd907be00785ec83db003c37941e5801e227a0efc00f196507760078bb883b7003c55241c7801e51020e2c00f124906e60078a74836f003c45341af801e24ca0acc00f02b106b60078b0a834f003c584419f801e23ea0cec00f16b5066e0078b4e832b003c5574191801e280a0c5c00f15f906260078b548303003c5a94179801e2d720b9c00f156105c60078b6082cb003c5b3415f801e28120aec00f15fd056e0078b5e829b003c5b8414b801e2c020a3c00f16d1050e0078b768283003c5b7413d801e2d6209ac00f156904ce0078a9c8257003c4a44129801e2822093c00f1415048e00789ec823f003c5034113801e283a084c00f13b903d60078b7a819b003c5bc40ab849202ac22a80350d1902ae00780ab037a3fbc75d800b0afe11548c48eaf289204fc2ef824f03a203340f7834127660ab41548213055502ae22a8035015619ec29f80a501ab4c9c10440ab88aa00d434480b10a7d00d622a80350cea02fc09e80ab08aa00d433a844f001606f4a8a82f0806b11540de80351e5e002ca8a8012817f150429f84a318e500d605f80348117003c06a8284806b18740de92b3289200d402b86011d5e022c05580c302b60c0c315862101de06bc32c40ef801e020402080ef050a039432e40ef81aa034e19880d281cb1b3c351850901c71c44a0691ae81ab003c06a408b88aa022a06ac217018b03ec8a2408b8116002a05fc455014602dc2a081710a7d02eeb2b80f08153190c9d2401f801e007a046c00f004e2de2036c06d27e1022e6ab8d5307463532020c03f008100ee01d8e8c811305bc363406382de02d2020c00f00820234031808b141a04a4234846d08c600741cd808901e62e0a045c00f0082023404a8063086202a4319839b08da11ac232808b0016022428284c12b1e0582054c00f0082023404a80630862029c045846d08c60e6c0a48088814f141426b8133091e126c94a852e80c7003c020808d014e2e0c9ec80630252024c5064063801e010405393d900c6023428a80a9141a054c8688545073619441ea800a8153003c02080a727b22e0c0468093812a024c134828d09be1e6424c829c814f003c0318041011a1c6c0538515235214fc8a584a502a6002c0398a0d071a0e6c21d901880c7003c03180a70cce010404681a701762e0c3888093141a054c69d853f0152022205dc00f014e09449528a0c8153003c020808d222e1c545c181910e49018e00780a7015228340a981b9001e199c58380a7015228340a981a701124bc403140a9801e199c5838189034d029e0078041011a022c09480d51419018e0078041011a002c0ed839b00e65b1c5c1404180c6115c02081c080cb115c28983d92da23ebc2518429012202948c38409075a1e52031c00f011601040548ac3141901760078067278a02d4173910e8083003c0548a0d0082002c0d3832521d2034c3ca83a5014d010600780a9141a01941cd80410116110c044805d088d00ee01d80ab2a19010600784cd015228340d38041227e144ca8680570b7901060078431034e13340548a0d00ca0e6c1c7806322460f142d2837306fa022407d80e7097e0c54436880b10220fd475b885b230e04d410e866a807713341c78063078a010401d837d06fe448c273851524163b149cf81a28153003ca24812880cb003c054808b1d5e2e0c19890cb0cce1c440de80890a4201940d340a9815218d402ec09100b902a600790b51705029e2dc8314813736940054097803a3fbc2748ee0811b003c01f8b628117003c1374089801e067a043c021036e03140e04073801e3abc0de8017003a002c04080731406021c5024073801e06f400b8073010e2d5c276909f04ee077c100408781ce10cc18d4073801e3abc0de8349169d01560078072803b003c004803f00fa007402a8b08803b003c0058059001200fc03e8b7d010e2d6400e80171702541443487ff2892065433140879a76007203ec00f003a005c02c804f007e01f41cd85110e2a25fc44192e50e5e2d5c30082930e2501f600b80799eb6013a02cc03f003a005c0058eaf00b2003c04080791eb62d8a03cc00f037a02040308f5b16ad0186219846d03810166007801d1d5e06f401f800900162d64331838d08662dbc65280e722b6026c02d81f680ab094400ec03f001e015405a801d001606a405d4055802a093c02c8055054605040db4059803a) (ReplayFast.packedGroup 6 0x2bc053815d2a7201f2004c083001202bc03e803f033e030c01282f7006e014400b818b0056185418480410cca0524099820702b9030e0418009015e01f4034824e81070024057800b007e06b400782c7049d003e01f81ad0662003c231845703160574a6a8095093a50c2007c07d007e06b4a0e8041038e4a0a004c03f00fa00240d680e100165b8ca248041001e057426385ad038e22b411b882b016a1bdc7e8869b0006020c102407d807e00d406180e102a651240ae80c500fa4b9c0c540c5807e030c070944902ba054c01a91030272062a03ec03f001601f4af081ac818703140f280af006a00fc874879d11263ddc0d680170185031601a804103ca02bc01f90e90f2a16e480d814a818741e412740a7887a18cc04a80a6814b0294087406f93f20b5416e80f4802b00541124065895613ca030c03f03350176a14800b04361104037403b8042031c0e04035807e00ec10b80350286046485a8218806b00d41199449043200ec10b871700c2230c11a403580c208d401d8217007e00d4079813c806b018411a803b042e18bc02e86a900690186009823300ca00fc0de813d00c2002a032c1fb00bb00fc01d821700821b3c02e814300ca043c009823301860a3410c40c3807e00ec10b805d028601940878013046606f409e81530282039cb53800b0a8a030c184832d09c6069a061c03b042e00fc02e814300ca043c0de813d0282004c373823280cb00ec32b803f00ba050c02082170c624a1410c81532892557202ec03b042e010436780270a0a08649af883100ba0cc43ad83c1021e09246fc405d9e923adc01f803b042e009c10c83090e9604dc31582d7044202443ad810f04923a2c9258459001604f421f8dfe807700fc01d81190432499c0a1405380a6010201dc03f0076017409e801d0432084c01f827b0281017601d801d043200fc07d8073046a002c0a08065242208ca01dce8701aa11a42668017008200fc09e803b2892094411981a70282147421b86330da603f4265847100ba030c062837307160c5497c85b90b4a21ac855403b807e04f400b821901aa4bc401d8149046503562348017008200fc130804700a60924aff8155043205049a5830906ce0852062c51d067e127a061c3c7078a16941c58d8a80b3016432281d302d902fe25f8f19214102f612480f10366083a05cc0f100da0072059cb11001502be01f8122815711a400540a5807e0802051c03f02b502768a5800a8077452c2348e87099a004c01d408b82de0a6203dc03f02bd014e023805300d601ec08c81130286076c02a811280f7011c029806b0dd64444177913b014a05e40ad80a305a2002a035c01300e6432c1194053808e01ec02990cb00e5014e375804700f644e4315911105de0274029825d036e0c44261947d079220cc035800a80a7011c03d82ef22221c6c04e86eb012a014c04580af028e461c035879480a7104c0298278813b0644045818080f701ec128811880f7011c0898325013a04f40de807a813b044c37783e5013a01cc075808102ee29ac05a409d8a1e050c261809c814b1bac02380a5033644ec09e40a5808e06f4177807b80f6050a051c505008e130c0e2823302f245e4035c46b0b724174124836700d609da04ed47d106220cc04cc7ff086a0254aab915f23d2105203dc07b011714ac118407b808e0bbc089952f106616e480d811e80ef0074023807701ee03c203bc03f008e57fc00f80f1039601b62e886970dbe13441c181b30d7a02f42a9824c80d71884036868880d341e4118830922560102028c03705ee16047f2811b22a5011e0878047002e07e409680ed1eb608d2025c03f02e1011e0f48f8102590116924805111fe041c19c8841029e4c9c05880a50405003601f8188800b004c23680050946012c2a080c3008e00340228dd3076e00e2023c46d0026005c2cd868b041e0262022c46d000a128c2a080c3009612a425784b10026148c0068dd30cea019c05a85a103e206c2002c46d000a01140fa80b90d1101160028045008d018e01f8164808f11b412285f508da07acb0080ce808b001423680c3008a083c344868b0bea174c3c181e2808b0014006403581260862019c1ef01c500360a980c308da015c0b386890d1618042fa85a50af218840068045042a078c3c1810303bd00360208013007e0204077800d0d460b5a006c1bd00260104006808101de12f404585070e520b5a002c46d006a00cc0a980c326160012006c34d026200fc062813c800b005c02086410bf6015c00981bd00f6059c29181e3001a00149bf8047042a04940cc8389063a11e412d8535290a08fc06e86c503e205bc05a8bbb069a12f4031803f026201dc0cd406385da0102023c61d03060d9c6ea820c806b00cc2fd80130caa054c061862b08da015c30686010c4200d429a859901dd00d68c480ee806711b49858249264e033a011c0b30045004e1248033006a004c31f82e4806700d422a8244802711540198063006a004c7228208802702ac273803300d6002c0de91ed08aa011c05880130855011e019806b001606f48f68455017e004e33d8012806702ac2738455008e10a41cb8032808f011c019c03300d600d422a806903a20734346406b80c606f405591ed09ce00d422a838f099a471422883c30cf60352031c1bd015647b42738063238a)))) (q (q (ReplayFast.packedGroup 6 0xcb404f8049006a02ec310804103fa132c00a888d0e961d1c31584dd272a20fc2d28120802b00043a1810f0c42116404f82491f62219c05a814500290126002803f001200c40f3809f00021d0c087813f01c20cb436c80fd004e05448f881e104ee223405a882b1f563ec41d7804103fa06342658e6f21560ac40bf869b0b4a094c0eb9115053500c60008743021e00140188043a1a200d2018c03f001200043a1810f002605741968005004e05448f881e104ee223405a8fab006206d41d7402bad9201049308080801300043a1810f000a009c004824f21a200d438896c900820204010c0431131002631d80010e86043c36c832d0e9622344158009006a188405d8021008100260008743021e00140138711065a18ec36c874b111a3ec443380b5111616e401f80090ba65b240a38471097e039c18a91cd06e60e2c015838d05c6002c22e83a0805718ec59a92d500150026020808105ba08ea002c001007e00140048017099e043c0de80132136145401a802b015e090c014813100f60c4418f871103c20b2c23884bf239a02d4162800a805700fc01581ad02ba00f631d8092805700fc1958f412bf20532004c0050002002401a8001007e00ac0f481af049e04a47a08f331fc2033413b879702d63eac0dc806d009a002a015c03500023cf441a8fab008e00ac0f2907880571314288803f015e06dc88486e9048609dc03a816b017a01ec05980b4801302ec0234005808200241188009000a0104000803f015e049c12e862100563bda004c0050082000401f8515001202bc0938621061606fc08882428013001428a8041000200fc00489f9060e0c2c07d870f0422071c73e81ac8013001402080011fc20cac3cb8fb1209602d400480338c420c1c07481bf0e3a09d40444009807e01bc1334005806a14440208001008e00141188d15015e097426280fd2df20b7413b86d31e7a3bdc06f8831106a1a6c3e1882b1f5642ac8c885a500ae0a6c1298ee7056605a405a4005806a010400280af24c20c42002c035008200fc00280b504be0bcc7fc814a800b010402a8001008e14ac01a803f0012002c03984c7038e054413b80050b4a00cc43486f70d460202019c041007e3adc7a48fe129c206b2002c001008e0024019800502de25f2002c24900920012019c24902de122c002c0b7000a080a004c2490baa019c131839303b10006004831d0012079415a800080630214020401581b20d8a004c0012c2a000469d944902a6002401f800b003a080400a80411e2200d401885a50b6202d40198639033a3c540a64033800214ac0a884cf007e0804004817300661a6c38486e104820dea018c035007e0804018806300c21b6419684410c1203e2018c03f0062215c3ff8f4923fe416c0ce4033806a018c03086090db200ca018c035007e10ec33486090c72067200ac001289234ec005801d007e002400a85ad10d242aa00ac6ef04021ffc7a4905b03ba47fc0b240038d36270c0a34001802a0004001800910e61e140208027007e47640a34021a28206fa00ac003008200c42d780b50002005400e8657004100c6001804121560022015c69b037d00860338020802b0024000803f011a416c4468fab0006010401e80fd1fc6088a001c001004e002401f8003011a416c4468fb1002a219c0dc40158012000401f8003011a416c44585b9065a1b640158015006200fc171800b047a088c76883ab0e3d00c6013803f02a205bc09a40158002000c004803f011a1b64196905b111600ac005803f011a195c00a8031006a1c441328241011e079c101809f07b211340f940318c4e0904047820c805716e43fd803f011a009c033802b05c6117c1388222805745ec05180670bae0f94287843723aa0f441c5837704820dcc1fd83f900fe18048f6820c80070004013803f0006028c319801d028e00ac218845f05c600c403385d700a20ddc1c59137100216e44e1869b045101461e8850b06e647b418a88110ffa0fec1fc807f0c02068a018c001007e06a402e8d31003900ae0008027007e051c073850b001203f400e802b037206a416c803100a201769ea81ce80a313441e583c300ae0dcc05f4031807e06a442381ce8057000400e800f8bae34c2001c01d09a21b7c013803f003e027c229838f22f63a2c0d281a927920414018814701ce333a000c00900060cac83c80010012000c19580ff001e195c01f81af030253540518051037207dc0f682f3008200ac8fb83cd1b3e191c32481ab021a346405880c900ba36d2028c009000603fc1958001007e0604a6a80a3001e08c47f080410f2e45ec7d5800b0992493c09a8051006a57e40a34051807e0722015c001007e060400180091fc200ac3ca40018012000c19583e52b9e0002001c25d001201a40ac80510012097401f95250016255441a80031f5601f2001c3e502de000c1508619000101f6374810880a30974098800f00120144034c0b520aa039c1884051807e063c41a8fab0dd20424028800b062221448ec869b2d220102028c16f031e20cc2dc82b9062100ae79592e50069003e004800f04860974b31905a801f002440d832b007e41e40664009807e01440d68009049e038401580af03161d6c147400980a2002403e8515001e15140574051801201f40e1807d007e093c0708069015d00ae01f824f01c2) (q (ReplayFast.packedGroup 6 0x40038027000a028c04f823d0d5a00fc00f8009021e092409f863f02f60662004c02700020014051809f00be00fc046862b1632223c42d888b000e54e40c081070cae08f400180410dc6069400580cb030e02d4120816f049609cc32640038b7200fc04680270e2e54e40c0851f000618040048f9704ae051a004c00b019656b2001c027007e000c0df4007807e0004002802701460034004800f011a010401a80db0c62467c38880071115003e083800e801300fc00680db006a1444002802701460004004843100220054046805f1e6a222c77e8ffd1e5600ec0c9401588a60072008c6e3020e08f400e833902161d74268910b08460192004c001000a009c0518107001208b40a8800f803a0ce43034009801a009c007800903ee0752004c027001a036c01a8511000a028c8bd80091e6a00b460f400f84820004371800d01b6001401380a3020e02d404f81a50016007400485b10c620a943d38246801b00d400280270146000402c815104ee017c0068efd1ffa3cac080400d804e0014051800100b2017c01f808d11162c64315809f1c1a09240be40079e5600fc0138147008200bc01a4005800e011c006843d000a021a006c007008e18cc209828b001a004401a911100010036002800d008200fc0074011801a0104002803f000e011c3198413000204e41458181008a003e1188128801b001c023863308260a2c003800d000214a4209801d09a20052006c005057d001e0028007001e0afc000803f035e055c020800d006a3d6c0a3400f800a009c15f400d8cae00fc39380bb00a5001e0068027000e499c1214007801a1414003800b000a4e644188f490ffe10e41c68249082618ec20d8417226e025426f801101521194010400d800a00fc00780cc800f001401f8007006a003400d800f801e0604002803f00be1c5c3928146801f0c14112800e8037001c01a80bb00820034367846b0492006c282863b082610d49c584ff00430874113822b1bfa36fc9d58d988037009c0388030801b001405d8041007e023406682430a0a130cae8883110660264038819c800f0014003800c801f00f4094400d807e051c0a6802721660c42003c007001a174426887110c7600040c2869b001e472a008c2e30261003e4458f2b0141003631d8249008212f435186cf11320394446860110564794a8f4007800a00fc04680cd048632647364005801a00840058433071a001c0078011003600d402083d108da09240118091012a00140a980cf00fe0a440404005882600fc1218029000a1b3c8e44023801a10cc003800f002200d4020803f02c2068440085b918960532010c00d000e003c008801b23c200d4295815104ee01041f2815302ee020405a86a300460014010402384860bb4811401b806a0104209810f014a194421b80d101563972008c00104a2004200ac1070dd6492477084e909e213e474c4011801e00d40038041001a00fc008800b00e603440234011801e00d40038041001a0f442878001002a452c00884e9003653d409b862b0e2a02b200ac00f006a001c020809500233d6c188400f800e01040068515001e02d400a8037002218043198437046e16bc33688570ffe47fc04e40158826008c3108015060d008e011800f016a001c020800d0826043c0528437046e16bc338896f10b2025441582430d9e065a011c00f016a14540038041001a104c868810f014a10dc11b85af0ce2215c3ff91ff0a8a002a007c007001e0044019810e802314541858046801f1454003800d0cae18cc00780370c02013c140809c801f003431986570a2a001c020800f0022002c1c691ff0b5a200c86e8381009d004600685450292090a007c0f30019001e0068001001e18cc21b802308d2002c8ff87ff10ae061c05a802b2bc200d400396e1002100ae000800d001e10dc01184690016005c31991ff0ffe215c0c380b5007e04ac00381390069008e00b800f0c66104c32b8651001a10dc161400f80021b8c00b84cf001a00fc08796c92546002c93e870b0d3616943808311029a025411c400d801a003c011810f082600fc100865108c63a1c72e843b0015008e00b8041001a009401a800f00f100360078001001a00ac01a851500464444098914b013500c601e81308057003c00686330a4614ac2098001007e00ac02084cf002e1b8c328819d02a2065410f8131020e0c9c09d82c9111612d47fe8f2b2cb61e2c129869b011609b2015cf5b001e1bbc0274023801e003431984130515003e0de81ff001e00d4124846d000200fc1a6802300721a2c300862b005601cc0ce80e501820102015c1bd069a07fc0078035000258540988095230e1e542dc92a30055008e0de834d03fe003c01a85a5004658540988095230e1e542e885b90057406c0204023837a0d340ff800f006a000401f800b00e6067401180412dba5b2405a813100b6034a00ac46d04921a24306803f09d217dc8a580730ca9003e124846d0c420c1c01c81bf0d121c740ba4009807e007404640058e1e1c4418380348003003c0008005001200fc023807721a206b40158034801f00240028027000200fc07080db003e023407e8015006a003c0209261028d003e00e800f0171005601f80bb0c4201040df814703fa4262004c005004e000401f851f0e86043c004803101c2007c0f380fd0db2) (ReplayFast.packedGroup 3 0x4001800d0096025c0318327007e5b24020887d02f10036002803f0012000c000800d04a20592006c005007e0024006819b0a3e0c9c38b86311632222c0978178801b00240018005007e06f40b88179001a003c00e80631e6a222c77e85b9062a0dcc07391012d2e00d403f830c801f3a1c001400d80063a1c34d8005001200fc0bc8003037a05c400e8063022a270a004d4490005001e01f820a8007009c00080050146003c01f808d000e007c002802701460004a9c8181047a1ab400481170016003406d86311e6a032c445888f10b6000c0c38041016a1aec12080d6801b027c124813f1c1a05ec1ef81988013))) (q (ReplayFast.packedGroup 2 0x145432b80170006001401f914b001639dc00386ad009e002403d819b0f361c7a004c1bb001a07fa003c0170082000c28a914b0016131c32b8e770002407c18480250012013c00680e70262001c1cf400d802e01042d684411cad00260018005007e05cc332807a800700140048003001a012c02180050012) (q (ReplayFast.packedGroup 1 0x962000c005007e005c0208001000e012c0358f5b02f1001e0008013008d000600b8041000200d432b8078800300043759139006e189417b869b004a) (ReplayFast.packedGroup 0 0x2000c15f40018002000c00c803f04aa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34358 : (runProg 6 (evenMask 217) (s34358,get4 s34358 0) p34358).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1910 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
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
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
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
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3950 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4189 := (m.poolC true [14, 19] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [14, 19] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4229 := (m.poolC true [14, 41] [16] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4599 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4625 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4627 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4687 := (m.poolC true [41, 61] [32] 0 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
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
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6129 := (m.poolC false [6, 27] [40] 0 0 (by decide))
  have Z6133 := (m.poolC false [6, 29] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h23 h29 h30 h64 h72 h76 h78 h86 h87 h92 h93 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u22 := (R u86 Z1095 86)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have good : Claims4 f s34358 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z3682,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1141 86),Z5268,(R u86 Z1141 86),(R u86 Z1141 86)⟩,⟨Z1985,(R Z6261 u16 16),Z1985,Z1985⟩,⟨Z2734,Z7679,Z2734,Z2734⟩⟩,⟨⟨(R u14 Z256 14),Z3876,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨(R Z1330 u30 30),Z5389,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2177,(R Z7065 u16 16),Z2177,Z2177⟩,Z2879⟩,⟨⟨(R u107 Z551 107),Z4484,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1558,(R Z5666 u106 106),Z1558,Z1558⟩,⟨(R u45 Z2331 45),(R (R Z7271 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u23 Z941 23),Z4668,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R Z1778 u106 106),Z5786,(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨(R u113 Z2553 113),(R Z7447 u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3724,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u23 Z1158 23),Z5287,(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2025,Z6717,Z2025,Z2025⟩,⟨(R u86 Z2775 86),(R (R Z7739 u30 30) u92 92),(R u86 Z2775 86),(R u86 Z2775 86)⟩⟩,⟨⟨(R Z352 u87 87),Z4204,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R Z1359 u92 92),(R Z5592 u106 106),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2226 107),Z7164,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2957⟩,⟨⟨(R u109 Z659 109),Z4558,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u29 Z1584 29),Z5689,(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z994,(R Z4687 u106 106),Z994,Z994⟩,⟨Z1847,Z5815,Z1847,Z1847⟩,⟨(R u113 Z2617 113),(R (R Z7522 u30 30) u92 92),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3767,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u86 (R u72 Z1239 72) 86),Z5305,(R u86 (R u72 Z1239 72) 86),(R u86 (R u72 Z1239 72) 86)⟩,⟨Z2061,(R Z6797 u30 30),Z2061,Z2061⟩,⟨Z2818,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u72 Z395 72),Z4246,(R u72 Z395 72),(R u72 Z395 72)⟩,⟨(R Z1408 u92 92),Z5620,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u43 Z2247 43),(R (R Z7201 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z2993 u106 106)⟩,⟨⟨Z758,Z4579,Z758,Z758⟩,⟨(R (R Z1622 u87 87) u93 93),Z5754,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R Z2486 u128 128),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R Z3210 u128 128)⟩,⟨⟨Z1016,Z4720,Z1016,Z1016⟩,⟨Z1882,(R Z5840 u106 106),Z1882,Z1882⟩,⟨Z2662,(R (R Z7577 u64 64) u128 128),Z2662,Z2662⟩,Z3570⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3842,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R Z1301 u93 93),(R Z5357 u106 106),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2089,Z6887,Z2089,Z2089⟩,⟨Z2852,(R (R Z7848 u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z4431,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1426,(R Z5640 u106 106),Z1426,Z1426⟩,⟨(R u45 (R Z2312 u13 13) 45),(R Z7238 u92 92),(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4620,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1674 u92 92) u128 128),Z5770,(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2518 113),(R Z7401 u92 92),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3324⟩,⟨⟨(R u29 (R u23 Z1057 23) 29),Z5240,(R u29 (R u23 Z1057 23) 29),(R u29 (R u23 Z1057 23) 29)⟩,⟨(R u109 Z1931 109),(R Z5860 u106 106),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2679,(R Z7646 u92 92),Z2679,Z2679⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3688,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u86 Z1145 86),Z5272,(R u86 Z1145 86),(R u86 Z1145 86)⟩,⟨Z1991,(R Z6309 u92 92),Z1991,Z1991⟩,⟨Z2748,(R (R (R Z7696 u64 64) u92 92) u128 128),Z2748,Z2748⟩⟩,⟨⟨(R u72 Z277 72),Z3881,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1341,(R Z5403 u106 106),Z1341,Z1341⟩,⟨(R u43 Z2211 43),(R Z7098 u30 30),(R u43 Z2211 43),(R u43 Z2211 43)⟩,(R Z2890 u128 128)⟩,⟨⟨(R u107 Z558 107),(R Z4491 u106 106),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1572,Z5670,Z1572,Z1572⟩,⟨(R u45 Z2335 45),Z7279,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3102 u92 92)⟩,⟨⟨Z970,(R Z4675 u106 106),Z970,Z970⟩,⟨(R Z1782 u106 106),Z5791,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨(R u113 Z2557 113),(R Z7456 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u23 Z1164 23),Z5291,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2044,(R Z6738 u92 92),Z2044,Z2044⟩,⟨Z2781,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z383 72),Z4216,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1364,Z5596,Z1364,Z1364⟩,⟨(R u107 Z2232 107),(R Z7177 u16 16),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2963⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R Z4565 u106 106),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1588 29),(R Z5696 u106 106),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7340 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨Z998,(R Z4692 u106 106),Z998,Z998⟩,⟨Z1856,(R Z5823 u106 106),Z1856,Z1856⟩,⟨Z2634,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2634,Z2634⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3799,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u86 (R u72 Z1243 72) 86),Z5309,(R u86 (R u72 Z1243 72) 86),(R u86 (R u72 Z1243 72) 86)⟩,⟨Z2077,(R Z6820 u30 30),Z2077,Z2077⟩,⟨Z2830,(R (R Z7817 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z399 72),Z4274,(R u72 Z399 72),(R u72 Z399 72)⟩,⟨Z1412,Z5625,Z1412,Z1412⟩,⟨(R u43 (R u12 Z2251 12) 43),Z7208,(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,(R Z2997 u106 106)⟩,⟨⟨Z773,Z4586,Z773,Z773⟩,⟨Z1630,Z5758,Z1630,Z1630⟩,⟨(R u113 Z2506 113),(R Z7377 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3235 u64 64)⟩,⟨⟨Z1022,Z5195,Z1022,Z1022⟩,⟨Z1887,Z5845,Z1887,Z1887⟩,⟨Z2666,(R Z7597 u30 30),Z2666,Z2666⟩,Z3578⟩⟩,⟨⟨⟨(R Z191 u76 76),Z3858,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1306 u93 93),Z5361,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u72 Z2093 72),Z6956,(R u72 Z2093 72),(R u72 Z2093 72)⟩,(R Z2861 u64 64)⟩,⟨⟨(R u12 Z475 12),(R Z4448 u106 106),(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1431,Z5644,Z1431,Z1431⟩,⟨(R u109 Z2316 109),(R (R Z7247 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4627 u106 106),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5774 u106 106),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2523 49),(R (R Z7410 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3337⟩,⟨⟨(R u86 Z1124 86),Z5244,(R u86 Z1124 86),(R u86 Z1124 86)⟩,⟨Z1947,Z5864,Z1947,Z1947⟩,⟨(R u49 Z2687 49),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u23 Z1150 23),Z5276,(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z1995,(R Z6590 u30 30),Z1995,Z1995⟩,⟨Z2763,(R (R Z7711 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨Z300,Z3885,Z300,Z300⟩,⟨Z1351,Z5408,Z1351,Z1351⟩,⟨(R u43 Z2216 43),(R Z7119 u30 30),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u12 Z579 12),Z4495,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u29 Z1576 29),Z5676,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R (R Z7291 u64 64) u128 128),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R Z985 u87 87),(R Z4679 u106 106),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1818 107),(R Z5803 u106 106),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2602 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3758,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 Z1172 23),Z5297,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z2049,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2049,Z2049⟩,⟨(R u23 Z2796 23),(R Z7776 u30 30),(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R u72 Z387 72),(R Z4229 u106 106),(R u72 Z387 72),(R u72 Z387 72)⟩,⟨Z1383,Z5610,Z1383,Z1383⟩,⟨(R u107 Z2239 107),(R Z7184 u16 16),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2971⟩,⟨⟨Z724,Z4569,Z724,Z724⟩,⟨(R u23 Z1592 23),Z5700,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z7352 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R Z3183 u30 30)⟩,⟨⟨Z1002,Z4701,Z1002,Z1002⟩,⟨Z1863,(R Z5827 u106 106),Z1863,Z1863⟩,⟨Z2647,(R (R Z7545 u64 64) u128 128),Z2647,Z2647⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u72 Z1247 72),Z5340,(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨Z2081,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2081,Z2081⟩,⟨(R Z2837 u87 87),(R (R Z7826 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u72 Z404 72),Z4294,(R u72 Z404 72),(R u72 Z404 72)⟩,⟨Z1417,Z5629,Z1417,Z1417⟩,⟨(R u107 Z2276 107),Z7216,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u72 Z811 72),(R Z4598 u106 106),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5762 u106 106),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2510 113),(R Z7385 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3252⟩,⟨⟨Z1031,(R Z5202 u106 106),Z1031,Z1031⟩,⟨(R u45 Z1892 45),Z5852,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2671,(R (R Z7622 u64 64) u128 128),Z2671,Z2671⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3862,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1311,Z5375,Z1311,Z1311⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R Z2865 u64 64)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z4460,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨(R u29 Z1477 29),Z5648,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2323 109),(R Z7252 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3054⟩,⟨⟨(R u86 Z921 86),Z4636,(R u86 Z921 86),(R u86 Z921 86)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5778 u106 106),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),Z7429,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3353⟩,⟨⟨(R u86 Z1128 86),Z5250,(R u86 Z1128 86),(R u86 Z1128 86)⟩,⟨Z1955,Z5868,Z1955,Z1955⟩,⟨(R u113 Z2708 113),(R Z7655 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3718,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1154 23),Z5282,(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2018,(R (R Z6628 u64 64) u128 128),Z2018,Z2018⟩,⟨Z2771,(R (R Z7735 u30 30) u92 92),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z330 72),Z3962,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1355 u92 92),Z5415,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2222 43),(R Z7142 u30 30),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2942⟩,⟨⟨(R u12 Z589 12),Z4508,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨(R u23 Z1580 23),Z5683,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R (R Z2381 u78 78) u106 106),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,(R u45 (R u29 Z3125 29) 45)⟩,⟨⟨Z990,(R Z4683 u106 106),Z990,Z990⟩,⟨Z1833,Z5807,Z1833,Z1833⟩,⟨(R u113 Z2612 113),Z7506,(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3762,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 Z1210 23),(R Z5301 u106 106),(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2054,Z6788,Z2054,Z2054⟩,⟨(R u23 Z2806 23),(R Z7784 u30 30),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩,⟨⟨(R u72 Z391 72),Z4234,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1398,Z5614,Z1398,Z1398⟩,⟨(R u43 Z2243 43),(R Z7192 u92 92),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z2983⟩,⟨⟨(R Z749 u16 16),Z4574,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1617,Z5704,Z1617,Z1617⟩,⟨(R Z2482 u128 128),(R (R Z7357 u16 16) u92 92),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3206 u128 128)⟩,⟨⟨Z1006,Z4706,Z1006,Z1006⟩,⟨Z1875,Z5836,Z1875,Z1875⟩,⟨Z2653,(R (R Z7560 u64 64) u128 128),Z2653,Z2653⟩,Z3559⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3828,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨(R u29 Z1267 29),Z5349,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨(R u72 Z2085 72),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2841,Z7838,Z2841,Z2841⟩⟩,⟨⟨(R u65 Z440 65),Z4310,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u12 Z1421 12),Z5636,(R u12 Z1421 12),(R u12 Z1421 12)⟩,⟨(R u45 Z2300 45),(R Z7229 u30 30),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4604,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1654,Z5766,Z1654,Z1654⟩,⟨(R u113 Z2514 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3261 u128 128)⟩,⟨⟨(R Z1040 u92 92),Z5207,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1918 109),(R Z5856 u106 106),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,(R Z7634 u30 30),Z2675,Z2675⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3868,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1321,Z5379,Z1321,Z1321⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7041,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z2872⟩,⟨⟨Z512,Z4468,Z512,Z512⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5652,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 Z2327 109),(R Z7262 u30 30),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3074 u64 64)⟩,⟨⟨(R u86 Z926 86),(R Z4650 u106 106),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1756,Z5782,Z1756,Z1756⟩,⟨(R u113 Z2549 113),Z7442,(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3375⟩,⟨⟨(R u86 Z1134 86),Z5254,(R u86 Z1134 86),(R u86 Z1134 86)⟩,⟨Z1964,Z5872,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R (R Z7666 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3683,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1142 86),Z5269,(R u86 Z1142 86),(R u86 Z1142 86)⟩,⟨Z1986,(R Z6269 u16 16),Z1986,Z1986⟩,⟨Z2736,(R (R Z7688 u30 30) u92 92),Z2736,Z2736⟩⟩,⟨⟨(R u14 Z265 14),Z3878,(R u14 Z265 14),(R u14 Z265 14)⟩,⟨Z1338,(R Z5391 u106 106),Z1338,Z1338⟩,⟨Z2178,Z7083,Z2178,Z2178⟩,(R Z2887 u128 128)⟩,⟨⟨(R u107 Z554 107),Z4488,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u86 Z1560 86),Z5667,(R u86 Z1560 86),(R u86 Z1560 86)⟩,⟨(R u45 Z2332 45),Z7272,(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u23 Z953 23),Z4672,(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R Z1779 u106 106),Z5787,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨(R u113 Z2554 113),(R Z7448 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3733,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1159 23),Z5288,(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2032,Z6719,Z2032,Z2032⟩,⟨(R u86 Z2776 86),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u86 Z2776 86),(R u86 Z2776 86)⟩⟩,⟨⟨(R u72 Z380 72),Z4206,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1360,Z5593,Z1360,Z1360⟩,⟨(R u107 Z2228 107),(R (R Z7166 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2958⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4560,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u29 Z1585 29),(R Z5693 u106 106),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7334 u16 16) u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3145 109)⟩,⟨⟨Z995,(R Z4688 u106 106),Z995,Z995⟩,⟨Z1849,Z5816,Z1849,Z1849⟩,⟨Z2626,(R Z7523 u92 92),Z2626,Z2626⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u86 Z1240 86),Z5306,(R u86 Z1240 86),(R u86 Z1240 86)⟩,⟨Z2063,Z6801,Z2063,Z2063⟩,⟨Z2819,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u72 Z396 72),Z4248,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨(R Z1409 u92 92),Z5621,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u43 Z2248 43),Z7203,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2994⟩,⟨⟨Z764,Z4580,Z764,Z764⟩,⟨(R Z1623 u87 87),(R Z5755 u106 106),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u49 Z2490 49),(R Z7371 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3211⟩,⟨⟨Z1018,Z4724,Z1018,Z1018⟩,⟨Z1884,(R Z5841 u106 106),Z1884,Z1884⟩,⟨Z2663,(R Z7579 u30 30),Z2663,Z2663⟩,Z3572⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3848,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨(R Z1302 u93 93),Z5358,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u72 Z2090 72),Z6898,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨Z2853,(R (R Z7851 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z4432,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨(R u12 Z1427 12),(R Z5641 u106 106),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2313 109),(R Z7239 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4624,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5771,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2519 113),(R Z7402 u30 30),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3325⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R Z5241 u106 106),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1939,(R Z5861 u106 106),Z1939,Z1939⟩,⟨Z2680,(R Z7647 u92 92),Z2680,Z2680⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3707,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u86 Z1146 86),Z5273,(R u86 Z1146 86),(R u86 Z1146 86)⟩,⟨Z1992,(R Z6457 u30 30),Z1992,Z1992⟩,⟨(R Z2757 u22 22),(R Z7702 u30 30),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u86 (R u72 Z285 72) 86),Z3882,(R u86 (R u72 Z285 72) 86),(R u86 (R u72 Z285 72) 86)⟩,⟨Z1342,(R Z5405 u106 106),Z1342,Z1342⟩,⟨(R u43 Z2212 43),(R Z7108 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2891 u128 128)⟩,⟨⟨(R Z559 u76 76),(R Z4492 u106 106),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u29 Z1573 29),Z5671,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z7280,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z971,(R Z4676 u106 106),Z971,Z971⟩,⟨Z1784,Z5795,Z1784,Z1784⟩,⟨(R u113 Z2558 113),(R Z7459 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u23 Z1165 23),(R Z5292 u106 106),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2046,Z6750,Z2046,Z2046⟩,⟨Z2787,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z384 72),Z4220,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1367,Z5597,Z1367,Z1367⟩,⟨(R u107 Z2234 107),(R (R Z7178 u16 16) u92 92),(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z2965⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R Z4566 u106 106),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u23 Z1589 23),(R Z5697 u106 106),(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨Z2435,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2435,Z2435⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z999,Z4696,Z999,Z999⟩,⟨Z1858,(R Z5824 u106 106),Z1858,Z1858⟩,⟨Z2639,(R Z7532 u30 30),Z2639,Z2639⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3800,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u72 Z1244 72),Z5310,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨Z2078,Z6824,Z2078,Z2078⟩,⟨Z2834,Z7818,Z2834,Z2834⟩⟩,⟨⟨(R u72 Z400 72),Z4276,(R u72 Z400 72),(R u72 Z400 72)⟩,⟨Z1414,(R Z5626 u106 106),Z1414,Z1414⟩,⟨(R u43 (R u12 Z2252 12) 43),Z7211,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z2998 u106 106)⟩,⟨⟨Z774,Z4588,Z774,Z774⟩,⟨(R (R Z1646 u16 16) u30 30),Z5759,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2507 113),(R Z7380 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3236 u64 64)⟩,⟨⟨Z1025,Z5196,Z1025,Z1025⟩,⟨Z1888,Z5846,Z1888,Z1888⟩,⟨Z2667,(R Z7602 u30 30),Z2667,Z2667⟩,Z3579⟩⟩,⟨⟨⟨Z194,Z3859,Z194,Z194⟩,⟨Z1307,Z5362,Z1307,Z1307⟩,⟨(R u72 Z2094 72),(R Z6972 u92 92),(R u72 Z2094 72),(R u72 Z2094 72)⟩,(R Z2862 u64 64)⟩,⟨⟨(R u14 Z478 14),Z4450,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨(R u12 Z1432 12),Z5645,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 Z2317 109),(R (R Z7248 u30 30) u92 92),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z905 u22 22),(R Z4628 u106 106),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5775 u106 106),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7424 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3339⟩,⟨⟨(R u86 Z1125 86),Z5245,(R u86 Z1125 86),(R u86 Z1125 86)⟩,⟨Z1949,Z5865,Z1949,Z1949⟩,⟨(R u49 Z2688 49),(R Z7652 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1151 23),(R Z5279 u106 106),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1996,(R (R (R Z6597 u30 30) u64 64) u128 128),Z1996,Z1996⟩,⟨(R u86 Z2764 86),(R (R Z7732 u64 64) u128 128),(R u86 Z2764 86),(R u86 Z2764 86)⟩⟩,⟨⟨(R u23 Z316 23),Z3886,(R u23 Z316 23),(R u23 Z316 23)⟩,⟨Z1352,Z5409,Z1352,Z1352⟩,⟨(R u43 Z2217 43),(R (R Z7128 u30 30) u92 92),(R u43 Z2217 43),(R u43 Z2217 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4496,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R u23 Z1577 23),Z5678,(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2357 109),(R (R Z7292 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R u45 Z3113 45)⟩,⟨⟨Z986,(R Z4680 u106 106),Z986,Z986⟩,⟨(R u107 Z1819 107),(R Z5804 u106 106),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2603 113),(R (R Z7487 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3759,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1201,(R Z5298 u106 106),Z1201,Z1201⟩,⟨Z2050,Z6779,Z2050,Z2050⟩,⟨(R u23 Z2797 23),(R Z7777 u30 30),(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u72 Z388 72),(R Z4230 u106 106),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨Z1384,(R Z5611 u106 106),Z1384,Z1384⟩,⟨(R u107 Z2240 107),(R Z7185 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z2973⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z4570,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1604,Z5701,Z1604,Z1604⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z1003,Z4702,Z1003,Z1003⟩,⟨Z1866,Z5830,Z1866,Z1866⟩,⟨Z2648,Z7554,Z2648,Z2648⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3816,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1254,Z5342,Z1254,Z1254⟩,⟨(R u72 Z2082 72),(R Z6849 u30 30),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2838 u87 87),(R (R Z7829 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u72 Z405 72),Z4296,(R u72 Z405 72),(R u72 Z405 72)⟩,⟨Z1418,Z5630,Z1418,Z1418⟩,⟨(R (R Z2294 u76 76) u106 106),(R (R Z7226 u64 64) u128 128),(R (R Z2294 u76 76) u106 106),(R (R Z2294 u76 76) u106 106)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u72 Z812 72),(R Z4599 u106 106),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R (R Z1650 u16 16) u64 64),Z5763,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2511 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3255⟩,⟨⟨(R Z1036 u92 92),Z5203,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u45 Z1904 45),(R Z5853 u106 106),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2672,Z7624,Z2672,Z2672⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3863,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1315,(R Z5376 u106 106),Z1315,Z1315⟩,⟨(R u45 (R u43 Z2113 43) 45),(R (R Z7021 u64 64) u128 128),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R Z2866 u64 64)⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4462,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u29 Z1479 29),Z5649,(R u29 Z1479 29),(R u29 Z1479 29)⟩,⟨(R u109 Z2324 109),(R Z7254 u92 92),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3056⟩,⟨⟨(R u86 Z922 86),Z4640,(R u86 Z922 86),(R u86 Z922 86)⟩,⟨Z1731,Z5779,Z1731,Z1731⟩,⟨(R u49 Z2529 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3357⟩,⟨⟨(R u86 Z1130 86),Z5251,(R u86 Z1130 86),(R u86 Z1130 86)⟩,⟨Z1956,Z5869,Z1956,Z1956⟩,⟨(R u113 Z2712 113),(R Z7657 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3719,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1155 23),Z5283,(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2020,(R (R Z6649 u64 64) u128 128),Z2020,Z2020⟩,⟨Z2772,(R (R Z7736 u30 30) u92 92),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z331 72),Z4189,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R Z1356 u92 92),Z5416,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2223 43),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2946⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4512,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨(R u23 Z1581 23),Z5684,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7322 u16 16) u92 92),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3134 109)⟩,⟨⟨Z991,(R Z4684 u106 106),Z991,Z991⟩,⟨Z1837,Z5808,Z1837,Z1837⟩,⟨(R u113 Z2613 113),Z7507,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3763,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1219,(R Z5302 u106 106),Z1219,Z1219⟩,⟨Z2055,(R (R Z6792 u64 64) u128 128),Z2055,Z2055⟩,⟨(R u23 Z2807 23),(R (R (R Z7786 u30 30) u64 64) u128 128),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u72 Z392 72),Z4236,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1399,Z5615,Z1399,Z1399⟩,⟨(R u43 Z2244 43),(R Z7193 u30 30),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z2985⟩,⟨⟨Z751,Z4576,Z751,Z751⟩,⟨(R (R Z1619 u87 87) u93 93),Z5705,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨Z2483,(R (R Z7359 u16 16) u92 92),Z2483,Z2483⟩,(R Z3207 u128 128)⟩,⟨⟨Z1007,Z4708,Z1007,Z1007⟩,⟨Z1877,Z5837,Z1877,Z1877⟩,⟨Z2654,Z7561,Z2654,Z2654⟩,Z3560⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3829,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1278,Z5350,Z1278,Z1278⟩,⟨Z2086,(R (R Z6862 u64 64) u128 128),Z2086,Z2086⟩,⟨Z2844,(R (R Z7839 u64 64) u128 128),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z449 65),Z4422,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1422,Z5637,Z1422,Z1422⟩,⟨(R u45 Z2306 45),Z7234,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u43 Z3019 43)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4608,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1659,Z5767,Z1659,Z1659⟩,⟨(R u113 Z2515 113),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R Z1041 u92 92),Z5235,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u109 Z1924 109),(R Z5857 u106 106),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2676,(R (R Z7642 u64 64) u128 128),Z2676,Z2676⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3873,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1322,Z5380,Z1322,Z1322⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7043 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2873⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4474,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5663,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u109 Z2328 109),(R Z7263 u30 30),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u86 Z927 86),(R Z4652 u106 106),(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1769,Z5783,Z1769,Z1769⟩,⟨(R u113 Z2550 113),(R (R Z7443 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3378⟩,⟨⟨(R u86 Z1138 86),Z5255,(R u86 Z1138 86),(R u86 Z1138 86)⟩,⟨Z1965,(R Z6129 u92 92),Z1965,Z1965⟩,⟨(R u113 Z2720 113),Z7674,(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3684,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u86 Z1143 86),Z5270,(R u86 Z1143 86),(R u86 Z1143 86)⟩,⟨Z1988,(R Z6281 u16 16),Z1988,Z1988⟩,⟨Z2742,(R Z7689 u92 92),Z2742,Z2742⟩⟩,⟨⟨(R (R Z270 u8 8) u22 22),Z3879,(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,⟨Z1339,Z5392,Z1339,Z1339⟩,⟨Z2179,(R Z7085 u92 92),Z2179,Z2179⟩,(R Z2888 u128 128)⟩,⟨⟨(R u107 Z556 107),(R Z4489 u106 106),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u86 Z1563 86),Z5668,(R u86 Z1563 86),(R u86 Z1563 86)⟩,⟨(R u45 (R u14 Z2333 14) 45),(R (R Z7277 u64 64) u128 128),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R u23 Z954 23),(R Z4673 u106 106),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨Z1780,Z5788,Z1780,Z1780⟩,⟨(R u113 Z2555 113),(R Z7451 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3437⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3735,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u23 Z1160 23),Z5289,(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2041,Z6734,Z2041,Z2041⟩,⟨(R u86 Z2778 86),(R (R (R Z7747 u64 64) u92 92) u128 128),(R u86 Z2778 86),(R u86 Z2778 86)⟩⟩,⟨⟨(R u72 Z381 72),Z4208,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1361,Z5594,Z1361,Z1361⟩,⟨(R u107 Z2229 107),Z7167,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2959⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),Z4562,(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 (R u23 Z1586 23) 29),(R Z5694 u106 106),(R u29 (R u23 Z1586 23) 29),(R u29 (R u23 Z1586 23) 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z7335 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R Z3153 u93 93)⟩,⟨⟨Z996,(R Z4689 u106 106),Z996,Z996⟩,⟨Z1850,(R Z5817 u106 106),Z1850,Z1850⟩,⟨Z2628,(R Z7525 u92 92),Z2628,Z2628⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u86 (R u72 Z1241 72) 86),Z5307,(R u86 (R u72 Z1241 72) 86),(R u86 (R u72 Z1241 72) 86)⟩,⟨Z2066,(R (R Z6805 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2821,Z7805,Z2821,Z2821⟩⟩,⟨⟨(R u72 Z397 72),Z4252,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨(R Z1410 u92 92),Z5623,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z7204,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R Z2995 u106 106)⟩,⟨⟨Z767,Z4582,Z767,Z767⟩,⟨(R (R Z1624 u87 87) u93 93),Z5756,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u49 Z2496 49),(R Z7374 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z1019,Z4728,Z1019,Z1019⟩,⟨Z1885,(R Z5842 u106 106),Z1885,Z1885⟩,⟨Z2664,(R (R Z7588 u30 30) u92 92),Z2664,Z2664⟩,Z3574⟩⟩,⟨⟨⟨Z183,Z3849,Z183,Z183⟩,⟨Z1304,Z5359,Z1304,Z1304⟩,⟨(R u72 Z2091 72),Z6913,(R u72 Z2091 72),(R u72 Z2091 72)⟩,Z2856⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z4444,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨(R u12 Z1429 12),(R Z5642 u106 106),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2314 109),Z7240,(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4625 u106 106),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5772,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2521 113),Z7405,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3327⟩,⟨⟨(R u86 Z1122 86),Z5242,(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨Z1943,(R Z5862 u106 106),Z1943,Z1943⟩,⟨Z2681,(R Z7648 u92 92),Z2681,Z2681⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3708,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1147 86),Z5274,(R u86 Z1147 86),(R u86 Z1147 86)⟩,⟨Z1993,(R Z6545 u92 92),Z1993,Z1993⟩,⟨(R Z2758 u22 22),(R Z7703 u30 30),(R Z2758 u22 22),(R Z2758 u22 22)⟩⟩,⟨⟨(R u72 Z286 72),Z3883,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1343,(R Z5406 u106 106),Z1343,Z1343⟩,⟨(R u43 Z2213 43),(R Z7109 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u12 Z567 12),Z4493,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨(R u29 (R u23 Z1574 23) 29),(R Z5674 u106 106),(R u29 (R u23 Z1574 23) 29),(R u29 (R u23 Z1574 23) 29)⟩,⟨(R u45 Z2337 45),(R (R Z7286 u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨(R Z983 u87 87),(R Z4677 u106 106),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u43 Z1789 43),(R Z5796 u106 106),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3741,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 Z1167 23),Z5293,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2047,(R Z6754 u92 92),Z2047,Z2047⟩,⟨(R u23 Z2791 23),(R Z7770 u30 30),(R u23 Z2791 23),(R u23 Z2791 23)⟩⟩,⟨⟨(R u72 Z385 72),Z4224,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨Z1381,Z5608,Z1381,Z1381⟩,⟨(R u107 Z2235 107),(R Z7180 u16 16),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z2968⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R Z4567 u106 106),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u23 Z1590 23),Z5698,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R Z2456 u64 64),(R (R Z7343 u16 16) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z1000,Z4698,Z1000,Z1000⟩,⟨Z1859,(R Z5825 u106 106),Z1859,Z1859⟩,⟨Z2645,(R Z7534 u30 30),Z2645,Z2645⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3803,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1245,Z5311,Z1245,Z1245⟩,⟨(R u72 Z2079 72),(R (R Z6828 u64 64) u128 128),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨(R Z2835 u87 87),Z7819,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u72 Z402 72),(R Z4290 u106 106),(R u72 Z402 72),(R u72 Z402 72)⟩,⟨Z1415,Z5627,Z1415,Z1415⟩,⟨(R u107 Z2273 107),Z7212,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2999⟩,⟨⟨Z775,Z4592,Z775,Z775⟩,⟨(R (R Z1647 u30 30) u64 64),Z5760,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3237⟩,⟨⟨Z1027,Z5198,Z1027,Z1027⟩,⟨Z1889,Z5849,Z1889,Z1889⟩,⟨Z2668,(R (R (R Z7604 u30 30) u64 64) u128 128),Z2668,Z2668⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3860,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1309,Z5373,Z1309,Z1309⟩,⟨(R u72 Z2095 72),(R (R Z6981 u64 64) u128 128),(R u72 Z2095 72),(R u72 Z2095 72)⟩,Z2863⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4452,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u12 Z1433 12),Z5646,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 Z2320 109),(R Z7250 u92 92),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R Z906 u22 22),Z4630,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5776 u106 106),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),Z7426,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3351⟩,⟨⟨(R u86 Z1126 86),Z5248,(R u86 Z1126 86),(R u86 Z1126 86)⟩,⟨Z1950,Z5866,Z1950,Z1950⟩,⟨(R u49 Z2700 49),(R Z7653 u30 30),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3715,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1152 23),Z5280,(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2008,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2008,Z2008⟩,⟨(R u86 Z2769 86),(R (R Z7733 u30 30) u92 92),(R u86 Z2769 86),(R u86 Z2769 86)⟩⟩,⟨⟨(R u23 Z320 23),Z3906,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1353,Z5410,Z1353,Z1353⟩,⟨(R u43 Z2218 43),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4504,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1578,(R Z5681 u106 106),Z1578,Z1578⟩,⟨(R u109 Z2358 109),(R Z7312 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨(R Z988 u87 87),(R Z4681 u106 106),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1827 107),(R Z5805 u106 106),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2604 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3760,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 Z1206 23),(R Z5299 u106 106),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2051,Z6781,Z2051,Z2051⟩,⟨(R u23 Z2802 23),(R (R (R Z7781 u30 30) u64 64) u128 128),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u72 Z389 72),(R Z4231 u106 106),(R u72 Z389 72),(R u72 Z389 72)⟩,⟨Z1385,Z5612,Z1385,Z1385⟩,⟨(R u107 Z2241 107),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z2976⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z4571,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1605,Z5702,Z1605,Z1605⟩,⟨Z2474,(R (R Z7354 u16 16) u92 92),Z2474,Z2474⟩,Z3201⟩,⟨⟨Z1004,Z4703,Z1004,Z1004⟩,⟨Z1869,Z5831,Z1869,Z1869⟩,⟨Z2650,(R (R Z7556 u64 64) u128 128),Z2650,Z2650⟩,Z3551⟩⟩,⟨⟨⟨Z139,Z3817,Z139,Z139⟩,⟨(R u29 Z1255 29),(R Z5346 u106 106),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R Z6850 u30 30),Z2083,Z2083⟩,⟨(R Z2839 u87 87),Z7834,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R u1 Z408 1),Z4304,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u12 Z1419 12),(R Z5632 u106 106),(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u45 Z2297 45),Z7227,(R u45 Z2297 45),(R u45 Z2297 45)⟩,(R u43 Z3011 43)⟩,⟨⟨Z813,(R Z4600 u106 106),Z813,Z813⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),Z5764,(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2512 113),(R Z7389 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R Z1037 u92 92),Z5205,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u45 Z1910 45),(R Z5854 u106 106),(R u45 Z1910 45),(R u45 Z1910 45)⟩,⟨Z2673,(R (R Z7626 u64 64) u128 128),Z2673,Z2673⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3864,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1316,Z5377,Z1316,Z1316⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z7026 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2867⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z4464,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R (R u29 (R Z1487 u13 13) 29) u30 30),Z5650,(R (R u29 (R Z1487 u13 13) 29) u30 30),(R (R u29 (R Z1487 u13 13) 29) u30 30)⟩,⟨(R u109 Z2325 109),(R Z7255 u92 92),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3067⟩,⟨⟨Z923,Z4644,Z923,Z923⟩,⟨Z1742,Z5780,Z1742,Z1742⟩,⟨(R u49 Z2530 49),(R Z7434 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3359⟩,⟨⟨(R u86 Z1131 86),(R Z5252 u106 106),(R u86 Z1131 86),(R u86 Z1131 86)⟩,⟨Z1959,Z5870,Z1959,Z1959⟩,⟨(R u113 Z2714 113),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),Z3721,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1156 23),Z5284,(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2021,(R (R Z6669 u64 64) u128 128),Z2021,Z2021⟩,⟨(R u86 Z2773 86),(R (R Z7737 u30 30) u92 92),(R u86 Z2773 86),(R u86 Z2773 86)⟩⟩,⟨⟨(R u72 Z333 72),Z4191,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R Z1357 u92 92),Z5588,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u43 Z2224 43),Z7149,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2947⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4554,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1582,(R Z5687 u106 106),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7324 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z992,(R Z4685 u106 106),Z992,Z992⟩,⟨Z1840,Z5809,Z1840,Z1840⟩,⟨(R u113 Z2614 113),Z7509,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3764,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1227 u8 8) u22 22),Z5303,(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨Z2057,Z6794,Z2057,Z2057⟩,⟨Z2815,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2815,Z2815⟩⟩,⟨⟨(R u72 Z393 72),Z4240,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1403,Z5616,Z1403,Z1403⟩,⟨(R u43 Z2245 43),Z7198,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z2987⟩,⟨⟨Z753,Z4577,Z753,Z753⟩,⟨(R (R Z1620 u87 87) u93 93),Z5707,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R Z2484 u128 128),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3208 u128 128)⟩,⟨⟨Z1008,Z4712,Z1008,Z1008⟩,⟨Z1879,(R Z5838 u106 106),Z1879,Z1879⟩,⟨Z2659,(R Z7569 u30 30),Z2659,Z2659⟩,Z3561⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3830,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1283,Z5351,Z1283,Z1283⟩,⟨Z2087,Z6864,Z2087,Z2087⟩,⟨Z2847,(R (R Z7841 u64 64) u128 128),Z2847,Z2847⟩⟩,⟨⟨Z455,Z4424,Z455,Z455⟩,⟨(R u12 Z1423 12),(R Z5638 u106 106),(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u45 Z2307 45),Z7235,(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4612,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1672 u92 92),(R Z5768 u106 106),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2516 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3263⟩,⟨⟨Z1042,Z5237,Z1042,Z1042⟩,⟨(R u109 Z1925 109),(R Z5858 u106 106),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R (R Z7643 u30 30) u92 92),Z2677,Z2677⟩,Z3615⟩⟩,⟨⟨⟨Z244,Z3874,Z244,Z244⟩,⟨Z1323,Z5381,Z1323,Z1323⟩,⟨Z2175,Z7050,Z2175,Z2175⟩,Z2876⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4476,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R u29 (R Z1492 u13 13) 29),Z5664,(R u29 (R Z1492 u13 13) 29),(R u29 (R Z1492 u13 13) 29)⟩,⟨Z2329,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2329,Z2329⟩,Z3076⟩,⟨⟨Z933,Z4656,Z933,Z933⟩,⟨Z1770,Z5784,Z1770,Z1770⟩,⟨(R u113 Z2551 113),(R (R Z7444 u30 30) u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3380⟩,⟨⟨(R u86 Z1139 86),Z5256,(R u86 Z1139 86),(R u86 Z1139 86)⟩,⟨Z1967,(R Z6133 u30 30),Z1967,Z1967⟩,⟨(R u113 Z2725 113),Z7675,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3686,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u86 Z1144 86),(R Z5271 u106 106),(R u86 Z1144 86),(R u86 Z1144 86)⟩,⟨Z1990,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1990,Z1990⟩,⟨Z2745,(R Z7695 u92 92),Z2745,Z2745⟩⟩,⟨⟨(R u86 (R u72 Z276 72) 86),Z3880,(R u86 (R u72 Z276 72) 86),(R u86 (R u72 Z276 72) 86)⟩,⟨Z1340,Z5396,Z1340,Z1340⟩,⟨(R u43 Z2210 43),Z7091,(R u43 Z2210 43),(R u43 Z2210 43)⟩,Z2889⟩,⟨⟨(R u107 Z557 107),(R Z4490 u106 106),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5669,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u45 Z2334 45),Z7278,(R u45 Z2334 45),(R u45 Z2334 45)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z960,(R Z4674 u106 106),Z960,Z960⟩,⟨(R Z1781 u106 106),(R Z5790 u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨(R u113 Z2556 113),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3439⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3737,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u23 Z1162 23),Z5290,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2043,Z6736,Z2043,Z2043⟩,⟨(R u86 Z2780 86),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u86 Z2780 86),(R u86 Z2780 86)⟩⟩,⟨⟨(R u72 Z382 72),Z4214,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨Z1362,Z5595,Z1362,Z1362⟩,⟨(R u107 Z2230 107),(R Z7173 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2962⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),Z4564,(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R u29 (R u23 Z1587 23) 29),(R Z5695 u106 106),(R u29 (R u23 Z1587 23) 29),(R u29 (R u23 Z1587 23) 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7339 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3158⟩,⟨⟨Z997,(R Z4691 u106 106),Z997,Z997⟩,⟨Z1853,Z5821,Z1853,Z1853⟩,⟨Z2633,(R Z7526 u92 92),Z2633,Z2633⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3795,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u86 Z1242 86),Z5308,(R u86 Z1242 86),(R u86 Z1242 86)⟩,⟨Z2076,(R Z6819 u92 92),Z2076,Z2076⟩,⟨Z2827,(R (R Z7811 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z398 72),Z4262,(R u72 Z398 72),(R u72 Z398 72)⟩,⟨(R Z1411 u92 92),Z5624,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u43 Z2250 43),(R Z7205 u92 92),(R u43 Z2250 43),(R u43 Z2250 43)⟩,(R Z2996 u106 106)⟩,⟨⟨Z772,Z4584,Z772,Z772⟩,⟨Z1625,Z5757,Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3234 u64 64)⟩,⟨⟨Z1021,Z4732,Z1021,Z1021⟩,⟨Z1886,Z5844,Z1886,Z1886⟩,⟨Z2665,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2665,Z2665⟩,Z3575⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3854,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1305 u93 93),Z5360,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2092,Z6947,Z2092,Z2092⟩,Z2859⟩,⟨⟨(R u14 (R u12 Z472 12) 14),(R Z4446 u106 106),(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨(R u12 Z1430 12),Z5643,(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2315 109),Z7246,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4626 u106 106),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1678,Z5773,Z1678,Z1678⟩,⟨Z2522,Z7406,Z2522,Z2522⟩,Z3328⟩,⟨⟨(R u86 Z1123 86),Z5243,(R u86 Z1123 86),(R u86 Z1123 86)⟩,⟨Z1944,Z5863,Z1944,Z1944⟩,⟨(R u49 Z2682 49),(R Z7649 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u23 Z1149 23),Z5275,(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1994,(R Z6573 u30 30),Z1994,Z1994⟩,⟨Z2762,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u86 (R u72 Z289 72) 86),Z3884,(R u86 (R u72 Z289 72) 86),(R u86 (R u72 Z289 72) 86)⟩,⟨Z1350,(R Z5407 u106 106),Z1350,Z1350⟩,⟨(R u43 Z2214 43),(R (R Z7117 u64 64) u128 128),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u49 Z2902 49)⟩,⟨⟨(R u12 Z573 12),Z4494,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u29 Z1575 29),Z5675,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u45 (R u14 Z2338 14) 45),(R (R Z7289 u64 64) u128 128),(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,Z3105⟩,⟨⟨(R Z984 u87 87),(R Z4678 u106 106),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u107 Z1815 107),(R Z5802 u106 106),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R (R Z7467 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3756,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 Z1168 23),Z5295,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2048,(R (R Z6769 u16 16) u92 92),Z2048,Z2048⟩,⟨Z2795,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z386 72),Z4228,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨Z1382,Z5609,Z1382,Z1382⟩,⟨(R u107 Z2238 107),(R Z7183 u16 16),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2970⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),(R Z4568 u106 106),(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1591,Z5699,Z1591,Z1591⟩,⟨(R Z2457 u16 16),(R Z7350 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z1001,Z4700,Z1001,Z1001⟩,⟨Z1862,(R Z5826 u106 106),Z1862,Z1862⟩,⟨Z2646,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2646,Z2646⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u72 Z1246 72),Z5312,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨Z2080,(R Z6843 u92 92),Z2080,Z2080⟩,⟨(R Z2836 u87 87),(R (R Z7822 u64 64) u128 128),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z403 72),(R Z4292 u106 106),(R u72 Z403 72),(R u72 Z403 72)⟩,⟨(R u12 Z1416 12),Z5628,(R u12 Z1416 12),(R u12 Z1416 12)⟩,⟨(R u107 Z2274 107),(R (R Z7214 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 Z3005 43)⟩,⟨⟨Z776,Z4596,Z776,Z776⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5761,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2509 113),(R Z7383 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3248⟩,⟨⟨Z1028,Z5199,Z1028,Z1028⟩,⟨Z1890,Z5851,Z1890,Z1890⟩,⟨Z2669,Z7620,Z2669,Z2669⟩,Z3583⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3861,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1310,Z5374,Z1310,Z1310⟩,⟨Z2096,(R (R Z6992 u30 30) u92 92),Z2096,Z2096⟩,(R Z2864 u64 64)⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z4458,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1435,Z5647,Z1435,Z1435⟩,⟨(R u109 Z2322 109),(R Z7251 u92 92),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3052⟩,⟨⟨(R u86 Z920 86),Z4632,(R u86 Z920 86),(R u86 Z920 86)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5777 u106 106),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),Z7428,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3352⟩,⟨⟨(R u86 Z1127 86),Z5249,(R u86 Z1127 86),(R u86 Z1127 86)⟩,⟨Z1953,Z5867,Z1953,Z1953⟩,⟨Z2705,(R Z7654 u30 30),Z2705,Z2705⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3716,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1153 23),Z5281,(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2017,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2017,Z2017⟩,⟨(R u86 Z2770 86),(R (R Z7734 u30 30) u92 92),(R u86 Z2770 86),(R u86 Z2770 86)⟩⟩,⟨⟨(R u72 Z328 72),(R Z3950 u106 106),(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1354 u92 92),Z5411,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u43 Z2219 43),(R Z7137 u30 30),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u113 Z2937 113)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4506,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1579,Z5682,Z1579,Z1579⟩,⟨(R u109 Z2363 109),(R Z7317 u16 16),(R u109 Z2363 109),(R u109 Z2363 109)⟩,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z989,(R Z4682 u106 106),Z989,Z989⟩,⟨(R u107 Z1828 107),(R Z5806 u106 106),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2605 113),(R Z7502 u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3761,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 Z1208 23),(R Z5300 u106 106),(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨Z2052,(R Z6783 u92 92),Z2052,Z2052⟩,⟨Z2804,(R Z7782 u30 30),Z2804,Z2804⟩⟩,⟨⟨(R u72 Z390 72),(R Z4232 u106 106),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1397,Z5613,Z1397,Z1397⟩,⟨Z2242,Z7191,Z2242,Z2242⟩,Z2979⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z4572,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1608,Z5703,Z1608,Z1608⟩,⟨Z2479,(R (R Z7356 u16 16) u92 92),Z2479,Z2479⟩,(R Z3205 u128 128)⟩,⟨⟨Z1005,Z4704,Z1005,Z1005⟩,⟨Z1873,Z5834,Z1873,Z1873⟩,⟨Z2651,Z7558,Z2651,Z2651⟩,Z3553⟩⟩,⟨⟨⟨Z141,Z3826,Z141,Z141⟩,⟨(R u29 Z1266 29),Z5347,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨(R u72 Z2084 72),(R Z6851 u30 30),(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2840,(R (R Z7836 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z414 1),Z4308,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1420,Z5634,Z1420,Z1420⟩,⟨(R u45 Z2299 45),(R Z7228 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u43 Z3016 43)⟩,⟨⟨(R u72 Z823 72),Z4602,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨Z1653,Z5765,Z1653,Z1653⟩,⟨(R u113 Z2513 113),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3260 u128 128)⟩,⟨⟨Z1038,Z5206,Z1038,Z1038⟩,⟨Z1913,(R Z5855 u106 106),Z1913,Z1913⟩,⟨Z2674,(R (R Z7631 u64 64) u128 128),Z2674,Z2674⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1317,Z5378,Z1317,Z1317⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z7033 u64 64) u128 128),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z2869⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z4466,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5651,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 Z2326 109),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R Z3073 u64 64)⟩,⟨⟨Z924,Z4648,Z924,Z924⟩,⟨Z1754,Z5781,Z1754,Z1754⟩,⟨(R u49 Z2532 49),(R Z7435 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3373⟩,⟨⟨(R u86 Z1132 86),Z5253,(R u86 Z1132 86),(R u86 Z1132 86)⟩,⟨Z1962,Z5871,Z1962,Z1962⟩,⟨(R u113 Z2718 113),Z7664,(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3666⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1157 23),(R Z5286 u106 106),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2022,Z6677,Z2022,Z2022⟩,⟨Z2774,(R (R Z7738 u30 30) u92 92),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z335 72),Z4202,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1358,Z5591,Z1358,Z1358⟩,⟨(R u43 Z2225 43),(R (R Z7162 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2952⟩,⟨⟨(R u109 Z657 109),Z4556,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u29 (R u23 Z1583 23) 29),Z5688,(R u29 (R u23 Z1583 23) 29),(R u29 (R u23 Z1583 23) 29)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7329 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z993,(R Z4686 u106 106),Z993,Z993⟩,⟨Z1841,Z5810,Z1841,Z1841⟩,⟨(R u113 Z2616 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3765,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u86 Z1238 86),Z5304,(R u86 Z1238 86),(R u86 Z1238 86)⟩,⟨Z2060,(R Z6796 u92 92),Z2060,Z2060⟩,⟨Z2816,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u72 Z394 72),Z4244,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R Z1407 u92 92),(R Z5619 u106 106),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u43 (R u12 Z2246 12) 43),Z7200,(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,Z2990⟩,⟨⟨Z756,Z4578,Z756,Z756⟩,⟨(R Z1621 u93 93),Z5753,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R Z2485 u128 128),(R (R Z7362 u16 16) u30 30),(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3209⟩,⟨⟨Z1009,Z4716,Z1009,Z1009⟩,⟨Z1880,(R Z5839 u106 106),Z1880,Z1880⟩,⟨Z2661,Z7572,Z2661,Z2661⟩,Z3566⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3831,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1284,Z5353,Z1284,Z1284⟩,⟨(R u72 Z2088 72),(R (R Z6877 u64 64) u128 128),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2850,(R (R Z7847 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z459,Z4430,Z459,Z459⟩,⟨(R u12 Z1425 12),(R Z5639 u106 106),(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u45 Z2309 45),(R (R Z7237 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4616,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1673 u92 92) u128 128),Z5769,(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2517 113),Z7399,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3317⟩,⟨⟨(R u29 (R u23 Z1056 23) 29),Z5239,(R u29 (R u23 Z1056 23) 29),(R u29 (R u23 Z1056 23) 29)⟩,⟨(R u109 Z1930 109),(R Z5859 u106 106),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2678,(R Z7644 u92 92),Z2678,Z2678⟩,Z3616⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1327,Z5385,Z1327,Z1327⟩,⟨Z2176,(R Z7064 u16 16),Z2176,Z2176⟩,Z2878⟩,⟨⟨(R u43 Z531 43),Z4480,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u86 Z1556 86),Z5665,(R u86 Z1556 86),(R u86 Z1556 86)⟩,⟨(R u45 Z2330 45),Z7269,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3077 u64 64)⟩,⟨⟨Z936,Z4664,Z936,Z936⟩,⟨Z1773,Z5785,Z1773,Z1773⟩,⟨(R u113 Z2552 113),(R Z7445 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3432⟩,⟨⟨(R u86 Z1140 86),Z5257,(R u86 Z1140 86),(R u86 Z1140 86)⟩,⟨Z1983,(R (R Z6253 u16 16) u92 92),Z1983,Z1983⟩,⟨(R u113 Z2726 113),(R (R Z7677 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3680⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34358 ok34358)
