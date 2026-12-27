import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1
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
private def s44513 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178761) (lf 57349) (lf 57349)) (node (lf 105014166282383) (lf 109961363914776) (lf 105014166282383) (lf 105014166282383)) (node (lf 1126004372998078618) (lf 116008409235476) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 2056413) (lf 6125057700878335901710) (lf 2056413) (lf 2056413))) (node (node (lf 9740205143287027277830) (lf 3195205) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 101166211170440) (lf 100067638165556) (lf 101166211170440) (lf 101166211170440)) (node (lf 1613893) (lf 122608700391472) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 7010564470111323176980) (lf 1990819) (lf 1990819))) (node (node (lf 711647915559436422) (lf 3416479) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11142328850567661928462) (lf 8264979101420431556638) (lf 11142328850567661928462) (lf 11142328850567661928462)) (node (lf 44535388872717) (lf 7010528434717234380808) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 1062977066146562152) (lf 15772246187) (lf 15772246187))) (node (node (lf 1677910023) (lf 819754092724666420) (lf 1677910023) (lf 1677910023)) (node (lf 31339772796967) (lf 7822320312737077985344) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206597) (lf 738667307924226060) (lf 134705007206597) (lf 134705007206597)) (node (lf 134705544077493) (lf 1098976173398310960) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1335443) (lf 3408153) (lf 1335443) (lf 1335443)) (node (lf 123705863905425) (lf 7527082313574408159256) (lf 123705863905425) (lf 123705863905425)) (node (lf 1423205655862738988) (lf 14161281104) (lf 1423205655862738988) (lf 1423205655862738988)) (node (lf 6241820749) (lf 855761998687109134) (lf 6241820749) (lf 6241820749))) (node (node (lf 13490069641) (lf 3375445) (lf 13490069641) (lf 13490069641)) (node (lf 1053944578863022218) (lf 123157516910646) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8412670172895966150788) (lf 1062977070374420584) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15638241445) (lf 765703206855852070) (lf 15638241445) (lf 15638241445))) (node (node (lf 44533509398537) (lf 774708756306296856) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945179827) (lf 7822230229749414133804) (lf 133602945179827) (lf 133602945179827)) (node (lf 1062970472097464460) (lf 9002812823478508863496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 16980484325) (lf 7010564478907416199204) (lf 16980484325) (lf 16980484325))) (node (node (lf 31337759301641) (lf 954875284275494988) (lf 31337759301641) (lf 31337759301641)) (node (lf 105015642841255) (lf 116009886015530) (lf 105015642841255) (lf 105015642841255)) (node (lf 103367511432038938879508502) (lf 8707628891700623392780) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 7986913385) (lf 130849266335792) (lf 7986913385) (lf 7986913385)))) (node (node (node (lf 11074084997) (lf 3162407) (lf 11074084997) (lf 11074084997)) (node (lf 10773132750418740527108) (lf 7822284261949826400280) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 4228341791) (lf 1062972118612672548) (lf 4228341791) (lf 4228341791)) (node (lf 1826975) (lf 8781532962685419290638) (lf 1826975) (lf 1826975))) (node (node (lf 1155085) (lf 3490145) (lf 1155085) (lf 1155085)) (node (lf 7315234853) (lf 138551351017536) (lf 7315234853) (lf 7315234853)) (node (lf 57729259986953) (lf 7231763262812585050120) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 101165807632432) (lf 16577798375) (lf 16577798375))) (node (node (lf 1204243) (lf 12482723875) (lf 1204243) (lf 1204243)) (node (lf 31339638579221) (lf 9297978767246163886132) (lf 31339638579221) (lf 31339638579221)) (node (lf 1071978770998051014) (lf 1044909887320621064) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16040911055) (lf 882796791798988838) (lf 16040911055) (lf 16040911055))) (node (node (lf 119307280490633) (lf 113259361976336) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362543159) (lf 1004380791624548364) (lf 4362543159) (lf 4362543159)) (node (lf 1777753) (lf 7231952416195958210572) (lf 1777753) (lf 1777753)) (node (lf 16980598971) (lf 1098979471933440056) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 10134560903) (lf 10134560903)) (node (lf 10847144912192639614982) (lf 113260301500446) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 105015844192414) (lf 950363986388828202) (lf 105015844192414) (lf 105015844192414)) (node (lf 942183) (lf 6567779561946705330196) (lf 942183) (lf 942183))) (node (node (lf 7527046280383705464964) (lf 3162479) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 4228259879) (lf 13825458254) (lf 4228259879) (lf 4228259879)) (node (lf 8560262138234951729288) (lf 1062937482117349384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908965) (lf 1062950677867495480) (lf 1908965) (lf 1908965))) (node (node (lf 10182981059645284720644) (lf 15033172003) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 101716973740181) (lf 837769594705231926) (lf 101716973740181) (lf 101716973740181)) (node (lf 12396644407632502259728) (lf 6272559594774731063308) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9224480056519836713138) (lf 8707691958588081111082) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671579275) (lf 7600923328666862616592) (lf 10671579275) (lf 10671579275)) (node (lf 12953526425) (lf 1004393985898496014) (lf 12953526425) (lf 12953526425)) (node (lf 14564270233) (lf 9003074034455920082956) (lf 14564270233) (lf 14564270233)) (lf 14093884496544365527102)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178765) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8191075032088930599054) (lf 123155503644696) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4362559541) (lf 122606553661476) (lf 4362559541) (lf 4362559541)) (node (lf 1826971) (lf 738668409583337486) (lf 1826971) (lf 1826971))) (node (node (lf 110510650499207) (lf 3293511) (lf 110510650499207) (lf 110510650499207)) (node (lf 127555698196616) (lf 112162266251316) (lf 127555698196616) (lf 127555698196616)) (node (lf 97926681115941660810297348) (lf 129757338239024) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 9002839851673342902292) (lf 7852597349) (lf 7852597349))) (node (node (lf 927828394321764486) (lf 3383707) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 4362477585) (lf 7600923336363444011038) (lf 4362477585) (lf 4362477585)) (node (lf 100344237589254090412032012) (lf 8707628889501600137224) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 68726792429645) (lf 6789167521225479897124) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 10268893331) (lf 1008905283517022260) (lf 10268893331) (lf 10268893331)) (node (lf 93696104730989123407855638) (lf 7822338327135587500096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9003002018649834406084) (lf 8560027917512914272268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 1071957873766367280) (lf 1103514964915290292) (lf 1103514964915290292)))) (node (node (node (lf 872488965) (lf 3359007) (lf 872488965) (lf 872488965)) (node (lf 1008894837821472912) (lf 9297969744653746339864) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 4362592315) (lf 129757338665068) (lf 4362592315) (lf 4362592315)) (node (lf 15101305037) (lf 1062927584633159694) (lf 15101305037) (lf 15101305037))) (node (node (lf 1006739467) (lf 3539285) (lf 1006739467) (lf 1006739467)) (node (lf 26941055131661) (lf 109963645616186) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893181639) (lf 6272523563778688778248) (lf 13893181639) (lf 13893181639)) (node (lf 16443547845) (lf 91270203179046) (lf 16443547845) (lf 16443547845))) (node (node (lf 10035389090457605750792) (lf 107212585287704) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 102816619585683) (lf 819749698637578284) (lf 102816619585683) (lf 102816619585683)) (node (lf 61028331806791) (lf 8560117987306438590472) (lf 61028331806791) (lf 61028331806791)) (node (lf 16980484269) (lf 8707718976887310499876) (lf 16980484269) (lf 16980484269))) (node (node (lf 10330573028832560988180) (lf 138551552360572) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 135802505322663) (lf 1004393985495842824) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023641) (lf 828739301008605196) (lf 2023641) (lf 2023641)) (node (lf 1693418338862694456) (lf 1099008059235991600) (lf 1693418338862694456) (lf 1693418338862694456)))) (node (node (node (lf 13221601413) (lf 3326247) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 918817895323631640) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523341879) (lf 122606686961702) (lf 8523341879) (lf 8523341879)) (node (lf 1585320401457348696) (lf 8707908115977032499214) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 9887797121270329483274) (lf 3309923) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 130303739125901) (lf 116561655005256) (lf 130303739125901) (lf 130303739125901)) (node (lf 57730333810761) (lf 666607514862911496) (lf 57730333810761) (lf 57730333810761)) (node (lf 16040911047) (lf 127554087092272) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 12886237248) (lf 10134659219) (lf 10134659219)) (node (lf 7852171315) (lf 8264979113515059462196) (lf 7852171315) (lf 7852171315)) (node (lf 8781650092016033906830) (lf 5460875833932270125068) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1958121) (lf 828755793683021866) (lf 1958121) (lf 1958121))) (node (node (lf 119309428072601) (lf 9664708624) (lf 119309428072601) (lf 119309428072601)) (node (lf 3825639449) (lf 1004392886252634124) (lf 3825639449) (lf 3825639449)) (node (lf 5973385241) (lf 8707718963693170966540) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 1071961172301447230) (lf 2072701) (lf 2072701)))) (node (node (node (lf 11208351879) (lf 3211577) (lf 11208351879) (lf 11208351879)) (node (lf 127005875298439) (lf 10604232734) (lf 127005875298439) (lf 127005875298439)) (node (lf 4362543153) (lf 116009885892650) (lf 4362543153) (lf 4362543153)) (node (lf 1925349) (lf 9002749779680795328532) (lf 1925349) (lf 1925349))) (node (node (lf 1171471) (lf 3309941) (lf 1171471) (lf 1171471)) (node (lf 7449600049) (lf 138553498501216) (lf 7449600049) (lf 7449600049)) (node (lf 5302231115) (lf 6789140484234552836104) (lf 5302231115) (lf 5302231115)) (node (lf 7449976939) (lf 104464342712382) (lf 7449976939) (lf 7449976939))) (node (node (lf 99516071190661) (lf 16912449571) (lf 99516071190661) (lf 99516071190661)) (node (lf 134702322573461) (lf 864791192469504054) (lf 134702322573461) (lf 134702322573461)) (node (lf 1745107) (lf 8707529812508821061644) (lf 1745107) (lf 1745107)) (node (lf 8389566549) (lf 8707718980185845383210) (lf 8389566549) (lf 8389566549))) (node (node (lf 837756402512576650) (lf 7527172381168909221904) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4228341803) (lf 1004400582968360974) (lf 4228341803) (lf 4228341803)) (node (lf 1007709) (lf 738678309348737038) (lf 1007709) (lf 1007709)) (lf 2072769)))) (node (node (node (node (lf 1335429) (lf 3375377) (lf 1335429) (lf 1335429)) (node (lf 8191210140077751713934) (lf 6641602569237720039448) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 8389091381) (lf 14161281072) (lf 8389091381) (lf 8389091381)) (node (lf 2056395) (lf 8707610878401625505806) (lf 2056395) (lf 2056395))) (node (node (lf 84122371432581) (lf 3391821) (lf 84122371432581) (lf 84122371432581)) (node (lf 102815948431499) (lf 138550545711156) (lf 102815948431499) (lf 102815948431499)) (node (lf 125908377215173) (lf 1004407182856798264) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 801730904363253796) (lf 7315693637) (lf 7315693637))) (node (node (lf 26939175854093) (lf 3506559) (lf 26939175854093) (lf 26939175854093)) (node (lf 32439284441139) (lf 8265069173412979130398) (lf 32439284441139) (lf 32439284441139)) (node (lf 130305886871693) (lf 882780298319101960) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429720636300764741676) (lf 828752495148138532) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546515) (lf 1135009371618508858) (lf 10671546515) (lf 10671546515)) (node (lf 101717107957927) (lf 8265069192104676802624) (lf 101717107957927) (lf 101717107957927)) (node (lf 9003002017000365523092) (lf 747674507178983436) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 974963) (lf 1062953972912341040) (lf 974963) (lf 974963)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 8264961083723387158552) (lf 303139) (lf 303139)) (node (lf 35738356211743) (lf 1004393987374891044) (lf 35738356211743) (lf 35738356211743)) (node (lf 16980353229) (lf 828740402130911246) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476770955) (lf 3490135) (lf 11476770955) (lf 11476770955)) (node (lf 3020251149) (lf 123157785346106) (lf 3020251149) (lf 3020251149)) (node (lf 13893165191) (lf 630578719991365640) (lf 13893165191) (lf 13893165191)) (node (lf 1892455) (lf 801734202898137130) (lf 1892455) (lf 1892455))) (node (node (lf 88520417992841) (lf 13087637548) (lf 88520417992841) (lf 88520417992841)) (node (lf 6863008549520194945170) (lf 7822257251347178405932) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 100948774286038799349235726) (lf 7231979435594699227144) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 1062939679261327396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 88520954929301) (lf 86871082516496) (lf 88520954929301) (lf 88520954929301)) (node (lf 9076626847213796245654) (lf 950360685572194312) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1728663) (lf 1044912086343614476) (lf 1728663) (lf 1728663)) (node (lf 8523849851) (lf 855781791104483378) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 7231862348606289805445) (lf 3244337) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12148056197) (lf 9298167903037351002136) (lf 12148056197) (lf 12148056197)) (node (lf 106115691405471) (lf 122606687223846) (lf 106115691405471) (lf 106115691405471)) (node (lf 123709890961569) (lf 9003083042754686468110) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 112709673787531) (lf 3309929) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062944631225090188) (lf 113263388508236) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 99135754527527676485877768) (lf 765699906710355976) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 828760198708920370) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013756563) (lf 13691543628) (lf 12013756563) (lf 12013756563)) (node (lf 7852204085) (lf 9298023803242437673012) (lf 7852204085) (lf 7852204085)) (node (lf 53331750412361) (lf 639588116121894924) (lf 53331750412361) (lf 53331750412361)) (node (lf 7986896947) (lf 1044928579018031146) (lf 7986896947) (lf 7986896947))) (node (node (lf 7969822186296669536392) (lf 711647914417700880) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 12416639157) (lf 116007872364556) (lf 12416639157) (lf 12416639157)) (node (lf 729161) (lf 8707745985290935238668) (lf 729161) (lf 729161)) (node (lf 16980599021) (lf 1071984262045827152) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 7305658333200028598407) (lf 3244349) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15637733541) (lf 105564659515436) (lf 15637733541) (lf 15637733541)) (node (lf 12953575585) (lf 1071979318270083114) (lf 12953575585) (lf 12953575585)) (node (lf 1925351) (lf 8707628896098669903892) (lf 1925351) (lf 1925351))) (node (node (lf 5301854223) (lf 3424633) (lf 5301854223) (lf 5301854223)) (node (lf 4228210703) (lf 6862963501421172195358) (lf 4228210703) (lf 4228210703)) (node (lf 13758980235) (lf 8707601867903835865096) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 107762877595716) (lf 16040960235) (lf 16040960235))) (node (node (lf 810731505810817156) (lf 1335422) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 134702322458773) (lf 7600923351756606799930) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 87970325856268) (lf 1744981) (lf 1744981)) (node (lf 68727329169461) (lf 1044928579018293290) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10551960982613777399830) (lf 9298113855443775946768) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 105015911276699) (lf 122605076611086) (lf 105015911276699) (lf 105015911276699)) (node (lf 679963) (lf 801728704132038670) (lf 679963) (lf 679963)) (lf 3162371)))) (node (node (node (node (lf 1597575) (lf 3277077) (lf 1597575) (lf 1597575)) (node (lf 106113677910161) (lf 6715425574329711493144) (lf 106113677910161) (lf 106113677910161)) (node (lf 8389140525) (lf 122608298491966) (lf 8389140525) (lf 8389140525)) (node (lf 1810525) (lf 8560054940210190172174) (lf 1810525) (lf 1810525))) (node (node (lf 110511187370117) (lf 3457359) (lf 110511187370117) (lf 110511187370117)) (node (lf 837764100167843978) (lf 109963377180726) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8412670172896167502018) (lf 1062972120357503038) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 6778560549) (lf 90170691551268) (lf 6778560549) (lf 6778560549))) (node (node (lf 44533509398543) (lf 13087408144) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031301390908245950482) (lf 6862999537914772619308) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 130306960629901) (lf 1071931485487235080) (lf 130306960629901) (lf 130306960629901)) (node (lf 15906726093) (lf 1044925280483147812) (lf 15906726093) (lf 15906726093))) (node (node (lf 12282159239) (lf 107215269642304) (lf 12282159239) (lf 12282159239)) (node (lf 105015777091735) (lf 1135019264740130892) (lf 105015777091735) (lf 105015777091735)) (node (lf 778263) (lf 7010528436916257636364) (lf 778263) (lf 778263)) (node (lf 8523800631) (lf 1044942872669356080) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630683653) (lf 3227941) (lf 4630683653) (lf 4630683653)) (node (lf 1368227) (lf 7822257240352062128152) (lf 1368227) (lf 1368227)) (node (lf 69823350956063) (lf 122606552743972) (lf 69823350956063) (lf 69823350956063)) (node (lf 1040479) (lf 8781505941087655018510) (lf 1040479) (lf 1040479))) (node (node (lf 13624270987) (lf 3375457) (lf 13624270987) (lf 13624270987)) (node (lf 59926672416805) (lf 112163071557696) (lf 59926672416805) (lf 59926672416805)) (node (lf 44535120453701) (lf 6272532570977943535624) (lf 44535120453701) (lf 44535120453701)) (node (lf 7047274535) (lf 1044928582776586282) (lf 7047274535) (lf 7047274535))) (node (node (lf 79724123619464) (lf 13087703092) (lf 79724123619464) (lf 79724123619464)) (node (lf 8929061901273685835922) (lf 1008900882987483180) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532717255) (lf 8781505937789120135176) (lf 131405532717255) (lf 131405532717255)) (node (lf 8523735143) (lf 855775192826642470) (lf 8523735143) (lf 8523735143))) (node (node (lf 88520954912905) (lf 102264245534736) (lf 88520954912905) (lf 88520954912905)) (node (lf 35737953558581) (lf 116007604191240) (lf 35737953558581) (lf 35737953558581)) (node (lf 2023623) (lf 6789203536828359393292) (lf 2023623) (lf 2023623)) (node (lf 8523833451) (lf 8781505964177399201848) (lf 8523833451) (lf 8523833451)))) (node (node (node (lf 4764803079) (lf 3227955) (lf 4764803079) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 102265185058846) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105565935583414) (lf 116009885630506) (lf 105565935583414) (lf 105565935583414)) (node (lf 843877) (lf 828750302298963988) (lf 843877) (lf 843877))) (node (node (lf 112711552868493) (lf 3244397) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288686631) (lf 13691240524) (lf 3288686631) (lf 3288686631)) (node (lf 128106595131529) (lf 855771899257929736) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 855785095008075832) (lf 15638257865) (lf 15638257865))) (node (node (lf 46732801155093) (lf 13825065027) (lf 46732801155093) (lf 46732801155093)) (node (lf 7852171301) (lf 954862085505450036) (lf 7852171301) (lf 7852171301)) (node (lf 44535388905489) (lf 8559928838321111941132) (lf 44535388905489) (lf 44535388905489)) (node (lf 16443662515) (lf 6789203553321033809962) (lf 16443662515) (lf 16443662515))) (node (node (lf 2080595987) (lf 7084360451406527102992) (lf 2080595987) (lf 2080595987)) (node (lf 12416639129) (lf 1062965519932293132) (lf 12416639129) (lf 12416639129)) (node (lf 14564368585) (lf 1071933684510752780) (lf 14564368585) (lf 14564368585)) (lf 16980484317))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 13745036271621) (lf 13745036271621)) (node (lf 12416491657) (lf 116559775957036) (lf 12416491657) (lf 12416491657)) (node (lf 581699) (lf 122607894986800) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 81369229557780) (lf 1990891) (lf 1990891))) (node (node (lf 113809185431687) (lf 3539321) (lf 113809185431687) (lf 113809185431687)) (node (lf 7449403407) (lf 7084369466302363254814) (lf 7449403407) (lf 7449403407)) (node (lf 8634004080183119200394) (lf 747672310303211528) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846282987) (lf 127554087092304) (lf 16846282987) (lf 16846282987))) (node (node (lf 954862087049461892) (lf 810742495423397932) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1098977826827436180) (lf 864793391492759610) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762974726248130400632852) (lf 1044923083876270092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 134706483601589) (lf 9003083058147849257002) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88521357615247) (lf 98966247473176) (lf 88521357615247) (lf 88521357615247)) (node (lf 102816351084699) (lf 122606285127700) (lf 102816351084699) (lf 102816351084699)) (node (lf 104576584825608356753915930) (lf 1044923084010487822) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3260675))))) (node (node (node (node (node (lf 90117) (lf 3211529) (lf 90117) (lf 90117)) (node (lf 87421577519247) (lf 112160387203096) (lf 87421577519247) (lf 87421577519247)) (node (lf 1126004372998013082) (lf 122605479002132) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810587) (lf 738668407435853838) (lf 1810587) (lf 1810587))) (node (node (lf 9740205143287027277828) (lf 3227973) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 127555698213028) (lf 102266661453876) (lf 127555698213028) (lf 127555698213028)) (node (lf 46734412161093) (lf 14965932080) (lf 46734412161093) (lf 46734412161093)) (node (lf 8929278100447367282850) (lf 801722102901522452) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7600770206283894702214) (lf 3441021) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11142328850567259275278) (lf 837756400565698590) (lf 11142328850567259275278) (lf 11142328850567259275278)) (node (lf 59928820162573) (lf 7231889363602151653384) (lf 59928820162573) (lf 59928820162573)) (node (lf 9224444023324234301610) (lf 1099009161700474990) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691192343) (lf 878307492533633076) (lf 3691192343) (lf 3691192343)) (node (lf 34638441930791) (lf 8265042170506912530496) (lf 34638441930791) (lf 34638441930791)) (node (lf 121510330671253) (lf 6789140486433576091660) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980628) (lf 855785088431358000) (lf 1135041812513980628) (lf 1135041812513980628)))) (node (node (node (lf 1597587) (lf 3424537) (lf 1597587) (lf 1597587)) (node (lf 123708011454617) (lf 7600869289869380583448) (lf 123708011454617) (lf 123708011454617)) (node (lf 1423205656265392172) (lf 10738196560) (lf 1423205656265392172) (lf 1423205656265392172)) (node (lf 8389369941) (lf 882783596853985294) (lf 8389369941) (lf 8389369941))) (node (node (lf 13490135177) (lf 3391829) (lf 13490135177) (lf 13490135177)) (node (lf 1417261) (lf 138550679928886) (lf 1417261) (lf 1417261)) (node (lf 1630279) (lf 1099008066416705644) (lf 1630279) (lf 1630279)) (node (lf 16443613413) (lf 91270202916902) (lf 16443613413) (lf 16443613413))) (node (node (lf 10035244958226898321416) (lf 810737553325326360) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 102816485367955) (lf 8264952087519248678956) (lf 102816485367955) (lf 102816485367955)) (node (lf 8707854107422429315212) (lf 7010591485112017682440) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906676941) (lf 801730898994544676) (lf 15906676941) (lf 15906676941))) (node (node (lf 31337759285257) (lf 1135019269370642508) (lf 31337759285257) (lf 31337759285257)) (node (lf 105015642841239) (lf 1004379691844468744) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777875) (lf 8781415867995595816972) (lf 1777875) (lf 1777875)) (node (lf 7852597305) (lf 134148203872304) (lf 7852597305) (lf 7852597305)))) (node (node (node (lf 13221568645) (lf 3211559) (lf 13221568645) (lf 13221568645)) (node (lf 10773348927599370608674) (lf 9298023787849274884120) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 8523341883) (lf 1071979317867429924) (lf 8523341883) (lf 8523341883)) (node (lf 1843297) (lf 9002893891570336563214) (lf 1843297) (lf 1843297))) (node (node (lf 42334217707533) (lf 3514795) (lf 42334217707533) (lf 42334217707533)) (node (lf 7315234829) (lf 12885934144) (lf 7315234829) (lf 7315234829)) (node (lf 57729796874309) (lf 639585919246123016) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 104464342564912) (lf 15638257863) (lf 15638257863))) (node (node (lf 1812111379) (lf 12483584058) (lf 1812111379) (lf 1812111379)) (node (lf 64325255864371) (lf 819754096684089396) (lf 64325255864371) (lf 64325255864371)) (node (lf 999912930287337614) (lf 1062924286098538504) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 131407344877774) (lf 8560172046994641551398) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 119309428007061) (lf 116557896908816) (lf 119309428007061) (lf 119309428007061)) (node (lf 3825655833) (lf 116009215295500) (lf 3825655833) (lf 3825655833)) (node (lf 6510288981) (lf 828739302619283468) (lf 6510288981) (lf 6510288981)) (node (lf 16846315707) (lf 882809985938522174) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 11208302727) (lf 11208302727)) (node (lf 12282290311) (lf 116558836432926) (lf 12282290311) (lf 12282290311)) (node (lf 1581121) (lf 1004407181917274154) (lf 1581121) (lf 1581121)) (node (lf 942187) (lf 6789140490831622602772) (lf 942187) (lf 942187))) (node (node (lf 918828891648401546) (lf 3285391) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 3288653839) (lf 123159530176596) (lf 3288653839) (lf 3288653839)) (node (lf 1044953874296258696) (lf 1098966279136378888) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 15638241481) (lf 1071957877122252856) (lf 15638241481) (lf 15638241481))) (node (node (lf 99516071190675) (lf 15033720928) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702591025331) (lf 7527136373262611120182) (lf 134702591025331) (lf 134702591025331)) (node (lf 12396644407632368042000) (lf 666609713886167052) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2007157) (lf 9002839863767970807850) (lf 2007157) (lf 2007157))) (node (node (lf 12550660251) (lf 8265006115321614434320) (lf 12550660251) (lf 12550660251)) (node (lf 864792845495992472) (lf 950352989393338382) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1008925627771322520) (lf 720657313769357326) (lf 1008925627771322520) (lf 1008925627771322520)) (lf 14093884494345342271550)))) (node (node (node (node (lf 1106053) (lf 3244301) (lf 1106053) (lf 1106053)) (node (lf 8191210140627843104918) (lf 138548666662936) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 4362559533) (lf 122606687879206) (lf 4362559533) (lf 4362559533)) (node (lf 1728715) (lf 8560027918612425900046) (lf 1728715) (lf 1728715))) (node (node (lf 10268778631) (lf 3375433) (lf 10268778631) (lf 10268778631)) (node (lf 1400875) (lf 113261777895476) (lf 1400875) (lf 1400875)) (node (lf 117111747322053) (lf 130856849883184) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 1098959680724140052) (lf 7047258181) (lf 7047258181))) (node (node (lf 927828394254614662) (lf 3408255) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 35737416605713) (lf 7822284265248361283614) (lf 35737416605713) (lf 35737416605713)) (node (lf 100344827939109294114947084) (lf 8781415865796572561416) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 68726792429613) (lf 765702101975515172) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 10671562903) (lf 1135006073083625524) (lf 10671562903) (lf 10671562903)) (node (lf 93696104703966975552176150) (lf 8265060184905422045248) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8117540287063797563540) (lf 8707601870102859120652) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298262528114529304756) (lf 1098979471933243440) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 1409359877) (lf 3408159) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453079192) (lf 810731504266543128) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 35738356244511) (lf 130856850292846) (lf 35738356244511) (lf 35738356244511)) (node (lf 16980386013) (lf 1071934784022118414) (lf 16980386013) (lf 16980386013))) (node (node (lf 2885804043) (lf 3359063) (lf 2885804043) (lf 2885804043)) (node (lf 59926672416811) (lf 112162668904506) (lf 59926672416811) (lf 59926672416811)) (node (lf 15503794375) (lf 630578717843881992) (lf 15503794375) (lf 15503794375)) (node (lf 16443547813) (lf 1044926383753330726) (lf 16443547813) (lf 16443547813))) (node (node (lf 10035389090457605734408) (lf 10940039198) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 133603213631667) (lf 7084387488397454164012) (lf 133603213631667) (lf 133603213631667)) (node (lf 61028331806735) (lf 8707691939896383438856) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906480301) (lf 882795692287361060) (lf 15906480301) (lf 15906480301))) (node (node (lf 84628054252196339615170568) (lf 83572547584016) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 7010591510958326464662) (lf 950352988990685192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1777815) (lf 855760899175481356) (lf 1777815) (lf 1777815)) (node (lf 1693418338057388088) (lf 1099009158747635760) (lf 1693418338057388088) (lf 1693418338057388088)))) (node (node (node (lf 11074183301) (lf 3162411) (lf 11074183301) (lf 11074183301)) (node (lf 12148121765) (lf 8265096191712208519192) (lf 12148121765) (lf 12148121765)) (node (lf 69823216672799) (lf 1004400584578973734) (lf 69823216672799) (lf 69823216672799)) (node (lf 1585320401457348688) (lf 8781695092272004923406) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 9887797121270128132100) (lf 3342691) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130303739076749) (lf 123158724870216) (lf 130303739076749) (lf 130303739076749)) (node (lf 57729796874249) (lf 6789068426640514777096) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 129753110380592) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 13087801408) (lf 10403094675) (lf 10403094675)) (node (lf 64324987412501) (lf 7379562419573154644020) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535523156041) (lf 720654015100207116) (lf 44535523156041) (lf 44535523156041)) (node (lf 1941737) (lf 855777391849898026) (lf 1941737) (lf 1941737))) (node (node (lf 6789122479188201341064) (lf 6715326490739862650896) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 4362543129) (lf 1004393985764278284) (lf 4362543129) (lf 4362543129)) (node (lf 6510288969) (lf 8781505939988143390732) (lf 6510288969) (lf 6510288969)) (node (lf 8389566573) (lf 9003083069142965534782) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 13355835527) (lf 3227961) (lf 13355835527) (lf 13355835527)) (node (lf 1035927981061849222) (lf 98967589650476) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1441187619047669808) (lf 1044951123436044330) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1990885) (lf 765693303735009300) (lf 1990885) (lf 1990885))) (node (node (lf 2080514063) (lf 3252619) (lf 2080514063) (lf 2080514063)) (node (lf 7449485327) (lf 15033417824) (lf 7449485327) (lf 7449485327)) (node (lf 7181279307) (lf 7231862342004387381256) (lf 7181279307) (lf 7181279307)) (node (lf 8255283307) (lf 1044939577892864062) (lf 8255283307) (lf 8255283307))) (node (node (lf 117108257235077) (lf 16912769148) (lf 117108257235077) (lf 117108257235077)) (node (lf 101716973625493) (lf 927841587252805686) (lf 101716973625493) (lf 101716973625493)) (node (lf 1728707) (lf 9002677717688710758412) (lf 1728707) (lf 1728707)) (node (lf 8389566517) (lf 9002866885365735079978) (lf 8389566517) (lf 8389566517))) (node (node (lf 1302559) (lf 9298059812248247402512) (lf 1302559) (lf 1302559)) (node (lf 3959840811) (lf 1004403881503293454) (lf 3959840811) (lf 3959840811)) (node (lf 761883) (lf 747685508603494414) (lf 761883) (lf 761883)) (lf 16980385985)))) (node (node (node (node (lf 1597573) (lf 3457297) (lf 1597573) (lf 1597573)) (node (lf 88521357598865) (lf 7822194189957278826520) (lf 88521357598865) (lf 88521357598865)) (node (lf 8389091373) (lf 14966587440) (lf 8389091373) (lf 8389091373)) (node (lf 1663131) (lf 765690005200125966) (lf 1663131) (lf 1663131))) (node (node (lf 9731907717) (lf 3457357) (lf 9731907717) (lf 9731907717)) (node (lf 129205167038635) (lf 12080627764) (lf 129205167038635) (lf 129205167038635)) (node (lf 117111478853765) (lf 1071979319209607224) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 828752502127525924) (lf 7315693605) (lf 7315693605))) (node (node (lf 44531361898509) (lf 3539327) (lf 44531361898509) (lf 44531361898509)) (node (lf 63225878470707) (lf 9298086841542593069086) (lf 63225878470707) (lf 63225878470707)) (node (lf 130306960629957) (lf 74772159791112) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845393964) (lf 855774093315014692) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 12282159251) (lf 102265521160250) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 9298113881832055013440) (lf 101717107957911) (lf 101717107957911)) (node (lf 729159) (lf 765688905688498188) (lf 729159) (lf 729159)) (node (lf 1040503) (lf 1071961172301299760) (lf 1040503) (lf 1040503)))) (node (node (node (lf 2483134469) (lf 3522847) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 9297978751853001097240) (lf 319523) (lf 319523)) (node (lf 69823350956087) (lf 950352990869733412) (lf 69823350956087) (lf 69823350956087)) (node (lf 1135030266232471756) (lf 8781478919489890746382) (lf 1135030266232471756) (lf 1135030266232471756))) (node (node (lf 13624254603) (lf 3359067) (lf 13624254603) (lf 13624254603)) (node (lf 7315234859) (lf 138550948364346) (lf 7315234859) (lf 7315234859)) (node (lf 15503777927) (lf 8707493781512778776584) (lf 15503777927) (lf 15503777927)) (node (lf 7449944167) (lf 828755800662409258) (lf 7449944167) (lf 7449944167))) (node (node (lf 88520417976457) (lf 12080021539) (lf 88520417976457) (lf 88520417976457)) (node (lf 8929061901273753084066) (lf 8264979109117012951084) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 100949364644900102929465358) (lf 855758701360300040) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127393965) (lf 1071946878650286116) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 101715094462613) (lf 94567664025616) (lf 101715094462613) (lf 101715094462613)) (node (lf 9076653869361651826838) (lf 1004403881100640264) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827015) (lf 1062926485121531916) (lf 1827015) (lf 1827015)) (node (lf 8389615723) (lf 7231979461982978293816) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1105927) (lf 3309873) (lf 1105927) (lf 1105927)) (node (lf 15369412773) (lf 94568603549726) (lf 15369412773) (lf 15369412773)) (node (lf 106115691372703) (lf 1062972118746890278) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101304993) (lf 738678309751390228) (lf 15101304993) (lf 15101304993))) (node (node (lf 112711552835723) (lf 3342697) (lf 112711552835723) (lf 112711552835723)) (node (lf 129753983303820) (lf 116561923440716) (lf 129753983303820) (lf 129753983303820)) (node (lf 99135754527527676485861384) (lf 87970057420808) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 97867272945714) (lf 1908841) (lf 1908841))) (node (node (lf 7748434236364146507923) (lf 13691805772) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 9298059832039456702516) (lf 64325255864357) (lf 64325255864357)) (node (lf 44535523123217) (lf 6789041407241773760524) (lf 44535523123217) (lf 44535523123217)) (node (lf 8255332403) (lf 1062942977795948586) (lf 8255332403) (lf 8255332403))) (node (node (lf 7969822190145161576584) (lf 6862963493724590800912) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 101717107974297) (lf 122604942131212) (lf 101717107974297) (lf 101717107974297)) (node (lf 5973286937) (lf 8781532961585907662860) (lf 5973286937) (lf 5973286937)) (lf 139105067245805))) (node (node (node (lf 1122313) (lf 3277117) (lf 1122313) (lf 1122313)) (node (lf 12416508041) (lf 109962706092076) (lf 12416508041) (lf 12416508041)) (node (lf 12953526433) (lf 1098994318964588586) (lf 12953526433) (lf 12953526433)) (node (lf 1990887) (lf 9002776801278559600660) (lf 1990887) (lf 1990887))) (node (node (lf 87420906365067) (lf 3449251) (lf 87420906365067) (lf 87420906365067)) (node (lf 7449600043) (lf 774706005782396958) (lf 7449600043) (lf 7449600043)) (node (lf 15772278987) (lf 747672308155727880) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 1044942876427747396) (lf 16846266603) (lf 16846266603))) (node (node (lf 954846693886673028) (lf 1597566) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 828761849185206420) (lf 7822284280641524072506) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 64327135043605) (lf 828750301762093068) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434676543674628493180980) (lf 1062942977796210730) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10551960982613777399822) (lf 9298167898639304491024) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138001528610995) (lf 1062972117136277518) (lf 138001528610995) (lf 138001528610995)) (node (lf 1007691) (lf 855771899660582926) (lf 1007691) (lf 1007691)) (lf 3187075)))) (node (node (node (node (lf 1204363) (lf 3293461) (lf 1204363) (lf 1204363)) (node (lf 123705863954577) (lf 6862999526919656341528) (lf 123705863954577) (lf 123705863954577)) (node (lf 8389042221) (lf 116011631378500) (lf 8389042221) (lf 8389042221)) (node (lf 6510321749) (lf 8707628892800135020558) (lf 6510321749) (lf 6510321749))) (node (node (lf 13490004101) (lf 3539279) (lf 13490004101) (lf 13490004101)) (node (lf 1053944578930204834) (lf 112162400469046) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7822338331541218279556) (lf 1071972722542493758) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906709733) (lf 1044925284241702948) (lf 15906709733) (lf 15906709733))) (node (node (lf 26939175837705) (lf 918841536031588368) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 7084360466799689891884) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1062970472097464516) (lf 6789203534629336137736) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726061) (lf 1062939679261065252) (lf 15906726061) (lf 15906726061))) (node (node (lf 6715326495144419672198) (lf 918844288233209928) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 135802505339063) (lf 9298167936022699835476) (lf 135802505339063) (lf 135802505339063)) (node (lf 974919) (lf 7231889365801174908940) (lf 974919) (lf 974919)) (node (lf 16577880247) (lf 1062957271447273520) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630814725) (lf 3260709) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 8264979098121896673304) (lf 1400995) (lf 1400995)) (node (lf 4228341815) (lf 950363985986175012) (lf 4228341815) (lf 4228341815)) (node (lf 778271) (lf 9002866869972572291086) (lf 778271) (lf 778271))) (node (node (lf 11476885643) (lf 3408225) (lf 11476885643) (lf 11476885643)) (node (lf 3288702989) (lf 113262583201856) (lf 3288702989) (lf 3288702989)) (node (lf 57729259987013) (lf 639585917098639368) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927751) (lf 1062942981286101034) (lf 7449927751) (lf 7449927751))) (node (node (lf 87970662170764) (lf 12214255651) (lf 87970662170764) (lf 87970662170764)) (node (lf 1482805) (lf 7084369478396991160372) (lf 1482805) (lf 1482805)) (node (lf 113813078204559) (lf 882780299124572168) (lf 113813078204559) (lf 113813078204559)) (node (lf 8523735119) (lf 91264834207782) (lf 8523735119) (lf 8523735119))) (node (node (lf 101715631349909) (lf 105562780467216) (lf 101715631349909) (lf 101715631349909)) (node (lf 31339772813337) (lf 122604673957896) (lf 31339772813337) (lf 31339772813337)) (node (lf 1630359) (lf 8707664920497642422284) (lf 1630359) (lf 1630359)) (node (lf 8523833403) (lf 882806687403638840) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 4764852231) (lf 3309875) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 105563719991326) (lf 1368103) (lf 1368103)) (node (lf 864796144299327646) (lf 122606955397162) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 876645) (lf 87970862989332) (lf 876645) (lf 876645))) (node (node (lf 112711552835717) (lf 3260781) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228259883) (lf 116562057658446) (lf 4228259883) (lf 4228259883)) (node (lf 1044953874296258756) (lf 882793497022201864) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1908967) (lf 882806692772347960) (lf 1908967) (lf 1908967))) (node (node (lf 10182836929063844724740) (lf 13826023502) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7852171285) (lf 1008905281033994292) (lf 7852171285) (lf 7852171285)) (node (lf 53331750395921) (lf 8707502790911056789516) (lf 53331750395921) (lf 53331750395921)) (node (lf 16846348531) (lf 9002812842170206535722) (lf 16846348531) (lf 16846348531))) (node (node (lf 2080595979) (lf 9297969740255699828752) (lf 2080595979) (lf 2080595979)) (node (lf 12953526453) (lf 1071979316256817164) (lf 12953526453) (lf 12953526453)) (node (lf 14564368537) (lf 1098955282677628940) (lf 14564368537) (lf 14564368537)) (lf 1139548161054703836))) (node (node (node (lf 40133852274697) (lf 3506497) (lf 40133852274697) (lf 40133852274697)) (node (lf 15637880997) (lf 123156845821996) (lf 15637880997) (lf 15637880997)) (node (lf 1614019) (lf 116011227922480) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 1062930883168043028) (lf 1925315) (lf 1925315))) (node (node (lf 113810124972175) (lf 3187075) (lf 113810124972175) (lf 113810124972175)) (node (lf 7449600015) (lf 7600878300367170224158) (lf 7449600015) (lf 7449600015)) (node (lf 1679437) (lf 8781397851398063046664) (lf 1679437) (lf 1679437)) (node (lf 16040943819) (lf 129753110380624) (lf 16040943819) (lf 16040943819))) (node (node (lf 954862087250813060) (lf 878307491996762156) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1098979476296204436) (lf 9298113878533520130106) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 134705007239381) (lf 1062937482385784844) (lf 134705007239381) (lf 134705007239381)) (node (lf 139104664461525) (lf 828760191729549360) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 105014166282395) (lf 100065759117336) (lf 105014166282395) (lf 105014166282395)) (node (lf 138001260109995) (lf 1004393986301149204) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827037) (lf 1062937482520002574) (lf 1827037) (lf 1827037)) (lf 3318163))))) (node (node (node (node (node (lf 155653) (lf 3293449) (lf 155653) (lf 155653)) (node (lf 105014032031887) (lf 113259898847256) (lf 105014032031887) (lf 105014032031887)) (node (lf 1126002723126591642) (lf 1062972117538930708) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1827019) (lf 7010501416418004992014) (lf 1827019) (lf 1827019))) (node (node (lf 84122371432583) (lf 3293509) (lf 84122371432583) (lf 84122371432583)) (node (lf 127554490237064) (lf 105565196386356) (lf 127554490237064) (lf 127554490237064)) (node (lf 46734412128261) (lf 127558314950704) (lf 46734412128261) (lf 46734412128261)) (node (lf 1876069) (lf 9002812830075578630164) (lf 1876069) (lf 1876069))) (node (node (lf 927820697673220230) (lf 3506557) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 4362477613) (lf 7379562407478526738462) (lf 4362477613) (lf 4362477613)) (node (lf 59928551661581) (lf 765686708812726280) (lf 59928551661581) (lf 59928551661581)) (node (lf 1941613) (lf 7010510435711887654948) (lf 1941613) (lf 1941613))) (node (node (lf 3691241495) (lf 918841538447507508) (lf 3691241495) (lf 3691241495)) (node (lf 34638307680295) (lf 9298059838636526469184) (lf 34638307680295) (lf 34638307680295)) (node (lf 134705007206549) (lf 7231862344203410636812) (lf 134705007206549) (lf 134705007206549)) (node (lf 1135041812513980596) (lf 101160438923312) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 7158066364012550996100) (lf 3490073) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 123708011454609) (lf 7822230218754297856024) (lf 123708011454609) (lf 123708011454609)) (node (lf 1564735) (lf 14966587472) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 78070694674446) (lf 8389369933) (lf 8389369933))) (node (node (lf 7379382255801213173892) (lf 3473749) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 26941055131685) (lf 12214845494) (lf 26941055131685) (lf 26941055131685)) (node (lf 5302198343) (lf 5239505895649074839560) (lf 5302198343) (lf 5302198343)) (node (lf 15906676933) (lf 855775199403425830) (lf 15906676933) (lf 15906676933))) (node (node (lf 10035389073414974177288) (lf 878300893584719896) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 133603213615283) (lf 810742499382820908) (lf 133603213615283) (lf 133603213615283)) (node (lf 1062970472097415308) (lf 7231952413996934955016) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 15906676909) (lf 9002812838871671652388) (lf 15906676909) (lf 15906676909))) (node (node (lf 10330428896601853558792) (lf 113262784921678) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 135802505322675) (lf 1004380791356112904) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827033) (lf 9002776796880513089548) (lf 1827033) (lf 1827033)) (node (lf 1693418338862825560) (lf 1062977062656868400) (lf 1693418338862825560) (lf 1693418338862825560)))) (node (node (node (lf 10000375941) (lf 3227943) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 864774699795087384) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 69823216705567) (lf 950352991003951142) (lf 69823216705567) (lf 69823216705567)) (node (lf 12986944728738600517712) (lf 1044913185855504398) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 9887652990688889487364) (lf 3539297) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 95119232770189) (lf 112163608428616) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535120437257) (lf 8781289765007005958152) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 107762877497392) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 12482797626) (lf 3422724115) (lf 3422724115)) (node (lf 3557187621) (lf 7084387492795500675124) (lf 3557187621) (lf 3557187621)) (node (lf 1071978770998050958) (lf 1071931485487497224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040960233) (lf 8781713119864653971494) (lf 16040960233) (lf 16040960233))) (node (node (lf 101715631349897) (lf 123154966773776) (lf 101715631349897) (lf 101715631349897)) (node (lf 35737953542169) (lf 122606285062156) (lf 35737953542169) (lf 35737953542169)) (node (lf 5973385289) (lf 8707691942095406694412) (lf 5973385289) (lf 5973385289)) (node (lf 16846250171) (lf 8560172060188781084734) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 13355786375) (lf 3522871) (lf 13355786375) (lf 13355786375)) (node (lf 15503646887) (lf 123155906297886) (lf 15503646887) (lf 15503646887)) (node (lf 4362592313) (lf 950367284923760682) (lf 4362592313) (lf 4362592313)) (node (lf 106994141370981130044981282) (lf 7010501419716539875348) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 918828891447050372) (lf 3482023) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7449485351) (lf 138552693194836) (lf 7449485351) (lf 7449485351)) (node (lf 1044953874296242312) (lf 6272631650169745866760) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1908937) (lf 1098979474886524984) (lf 1908937) (lf 1908937))) (node (node (lf 117108257235091) (lf 15033172035) (lf 117108257235091) (lf 117108257235091)) (node (lf 99517816152213) (lf 7600923349557583544374) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728595) (lf 6567707499954620760076) (lf 1728595) (lf 1728595)) (node (lf 8389566579) (lf 855777393057972266) (lf 8389566579) (lf 8389566579))) (node (node (lf 12550627475) (lf 9298023783451228373008) (lf 12550627475) (lf 12550627475)) (node (lf 1531963) (lf 1004396184921784334) (lf 1531963) (lf 1531963)) (node (lf 761939) (lf 6272559595874242691086) (lf 761939) (lf 761939)) (lf 115457101795695841518534718)))) (node (node (node (node (lf 1138821) (lf 3260685) (lf 1138821) (lf 1138821)) (node (lf 8191210140627843104910) (lf 10201579544) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8389140539) (lf 116009886548010) (lf 8389140539) (lf 8389140539)) (node (lf 2056403) (lf 747675606690611214) (lf 2056403) (lf 2056403))) (node (node (lf 110511187370119) (lf 3424585) (lf 110511187370119) (lf 110511187370119)) (node (lf 3959791659) (lf 116560312827956) (lf 3959791659) (lf 3959791659)) (node (lf 125907840344261) (lf 134154579509296) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 765702107344224292) (lf 7047258149) (lf 7047258149))) (node (node (lf 1187857) (lf 3441023) (lf 1187857) (lf 1187857)) (node (lf 1369129474381414416) (lf 9298023791147809767454) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 130305886871749) (lf 828737101985349640) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 8560054952304818077732) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10268893319) (lf 98966986276916) (lf 10268893319) (lf 10268893319)) (node (lf 93696104730989123407757334) (lf 9298077853035035983936) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406036) (lf 9002749775282748817420) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041811574325428) (lf 104458973855792) (lf 1135041811574325428) (lf 1135041811574325428)))) (node (node (node (lf 2483101701) (lf 3440927) (lf 2483101701) (lf 2483101701)) (node (lf 1008911880453079184) (lf 7084369463003828371480) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 69823350956091) (lf 134154579869812) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832804045) (lf 1098956382188994574) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3408215) (lf 9597722763) (lf 9597722763)) (node (lf 3020251173) (lf 113262180548666) (lf 3020251173) (lf 3020251173)) (node (lf 13490512007) (lf 6789032397843495747592) (lf 13490512007) (lf 13490512007)) (node (lf 15369543845) (lf 1071947981517602854) (lf 15369543845) (lf 15369543845))) (node (node (lf 79724190736521) (lf 13087522846) (lf 79724190736521) (lf 79724190736521)) (node (lf 133602945163411) (lf 7379535393577343860780) (lf 133602945163411) (lf 133602945163411)) (node (lf 61028197523471) (lf 8781478916191355863048) (lf 61028197523471) (lf 61028197523471)) (node (lf 139104127590605) (lf 8707745998485074772004) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10330573028832560988168) (lf 6641512492847125954576) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 9076653869361651925158) (lf 1004396184519131144) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1728711) (lf 882782497342357516) (lf 1728711) (lf 1728711)) (node (lf 1693417238545760312) (lf 8707691962986127622194) (lf 1693417238545760312) (lf 1693417238545760312)))) (node (node (node (lf 13221666949) (lf 3457327) (lf 13221666949) (lf 13221666949)) (node (lf 11611185285) (lf 9298113859841822457880) (lf 11611185285) (lf 11611185285)) (node (lf 8523341855) (lf 1004407181648838694) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 9003056021156922195982) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 9887797121270329483268) (lf 3178857) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 95119165653132) (lf 138551887888456) (lf 95119165653132) (lf 95119165653132)) (node (lf 99135754527527676485877828) (lf 666607517010395144) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 130852622024752) (lf 16577781927) (lf 16577781927))) (node (node (lf 12013707411) (lf 13423108168) (lf 12013707411) (lf 12013707411)) (node (lf 3825639461) (lf 7527136372163099492404) (lf 3825639461) (lf 3825639461)) (node (lf 53331750412365) (lf 6051171644292049518604) (lf 53331750412365) (lf 53331750412365)) (node (lf 15973843176) (lf 882798990016774186) (lf 15973843176) (lf 15973843176))) (node (node (lf 7969714099905612644488) (lf 7084261372214724771856) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11511056563710617616408) (lf 950352989259120652) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 794713) (lf 882782498147827724) (lf 794713) (lf 794713)) (node (lf 14020088513050675347548) (lf 1071964470836330564) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11208417415) (lf 3277113) (lf 11208417415) (lf 11208417415)) (node (lf 12416508069) (lf 100067101294636) (lf 12416508069) (lf 12416508069)) (node (lf 106115691389089) (lf 1062965521945559082) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876163) (lf 6567806583544469602324) (lf 1876163) (lf 1876163))) (node (node (lf 43432789811215) (lf 3375481) (lf 43432789811215) (lf 43432789811215)) (node (lf 2886000655) (lf 16912466044) (lf 2886000655) (lf 2886000655)) (node (lf 13893214411) (lf 738665111048454152) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 1062953976402378814) (lf 7315742763) (lf 7315742763))) (node (node (lf 117110136316053) (lf 16912449603) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702591025317) (lf 1008906380545622070) (lf 134702591025317) (lf 134702591025317)) (node (lf 1990867) (lf 738678309214519308) (lf 1990867) (lf 1990867)) (node (lf 7852564565) (lf 882798990822244394) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696870935) (lf 9298077826646756917264) (lf 34636696870935) (lf 34636696870935)) (node (lf 8254873651) (lf 1004407180038225934) (lf 8254873651) (lf 8254873651)) (node (lf 680011) (lf 765699907113009166) (lf 680011) (lf 680011)) (lf 1843393)))) (node (node (node (node (lf 1138823) (lf 3522833) (lf 1138823) (lf 1138823)) (node (lf 106113677910169) (lf 8264916047727113371672) (lf 106113677910169) (lf 106113677910169)) (node (lf 4362510381) (lf 101165807853624) (lf 4362510381) (lf 4362510381)) (node (lf 2056347) (lf 7231889366900686536718) (lf 2056347) (lf 2056347))) (node (node (lf 110510650499205) (lf 3359055) (lf 110510650499205) (lf 110510650499205)) (node (lf 129204227498123) (lf 102266795671606) (lf 129204227498123) (lf 129204227498123)) (node (lf 125908377247941) (lf 1044957721847988286) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 855774099891798052) (lf 7852564549) (lf 7852564549))) (node (node (lf 26939175854089) (lf 10939924496) (lf 26939175854089) (lf 26939175854089)) (node (lf 92484965266054652776169490) (lf 1008893186406088734) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 121509793800333) (lf 1044909887320358920) (lf 121509793800333) (lf 121509793800333)) (node (lf 13429788191944442740780) (lf 882795691481890852) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10671546503) (lf 1008911880586788928) (lf 10671546503) (lf 10671546503)) (node (lf 135802102669491) (lf 1008911878103760960) (lf 135802102669491) (lf 135802102669491)) (node (lf 974937) (lf 6567806579146423091212) (lf 974937) (lf 974937)) (node (lf 974951) (lf 1098982770468175920) (lf 974951) (lf 974951)))) (node (node (node (lf 4630618117) (lf 3178789) (lf 4630618117) (lf 4630618117)) (node (lf 417827) (lf 819738703521300504) (lf 417827) (lf 417827)) (node (lf 4362592287) (lf 1004396186398179364) (lf 4362592287) (lf 4362592287)) (node (lf 794719) (lf 855761999895183374) (lf 794719) (lf 794719))) (node (node (lf 10403045515) (lf 3391835) (lf 10403045515) (lf 10403045515)) (node (lf 3288703013) (lf 12483280954) (lf 3288703013) (lf 3288703013)) (node (lf 8486430125394151096454) (lf 720654014831771656) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7986815079) (lf 882798996190953514) (lf 7986815079) (lf 7986815079))) (node (node (lf 720655664502898824) (lf 12080930868) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929043885775664726162) (lf 837764097147093036) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 100949364644900102929432590) (lf 8560145008904202862600) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298226494919463764140) (lf 765703199339659302) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 88520954929289) (lf 98965710602256) (lf 88520954929289) (lf 88520954929289)) (node (lf 9076653868811560468630) (lf 950363984107126792) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2023647) (lf 1071933684510490636) (lf 2023647) (lf 2023647)) (node (lf 8389615675) (lf 855785089639366712) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1006706695) (lf 3162419) (lf 1006706695) (lf 1006706695)) (node (lf 99517413499013) (lf 98966650126366) (lf 99517413499013) (lf 99517413499013)) (node (lf 105015911309471) (lf 1071979318001647654) (lf 105015911309471) (lf 105015911309471)) (node (lf 15101272225) (lf 87970862727188) (lf 15101272225) (lf 15101272225))) (node (node (lf 95117487743109) (lf 3178861) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062944631225090188) (lf 123158993305676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 110514274869385) (lf 801728703729385480) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258185) (lf 1044932980823097394) (lf 7047258185) (lf 7047258185))) (node (node (lf 1220629) (lf 13825064995) (lf 1220629) (lf 1220629)) (node (lf 64325255864341) (lf 9298077846437966217268) (lf 64325255864341) (lf 64325255864341)) (node (lf 53331750412305) (lf 7231763265011608305676) (lf 53331750412305) (lf 53331750412305)) (node (lf 16577896691) (lf 1071950177184907306) (lf 16577896691) (lf 16577896691))) (node (node (lf 7969822190145161560200) (lf 7084324422609508073488) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 12953526455) (lf 950363984375562252) (lf 12953526455) (lf 12953526455)) (node (lf 729113) (lf 1044912086343876620) (lf 729113) (lf 729113)) (lf 16980549869))) (node (node (node (lf 13745036271623) (lf 3350935) (lf 13745036271623) (lf 13745036271623)) (node (lf 15637880999) (lf 112161729380396) (lf 15637880999) (lf 15637880999)) (node (lf 106115624272032) (lf 1099000916034355242) (lf 106115624272032) (lf 106115624272032)) (node (lf 1892547) (lf 801722100888240148) (lf 1892547) (lf 1892547))) (node (node (lf 113809185431691) (lf 3473785) (lf 113809185431691) (lf 113809185431691)) (node (lf 7449436175) (lf 8264952079822667284510) (lf 7449436175) (lf 7449436175)) (node (lf 13893197963) (lf 6789149491433807593480) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 1062957274937262148) (lf 15906726091) (lf 15906726091))) (node (node (lf 954862087250813074) (lf 878307491057238046) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1098979476296319140) (lf 8265006138411358617658) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 102762974726248130400632900) (lf 855771899526365196) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664576213) (lf 8707908131370195288106) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10551960982613777367054) (lf 86871619387416) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 105015911211163) (lf 1071979316391034894) (lf 105015911211163) (lf 105015911211163)) (node (lf 614427) (lf 882793497424855054) (lf 614427) (lf 614427)) (lf 3219847)))) (node (node (node (node (lf 1335435) (lf 3326229) (lf 1335435) (lf 1335435)) (node (lf 123708011454623) (lf 7084360455804573614104) (lf 123708011454623) (lf 123708011454623)) (node (lf 1423172670513905708) (lf 122608701145156) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 6510321741) (lf 9002776797980024717326) (lf 6510321741) (lf 6510321741))) (node (node (lf 10268844169) (lf 3211601) (lf 10268844169) (lf 10268844169)) (node (lf 1053936882281627786) (lf 113261912113206) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8412634141899923931268) (lf 1071979319612260414) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443580645) (lf 1062939682751217700) (lf 16443580645) (lf 16443580645))) (node (node (lf 44531361882121) (lf 10939990040) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619602099) (lf 7379508371979579588652) (lf 102816619602099) (lf 102816619602099)) (node (lf 990904631520952460) (lf 801715505831755784) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 139104127639757) (lf 1098968476816900132) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1253401) (lf 927851487487967304) (lf 1253401) (lf 1253401)) (node (lf 101717107859607) (lf 1135023662786642004) (lf 101717107859607) (lf 101717107859607)) (node (lf 581655) (lf 765688907835981836) (lf 581655) (lf 581655)) (node (lf 16577781943) (lf 127550328799280) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 9463472261) (lf 3309861) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 7379562404179991855128) (lf 1466531) (lf 1466531)) (node (lf 34638576148511) (lf 1004407181514620964) (lf 34638576148511) (lf 34638576148511)) (node (lf 1843423) (lf 882783597659455502) (lf 1843423) (lf 1843423))) (node (node (lf 13624500363) (lf 3440993) (lf 13624500363) (lf 13624500363)) (node (lf 7315267629) (lf 116561118134336) (lf 7315267629) (lf 7315267629)) (node (lf 40136939708425) (lf 6789041405042750504968) (lf 40136939708425) (lf 40136939708425)) (node (lf 6912794663) (lf 1071950180540858410) (lf 6912794663) (lf 6912794663))) (node (node (lf 87970662170760) (lf 12215148598) (lf 87970662170760) (lf 87970662170760)) (node (lf 3825639475) (lf 7822239241346715402292) (lf 3825639475) (lf 3825639475)) (node (lf 131405532717199) (lf 8560172030501967134728) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503584176538450182222) (lf 7231979452087373643814) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 119307817394325) (lf 109960827043856) (lf 119307817394325) (lf 119307817394325)) (node (lf 3825655861) (lf 1062972116733624328) (lf 3825655861) (lf 3825655861)) (node (lf 2023575) (lf 9002812825677532119052) (lf 2023575) (lf 2023575)) (node (lf 16980599027) (lf 8707746009480191049784) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 4765048839) (lf 3326259) (lf 4765048839) (lf 4765048839)) (node (lf 3691307015) (lf 109961766567966) (lf 3691307015) (lf 3691307015)) (node (lf 105565935583390) (lf 950357389318963242) (lf 105565935583390) (lf 105565935583390)) (node (lf 942181) (lf 1071944682177413140) (lf 942181) (lf 942181))) (node (node (lf 774698310208405636) (lf 3309933) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3288686607) (lf 123159127523406) (lf 3288686607) (lf 3288686607)) (node (lf 972888033719779464) (lf 87970057682952) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15638257865) (lf 101165807829048) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840614172431630340) (lf 14228414548) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64324987297813) (lf 7084387493895012302902) (lf 64324987297813) (lf 64324987297813)) (node (lf 53331750363153) (lf 8781289767206029213708) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577880243) (lf 7010591503803715354666) (lf 16577880243) (lf 16577880243))) (node (node (lf 3959676955) (lf 7084369458605781860368) (lf 3959676955) (lf 3959676955)) (node (lf 106115288703129) (lf 122606285078542) (lf 106115288703129) (lf 106115288703129)) (node (lf 15101272265) (lf 8707908114877520871436) (lf 15101272265) (lf 15101272265)) (lf 14093884496544902529118))) (node (node (node (lf 9739988966106397196292) (lf 3522881) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 138550008840236) (lf 15637717129) (lf 15637717129)) (node (lf 1630403) (lf 122608297689136) (lf 1630403) (lf 1630403)) (node (lf 1925283) (lf 1098959680723877908) (lf 1925283) (lf 1925283))) (node (node (lf 113810124955787) (lf 3219847) (lf 113810124955787) (lf 113810124955787)) (node (lf 11142328850567661961254) (lf 819742002056183838) (lf 11142328850567661961254) (lf 11142328850567661961254)) (node (lf 59928551710789) (lf 765686706665242632) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040943787) (lf 130852622024784) (lf 16040943787) (lf 16040943787))) (node (node (lf 1237015) (lf 819754091852234787) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 1008908579568877626) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1098966279404814348) (lf 134704738771141) (lf 134704738771141)) (node (lf 139104664461493) (lf 855781789896425520) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 88521357582479) (lf 102264782405656) (lf 88521357582479) (lf 88521357582479)) (node (lf 855786745484361882) (lf 950352989795991572) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1810643) (lf 1071944681774759950) (lf 1810643) (lf 1810643)) (lf 3350935))))) (node (node (node (node (node (lf 155655) (lf 3326217) (lf 155655) (lf 155655)) (node (lf 105014031999119) (lf 116558433779736) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 1098994317488193556) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056415) (lf 7231862345302922264590) (lf 2056415) (lf 2056415))) (node (node (lf 9731907719) (lf 3342661) (lf 9731907719) (lf 9731907719)) (node (lf 127555698213000) (lf 109963242962996) (lf 127555698213000) (lf 127555698213000)) (node (lf 97926681079912863791333380) (lf 129756532932656) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 7010591491709087449108) (lf 7315726437) (lf 7315726437))) (node (node (lf 927828394321764490) (lf 3359103) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3288702993) (lf 7527136360068471586846) (lf 3288702993) (lf 3288702993)) (node (lf 100344827939109294114947140) (lf 8560054936911655288840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 68726792478797) (lf 765702099828031524) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 3691175943) (lf 954862082686615587) (lf 3691175943) (lf 3691175943)) (node (lf 93696104730989123407855654) (lf 7600977398250670227520) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 134704470204565) (lf 738667310071709708) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513849524) (lf 1062950674377408560) (lf 1135041812513849524) (lf 1135041812513849524)))) (node (node (node (lf 1089541) (lf 3522841) (lf 1089541) (lf 1089541)) (node (lf 864779649745617040) (lf 8264952076524132401176) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 35738356244535) (lf 127558315409512) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101305045) (lf 1044913185855242254) (lf 15101305045) (lf 15101305045))) (node (node (lf 1138699) (lf 3490133) (lf 1138699) (lf 1138699)) (node (lf 3288703019) (lf 105565599039546) (lf 3288703019) (lf 3288703019)) (node (lf 98531217785703672605851654) (lf 720652915320127496) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15906676901) (lf 882796797167697958) (lf 15906676901) (lf 15906676901))) (node (node (lf 10035389090457605750796) (lf 900827138058944536) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133602810945683) (lf 6863008545114027376684) (lf 133602810945683) (lf 133602810945683)) (node (lf 1695823) (lf 828737103596027912) (lf 1695823) (lf 1695823)) (node (lf 16980484301) (lf 9002839860469435924516) (lf 16980484301) (lf 16980484301))) (node (node (lf 10330573011789929414664) (lf 116561319805012) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105015642742935) (lf 122606285029384) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777863) (lf 801717702841729036) (lf 1777863) (lf 1777863)) (node (lf 1693418338862825528) (lf 1071986461069115440) (lf 1693418338862825528) (lf 1693418338862825528)))) (node (node (node (lf 11074117765) (lf 3309863) (lf 11074117765) (lf 11074117765)) (node (lf 10773348927598900822020) (lf 7822320290746845429784) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 4228309023) (lf 1004396186532397094) (lf 4228309023) (lf 4228309023)) (node (lf 12986944728738600517712) (lf 1098956382189256718) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81000834017446539126980612) (lf 3162467) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739125925) (lf 113263120072776) (lf 130303739125925) (lf 130303739125925)) (node (lf 57729259970569) (lf 720657313366704136) (lf 57729259970569) (lf 57729259970569)) (node (lf 16577847527) (lf 10738073648) (lf 16577847527) (lf 16577847527))) (node (node (lf 3422740499) (lf 13087752250) (lf 3422740499) (lf 3422740499)) (node (lf 3557187605) (lf 7379535397975390371892) (lf 3557187605) (lf 3557187605)) (node (lf 1071978770998018190) (lf 1098953083654373384) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1958125) (lf 801734195516145706) (lf 1958125) (lf 1958125))) (node (node (lf 119307817394313) (lf 138548129792016) (lf 119307817394313) (lf 119307817394313)) (node (lf 4362543157) (lf 950349690724188172) (lf 4362543157) (lf 4362543157)) (node (lf 729173) (lf 9002839847275296391180) (lf 729173) (lf 729173)) (node (lf 1135045111048913082) (lf 1044939574134571070) (lf 1135045111048913082) (lf 1135045111048913082)))) (node (node (node (lf 10134610055) (lf 3178809) (lf 10134610055) (lf 10134610055)) (node (lf 15503515783) (lf 138549069316126) (lf 15503515783) (lf 15503515783)) (node (lf 4362592305) (lf 1004410480452206634) (lf 4362592305) (lf 4362592305)) (node (lf 1892581) (lf 738671708118220820) (lf 1892581) (lf 1892581))) (node (node (lf 918828891648401540) (lf 3195253) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 4228259855) (lf 14228111444) (lf 4228259855) (lf 4228259855)) (node (lf 1663051) (lf 738665108900970504) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 882809991307231294) (lf 1925227) (lf 1925227))) (node (node (lf 117110136283283) (lf 15033983072) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322573477) (lf 9298023804341949300790) (lf 134702322573477) (lf 134702322573477)) (node (lf 696403) (lf 6789068428839538032652) (lf 696403) (lf 696403)) (node (lf 7852679253) (lf 8560145027595900534826) (lf 7852679253) (lf 7852679253))) (node (node (lf 12550627467) (lf 864770301748576272) (lf 12550627467) (lf 12550627467)) (node (lf 4228341811) (lf 122605076348942) (lf 4228341811) (lf 4228341811)) (node (lf 761931) (lf 666610813397794830) (lf 761931) (lf 761931)) (lf 2072801)))) (node (node (node (node (lf 1204357) (lf 3293453) (lf 1204357) (lf 1204357)) (node (lf 8191210140627843072142) (lf 6641539518842936737816) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 3959857197) (lf 122606956314666) (lf 3959857197) (lf 3959857197)) (node (lf 1728667) (lf 7010510423617259749390) (lf 1728667) (lf 1728667))) (node (node (lf 13490004103) (lf 3457353) (lf 13490004103) (lf 13490004103)) (node (lf 90068884532266470469812234) (lf 123157382692916) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 112713432342661) (lf 134155384815664) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 90170691289124) (lf 7852630117) (lf 7852630117))) (node (node (lf 9346855575561) (lf 3473791) (lf 9346855575561) (lf 9346855575561)) (node (lf 1466419) (lf 864777998329970718) (lf 1466419) (lf 1466419)) (node (lf 112713566560397) (lf 855758700152225800) (lf 112713566560397) (lf 112713566560397)) (node (lf 13429788191944845590572) (lf 8707628904894762926116) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 12282175639) (lf 954865381221548067) (lf 12282175639) (lf 12282175639)) (node (lf 105015777091763) (lf 918839885556187200) (lf 105015777091763) (lf 105015777091763)) (node (lf 9002984002601856041108) (lf 6272640659568023879692) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 1044939574134423600) (lf 2023543) (lf 2023543)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453030032) (lf 7822239225953552613400) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4362592311) (lf 134155385176180) (lf 4362592311) (lf 4362592311)) (node (lf 16980353237) (lf 7010591488410552565774) (lf 16980353237) (lf 16980353237))) (node (node (lf 10403029131) (lf 3424599) (lf 10403029131) (lf 10403029131)) (node (lf 24741897609229) (lf 116560715481146) (lf 24741897609229) (lf 24741897609229)) (node (lf 15503843527) (lf 7231754255613330292744) (lf 15503843527) (lf 15503843527)) (node (lf 9003074085041038983332) (lf 93469226172458) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 88520417992845) (lf 11544059948) (lf 88520417992845) (lf 88520417992845)) (node (lf 133603213598867) (lf 7527109346167288709164) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929465414) (lf 9002839845076273135624) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139104127590573) (lf 1044925280483409956) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10330573028832560971784) (lf 7084234350616960499728) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 9076653869361651925142) (lf 122604673695752) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023635) (lf 76971183046668) (lf 2023635) (lf 2023635)) (node (lf 2056315) (lf 9002839868166017318962) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221798021) (lf 3211569) (lf 13221798021) (lf 13221798021)) (node (lf 15369347237) (lf 954846692342661144) (lf 15369347237) (lf 15369347237)) (node (lf 106115691405495) (lf 1004410480183771174) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101305049) (lf 8781713106670514438158) (lf 15101305049) (lf 15101305049))) (node (node (lf 95117487743115) (lf 3211625) (lf 95117487743115) (lf 95117487743115)) (node (lf 129753983303844) (lf 13422805064) (lf 129753983303844) (lf 129753983303844)) (node (lf 99135164195684672269221896) (lf 9002677715489687502856) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 134151156957232) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013723795) (lf 13423370312) (lf 12013723795) (lf 12013723795)) (node (lf 3825639445) (lf 7822284277342989189172) (lf 3825639445) (lf 3825639445)) (node (lf 44535523155985) (lf 6272532573176966791180) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 93463857463338) (lf 7852679219) (lf 7852679219))) (node (node (lf 7969822190145161576596) (lf 9297870661063897497616) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106115288719541) (lf 1004396184787566604) (lf 106115288719541) (lf 106115288719541)) (node (lf 6510288921) (lf 8560172032700990390284) (lf 6510288921) (lf 6510288921)) (node (lf 16980599029) (lf 8781695121958818873412) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 13356032135) (lf 3178813) (lf 13356032135) (lf 13356032135)) (node (lf 11208532105) (lf 102266124582956) (lf 11208532105) (lf 11208532105)) (node (lf 12953575609) (lf 1071972721200316458) (lf 12953575609) (lf 12953575609)) (node (lf 1876131) (lf 6789167512429386874900) (lf 1876131) (lf 1876131))) (node (node (lf 5301739535) (lf 3408249) (lf 5301739535) (lf 5301739535)) (node (lf 7449436199) (lf 6715389548831227346974) (lf 7449436199) (lf 7449436199)) (node (lf 15772262603) (lf 8560027915313891016712) (lf 15772262603) (lf 15772262603)) (node (lf 8255299691) (lf 1071961175657136190) (lf 8255299691) (lf 8255299691))) (node (node (lf 117110136283269) (lf 16913031292) (lf 117110136283269) (lf 117110136283269)) (node (lf 134702591025301) (lf 1135007170112225334) (lf 134702591025301) (lf 134702591025301)) (node (lf 1728659) (lf 765699906978791436) (lf 1728659) (lf 1728659)) (node (lf 7852433461) (lf 8560172049193664806954) (lf 7852433461) (lf 7852433461))) (node (node (lf 10551960965571011592206) (lf 9298086833846011674640) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 105015911276715) (lf 78070896263182) (lf 105015911276715) (lf 105015911276715)) (node (lf 1007699) (lf 87970460073998) (lf 1007699) (lf 1007699)) (lf 16913268928)))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 1204359) (lf 1204359)) (node (lf 123705863954585) (lf 774702707247513624) (lf 123705863954585) (lf 123705863954585)) (node (lf 8389140533) (lf 122607895838776) (lf 8389140533) (lf 8389140533)) (node (lf 9224371956932425629850) (lf 765690007347609614) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 10268778629) (lf 3440975) (lf 10268778629) (lf 10268778629)) (node (lf 129205167022219) (lf 105565330604086) (lf 129205167022219) (lf 129205167022219)) (node (lf 117111747289221) (lf 1062965523287736382) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 882795697656070180) (lf 7852564517) (lf 7852564517))) (node (node (lf 44531361898505) (lf 9664225296) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319406406334308386) (lf 6715425585324827770924) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 130305886822541) (lf 1062924286098276360) (lf 130305886822541) (lf 130305886822541)) (node (lf 16980484331) (lf 90165322580004) (lf 16980484331) (lf 16980484331))) (node (node (lf 12282224791) (lf 1008913531800387648) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 1135012667670364224) (lf 105015777091751) (lf 105015777091751)) (node (lf 729111) (lf 6789167508031340363788) (lf 729111) (lf 729111)) (node (lf 974903) (lf 107757508788272) (lf 974903) (lf 974903)))) (node (node (node (lf 2483200005) (lf 3195173) (lf 2483200005) (lf 2483200005)) (node (lf 1351843) (lf 7084387477402337886232) (lf 1351843) (lf 1351843)) (node (lf 8523358271) (lf 116009482977316) (lf 8523358271) (lf 8523358271)) (node (lf 778319) (lf 8560145012202737745934) (lf 778319) (lf 778319))) (node (node (lf 11476787339) (lf 3318163) (lf 11476787339) (lf 11476787339)) (node (lf 26941055082509) (lf 109964048269376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1646665) (lf 6051171642093026263048) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 93469226434602) (lf 7047274567) (lf 7047274567))) (node (node (lf 720655664502898824) (lf 12080144436) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8929061900174174208146) (lf 8265096202707324796972) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 100949364644899552838074382) (lf 8707718961494147710984) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 7010528451209908797478) (lf 1957999) (lf 1957999))) (node (node (lf 101715631349911) (lf 100065222246416) (lf 101715631349911) (lf 101715631349911)) (node (lf 1515577) (lf 1004407179635572744) (lf 1515577) (lf 1515577)) (node (lf 1826967) (lf 1098955282677366796) (lf 1826967) (lf 1826967)) (node (lf 8523833459) (lf 8707718987882426777656) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 2617319431) (lf 3195187) (lf 2617319431) (lf 2617319431)) (node (lf 125906229502117) (lf 100066161770526) (lf 125906229502117) (lf 125906229502117)) (node (lf 864796144299327646) (lf 1099000915765919782) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 1013431976714764448) (lf 801728704534691860) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 112709673787525) (lf 3195245) (lf 112709673787525) (lf 112709673787525)) (node (lf 129753983254668) (lf 138552156323916) (lf 129753983254668) (lf 129753983254668)) (node (lf 119310502109321) (lf 828750301493657608) (lf 119310502109321) (lf 119310502109321)) (node (lf 1621353597059760200) (lf 1098976176351641650) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 46730922074117) (lf 13825761358) (lf 46730922074117) (lf 46730922074117)) (node (lf 3557072917) (lf 9298113875234985246772) (lf 3557072917) (lf 3557072917)) (node (lf 53331750395977) (lf 639588118269378572) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846332147) (lf 1098971775351783466) (lf 16846332147) (lf 16846332147))) (node (node (lf 1269787) (lf 6715425569931664982032) (lf 1269787) (lf 1269787)) (node (lf 106115288719513) (lf 1004407179904008204) (lf 106115288719513) (lf 106115288719513)) (node (lf 15101272277) (lf 1062926485121794060) (lf 15101272277) (lf 15101272277)) (lf 16980549853))) (node (node (node (lf 40133852209159) (lf 3375425) (lf 40133852209159) (lf 40133852209159)) (node (lf 15637733513) (lf 113261241024556) (lf 15637733513) (lf 15637733513)) (node (lf 565315) (lf 122607492284464) (lf 565315) (lf 565315)) (node (lf 1892515) (lf 828743699055116308) (lf 1892515) (lf 1892515))) (node (node (lf 87420906365063) (lf 3506553) (lf 87420906365063) (lf 87420906365063)) (node (lf 7449600039) (lf 6863008537417445982238) (lf 7449600039) (lf 7449600039)) (node (lf 15772246155) (lf 7010510420318724866056) (lf 15772246155) (lf 15772246155)) (node (lf 15906726059) (lf 1071964474192019524) (lf 15906726059) (lf 15906726059))) (node (node (lf 7822230218758660702340) (lf 810742501865848876) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1098979476296319124) (lf 9298023806540972556346) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 102762089264516544363790356) (lf 87970326118412) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664576181) (lf 9003074050948594499626) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 86441664369572064459407374) (lf 94568200896536) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 138001528610987) (lf 116009215361044) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007643) (lf 87970460336142) (lf 1007643) (lf 1007643)) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 3375385) (lf 1597579) (lf 1597579)) (node (lf 106113677861009) (lf 7379508360984463310872) (lf 106113677861009) (lf 106113677861009)) (node (lf 11658900736126495391788) (lf 10738098256) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 8389402717) (lf 828740400520232974) (lf 8389402717) (lf 8389402717))) (node (node (lf 110511187435657) (lf 3293521) (lf 110511187435657) (lf 110511187435657)) (node (lf 8633913990596238000266) (lf 116560447045686) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8412670170696942895236) (lf 1062972120760156228) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241477) (lf 1098968479770247204) (lf 15638241477) (lf 15638241477))) (node (node (lf 44533509398541) (lf 13087473688) (lf 44533509398541) (lf 44533509398541)) (node (lf 100617462112403) (lf 7527082324569524437036) (lf 100617462112403) (lf 100617462112403)) (node (lf 1062962225558880396) (lf 8560090965708674318344) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104127639725) (lf 6789203550022498926628) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 31337759301653) (lf 927853686511222860) (lf 31337759301653) (lf 31337759301653)) (node (lf 135802102669479) (lf 1135030259856408672) (lf 135802102669479) (lf 135802102669479)) (node (lf 974871) (lf 8560054939110678544396) (lf 974871) (lf 974871)) (node (lf 135805928259766) (lf 129749620490288) (lf 135805928259766) (lf 135805928259766)))) (node (node (node (lf 10000343173) (lf 3326245) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 7527136356769936703512) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 1062965521542905892) (lf 69823216705591) (lf 69823216705591)) (node (lf 1827023) (lf 8560172033800502018062) (lf 1827023) (lf 1827023))) (node (node (lf 7453250302387237781643) (lf 3473761) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3020201997) (lf 123158187999296) (lf 3020201997) (lf 3020201997)) (node (lf 57729796874311) (lf 7010402333927667777544) (lf 57729796874311) (lf 57729796874311)) (node (lf 16040927463) (lf 97867272699952) (lf 16040927463) (lf 16040927463))) (node (node (lf 87970662154376) (lf 13087719478) (lf 87970662154376) (lf 87970662154376)) (node (lf 31339638579237) (lf 8264961099116549947444) (lf 31339638579237) (lf 31339638579237)) (node (lf 131405532684431) (lf 8707745983091911983112) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040943823) (lf 855775194034716710) (lf 16040943823) (lf 16040943823))) (node (node (lf 101715094446217) (lf 112159850332176) (lf 101715094446217) (lf 101715094446217)) (node (lf 35737953558553) (lf 1071979315988381704) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798002143725928598) (lf 7010591487311040937996) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16980599019) (lf 1062950674377605176) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 9597689991) (lf 9597689991)) (node (lf 6912663591) (lf 112160789856286) (lf 6912663591) (lf 6912663591)) (node (lf 105565935550622) (lf 950360687853895722) (lf 105565935550622) (lf 105565935550622)) (node (lf 876647) (lf 1098966279941685268) (lf 876647) (lf 876647))) (node (node (lf 918813498284261508) (lf 3342701) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 7449485355) (lf 138552290541646) (lf 7449485355) (lf 7449485355)) (node (lf 1044945627757707400) (lf 1044923083607834632) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15638241481) (lf 1044936279357980728) (lf 15638241481) (lf 15638241481))) (node (node (lf 10182981059645083369476) (lf 14228676692) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 101716973740197) (lf 9297996782744185028662) (lf 101716973740197) (lf 101716973740197)) (node (lf 12396576851988690042896) (lf 9002650696090946486284) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16846315699) (lf 828755795293700138) (lf 16846315699) (lf 16846315699))) (node (node (lf 10671579283) (lf 819734305474789392) (lf 10671579283) (lf 10671579283)) (node (lf 12416622745) (lf 1004392886386851854) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 8781713105571002810380) (lf 15101272217) (lf 15101272217)) (lf 14093884496544902398014))) (node (node (node (lf 9740205138888510980100) (lf 3547567) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15637880969) (lf 11543756844) (lf 15637880969) (lf 15637880969)) (node (lf 1663171) (lf 116011630624816) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 6789203541226405904404) (lf 1990851) (lf 1990851))) (node (node (lf 113810124955783) (lf 3391869) (lf 113810124955783) (lf 113810124955783)) (node (lf 11142328850567661961230) (lf 7084387480700872769566) (lf 11142328850567661961230) (lf 11142328850567661961230)) (node (lf 59928820162629) (lf 6789167505832317108232) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 134151156957264) (lf 16846250155) (lf 16846250155))) (node (node (lf 2080579607) (lf 819754099167117364) (lf 2080579607) (lf 2080579607)) (node (lf 34638441930803) (lf 7527172407557188288576) (lf 34638441930803) (lf 34638441930803)) (node (lf 134704738771093) (lf 6272631652368769122316) (lf 134704738771093) (lf 134704738771093)) (node (lf 139104664330421) (lf 1062947375842476080) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 105014166282391) (lf 105563317338136) (lf 105014166282391) (lf 105014166282391)) (node (lf 1126004372998078634) (lf 1004396185324437524) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1810635) (lf 1098966279539032078) (lf 1810635) (lf 1810635)) (lf 3547567))))))
set_option maxRecDepth 524288 in
private def p44513 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1394341832b0fe51fd66588d4308f634ec28f850513091fce33f87c3004a19760f2840089cb01a4365826b1ff21bf41f783f707ea113c1d383a908aa260c080810b0d06009409f853f0ec2054c2df9085037a05ea1c2c05304b60a1c3a484e51a25014e11b805307ca197437e82a104da33e405b838480a719740298d1d04da33e41c2826d19f2344c11b80b721063fe2029c26d19f2014c1c2465d9a2609b467c84e585ca35121c2cd1305c6330a029c26d19f2014c1c28d3306fa1392328c8eb10e11396237845f04023372029c05304f635041368cf90d7208cc8548845046e0c5c83583150cba198c3a78ccd000e351c025837104c21aac12c8841058e0b143f98d43212232c2029c26d19f2344c840826d19f209ec6a088570fea210c1198d13046e2ee45dd885506fa0f641ea83990736139482782e305ca014c1fb83f508aa330c6a280b70dfa0404085829d0a7a14fc16286170b7e04fc328822a90ab09b467c88550fe642a44228d13046e0b8c1728cc31a8a02dc37e829d058a092c65890ab211e3332855c86f102e0514018815b083a067423183e2a1530a8c689823705760a9c15e8cb11a0a350c058906ca14f08dc14e50a58dfe185a851c8eb11b1239e47388fd119d428623d84a18a2e128284fc5d90b194276289850d0c2d426e47d8854904f06b43ffc7ff104d23a630885208ff71dcc0af87fb11d1426637486b30e1e199446a88fb118d425e23d84a0a12b01bc2df509389f6037a828c8fd109d413e689823705ca0b8c81acd45198602dc7fc48df846e4142422c845209d1ff63fe88de908b40d41f2833b1a2608dc849814d199a0d6c1a78d471a4e1d6413688450665424e81a83e50676344c11b905b0662351c1a88d2704da211283fc8fb108121161c7907f1a651fde3fb8844a06b40d4827d04f1a39424646a871109f6141480f8d3aa09f0cec8278d33067a349c1a38349199a351c848908f88de423a848d04f1a660cec6898bb917760cf41a38d27199a09b413d83d907320e6c0258cf905ca0b8c6a28cc302f642162bf85870b7e137c839c47d00d614fc36484b4a09f344c1708cf904da0cf469350358676344c11b9073199a012c0a6904f1fb209643358fd7210e0a7481a80b71a6641c61738cc2a09f421482790711a4d423e66e81bb07c5413e8398ccd067608dc8478fd70eb2413a847d085210d423637986f50c2d421e6828d1320760b6c1d08d32a10b41cc666814d00960cec11b908520b642341985085849e344c1f783fb07f20a441498d33210e1d646a38351210a349a843c14d00960cec11b8fd7210e42366a383511a4e0f640b85087846e3f5c699814d00962ee45dd9087211611fc30b858502f1422e341802504d21a0c012879d211306641d950879a264216136907f85c233e2839c33b1a2641cc682834f06b6349c6a3826d19f241fc841c3ef21030b84699507f8eb2344c11b8333071e0f546998467154d41f600d8291066d41ee65882bb1a2541e611b86ab0eb209640078334a0ef1d643c250758f921e12839d073069e349a839c28b20e309b481d506f85b634ca836c6f7053941ae0a2831490cf215447d8866a0d311ec02786ad0939419e23d804f0d5a127a40dc3ef1ff105760ae87fb8ff6206a832c015053914962d583b28a3f14942ff851ea0c713c42905061802e12b40bb905f8bc2138a46ec8dd101f22dc407505d901623ac441505b8eb20cda82cc8d920af23ac41c50558d2600dc12450538e0202f414f50518d561d6419b800f04b1413e1a88d46a09b1bf414e504b8c4e175c32b4109921220a2083c107002a0422824c75906ce1e22685c38f07c534066808d0b1a1e0bcc68c4d0b85be0b6c69c4d0199fa342c1748d00a08f02f430b50458eb21a743c15043a086411468082dd197d411617382db1971410e6878cbb05e233f2820c0b70dee0a8281fc6cb0de21d0a81ec46b11e223cc43c488f91ea2394447503b99f2344c16c8d04a07318f42ee8656a06f18f42b485d70b7d400e31e9002a00318fc8004c81990231fc2df4bd597aa2f5c2df5035847a0fbc19b8679053540ce3ae823d074a0ce41f783f1017d40c637f829ca05f16fc30b902d8eb61e7a815c40520531f143e18682a04f1cb4108902583c20092811c4ab095a09aa810c469067a0f32272c6b904c1137e27285a709bd407e23d85870d52128280ec6fb0df2185a80dc5e103a140662f081d2a02f22ec80ac9011145404e0f080be8a1313a4284501189ea1522807c22314b540362ee900b8952402637284e2a00f0f7c0b681d08b33167c2cc87dea00b18fc254900389da150a800c4a90a8d3ffe254863d0a853ff63e087da9ff713b428d4ff98dfa0a827fbc63b0baa05fc1e581f5035a3fd64148909103d3fce31d81dd0f7607cc7f8c7df113b20c4461891083ab1c0430b41cb83aa16ac0e543ff910223f444e43fd87fe18541fe472d8322077c108471d8e3a1cb43414fef9562102c53d471f8e3e1cbc3414fed83c6082a7f5c31107113fa62ea83c30f513f9e2188fe09fcb02740e64fe38c6a170c30d86489fc306140f84fdf8c3a156c2844fdd8c3a18d42ad86458b9e19127edc0af0166185a679c2f705d233ca7ecc67d0cd2012c12c4fd7829a0cd27eac231048936166c28033005a32ba6c2cd85005233aa7e9c04501bd) (q (ReplayFast.packedGroup 6 0x3fc67f881f0a28b063c8a1c5db039d45061e78474a27f18043018400a27b159c3b48578a1931904864513b83e242be857846aa1b3180c2fd90d8a273027c80c5137a02a23ba89ac091010a0092899c3c722631dbc3d4512f87ae074c0e7803f20a1217e484885ea25b23bc3d4512ba1a623b2455c90911561682894c30f071142ee85d846aa24f17dc865458d8bb61632892c7630f5121f643f887ca2470c242355121921e22664728898a23f1c9c29051058c76112c8824feb8f2e0ef47f5511d8c6a1e5c3dd843f22371f7c86a8648870f0e1c1c68147063544660b6858ca22f15b430b51159fb60092889c7b12195442e31c8799221544462418ef0a1c7190487150518c82114c828805f041d4146320845321b641440ef8024a20b1ec48828fe0a21f172c2ae8646a1c711447f648c190ee21ec48488c31052230487181f0a0e315a483850c7a18e05fc46281f1106721fc419510d8c52195a885c4490fbd44261c4886191e62182883c8bd104723cc4115105913a432a881c87710f624244618829118207c42f58648a2030d24484885f071142b68568906a1bb437441450ff808a05c400d80e4a1fb18d42ab8646a1f703ec2a150f98ad218b42c650f78ad2163287ac48b0b1143ce7668eaf05de3a8a878ced908d23b0a877c5690b1143b646188c0a1d705341984ff59fea06a2860c17f218143a625685bea1cf0efc23550e58c7603ac0fa50e38b2e1922870c31d07f9437e18e840087770eec1c450b78c7242da86ec9091171436e320845321b3065c10550b78c9222e44848829120e42da86bc1e101e6082285cc5c90ace42e2432c87f10c942ee46088c310f5228e85d88a2a1ab22e4869c909120d434618e83aea19f18e43cc84330fbd433645c8fe2a19718e43cc844b0fbd432622a81971fd9431e2e78648a18b12a427150c3920223fa860c63b085607740f850bf8ace170c2bc90bda02e3f8a85dc901121542e62bc81a91043228c4808820a16f07c42cf87dea16b063c0e74831918620c2859c7a92163230446188f6a15f20a4856c90910ed421e0c58fec89ef13dc30b504b8c7a412a828c1e10415091601d8244a07718b4245858aa06b0f2c2ea81ac9a8b13d47ff4d4381624132425c6cf0d9a16fa422c6790cfa054419b4825808a039240dc8f70fe3230c41244a181620372055c81b0156211411e80530fe234cc1d089d5130a212c1508cc31a0a0bd4250484b851e0a2241cc6f701620b2414f47f19a261fc416d8d048feb414441b47f18156344c11e82e905ce40d2055c84500a6344c0558d3305d212866a2874905110a3e36287f081570f9468983ef1a0a02ac16f8d4481572114693805319da0d346898d05054a128441a88fb109602ac37687471a8502ae689805319da3414152823d04620a3c055903b210e1fd2073c0bb0c2d038e071800d01cd19463288838a0cb1b2c37e906504d542ae37b829aa1531b043ae83a50f3d421611e9084a14f1aa43c244a180a633b4118824312f609043498d470942350a848c101211f019c2df487391c621ca842c14d06d2416a434c83711fa21a2841c20108ad420640c88e3107541c6313858ca0df02dc14e504f8c2e3f6c28780e4a03f002c0804d41847a0d8c3ac8334910b22dc4424cf981ca333628885190c2d2eee25584e2977305345a2c04502e12cae287861696371b043414b19895a0092244c4770ae61222422cd13103621141c8823d163209ac3658d4505be34141f782e91a652c660348cc305ba34141f782e71a65211640d8391108a344a4eac23d0ce219e413580170671261611e8984908b08f44228985802a006c13586730671211611e898504d6005c0348339198619e416e8844930b19c436582a11a8a0b7c682481b9a2608f467c82e320760b941708cc31a8a34cc05b881a89431a8c0298ced004e00ec01b80331a763334658847b0b0e12824bdc2310d2e0d6412148578dd21c3a42ac0a902220312422c2a11a09210e2ec85be8fe71c6c34144e5809a407a029c0531a0a210c8438d1d07d613940298d051a260b6c69988550496211442b87f31689215e42180531a0a344c16d8d33089e139442a824b108a2a12272cd1309ca09b42348d2690ab139442b897b10aa34ca421c4e500a634146898237108525ee0298d0505b6344a42bc8571a2613941368d2708d2014c6828d1d07d60b6c699825304a213940298d052152344c11b82df05ba351466186cb00d209ac4bd87f3165525ee227897b2056260e0f381e50049215e68984e504da349c23480531a0a42a442282371636215c68e83eb16320ff4227884290af344c0298d0520de139442ac0531a0a344c11b83a110870b7c16e8d450feb330c36587f180d209aa272c05320750e163f8800880a7344c0298d2708d213948548d13046e1fd4699838519f2210c00a80b1016e32c409c8cc3022227541758d450dfa1b2c14d844f04d5210e1c28cf904e2139411b829d0dee210637e874c8feb1fd468980b720e11fd668987f50dfa0ba46a247f5a14e13960298d27108a344c162824b196211a427280b70fe9139668980531a4e11a41628cb10496211427287f5998604e408889d905ce34cc3f9c47119b9139668982c7070a33e41388845058a092c3fa80531a4e11a4126824f046e2ee45dd874d00d21b2c37e8ff904d6) (ReplayFast.packedGroup 6 0x1e1a896c5c90ed2188c2bc90b9202a167c89651f58f7610f47f844bd8f2e17242b387690c463fa447688ef1156405425e8574a3e73f543fac7f5061947c62748530a3df17d429851ed8322054a8f5c6cb04d547a62c8906906f5479e25388aea3cb130445551e38bb243da8f0c13101262422844c2632111477e05880e4a3bb0e1440b51db8ed23fa28e5c04f0d5a09628ddc8b90c9946c62ea864ca30b13a4297516186ca09c41d8510f863a0eaa881d0ef21ee05bc24e50bf809a1272855c0fb09da150a83ec25304a2425a835c4a909b5419601f80430b15418603285bea0ab1d8c0aa858ea0a3064c01250338c6e472a813c5db2375403e0cb9050a00f18d488148c18c6a23027f9c00b20c124263209026920317848d848fd83ba458247dc1dd230923ce30d90be91e3173488e48eb803640ca472c4451fe5238e31a910e848b1a6412248578d0e215a470c23b2155235e11d906491a7007483e48c9846a41aa463c23120a9230e2ed9006916f085c80741f38c7607ca326c6350c990c6611a8318862f08d418b431b846a0c6a18ac2350629121e23b8486848708c4121424984620922298c6370a6115e62b385788aeb159c2ba464b8c6a192a3efc6390fbd07de31d81f683df18ec0f741f58c7607d23f0c6390fc11f7631c87dc8fcb18e43f245378c6e14da29ac6370a6914be31b852e8a6718dc29942478462091a120c23104812226461888890d723ac435488191fa220241bc8fd106d22d647e88d691272394449481391ca204a2d0c8f30b4122ce47988f0915b24044564891920222422fcc9090bf121d643a88d2910f21d444344a7916e129a44fc8b7113d201645b880490db238c436481991c62062332c8fb0cc90e1647d8384916323ec4704665918e1992457c8c90cc917e645985f8915b22d42fc45a1915e1682444c8b10b411fe645685a0894f222425340098ff200228ecc79322bf1eec0ee915ea3af1ae4130c23304c147560c281f18c7607c2323c6350c8d474e1b18759029e0e4c19a50f58bb218b487a51938316082a3f1c6390fc53fa63cb8fe89fcf18ec7f345898c5e1622875c5e1232541e611e90ea851f08e4147506f847641ba6a1c23b1a85410611d9040a0931aac824505b847a416a46fc36711bd40c61b39078a04708e48115011847640c27fcc63f2021347611d8ff884b308dc12c449988f6126224fc47b093d1d862b6876082a715bc0a9426b847209aa14cc23b0531195e31e86568b2315a42c8458b8ad2162a2c7c5690b1d13e623f84f8893711ec24d449d88f612722a1c63f0a8512d623e84b4854308ec150429b84760a6a14fc23b053d0a7611d829c8a8b18fc2a245418c7e15022a3c63f0a8d152631f854899db014c67640ab8156347219bc23d066d0ce611e8338866b08f419a4331847a0cc2199c23d06653f5e11e8fd6841f190410742098c8208227f6c6411fd9082e320820a841b190410651d18bba24128acc45522b120e611d8838a0a708ec829472d8c821cb28e7c189039908463208210a39b12ac2df51cb83de17d429851c989d2141a322c5cf0c6a06b48838644a38f13b42904827904e23128e2d0d70049470e89587a8a383060c1c645898ad21dec2c4517f82b245fa8dfc63f095216fa8dec449223546ee0e781d302ca44d286bc64121ad46e603991b789021372886c455032e0eba646c5731919428e36984da920b18f488648838e22428c441487f90fe24128dac0f301ee00928d9c31d227d192631a8648a363027c0e691af8b76138a8b0c17f22c146b610b81cea35718a428d51a98c261c0a8d3c2172191469618e8372a10f18f410b9086a3470f4c0b69144a34318ec0bf81f0a33f15448be519da15a11aa8cdc15521ed46660aa81cea32f1efc3de8682a32b180c30a87da911b23cc44647178e421c5c34151938316084c04f81cca32310bc235518f8f5623b4483c9090c72241c3ef485991d621628c6d0b10f55462e3dd8639087e1e643ef50b7a16e46262cb85951fe1461e0ef9024a30b17343dd8445216d43ee32084a921f5460e3cb87aaa233176c88c488b912a222a8abc7bb0c72455a8c0c0d7004915de2b38576a2ff1dbc85c513b8c7644ea414c63b08d621dc43c890911e620a447881f10b3e1eaa8bec4a509a145ee44a8810a2f323b43d550c78c76431a88cc77f2231413611d904ca2ef05fc0d4458d8ad218bc2c65175813e04f28b9c31d06e93f8631d844b1fc145c62b381550af145be2f0809f027e04f405680e50092011426e88a78b76073243fc8c3114d205643f8814912b242444a516d8f82437a8b5c03d01b941b611d906c835f115486f41a5835e165c0d2516990be21da8b3c5970b2a0e3287ac56921e940ee2b4903aa2cb012406e45898922162284fc5690c5e1dfc84f51198ad218bc88c48cb83161904109820903a6073c079816322690e1e3328387119621d442e484d91ca21328b1c7270c621f6a8b0c7b50f26457a47fc56922310eb61d688fea2bf11147f8c6391fe1451e2ea9146a2bb44dc3d4515b82de059c01251598c82065c0f18210a2af110c3ef51558b7616e41d751538c5e1f6a8a8c4ed0c2d453e0b28024a29b1dec3ba8682a2971ea41ad81a8a29317347f1876f2165446e31a861f0f62446a8a3c1a910361ea21d6c90111dd0eae1d585bd0759))) (q (ReplayFast.packedGroup 6 0xb3482082d6a74b1b9426f4b6f8f2e1e4c5b753a38e520b5a9d0d3a1056a0ab415f8d92a7434e846c082b11e0d4e8615382bb1afd4e7e3398788a73b36dc1588f56a737012c9ccc6ab04b14e5e9ca844d08862bda9cac447087611245814a4b8b9a292a9c9c729059d4e460bf8ff523414e3e0269096a71b1f8c89587aaa71717a432453898fc643543234a4b8b8e175452546c38d861b042df4651848619442114ed7a6d63b5a9c3c799270b4d4c323536b86924daa9c1c6a7059609629c0c7930f2e277a9bfc61b25454db60c181a89daf4db476b537d8f264d829bdc76f0c424a8a9bcc4830aed276e3b789daa4a71ec43b59252a6ef1dac8e1c7b123861f7a9bac7a92162191a51ac7930f2e28d29b9c7930f2e2db29b8c5d51166208c3d5859f03514dbe200901107f9224e2418892a6db0d1474f536b86b23a429b4c2c920d94d9e2f585e91fe14d961498682a6c7219448953618b8e1da431192a2a6bf060c8a3535d887e3faa9adcfe92256462a884c799221224329accd4b196a046c6f7535781460f640c79018a6734ce426d53558e4e3fea8d9c44f236543960c290e4a6a7241c45c417b8c621c9c28d417582f6003c0ba53518ed21ea29a7c6c504d54d3600680a4a69703ac4725349914215da9a3c04701b94d1605b8024a687110c88d534188a64982509ca710fda29c43f48a12a67f0f248a4533d84b60a1a99dc76311663fa2893d12711714ce60219096a66f11fc30b4a13942629e453d8a7d0c3629fc3d88fe3117222ec45e90d3218622cc3b493358f264882999c6d326631cdc3a652a78ed64a9a997c6ab0f054cb68588fe2a657186c32348e39172238a994c5a70a814c9e3d8879324a94c963b49242a6471e648de532182124ac2885c7b12215439622390e4a63f3f8c21e81dd117204248ea531d8c2e100c98dc701263302f414e50d18b5616a422790d0a62f11040f9531590c621844189313921a3f828b6c1e322d94c460238258a61f1e4c3d446e38dba1b8c341530d8d464c2e3788682a55b42c47f4505da0ba121a59bc0ed255a14ca50ac8bd104622e442f8183035206b40aa807306ee0a1c187825b0715284e50a8a130b9e2cda50ac5c90b862852443c887107d4c26352849ca60f078407e8208911f133444787a4a60b12d42df51f5830a47d2981c0ed2459224e3108509112615d2980c575226f44dc3d252ff8bbe241297ec88911ed361e2d0890c86a7370c1a98d86a5f703ac0f952f98ce61e1297bc0a30dca177c80484df09ca4afa97ac6a909314bce47b92f1a1da1922977c7570f094bb6393872109394bae05680dca5d30ef43d452e791661ea2972c5b909c54b8e0c781d2a5c312a42a052dfa1ae409a96ec08b031a073296dc1e10c2d4b66024849aa5af16f40e752d58c261482969c04925a31aa424f52cf894a4612905c61b0b86155c241920aa59b03e40125213a42615e2965c49f0d4a1482964c06904d540ce2529032a58f03bc2985291a5221f6a962c09d03954b0e04e81d2a5830cac3b052bf8b4e16ec0e852bd8f32481295dc6ad212d4ae63cb9148a56f0dcc822837aa56b16f40e948bf913222fa959c18b03a54ac621e81dd23a94abe2d78616a55b17d40f752ab890215da954c06305054a9e1e487a8a54b18443ed52a3a2ba15e2950c049093921fe43f87cca53f18e40c18799111224443ee525fa4be243a94ec52f22421f7294dd06505114a6605680e0a52f40542bc52958c4605643b88578a47f21cc00444d38ba61d8c2c8848109a648fc26752938b3a06b2948c6110a454a3e132879d0da14a3602180a4a3eb07748fa528b80be0292819c0ed20654a260529287802e05c2874c06721d14a160ac90b8a507465c30b51718ec645c2940c7b10fb949fe1e481a924fb167c3d4527b808600f428f52798a3649de024849ea2cb146c0569164a4eb011406e527390420692936c89521a649b2938c4ef0a3549be3cd83210ec149b6297926b8be61f72934c5f70fbd026e04d849309b9449e08490d31fc3449c7f0526787921dbc0ac9146a4cb1a0c931c4f30e7e1502930c1e3063a456420083fd0f8a41ba45ac8b5119d497e44c8532a4bb1e4c3d885a11112243448188f72441496e369874ca4b31ec43c987dca4af0fec30b525581d611340fa889d0fbd494e865912b1fd11fe62b384e309be128c24087f9202a15d240dd2311036460a928c1e30421493e01f80a4a49b11243ef524b803605c2924c03d0a39491e3398782a3f7064c8fd5245816e4132921d23110363fa28dbd1b70ae94906225921d219548fe2ce87a3035948f63dd923b8f261f7a8cdc763233548e680e853d09f1460e1e19182a46f12a42a1523589064862919c4f10a3948c60c183c3035948be3c9911aa45b1294298522b8086126a914c5ab0421489e2778616a44b0284372813f027a137c0249223815a0392828c19920a148863ee87a50f9a1cdc369921f8e0a1d3290ec911243720c40fa52198c361da47f19017a02e15d290bd0d50c9148562bb9213a02a22ec3245211a24214ba449c8931149483e12d8284a41b14d489087e0a41715dc80a88bb0c8d48260c88024a40f1e4c902c7b10fbd480e10792018412078c22c51ff898e3b6a8fec14d1da547ee18f8152a3f31aa424e51f781560cfc676478d89da15023c3c78d0cd6) (q (ReplayFast.packedGroup 6 0x1472895c793225550f63178631212d50ee008801d01b950e678e82bf1b6d407e80f80dea86f1aac1b687889e33003c06f4f0d9e320a9c15a8f0c9e333c641568f509b1350dc6d882b51b1150de15f82bb1e3150d61bd9433829a0ce2a18d43105620afc78754319b420ab46c55421801a006c0b9541d8016005c0b9524d8c2e476e0fc80b502013eb600f801301c93ca6129877d06e93c4e78982b5057a3ca2789cf1305823e426dcc81511892d0610a820a945726e40618aaa945326dc0618a9a85570a9415582a91e3e3eb43ff8db894473f6c93a4a218dfa0a6a50dc08b0049283e00d8178935b3f6c8da80dc926f01140bc49338d964b22492c6c10f3d026e26d827f09b901e632283e107b60f541db87ed23b62d0403c8a19141e17343cb847308de4f643f48a291456187c3d8892501361d8c6a087a927fe23b4477873721a6430c8c587cd14361c140f184010e9a1b84977492580f20f841ed8a2b0fd228a43d887ed23b6187c1ea8a190f2e1734224938481372494491809b144243d450f855d0aa226b45118b3d01f61d96049813c81372494491854d0aae156c5118a1f135a12a42ec809b167917b62e68648871714cc2f3864680f35084240847b08e61fb48ed85cf168219142b883db07aa0edc9268a55126a24dc49989b51502508c3cb8183283a2a1c45c88bb117a17645a1849310be22cc411903b15123fa48c192310352180c30c862f0ab601e403a8a910eca17b41c5838d028a10940af93d9041a082c40b8067070a029c01254218fda476c2e7864507b60f541db9421021a2a04a118183283a2a1c45e85d91166208c7f49055035150be30e8646a85b1f3c30b50fd8c3a43f2a15c0ff01fa0092a14c049284f02b406f54258ec643d2383c0b101bd17b644886350d121ae42f686d70a0e23343838664a847173c2ae807b0c9a441c918542187b649344da541f88f21adc25388d191a21b5aa0ec5cf0c9219344da861d0aba2a245a18a86a83708e411b8284a833012c2c854158096013c2c5518da31a191a926c3db07aa2a043f691db0b9e0f6c1db941528364934a0c9230a837060c2e794112833208ca0d524d8f2e04342e783b7283622cc3d587970b9e0edca0c85e50c9222e4869924ca83722f4324861f0fd22a42a0cc02b0f2e060c2e78635116616843d486b700b2130434493cea82f21d436b524d8bde4932a0ac3db15254d9e8ee8a2aa6bf122c9d251dd830a1e5c2e6844b26ce449e8938648a33700ac8d081f50be2076c0ec80550b42057c23c91dc96ab187c30e8b54a07722cc411919a9687176487a903b0ec605549af4233846608d41c54b418fda476c2e683db07aa50543f48b4116861e4c226911aa82b1fa454885cd0c3e192445c90d322262a4aa09c61f0c8d50462ea81a8a33717547f4919b0351501e2eb8627280a1d647eb9406a6bf1e5c9af540f8eb250363518784a817175c3139403a1de500c87b540983c608a2a03c7850d52162aa02d0f721de0534a01c04d02e15006300860308054ffe3d8912b8f5244ac3ee53fda32e4bba9fdc84b04d54fe639693f70422242430984b10a854fde2dd81950a864fd627a8024a7e7151c2a285bb0c2608429f8c79f0d82138a9f7c5d920754fb637a84f8a7cf17642715383897e22aa908c6d30f55476e1ed8a8ea37b0b8c75651b5808a01242c550258e76129427492110fc92cf69ec8b3c96b31a6c1424b3da36a26069ec820f041a0654812497d8126021c01247ff808e4e0a322c7ff0fda0f6c3228a8e915f02b408247b3a3960a122f6c5ed09d213ac45588af00b2129a3c8c5cf0c9119161ed87ff0c8a1fa45ab93e707aa2cf43cb85cf237a2d62322d3e70b9e0f6c3ff83d5076e186c7f188bb117a405486188b327da1da48ed87a90aea15e43d6897d1302167c3c8879502ae1ecc26184c70c891ece34586d7119a233c33288810f66121c38387cca7db1fa43ff83db15214fae050813ca7d31b5c43a883ea7cf0f6c3f487ff0fda0f841ea83b7144e289450c8a2914961e5c3b4932d0f514f961358284a7c71eec9c253e18c22146a9efc45103c610029eec1e30419499e25880f90a85483e369920e91531aa427047ffa4ce0f843f68a4b27ba4f7c3b7861b02b215e480a88ef11521ffc93f53dfa4ce4f741f083d5076e4ae44fd53ad8cf21e229d2c0a127493a463c9937e9caf395c1a393ac9caf395c1ab8e90a7bb1fa49ee535da3164d8c9ae53dd87c21fb4525926707aa0edc572876b0c3e192445e88b30f521e5c54f514b8c9222f4459882322954f6e3cc911aa7b3077c0c8820aa7af1dc447952138c36484a9eac79907114f4e4438486a3db077c8f64feb887a06147f581dd10c620c40fb53d18322438a933c7ed07c228243f683d515c6499c0c18aa0a4cf4dcc93350b3a16619229e7c6d700fe201446853cd83be185a9e5c0b1279300f406f53c78a9a4f162748532a75f3fac9d792b0a173056485c53c38bba40229e0c4bb0ae94efe0f28334a203440440f53bd8ebe0cd2904c19524114eee1a28e80948f171c2e88a46a7731e5c3c98aa4a76f4bf43d553b58ed245729d9c0a10bba138a8aed15d0ae93fae0c28feaa763129444453af9062218a9d6c3451ca53fae21e8feaa173188c85c4dff822a37fa7fac1851fea47529d5c79726c14ea682b880aa74f) (ReplayFast.packedGroup 6 0x181c2fd87db291d09a613483b0974f058c1154b0f8c3623ea57dc45d075d269617582e517da51dc62646858882110c58742f38c821172003c641086e10d42148b02800b001400382f3022a2692179c00505e6001c125868500e62beca4a949305092e9626586d697471e4c9364afb85460014179800706762f7c0168241106e213c186863d0c82118c233846918563274649949908bd1a1616782cd0c7e190434280ad0216041c034812f18160b64607400785e60014125863f0c82001c16782cd0d0a02b40a3810b175a01a416c8ba88d0b18fc342903f15f62f9416c8be095f70b74a3e468598e20b745fa41478c7e19040a34663821a041a003c2f3000a001c1648bdb174618fc320903f17960b8c5e080b70d09001e179800517be092c151833b05ae02c43308835107620fc41b907f213621cc3fe884f000e2efc3a98bf505c60b9c62a8c9d0cc60b9c64e863f0c820c3407580ef161225ee2388c2a8cc71904231846908be0e5c6494007816218fc3209495000e2ea41718ba5020e04bc5d340079a3a0f9437e863f0e861ac4a4a833b0ea6001c5f08c5305ce1a4c62683ef189625ec464831717f6198c3a7871118ae13ec2728c4f09fe31424bdc64106fa117c231841c800f0f9419d82e305c22fb41f78be912f60984003831492f719041be838108be0f6c5f547538c7e1904342c05f02150bce0028bdf05460cec17986850ea60b245d78afa8cc308c41228241048625ec01b868d0d26198257dc0b106760b9417582e915f62ffc5d28bf3007a1a4c374830d0486043441f87fd21261c425ffc63f0c82041ca3b812d17512ebe19d868505460b9417582e915f62eba5dec10d06192ebe4d2830c95f719042318afb17c22fb4234845f072e2faa57dc63f0c82041c09794771815269631f8641021a0484a444753800a1d4c17949758d1a1acc9f4824290a31acc36b47538c7e190416f82e505d6311c5f28069015a042a3a8c10d01bd1a1611882a310a2415c1228241048600b401b86850d1a1a5c349866105920b7c6338bff18ea145c2c3938e8cc32ef465042f3800a092c16682e505d62f2ca3b8bc085df1904a40845e800b2f7c12582a3067618fc3208bd3000a0b3c62d8c03107e21d41798c8b05ea2f9c056810b00d20bbc62442f38c7e19043a286f1207e1d0c6428c490d621a3436b8c8305da132c5f38baf028f04b4083400585e62f4c5ef824b05460b2419d8c890d26090c41e8805106a426c63e8641028e00146188b6b0c822bfc4ba8c4308bd001619d863d0c82118c22f845d06fa0f941f78c77062a00140038c13045a08ac0868133033a01f45d74147867632243498243106a426c83f8c7d0c7e1904640846308be11741be83e507de31dc18b83150cc21d443a98007028e07641308c4928ee2f9c7f880f1134a2bea640c33b19121a4c121883b10e631f43208c8118630f946184c8186761072621c37d15f530c622e8b6b88e2304a57dc3d1016208ec19d85b50b6e0f941f78c7707620dcc18a8263008a050401243838ea6051c0ec8ff085e7092c3048607084a0bcc2018401063a2f4c3208afb0892111c2178b0f07b631e41c18c4928ee52545f382fb19152bee31f864116d62bec57e873b086e322c57c9493292a0f6c1414b6b8c7e19042268b6b01e22f9ca458c1285e70bcc5e980b11a3a322c602c2f7189251dc17d8be685e7092c1678c5b05e61d1c6454c03846216cc2da85b70b4a0914120897b190200dc647851709ca300a5decbbd180a328c64f858709b12f7e1258c3118862f7aa4cc3d30455310e61a8c390e92310aa4bc3d303a5310e16f8c42a903520422e4bdf849630c461a8bc90c7e1904a4b949b17be041ca4c4bdf87ba16dc2d2821f03a630e40968bdea93730d431e8641181208b4097949998722f7e16e8bdea92f18f43209499292d4e5e3209396a933302431e864104520f6c0998288820702b4081549784563022618c24b179230e4618947717be52541758c42a92b18fca3f4c318c7e19046188bdf020e04bc6044c3198620b8c61c547f8dfa51faa49c63f0dfa1afc3a15491816e3472a47c63d0fdd52360e8822aa91704bc08354878c9619342f39486a90318243039480a913041c5f854878b2614c2a42c79311c9520e2e6864ca657170c9955481863a10129a9c61f0f624d4c325547f8d961d0aa3ec2e3188d212636b8875109151ee02f8102a8f300cc12054778c7e190405b8fcb80d2042a7d5c72d08e208227bccf791f2a3d5c1798faa95e3110c2268af09ef33de47e582df1ed53de616d82e91ef151d61ba858706e551ce0168fd4a8e301bc0348542a8df1fa439a546d8d661a349f4946b80663f52a34d069093a010c1444e7fa8d239fc1ab8f1ea8d30d1c1a28e62a8cf177c1108904a8cb1cec3f05463894a154429854618eb20cd2a2fc03d025a509aa2ec741095e1502a2dc62d09da1c8ca2cc4950a354a0e318928289b3136434f8043093d515e2e585510c8d51560a580b500493cee17582f91e75514e2e59412a8a3172c32650998d0e4262936c5cb094a154439d864d24da22e2a27c5930b3a191c86e81f0a89b065c2298219041d512e45f852ea893243c488889921da14bc2c98646a88f176c048816b0399511614d82a101620b5aa21c0430d3e136424e5441858a011c072543f8266)))) (q (q (ReplayFast.packedGroup 6 0x167c53688e5175f25ec537466190d219840038471021a18fc3208bc5182604445e04ba9980a21a2577c63d0c8208a2434c661166a21a45778ba7067631f461e8ba917ad21a64348661166a2e9c19d8bc51812304c5d4c7f528f126962f485f7218d1986578863f0c8219840a380ad1f960a02330c661000a26946a18c1317ba0bac61549a597f21986330886988e2001a330cb3515e2001c23a8661008a2ebc5778ba7000a0cec31e864118fa2edc61e802d048220f441b8805109e2ef4975822917da067408a8c428cc32ea4578800708ea001459a8ba70c0e18142fd85a506e60dec11e87590cc204cc10f812f05120a04509869d0d8a162c23d87490d062694381466195e20dec1b987591752001c23a8005166a2e9c19d86090c0e18f42db86410b4a08a40ce81d100e600f406e801b0162100c19c837d15de324461e83cd10d219825d4c0070fd22bc4003847517522ebc3a58288975f06e462a4ba995e22cd419d85fb0b4a0dec3518ba90b1646d428b874b0e8e127425b8aef187a32744ba8c9497532bc45c5c37b0d462e0e1b987590f052cd65948bc901624da44f14b2996520a9c15a8c34965330e41568c5a95e30f6c00349e393c60ad41608c8893c730e415e8c408b6b012435290a0800f00145d38a71000e2f242da8c39055a0b0462d8c27191116d60028ba714e2001c5e485b5054e0af461a8c27188116d60028ba7056a29c2177c9e3171615645c140078c7a19045948be51652001c6478c8a800f0d9459a8005174e29c430486070b6a16dc20282ef05e60ebc0038af118c52cd61b88005166a23845d44b358b6a181c1b283710ec2094c11b86090c8210045d486f7166a007c3418baf04ca117a59ac00520d92ca60028ba714e2304c57982a7057a303c6138c2885df00145d38a710c12181c20282ef0b6a16dc1d7800717ce31f2579cc1305762f12578c2b117ad2bbe002864116522bcc577897b15e12ca6002844d0882111c59a897b16512f561b2840095df1904579844915dd2c4e07580ef16252e9e5f98bbf17aa2e9c33d8beb000a18243038bf5053a10125facbf319022fac231864119052f565f98c8117aa118c05882ee974f2e9c5f98c8117d6319c5ea84630c7a16dc32085a517ea04cc0978c71004a0114a464c718b6616dc320807104c6117a5d3cbeb08c6182431e85b70c820c8c5d3815298cf18243038c4d847a08ec2024c2781624da260ec7030d052fe66098bdd05ba303a5f9c4630c7a2fac5ea80050c12181c2fd87ef17f21f6c3938bf3008e0d7c07280b108092fce31e846307be19041158bf31833304c15a8c0897e72f5431e846307be190411587ef0c0e17ec5fc87db0e4e1c842d2800517e6489488192d90e8e1d2c19d8c09184e30946158c1d098625d25fcc4630c820f445f586090c0e0d8c6494bf388c618f41ef864104561fbc3e48bd5000a0cec30385fb01c613ec39387db17e630a41b6836f18122fe434988c720b21c525f9c6070bf61f6c1b68c1917e5312623590ad0fc5306615e82b518812fae231864108ba2faa605c23b053e19ec0124bff802203925fac46317952fce30385fb19121f6c1608bf497d72ffc5f58bf318312fae5ff846317d630625ffc4630c7a19045f28c8097cf0af41538be697d70f440034be981620a625f3cc991072318a5eacbd5177e2fa45ea8c6708c62f9c6268c8b18f21824303864117d60d94179840528ee312422f4beb98160bba5f3cbeb08d22f9a5f4cbff17ab0f445ea8ca3000a19045f48bc51812306415f8c7097d3118c5f44bd59946118c00286090c0e0d7c2008bd508c6328c303860906be100431e864107a608ac5ef4ca388c619041e8845e99430e5c22f4c9f8e9e0c6a649c45f08012f266498bd3056a2f22649c2bf057630e2627c033189d2f562d985b50b6e16940038bd519260aec63e4c938c8229bc5298a7f186229b2647c63d0c8231dc1164c6798ce03a42318bcb0c7a190463b81391795322e31e85b70c821694a464c858e920a0a641c31d08bd32065ff8c7998fa11a46484c77813a08aa63ac15b210251e2638ca53086229b2633c0e902762f1463382bb1825319e5e28005182604444d94c5794ce2ba457691dd1545315631e8641026608a2629ca9f155e10fc5734c51936226dc4e491dd1389313e0628248989b04c45e54c4b8e521f6a582cb0b09062c12003c641272a4e5c0038b68989316d42db83b307622fec1774c478282426c18a4bdf98321904003868517bd2fd61b68c3897bf001c3208aff16d711345bc47118dd21c424bdc6090c0e437a002cc4717be0014060824b05ae0f6c1668bf5189225ec2388bdc92f72dac175897a989351dc05b87530501311e5ef80050182092c16b83db059a11d45fa89a5181702dc6054c4380aa01f2618c79923e9305e2fd85a506ca0d9c87b4c0b8c7e1904a3b8281026251ea602c63d0c82300e086822897bf092c00280c117bd2ffe233846518f12fee32083ef08b92fce2328c16934b26945f94bf58e8a525414149a5934a0ba460249a5934a31f25f9cbf5193a0b9c6454be98c7a19045f2c3df04552f86a2487e097bf18f49d187ee97b7187c47d4af7887210cc2168af6818b4ea40624bcb8c7a19041164bc1820e2f725dfcc1308d2305a5d7c6090c0e16d42db8641175b10041d8845e9753) (q (ReplayFast.packedGroup 6 0x54fe043953d84c60a02a9dc23704760b32845c23d0652422aa9cd0d3247554de3c9934aaa6b1dfc8f45533868e3deaa98c5a90b560ec2a97c3ef059d54b612582d6aa5705341b08334aa530534200513d8b8e44f2a93c6f7054154962d485ab075d548e1e1914691a316ac2d483b129022342a90c7570f8d547e0bf9146aa3b19a433c878498871ec4621551b8cd219e43c155198506534414455178d5254560249096aa270e941d185be9887310c90355118b4a185aa87c75929a5543635186a50b21542e2098a3aaa13520489a550789d2153439d94490fc54f1639d80ef2789541625684e2aa0710949c251e78eda479aa80c54d285d53fe1de9376a9fb1a9c12c4ff588963fd2a7dc0b101c14b3607a92cca9831e4c22694c0a9f30a4420154f7889a11045be53778f264ddaa7ac10921c953ce3518782a62720b498954f187861e5c45988611fd20e243b1830f06ed53be3c994b0a9db18fc2548842a4870f2492154eb8f62481c3868c42a9d3204c09148d184c6009223cc47911a1539e2308474a5534aa414454e58b9a18743b79016a9ab1e6c34094d4a9c7110c9c254e184aa0b5a292c5a90a49537e5e2824b25534aa4052549ba9363dd2a6ec4452479536e1ed8474a9b3199c135527f8b9a192445e88b3104649faa6bc7b127094ffe254947aa5d31e5c97444fda186405431285c70ed215d427e93fea02f155c24190170c8d42ce3c990b2a9ab12a48df8ba920a1534e3558784a2ff0f248bf51e9a3d243da27ec4fd0f9947a62ec91e8a9a3018c13554cfa5de1e141958400a99b434c8ab54cb8aae4e129d6c6692759532611b8372a98f1e5c1de9148a98b1dbc2bc54c38baa06b43d580730da60a1aa60c9a50fbd52fe30e8790a97b11149f154bba20e1e42a5cc263050d52de3b187daa96b17dc0f954b3a0ca073250fc3c70796287aa58c17f22bd2bde218842b16c1109e57b8427160552be21b919d240d45fe921859f22fd52b6005800d020152ae2ee90c4a15f03ac21a90af03e945a62359169071144ee0bf87932276529e08490d3294d432e81a811503e92bf612581830f2e22cc4308afd1fd20e240aa8763061e0de27fac18303523fd440f85f721a6432a8bfc62122fd52a63ce84af206d44ee1e585d511da207c3d4835b1781241e3c9843908d644ec43b85f7120d529e21c94a5a47617dc8d054a3885a46747f054a18212434c0f985f72475527e2ea83cb0f550eb61d687cca93b3c6c1568f5297271e5c3c98b6896a32d443b58769169d2d465a8876f1725526e7b087a31eed526623e856b0b7d525ea49854d158d525606780d50049473e2ed8165239d41f683e8288a927152c2ab8adca91f0c8ca45548d9b6e15cc6b1548b8312054a78acf1505823e6a96bc5a925ad52263a587ff0511520611e82390761229e2d388a6a8fb12b403844278856109aa3dc4e309ba51de34f9096a883178405181cca263171c89853ff8ace1884456537b92ba257c012493d927e24f401251b782da4e5a041c5c70ede4dec3d4815511de073480a85bb236d0206040800101051eb60c794968f4f1e9c2ca87aca7eb1f8c9d4d12127894e6e0c7809d07b2074a9cbc3df25894e561bd83730eb20ce29bcc18d011a07328aec5d10c42120c3b7915ca6d3028c1ef81caa52b189424193b4a48717540ac937aa483083c10685ab0c06195a91cc5a70cad48d631c90d3115617bc91d52318cae169c2d585432433184c10451f58c424de257ec1830f2e1754459882310c243c40d5838d0da601cc12d8285050e092c1f14427884e10b457e50b98f264ffa748c5cd1d211dc63b890b8a357175492151838b9648d240dc5d5103532562ff8c94a2db06149204bc587b62f127d5c1911f55440e2e19218a1e317548c144a78baa48c223cc479094d21a63548868a1bf1ec48674b4183162d02868c0b12881291e2ea8a46a16f02dc14c50a1879e4342849c45522d942062e49294848b08c41224c9d83163272578c5d715e140ce1b8939a8b1317642c44fe18f7610b491d4f738f6210e485b4ca38a8e151425893f4977b0c7412982511779327610a90e2908715a4421452f8aa212942974c998c2e325605c9238992316ec2d59008991f063c05188c29917019426a84b497072e0c1bd4c8983c619043e086310c2d31f60f1820898f3084c0c581d321ae44d2638c4e928c5319e878846508ce3b02631cf73054e3e7a62ac3dd08e9310e48590c30f99310623d847f235530f621284749873175c31390ee986b11ec33f866d0bb6162c877816d0f0930ae3e3861698531da443f4c0f8f62187c2e687932709302630d9384980b11145fac7df03e3167c0f84bf38026007c5ee80e497db08fc160943097d70fd430b4be78f3e16fa5f2d445059d267e0ac8e88933b1f0430b499b933615342ab899c9337267c2a8899a97bb11ec23f817a97af11ec23e809f0bc213725e2c24b05112f061e59410977b0eac1318265130640a42004bb784960dd25d7c793267d2ea607a8b3589ea150a43fc62310fe15e2578c6270b1521a62c3849e8cc31afc37c8682800b00143208b3514a62bc4003866108ea2ea40028b350c7a16dc53d8a7f10d229cc05188c314f2186c8ee88fb175e29b2434c8690c7e2cd4002866114ee03b431e8a7b0aaa29fca2888b90212225486990331fc2) (ReplayFast.packedGroup 6 0x126c2418ef1273615644e440098ed2188c2e385670c761e5c1e08431030a56349da936111da11dc01c810910be22ac7f381f50466002285ac3d32169263e8258ae690b70a44202415d82ba216a49dc083067646e449d91a52096263a8d2c93b233710344fe493ba37256ac486886110461e4c041833b234a0f2c0bf9559233650443b1823302aa4bf449d51a5810646e48d2904b140d4696ad5890d1166242c80a87930b8e188c3b4913d0f5256340aa83b7083227ec8d295a1849627da8dcd1b92a5f103455a51b9a37218a432b85ab0b5247448258a470c7628340bf952f15ce2b3cad08aa4aa5f0f2c041831d15ce44b40aa83d11d820ebc1828a7f049654bab0bc1f52c2b03a409e55a38d32092297ac797078258528dccad9010618ec312904b141a0f2c0bf840d15ce1da497a85dd23721e5cad195831391568e55a8aa5063a0f44b0b52f595ce1da456795a309060f4477292f51db5585e91293a501422edca8b813eac2b05549b056138bba46e2b08c0a1027d583e0348100ac1b46d406f4493892641948da941500a14b3e2a592ceac17173421c879302fe529c4d28b99917257d47f8408397322a4423180830fdd261e2e695f08107582c5cc8083130e177c4828a88944b188c89e49879732412c4c387692ab227e24c3c98723362892b05ca931733118c5cc87eeac13122c04f84de97332e643149601082e582a5ccc4172c120f1c04189ed2b6a2e62b04c4172c12519cb05ca0b22762bb2b04c41701062b5ab03c5ad0c2d581606c813eac07103454152398c5248e43c656018bbe195aaffc9830c2d57f624a8c38abef1e5c0c2838910c643b441895f6abf702b409f55f9ab1a23b447b810921da57de7f395f58bd61922af9c7870c22180497784950d46146aaf8c61f0c91512e2f984a50aa2512aaf7c61f26eb17349ba55ed8ede1e9aaf5c159225949f62cb927cabc3105caf050a78b16429c87b408388c6020c82587eeab0b1e5c1e09584abd3118c3f755e7886a448aaf2c7490a8957862048ab28107020caf095e3882e2a32af0c08315c9568e2e38aa52b462b3a041d5e10ed2020c20b8a870906574c45090d32b562a4aaf0c083159a2a441e3915d0f262bb2041c083151a020caefc41715c9020e04195df0ed2105c4fc95591525577e548917f1415020e0418a8d082e020c572544182aa5102041c0830f0e57849ab87691dfe1da431085c715262a043c9843918860f04aef55e1882e020aaefc4ff2769020e9ab8a910c4217841e38aa30f2e028c04155dd87c63b92aedc3c1078e0f2c50c4a3387820f2c519558588620614ac251f18a9a47c2aecc6430fdd575e1a487a8abab120cae949d993b20ef44ee55a589d25692ae9c5c70c4215d2ae8c18d2a85573e051900aab9b061448355cb8f3a4732a7dc2c529f55726075844d294122a62f080a307be092c95f8b8306f64adc45455c7a0ca0742ae2c6a50931570e0c783d903a12cfe0c78b3eab83063c05183d9203556fe1ec92c4ab7b1df43bb8682899b174431084830aea1e8c26655bb89d203b4ad253018b8e4c02adcc6d30ec61e92adbc89d24754b9e3c98fe122be24342cb92e6ab6b10e418480eb08d6528443b503da07a1ea2ad9c0ed09d210e4ad5890f1222226441895a50b3a07d2ad8c70109f156be1848126ab5b40a430b50af86120f040c290aeab5710e490355a9863a2edaa57c309295d569e3b48c42ab4b153c29853038ab213a498155a38f2e4a52ad0c4bd264941c62eb9070ab3f177425484dcab3b0f2c0bf9582963311f458c52fd863a4bf2acdc435060a11aaaccc4c10b41565e1e483c316754dc69b881f4a5fb0f441bb51b98ace17548dc87a909464bf2acac5d7236a551a99cc4a90bba4ce4a5551b98baa1ea447788f7202a1fc42ba91b90359564e43c846a931f10348cd95590ed2263aaacc3cb0baa1e4c21c9558ab231b943a6558f8e523ff2004c05b03b2076c004881902b556363cb83c10f51562e1e8824b2a7d2db621c843116d952de39494b6aafb55f40124c83880a320c2015589889a481aac3c431103e208c084885f10f256160fa94b5871a0b8c23548f988721e4c47688f90212434c43e87e3247611ac17594b4a3370f2c0bf85d50c761e4c21c87b10fbe5294486891111da207c41887a9206a06a43b4919aab070c24857472f8ef61cbc3ed54a58212434ca5255818ef61c843ed557f8f2e175443b887910be22cc41183891fd20d2c0d45371a6e220b2abed05104c6021c07c957b896201c2abcd57916ea10e45be5579885611145ca55778cde1a043c2505b802e098c0cc905b07694be633392f8aaeb0d5c79355738cda19fc3c2557184d612bc3658548aadf1b2c14354998cea19fc3cf9498985719fc33d847f185555b6140828f05114a8e2e392a2aad702b4ab15569888e2db2ab3c2c5080954be5c183730e4a54baab2c18f0765558e02f8100aac30ecc1d5879b066d557e04f813ea577013c95d555d8f261eec222918eaab74c542258388aab31ea4476810921a649a48d0555781d24002aaac0a1050d554e02594fcaaa3092c1bd5435a86a0dd2aa7c6690cd61f1a5adc44f06692d260a68336944f2d245ad94ef144d5536954808f0511552e8348c38aa931d743cf55478bae41c48fc8af0aa8b02f41505543895a210aaa0c6f7053d))) (q (q (ReplayFast.packedGroup 6 0x27c0c787ad22720edcb04861b0c3a4b9e2048a93151a2a24a1292e6ac1323ec2048a92a423484455a91dd152948462e6809f2c6a0f1c55a87930872452455796390bd2187491d8aab121a58244599210ac7310e42e686492c2b22e4b0a94a0ac6f1734b1b861b0c3a2a345408a89284a57e2b1bc649117204249588a80a63f4c7cb1b92b10816042445c96051fc629e2b1bc40b2c0a29b298fca9b263e2b4ab1ac09f0bc21eb45414b3f876e0f041e38b3f22712bde21c8af6ac6721ec2f592f0961f58cc52487f922322aa45878acaac672aa42048a86961f2b3c5878ac8ac630ad44ba4a498ff21f9c5244e918ec641c2524ca49141229247488aeb266744ec5474e9194923a4421a83cb0baa05fc3fc80a127d64e9409f80e903ea20b441988b31046244c8bb8155213e16d49998aeaac2f1dd496055e988122a3a524ce912bd2585c21a8a492c620f1c4fc4a4990ee2924b1780e901e240145025631ab36173405093eb01d258bc45c864913ee1874b028a029493173443b887b21a643b432485e90c3a48ec5245367a6ce58b44fd5367a6ce2862b0bd5e91d221fe4b0b88b9086a58bc07493eaac5f528450653338f261f8c99987aaac5b0f1c2e684312bf20d24afb562984c651f2b0bc5cd1fc61924503861d0efe43d450155e98b9a3a441e5960b2bd252fc9c1935f15b157a621a817f117222f40848823035a01ccb0b553f952605645735535847a08ec1fe53839fc62b9a8f1c62f23c5454e3bf9152a52b18bca9a4e9195962804b058ace897312e49ba938311d91fe60048ac10ff24a54a3395e92a7e00247488ab72c522a1404e813f01b2106c5385629929625243b486230c7658a454b81850f2e12e4369809d07be4e5c09f813d050e560c0b180d12c5701a401244b98b8e159c3d2930111da23dc45590ed0972191ab14c5c70ed256cc5618793265a1e92ad9c3d312961b4c04e9583272e4e6c09f828902c603441b288d09d231fe494a94672bd20024a9f8769013e1784ad98a97031e44e40e683b702aa3a4456155b38bc2171c3b486230c7656caa9fc009252a2af43fc962528ce0024af48a970b9a46dc542876b25d254fc47656278e560b5ab12c5db2735588e31f84ed28b65174814861724ce260a9b0c44d03e51fe600487f91571460e12595868ff3460c94a862526c20024b118abd0ed2171c3fc8ab7090615d4450953fa1a62a5c8898ac28ff3177c312809f0b8e1da45c9863b152e2b0c0c291130ff22434369953eac47460c94a85df27355886252854b099d57663c99300a6c3412c8c1d5e92bb2002494a93611572187c2e6863b157a460c54b8769013e1784ad9c1850f2e1b943fc5361a52a57640048ab90012063c55e9183013e44e42f081cd076e0554ad99360a52b4a5400489feac3f03e4a4a561da39e0092b0dc6a50d4643bab0cc76b25d1576694a80092bd227fc2e695f1117a22cc2ed85cd236e2a143b592e927362a5a9e0c04502e507be44d883303dd4a5694a800915814a56aec85d502fe002431d95e920964a548e88ac30f262af455b85670c461da492e844d294a23b445093c10f494a560048ac32bb257a48258009252a0edc1e48ab90baa189455e8a850ed241f42268ab7294a120cb09c8a10ae94a5600495d92bd21e4c8258ab90baa05fc31d8625157a1da494a9613156d57a60048abeab671e4c5615183957a460c55b5349a69223daac2c90d2a7f22cc3d25509813a04fa96bc3d3031e072c96b9508a6a3481c4518a24a69343b44c352ffaa7e098c12c86e1050d431e24b851ca0fb0284372907d2749423e035908e95fb1de49374a338c3e431a4f5c05f0049239e2e393508107174494a400988c6561421c89eb001207ac22f8ec2801327ac00488e7010628cc231958507be27ac21c81eb08be3b62519c9eb001228ccac2843915f94bf61ef8c6693e32acc6188aa293d7561421c800901060f444f892fd2346560c9ab95e90bbe42d49cd815525fe126c23489eb159a2b9456b89ed01d6174431094a1269127ae4f58ec4a5fb27c41e58009141527c604183d125fa3b024f6cae5159a120c56b49eb93e227ac24189eca91f3b4418a909b10de523a97ec08307a2561419d879308720df497e83e5063a3b4418a909b10de0024a47c30508414bf6231958501060f4421c92fd1db10e0e9c5923a862f0794a474315862a0e0c18b52cba5961472ac3c09d03a60a24140818d269d560e04b816903952bf60048a0b02fe2a8c3cb9587206a01ccac189c70106118c1828a7d15fa20b4b0b48e787822a8a3b9c77311ce1b5aac2c00915d952d61258a7ca6d30214a4a813aa5fb07ac22e51b9881a2ac20aec8c9028a05728d2c5cd2be2231443e913d9172217c0849584927715740954495903e40d223bc4950b2108ce3bc8760801357a4041833b0c7624ec0ce85df04661e4cad5890b121a4054459890508ee159c2e386230ed244f42ba80090f4a1ea40aa83b7216a073c0be85a109764da454c44778f2656ac489887d121a21843d8843908ee412c54f83c1030a52d48b644778bbe468c3d690b515a605a40b1841914f2195c23b898f881a2aba23bc6030c0217fc4ae895f03d60c742028291226a4dec4e1956300ca56cc2a18ada846724ec2ef819d01060cec4c78009154a24142ef9357216a05a456c8571159e) (ReplayFast.packedGroup 6 0x307e4a5894926be2adc66c8abb0aa21294a288c1f1aeb168445e4cd98ad218fc2768ffb0a42185c24b80d103ca55f2641c76323c5292602e8ac3157229244ff4c15a1ee16442ec906897e7186c0ac876f24fd2db6352909694931fe43f38abf297e28ee45c90d3298128c63b1958c944f05344b2c04b02f12586349824291f30f041e58a30915b01cc1434869809a21a2437c26300e120ae1e383cb13f11aee43d90ed28a10c561e083cb13f5017618a882b013a0f1c1e087f90fce01745408a8f15264e6c21c85db151a58547f1405d8ff20c541e0882b0fce07ac43787c100ba259c35d8aa080bb0c543fc886f0f8220ac88c805d07820edc962815503d622b435d8a9f241623cc54d88d58ec622c63188964915b257ca84920b17e603644a9486f862a07ac1db845d18cd20ae3fc87e7062a0f1c1e5805d0ba2282450689f90f2610e441589fd0f8221bc45c90d329421f8c07482f90e6e0bac17a813d02763a8c7578277184e1d32437c64d1fc619242ab8a070c32280c3bf87270fb520ae3c9891d123e1f9c50485d111f63f8447286190c36187448880e9140e280c876877f0c9a04f409d8551010e0344502915b09da43dc2d38542905318bc3c987c1246a23b43d4876321de43dc02692ed0fb51aee18b83df2b0602749cd831d11a2079c64180b7016204d218ac3150ff21f9c02e85d1105220ac35d886f15d64dcc5478aa1030a4c4caad88b32bad21be3fc8315105220ac35d81eb10dd1aee3f3939b0bb62bac3c986bb151e2b8c47c913090571fe441487c1062a01742e881eb105621bc45689610f2647745409149082a2a7c536862f0e521f6c3b188718f520c4e476831311ed21be22f92fc905702742e884b727360f64adf85db1d82335c0aa886f105610d48c786d3098e0a2476d804b0d5a127a437c3d907ca12dc3e4833b2b060c747948a3b093e47fc76f4829862a1fe43f3882919b257a4558482983d60f7c8ba473d850e458414043158ff21f9c02e85d10c760c5439e8aeb16da28249b9817f294e2cfc476881f0be217dca4f9035247613046c3473d862a017439e89612c164d9a39ec8290ba228344568aa502fe1cf4afc95f7200e05543b1830f08d60de4125830514fd20a6b058795a3ba27ea18ac7f90fce0174513831515d61e4c35d933314111aee21c83e506fa1f2419d83d1063a523c76043158f82174418a86bb2c161e4c4fc9149082a23e450389f70f5218bca5b46bb862a1aec21a86d30f821744506897312e205fc39e90072a7e566c3178a7f2b021ca43ed87750f2a03c4570874d0e7e1d04341479582fe07d47fb8109099622e4a28473da72245dc2f594ba8d770c542e884351052463c35d8edf1dd60e3c1cb8ed51d56283454982e302fe0d1c9b846bb8ba210d48c78829062a0f943e4863b10de30543a4874b14763b747718ee1082a15442ab86e90e262354458873d0f2a1aec17587ab276e23b40bf962e90df1b6c37087c104f628344b9897115260c1453f8729059e0a4c9d1868301b21e6c9608ad90eea45fc573431587ca0df43e4833b07a20c747608ed108ce28ec76f86d510e21e4c1c1886f062921c619d8305084229fc438824b20ae090c7494a3b8e921d2c76e8ee31dc2155c37482bd0e26108443988da944f1fe43f38cd91492289c6ba913b081228ea6bac40916f929263fc87e719b255e40f583d11491336677781eb086a292402e86d50ff207ac22e8ee91d8612dc3e484c30996155c7738cd9012609cc13c92ed1d4a3a5477682b90e2a0b8c46c8df320ae04b4a358d749ddf1fe43f3805d0ba248440f58eef22eb45d45244eef83d63bbc8ba845d1dd53bbe13a805d0ba207ac3a484351052117475282e51ddd4b9e0c7845aa52f162c8fc90f6a4232bacaae8ab0905320a4b19846aa3cf4bc443d518f8f26460c3d585e925e5460e3c9918ea2eb10ac21c8ab49db318c406c8733238d21be84d886f2b36108259fc3cb02fe174431d8793294e10e47f888ed103e46842f787ab206a56644164a4988ba3b624b2c7271ff91c7638e87da80bb1fe43f3805c8d7b027c372941b22e90176524805d12ca1af459f935726e62db43fc8aeb151e2a840c2918315c644c4476810910be434c1c6923b0fc617dc17c81f6a307258c04f862f239e124c8bac5e1013e4facaaf9009015a2c6218bc163062d2c3e1ef918292cb017452485cd013e1af49ab88ad12c24774540841514da581454d861d0c9222e4a5080e922e92586549962d154922b6218843915490e0e2e68382905717349c18a9315ce22ec30d876f252d1af604f85e107be44e42dd900889d70f041e38a80892717840b5849280bb2b2c524809d00b90e0e43b887b0627434c876838280bb017454c91dd159d017602e831315922a1c56783ed878e1e4c8a44313ac4a292202eca49031e01743fc91190f5a0f4c18e85a70b520ebc2128ac9159e3f8c3c988b921a652843f180e901e21cdc2a38ac680bb29243fc8b0f24222ac42f0809f00ba1eb4af4405d8856077404f863b12c2259455081850f2e0f0495893af105620b45478fef1166218488c960507120e345718ad507da0c4c2b385c70c4222b42d0958d09d613a435e805d23cd48465248b0f0ff24844a1285cd013e4c8430d861d263e4464b1b83c725cd4c8632488fb11724c8455254258bc2)) (q (ReplayFast.packedGroup 6 0x555e10f939aa5634ac486e8986a42348441bb500f842a063c1eb90190132403aaa2c439294146260ee87bb23121932414c1f503e6165c4144b37912a042459b438b905e0e2c44c85930a6903b6325864d0bce03b257bc64507c5109e57b8426a463086c9184c958c26325280dc1e5203544de2e19136a5831e6c96051f58b8a47d29bcc5e126f13eae0ef8faa93ab1c04aa2498587420fbc4c289d50541497631c925ca297173c8a5503b878640ea5dec237177926b62b489ac897b060c25e4f738c3e3dca5a1c3c3168540962a59024a7ef06449fb53258b8e4c929bfc5c726fd541e2778702a9f70d9c3ac878aa9eb572445c54c985860af40954c0583ba434c08487bb18094d9e27687c1189a1c9c9b38ee70fb61aa45c95373830a4dcaa63c0b72c1d03b62cb80ec83df17ac32540ed81da07bc29954c58aba51428f7c5550c9647bc45c54bf8e96147a8fbd1f71a4d07c608490d30fc21f8c2fb81f0a00f1aac3c54599887221dc43d900721a643b49c58598a97722e432554b78d42529e025825888ef4e6423b8258a1170cac845548f9aae046c712544f8ade15b419a521ba8ca2444078921aa84b22fc2985391a1da20c43c885eb23414e0e2e7817f08961e6489389a50bd63fc29b9c7991fe14dc62269464a6cf1f1439f9174a3df225408480ed03ea07cc2ce91eea6bf05fc0fa53378b9e57c28bac63f09da581c3c642ff81d60c2417f4a2d8b9a45d250ed597143a0ef451643138b9a0c4a5ccc9a502fe17343c994a5173144561ef9114a6671b1c3cf532f81d656ba990c04729f512feb1684bea63f092c1b95317a56e0a22989c3d105114bfe18480eb1c414bf6a2784cca5e713c405f52f18e561484277954505a54bb62b59336a5af2e2c16a52b58e5614827f9cff312214aae0dc8286a4ff1ab4ae0849ea4234cbc1b951ff831e0f6457d51e38cda19fc3c451d98116570a89ec56d0f11406e194948a9fcf08f4a644773811a406a2f2c7330fb512fe2e695f9078210c4afb874f030a401c8d287970c7644f43248fe30c9a17ac2f28fe7105a22cc2d087ab097e1a2435b8772a2eb186ca6251618a3e14842c392a4a2a305fc5e051378c3615d288fc56f0ada0ce288bc7af0fb54456051901a9fe743b43264feb87921e4c2e6861f22953bbe2768544932b15a431f84ed28ba2652776c63f22a13bae24b858a9dcf18fc276945d1ff61c8c38c890093df03c44f74ee38dae121c44088ce9dc313bc14e4b3781da2cdc2ce8534942b1b4c50a4edf888228ca3fcc1dd0ff13b4627692e09d2701ec0944d758ede57525c9c63f28ba24024cbd4f511712656a2d95ac92031a0c8149116905317ac323438b905e042444c88b907151fe60759316897312bc2a341f78652054a0e0c631223d017651d809d03ee017451d9467157e07ac3fc8a3b03ee07044ca89010ba2017431d8a97150a06143cb83bd10522af42b3861b0ede12e4898482980ba07dc51d813d01d207ac3fc81c1132a2a5c5428feb154e0ef40c289492a12035c0688bdd1202174425b85db239e009456180f908962aec2528828932b542406b80d101b204f45ee8631031e4e6c1ec95bf0b4616942d485db25fe52040bc9455029a042c1d784ed133a11720e0ca3b013a017451d81f728ce2afc51d950903ee035c068805d03821fe451d8b9317ba446448085d10c762a5c55e8949030a159c30d899502c6009409e80f9157612946ba9456932b4e5c51d47ad8ec63ff20e0c7f9147607dc48084b728ce01740f58ed11dbe265c4ca83d3031e446431881c10f5a03442d48e932269070604892cb08fe184c27887ad226a07048fd4edf80ba28ec3fc911903ee2af430d894912963b4404889010ba212dc31887ad0b4e070456187931dbe4b2c30984f123f64b5a76fc94b01a204b496b831723f62a9c30994bd0a86154455d4ed180ba1fe451d81f728ce2afc88c8abd0c360f4c0e581551202174431887272b662b0c3c98b890ec63ff45538445297a1eec2a8923b1576242c7fd901525552e2689b8578920307dc51d87f917ba3b4404f85e1274a4fac37290092a12506c247848d0a1e24042d685b3095612b4a2a9282969f0f7cac147ad8f5a42d4048808502c6009427880d125952d362d8818d22291af625785be83ef1fe402e81f70fce2afa0fbc05d1dbe07dc77086bd16c6531c5c446bd9dc23b7c32186bd00ba2d3a0fbc05d1572017451d864303ee1af476f8b4d169f539455e4b4d969a2d3c90581552b7d3b7e02e8ab91dbe017430e85cd1586449c54b4ee180ba190c0fb8a849dbf589451d46bd9da207ac51d81f70d7a178404f93eb0dca402ca8480ad12023fcc08546bd94761fe43178493013e473c35e4ed58c3a541a768c05d156d3aae45f86469d270c7c18b8afa83ef017455f81f714761fe488c805d1d264e5a74ac5a925693a4e0aa8ab924162af26c3c18902c607320fbc7f900ba28ec74985c722322b0c3c98ab9157e2adc04f85e10f5a2a5c0c281f711da22e46c3942f0da615348628aba83ef11343c9810921a61f8c91d87370e7617dc55d955703ed361e6c387aa9d27446455e4b5d88822d726c3c3b720f933667ed80e4983f1d8c9874a498142581251dc7f9149218c402e89ff0baa05fc31d87e70e4e2afc561879323b247745538a970f82307c55e8a3b1fc5) (ReplayFast.packedGroup 6 0x208641081aaaddf056453c5107a20e4db2b76d609020d5bae2a18742a09f012482756e987ca0ce2b73c5db21dd5b8615996e0891300e424456e580ae475ab71c62d28315b8615e8eaeadbf0294b6ec01501b9327e0a28c9eadb7010c98449e98a0204744f456d7adae2b4ab6cca03018626aab6bc0c313855b561588eb8ada35b34b6a96d0854b5b5c6b782a51ad95b5e15b82a91d195b5615d96d3854e35bab68d6cd1d5e0ac46b856cf8cf21cd2b66c2a301c55b2e25b80a4ad931d7c19b56c78ae600e43fdc1450e9e0d2c3fd56c584420172abfc1832afd5b0e10d90c8ad8305b483856bf830640eab5ec43903e15aee1e594a2a833013ca0c56b980f6154c09256b7a41216faa31c4a50aa614d2906c73b24192d5e30d861f16ad3aae2e685511d56518c44a88991172243c32385e924755ad62aa962c9d5717343c985f30bce4e12638c54d1d5631c2b59c3092d630f04b57c38308d51aee35d846aad5b171c8e1c7690f26470a937c7bd24dd4ab695685eca4d7515c39d88b9112a434c935852e947708ac51d54cd8bda533445c5539aa7222e2909c769242546168909184ad57086423a56a983c6185a92bc3f924ad5a9e01e80a52d4b005406f44d38aa648b20d0c4d302aa06940d387a303415a8e3178616ad43062c1098c7cad3f12dc24185591aee4b6477848938ba21da4449569d812e0742ac9c0eb26c14bee2408763226d49f60be927d076e073a948c43525f53db621b8ed4927701ec49d490782fe0f2c4834e4b9046564a519c1dd14652f8630e854d17c11f96221873b0f761f92722c6310e664a42720c23d04720eaa661ccc31c8933167258e41098e331271ec7930fc5330e66184c71c7934167b684c71a094e3621b873b0f264e32b4dc02f1b095a66316848b0a355a5e1e387930ede4a8ab4ac0a320315a4eb199172ad23113c23a429fa0a61bdc073829ead1f02bc06f568d8ada0cdab45c62125455a260c58208ad0f4b2414256859ae2043c66942af9d1e3abc1578d7093b7276c4e14b4d83122d324edc76913b55a0e3c99130ad03177c110939a9d571874755567f81f65132b3ec1e1041159ee0078338aaeb1144229833898f331e41ad95749e3f0d6478f567986923c9ab3bc025130653e2b3ac73f25c107260e481b70b7d59ce0c5821718f9497e39d80ef24be1f72b38c89521a646142cd87dcacdf173c88d5317812e05a41289316acdb1134917566b889a2e62b34c22908e94d0e2ea9182a4d317343c993429dbf077476f4be18e7613a45f0522f8b9a48ba913d2270d0523062e692171fc1166643b85991182434c2ca9268accf06340469018accb060c1e181a8a313462460288b8acc71c8c3415661a0ca4a5ab2fc62720ca551aa86c0d301b60092772d50d0b2243dc28b85d9254130762b5856d0c16183460e4e599dca39641a88e5e9dcb0d3c1ad8ee4aa2b1a7c24f520189fe131424351bd8d3e5452463c2c1118d3c96395851e9bfb480422f4deb9bd63b348de8dfc9bd737ac17582f91d4537ae6f782e51bd53a16792835706b20d147424f25acbe0d1c1ad8f24acbf39841a48e68a863044c6b84d7fa8620b0c1598d7eacbb1d543ae837886331d3c18c435d8d2e0d7401b8246acb750a4a2f84dca6db0efc9b6565981e2595e0c281f4a2df087c587916eacab178458c8025011a1372b1dc0fb2c75594e02f88aeaca3077c104527382b249cc8405233831a084c07b82088927027c2f0862d09164fbc24984dd02ca2c640689232aab71e64aad564f828a056ab26c3691fad592e34e8784ac8b005c00d8104aabf052c0f44b0fac8a087c04f85e10c8a555c80c81cb0312557c06a8b0f02f1592630d861d15a5591610f809f2c8a592c0e5816d2c91592e10f964507ba592649a8681047608dc337823d059e1ca43c28ed6ac8f08dc11c83e1050159165eb821f013e473caaf9495031a0f8489c5643859e1f6c7fe87bf054146362e6918caabf087caaf55ef8ed657bab20c21b207136e62ad80c32bae36e4093563f8f763022b1ec7a31ba952ce2ed816b296558ee0c590d7041204f40ef9134ac730c248c856378d0e1ae45d25635816e0a826c5d15b20e13606006810489a3362c6c041a18ba616740d084d091ff176c47f4297889e58cc18e83fd07560dcc1ba826504c6456c3c08779052e1a0ab19c44f17793ebe37f829e9e4f3c9c792834d1f5d3c9e19e83451e4d58be6108c250c2d58b6a419625a1aa3f82299c89521a614ca3b8c3c50ee158562ea83cb0f513a460aa8e90966b491437e86cb209a2cd43a1560f8dee1bcc20156098a82151425881009b170ad416082bf1b6536066c582bd058636026c5cf1b0576362ab03ce9f1ca615cc74b530590964c12afcc799071957de37f829aabd3062c10a9018abaf18742ad864aab67052c0b8478b8ad215b43c54e938aba3a4aad7c07907c556b6247851b0a3a1d2c01e84de8a6714d4299859b24d5566e1948391004a0934142523181f648c410d85ff0c06150caccc5bb0411565e1eb9138ab071f8c890853698931cec21b830918912cde45c90d3118a21f442f83cb0f26060c219838d0fc607be172846a81db155459b88b903de03b2abcc1f503e616742cf85f50bee14dc89087e4aabb0fbc68e4e63858e53f263cce8906b2398a465c8cb03be31e2837c6f720dd))))) (q (q (q (ReplayFast.packedGroup 6 0x247cbb087632ebe17344ad847b0026008c00f80192e965d042ec90f521de186448d8647117a22cc41190551279246e2aa854d12355d06bb080130046007c00c937b0ed25d02bb0d75f2ec24bb42ec9573123e1764228847b00465d948649769aece5da42c5913f1a8211d2bb4c36f08e95d9e23d858f21de44fc1b08474aecb17642e6847b0026008c00f801904325d2c91297650b1548960aa893f244a25cabb2c6190c9222f44598fe9127955ce23d8013004605c4ab9858eaec35d7c4ad891f2ec20864bb1c95f1fc622f4ba588b31fd224fabb0d0c912be186cbb0893f12321e5c1e1855526e95d8687185ab08a24f74864847b08fa186c49f879707864dd42a684dd09b6254c09694beaebf26a44a35755925a26a4baa8946aebb22e486987932ead4bb631792ecaeb710dc91757558c865d543f757599172434cbabc73b086e1f8abaac94b08fe15ac644897312a61e4c7b6895aaea71e4c7b650559fd24154b325751863a0f3c908574f87c24b0a4cec63d08fe15ac315899cace35b8476554bb8a6652ea8bec0730da645f2a24d4512d7a22e26bfc5cb259e22546bf45958c3a13a4a2496710fba22e42ca8646a1cf10bc873438b81e21cec226838b2af15d360789360a53f159c252873b253d38e639d84491c715d2e00f8019253b04148ac4bd79172520a4d4c9a912ce2f5c94e861f2e831fa44b7529d92b64a7448c85552e7225ca94ec47b253a4e944a7529d894a15444b987930f76538c39d85e725395cfe1eb96b588a611d24d4c7ed17ad269e4d3876913513c2e7a782b51e15428e1e0846a97af5cfc4a5895b17ae5d0485185d90026008c00f801926f6186c4608972a147247c1e585cd08f611f44b9842d2146463a5ebcbd72d6a5d06ba08966ad6b2464b5a8972ae93092c142574784265d160c59138ae872244284573f92965cfcba0c40d0fce25bab9fc94f12b6252c4b385512c5a25ca792c0d91e495cf63168c34a58f152c27484a5258d5cee3959698ae731e4ca71c7bb0b9a538ab9bc21b20955cd657890331871405e117820e9e4f170c80b4d7f917254025f6cbed1afd3c7e7938f1f06a23c9a976c7c125d95cce3d89731886e48eab97c43327b55cb62ed858aa5db19040f192eca42717340aa9212ae57173490957298c4e30d2a66c79329995c262ed970893372f5c4cd57278c1a181c2df519f8b96467ab92c0d728e7025409f50598dd21a4c387905928e55c8e2148b7cae431c346d9528587924a12b8fc62f21dd5b5617482fb1c591fce39287f2ac431a242638488a35f40642f091aea9f71aaca7d55238402558a9a7c11f061935e6b6a8d789b030444653488b80163602298c4a5090613a4b10888b0a61450e0b69142a65b1eec91d90d50bd948960c187992a4545d6af885952409453e140934f051140ee53690c9088629ba7f2d2252e2229f453d8a7f20764cb45358fe513ee1fa4538914f17e629e28a7c56907921e4c318840914de1f0486481e31fda29b477684252e062d0c53b855114e53f9653f903b125e24c48ba8a790bb6511c59e87e91fca4e6c22c4fe5a88e176c86b81e31fca48cc8a75175a65a29ac53f863122ea5c763f48a70a2eb1dbc30d87930b9a0f1c21b96970f52055447690eb21a629cc7f087e3247649ac53787370f5e29dc0f19174a65b29fc81d87270c621fa4538932d1ffa29bc7f0891121da18c4b168fe314f21f6c87a861514e608242a8971b81f629da996c7e914e21e4c81d87630efe29e4b8d89f7265a5852b8dc61b0f260f7c4978931119644e42d38a7324d642ac53b4311887e0c4281dc19714da062c4fb817d0b5618c43f48a7108662cdc2f68fe30bd229e491d903b12190c463cc831123155c663cc84491da94896b88922514f629b453f8a750b9a065c86487930c3a29bc3dd844317c24e1453b855701f629cc87dc2090c2643ea912d7110f2e29ec53f8a750b9a18749128a6f08923b5453b80fb18fa16ec2a38737242f485c71e522594ea18742e687970f7610fc9c28557244a29cab8bc90f11324b3a725c18300f6174c1df8e4b03595c56273922ca4df1ddc9375713913a564ab88c7e714f93a462ea91771d221ea2b87c15522a14796309851a86234d8c18843bb83061e5c87891e5094d0c460c1831107755c363cd970b86560ebab84c16d0b1d4dfe3b78797077a4dfa866d6bd21995c1e2ef821712095c163f68a70a62b061498a95f8ae07060c2e7864d117222f442f882307120d1c9b650d98fda4364b818a710fce0022b81ca712e065804315970114f95c0e5299087234e29fc2128a6d0fce29f482583c12d5a29e2b41c3c72d055c062068a6eadff062c22c820aa1b3436453951c38f321f8a86cc5dd0fda29c43f3904b0cae27dc53e8a7f0796175453c80092386294c212843321b229b2b7ec79318915bee1e796909c6f1e6422490248be317c42d04e199c320b741738f669c3338dc16d8e18adf350549cc5305847208dc1415095a12a4c129e6c56f2799101e06b951483ab075420356f7815a58229aac63126a959363ac964ca633190422881e30c2e4c642015289807e4a22b7ac0ad1fa55bbe2b896eea587087c961517b813a08b229ac07b094a03bc2a9812922f614d2b2cc4472cb15bce01f8176ade3013424d56efadde29aa4cac62d1329070e0e181b30b7d) (q (ReplayFast.packedGroup 6 0x4b5e02a811500fd41d62808c68883b15a40249515096e31a40908080848f1e8c635407d869a15a4123883d100a107434c86930d2e1a346328c6d18e631ac2da84d9179a2eac019805728f201fc03e84b7034621a45fe441d883a2f3496b838118ba08f483a89eb2ec54b5e20e8bcd048e20ec43692d7079a0674a888bfd2e96068c5d589eb20eb2f8c1718c58883b091c41d886d047e030415f841d06fa4b5c2b483cd033a19461668a12883b3034bb183b7047e10742b7856d2ece317419a837b007e15a4baa441d847e091cbb1883b057e5d9c62e88730ada15bc328837d06720f9496b841c8ca308fc1239763107621b415f976718ba030443985692ed241d432892d788d23162328c3b7047e0f34328819d0f924b5c50950758ada15bc535833705aa0f94351907508415da62b4856f007e0da40bc576784b60edc307860d0ad215bc2d785b1061e0e041d884052ece2ff401f817303723032bb3c56f02aa4e545405765a1062f8abb1c25b076e08fc14057618f9629f2a3cc11b18b10ade3d18c72848f091c2b486990d26319463685b5179a51e415b8c58848f091c013802d006e2eac5fe975faeb230324f5c03d0ad615bc05689eaaeb315a42b79755837205caba5c3b70b5e16c411e82391fce520462e8c45070225faa88c5690ade4f022afc5a32a210ffe24383ff0abd3d4e31685209b6736cc16182b31b2536ce6d982b11ea55b1e1e3846aad37095c1ba56798032007c08051f582aa47d2b3ad4f51fc5599686e87f8acbf178405190c4ac97120c54349e9898a27a2b14c63f0b5a14ec30b5627816e0402856c46b215a1f826e0cdc31b8a13fc6e05617802e006c0804f1facf23c7a734c69d0f1131e663c834f069a0d4473447f78fee23625f5c3f717d52c6e3cd8b1aa91b05340b942afa91a36b2152c2a5055d27be07589eea1ab435492c51898ed2575245ac6870d66215c45a86d68b3310e42cc442b885646229b3c63126cd463e2e6918ea76b188c9da4eeb80763baaad8c5d52cc9548e05b95228d2b1a54b6355958bae597a900c691240151ae15b946a9e4f18747934c9f8696327aac3c0732d3555ae096956a918f0d5c463558189e659d2244c695091155fe3aa964aa53b1f0c94e522583324892004c7c9001132563058c94aab702f4ad8554d86120c1c53854f1830653c28a5c3c922951cf61e8873ca9ab4e6cac354998ada53528b0c62f22c14d9e5ee93669713171c5c45497877a55fa9f4c00b2a9948d63c99234977b0f445de53b58b8e4ed293fc04f24fd11de3168476a54f175495353d3830a556a615c56b18554b0e3219496a5830364b1350098142402294ec79b2c2d48960479628a437189caca51ef8c5e56028ccc7dd22434484a315027850607141424f45807a4baa781c7c325813bde346803727d20902775c69927a60912756c0490b6a145c9f393089d231a4c7ea4e5d8c5a3baa727c6410c2e16c410549818476003400f80b71301384685b8e109acf3bec2828ef09acb359c6b583431ac902662f080990399384610681e1053130d661a8f4505d6384261ac2e505c6393a5eacd911b6a0be46a84ba7974e3ab416f8ea0974f0b9416c8ebc96172c343b48b0a9747055487549a98b96446a4d3c179004a063481349a184960f7c140499d87ae063c2ed92c293370f7433d867f003e19b422791b3063a30d41fe878312b70c745db829c927b113490d491b84964ada2fdc5fb12de24f44b3891b130e22e4869958912e524f63f6894b12b617ecbaf891b002619fc011801f0cda00644b78967133624c44b987932b56105c4868939133a0edc1e583c1123e24f4b94831d04961e0c1ba499d92de22cc41188e712be5ca4748891e933710644b7495b8bf6173448d896f129657c445c90d32b5625ca2fdc5fb0fd2252a2fdc7e72ebe1f0448d895b08fe15ac4b385cd0bf62e9c4b987930872582c4ce81d70bd617dc30b91ef270a247c48c8631133526764ad891b12e61e4c4ce45fb92ce25cc2fd87291272105449845fb88720c4c3c985cd0f8217ec4d086192eb219224d0c79308fe15ac30b81d7133917ee3c987c10bf61f6c3b187a9078e24e24ced74d113a5d5a48dc9a9128e246c4ad892d1342269c0f1899d12b611ec009867b0cfe008c33a866d0e86412c3c1817312e61cec77b8f031cba15cc4af4a3595e20dbc61c49a78436269c48f89730f260f2c6248918934f08744a549a1925a19040c5975f1236177c8d394989237259c49689a912365d52494c3b72331246e48d8c9d128d246e4d4891b128d249e3cb81831155246e48d895b124e24a44a78ba30fd2269a494c92713420864bb1891e924f268410c801f00324a7497689a1043211440f1891b12b611ec00f8019020a49442d5957317aa5d2c877858b0ec648944938a3524da24a2ba5c47b004644fcba58d4106c2163aba5c019002602948a74bd5ae82180489f8bd506ce163aba0d0ef06e2162a82ac36506ce16424d1c1710b21268622890c91342268c57b847493471144a6d49a1a1c616ac864845108f6008c97697692ae5246e4ad975f08a25d843b1891b0432438c2d589a12ece41524d0c45104324f7487185ab2e821b4c2e6847b08fa137423a812d076e1fa4a5f89a70f261eac47b90ed2a0226843b489a2ae8311ec23e84daa0ab4bb42ec95729237) (ReplayFast.packedGroup 6 0x1a54557840d1579031e62c8bcd057600a419d80371866183c30685b10b4606740bb8bfd006206041af836d07a631742028c73028a593c3a788171032426c406831b10aa0f9c5f18c61018e420c0e64181979a316415d8029006e026c6194177979a00dc619802918b20aec1b5809b98be11a41258a70805300dc61985690ade25942b7856d0c1a183c0148405066a100c1c7844f18b2317c2348bfd069e2a12014c56f006e30cc2b489650ada15bc19b8c5d005231841f38bfd068e2a0a014c56d0ade0cdc04d837d030208c462f8397188a2f3462c8037186609ec13c8c6b1756046c01481768463317401b8c330b5e16c41db833d076208c41378baa8303317401b8c330b5e16c41208bab0302317c1d8833d04e231642348498830300dc61987ff18da0df413d839718d63114343947900ae1ae442491d6813715b42b7833718ba00dc619856901360cf41a4818118bd026e2b6856f066e317404d8bcd04822eac01b8c330ffe18342b485fd0ac6317c13d8c6b083a51e45a38499081a2d4ca1b87da8ac731642348241006e30cc24c8271188a0e0459d856188e2303224ccbab18b200dc61987ff18da0af46359479083a2d2c58e87e9049e1e2c5a987cb18e510762d685a309c5090662c8037186608dc065c9eb17c609bc1718c44813715b42b7833718ba00dc619809b175609bc13c8c4518be0e0419e8a80813715b42b7833718ba026c62280cb006e30cc136823180e600dc61985b10b46317c1188bfd03a2068c4fc42318ad215bc4b240cb806e30cc19e826d18bd026e0148c5902360aec2b6856f066e317404d83810196317a0c0d43718e5032e2b4864518b2032c606409b806e30cc0bb8c6b013609ec62f417780ae00dc619856923ae211c402807f096e131c8338c648137316401b8c330ad215bc2d885a308d20cf458b89d716760934ba781771432068c5fe407d84fa091a01bc03709322ff201bc07d18be060401b8be318b20b8c1398c44806f00dc20e8c6b0302026c03e8c5f047e158460681c5048220fc43a82cd007a27ac9458239096e08c46224561825a0b32264c04316d908c634682308933060401f975e883b060403e827f18bd060662c8bab005a01f462f8241107e21d4634818118de0b94622827518d61a342644181975631a4090802d048220dc427883f10ea20f444f880501360a8c03e8c5f1742159420e8c6b0d1a132c2b086d7061a4b5c03f80810b9e1ae435b86b517c6060462288ab126623b440f88b907225854a0895f11fc61fec62e441d975631a4090802d048220f440285690d7e107432882390022311402b807f096e1314a8a8c64883b2eac6348121005a090441b884f107a2014442849901360a8c11f85690b5a168c63682d124023194186869f00921074231849f28f6067406c822f181912665d58c59005a090441f8875107a227c40286431742182c2b285690bfa31a42b08c6b0ac612dc2628c650d3e545424c80490e961482147c28f1889158e03e8c5f024200b4120883d100a01fc02b827518891586090802d0d1a132c96b86d70ac201fc04085630d661adc35a85d509d206042d088970a6d13263598ba48483026c1518fd504821a5c346833b18e6132463546658d7e194232fc1bf2de513262b685691cd1090eb80971084631ae436b40c7838a303204dcc59056a18342fe823118de026c63980c70e8e1f6a063ca7d0f961d1c636409b856a15a403e8c5f018e31ac3228a7108ce3184118868d10da090c41f88750ffa20ec40c883521362e84307860d0ada16b42d18763099229f43c18787081a1aa41b7836318ca026c5fe8c5d080a00ec3b38b2c89931d8c3e487d52e2231b438787150cbe1bac63486d70992155c8958b388463031c635868d056a15a403e8c5f0c8a29c42338c6110da090c41f87fd1076206441a909b04622e84b1886650dde1d8c1b7836317fa317401b88570ecf051453e840d2c9e057c46484bd23551bbe2b48c730dde29f43b48a788ddf18342fe87db096e15a439395c518d2130c63246658ba21acc30685690bfa2c844bc907518e61da43b387a114fa5c4433287db0e4e2c8c3778b25163e155c60450758ad21e1c42bc7c90faa215c636486d80fa317c2b7833b068a0d6462e8c73071e5182063c0c7188a1d24147c2e518dd032e1719764818f01f413a8c5e80fb08fc03e8c4504720d3462c8469056a031c36280cb107621b41478be305d60b9c6378c610ca20b3c2448c0c8ca315b42b5869b261512262388a70851f31642348569051e0df413b83cd175606740d18bfd2a221942065cc59056a0d34120824301961a4c63640c798b20ad4234834d00fa311411c83b7047e31ac3468243106e213c06382cf14e20a242448be313d62f349a78c6889130b9c606847118c1031e06580c71819032e2b4803b006631942da8bcc818f01f4622974b1756018c62c834d056a31ac3468243107a203c11c856b0ad215bc065804316da16d40128c6909f62f34053811f018d032e03e8c452e962eac0318c59069a0ad4635868d048620f44078469047208fc2b585690ade31942448bcd059a284c04b802520ea029c0654489807a5d645fe8489098631a2244cc59069a0ad43468243107a221403e8c45047215b42b59631091231bc63986cb26195d2e1db823f00e60a22a3cc4cb18d1))) (q (ReplayFast.packedGroup 6 0x110c58a4da5a73a0aec1538da49b671aac138827b046e478c9d6904920a22c6c1d84c5b9b66316c73b4db3aa66316e1a7833d1ce92f4e308945d232d2f3e5e78bd30562316a5e7c2a705762f3a6d0cdb3054e0af415d8da09cdf006c00780e49cdb00f40724e698ad25a8a6b3c6810f360094196876099f300440108178996b005c0058178960353dc5804c739c8259fc2fd8b3c851b0a342218f4a98cb176c6324c6fadc23aea636c0fb0a8931ae05d820898d313b4a2e4c658c5e472cb7c971e86870aa473a8e7d068639da630cc611cde3d8c1a58f5898c3318473983411eb531861aa83431cd9317eb7c90ee98bb2e644fc4c5982a207a2622c00f02a233e2619c01b001e0372507c00d141d30360dc803f02e13026355931097fb16c42d783ae97c701e41444bcd82420454a474bab9e023bd42618efa974b199c9234ba1943224325b9c01b1e312db63cc87b116bf061492a4b5d81fa3fe25acc3fd277a100a2f2c6310bc90cfe74c8edd067e3b4a5a9c62f1ff92d2e19d80788123087c04881ca8ee706343b94b478f2e527a59dc0ef24192ce6224922e964f17848624b21889e0f5c10f8474963f1cac79280d925820b4c83389d51ea504de309860301ae03ec28e8043026d2c7607d813a962f22f445988bb202a172c89b84c70f492be62199386949b07440e5818b045928f6184842f22d1286641194f102aa56c24f5c175291a0dd24e9c29d26360a6c0f38616884f109c4e9843b088e2bfa4e9cb5d15f125e67ed882492cb0f7cb4e4917a2b64fba44fcc39217e41c2267c5d3111a208c94984ce912f02dc0824885910a04640908cb4910b334c08b8dee90db3b1c66e811b1aed21ae318852090b30c9c3b048578c5a3bb242ac62d238d213e1cc85be9093359c6bb48478c2218049948656906f1e0487b48178b82429c525480d8c221804a2c480b98f22d2478f480980164a1a402c72b01b214823fdc26507651e86006924a8f17534caa54767831e42541da474fa4664712398c84b07691ad635a8f1e8ddf12ac0e446eb8b9a1dac9a492e88d7f59944c346b583763a120acc15915791a5e1e481590ede3a2234ac0ef15bd1a3e34f869d21dd199610f818f2b2d19462088a588acb056450445638d9212d22b0c5d7214d12662ed90a68913062c10b820a883f01a49fd43858d4e2d6218dc6a70d4631e218cc24f059a0b3c39880de856f00ac3fd428f8ade5a32124c4ed24f2471a123c351069e23ca120c3d303a1031e2b68569018d08d61bd87d5171508c608f91f283030e3c19c41778ada15a43c140cb87ca4102063c7d50f0502a611d856d0ad61bdc3538682813715a42d685a316da571402184e280fb0e848f540558d2e092201bc2010262089a014c037186600a41258037186600a402a836b18be0dc46398247006e30cc03e8c59046e09c4332828e80fb00dc619802900aa0dc46398c590c1a17f463687db057a5d8202ac0550052316401b8c330c1e18342b48bfd00fa026c2348419081a317c1af836d080a31cc3e58c6d059616d4598857318c9026e03e80a917fa01540148c59006e30cc307860d0ad2092c53882bd082631b42da8c6501360d7c1b6840518e615cc5b9409b80fa02a401b8c330052092c538841317fa183c30685b10b46317c04d8c6b04fa2eac0e881a302ee031c51b409b80aa31640548037186608dc065809a818f10141b38c7281371b4c62f8bfd0b62168c5d581d1083a068ca3c8a3c80fb02a40148c59006e30cc03e8c6d057a026c62c807d18da0af401b8c33005218342fe836d0fb652d203ecbfd00aa00a401b8c330ad216d4632807d06be0db462e869518e501f601b8c33015200a462c85af0b62317c234807d06ce3174063826f188a0ec41c087d516cd031e5fe807d0152316462f84690b62168c5d581d103461f54521407d98b2317c23480550ad216d463280a917fa16c42d18c7300fa15cc520823503a102a65fe8037186600a42b485b10b46118c0548c5f018e0d9c639818100fa08c46328573046a07443f48a4c846b090402a4231806e30cc014836718e6015419d8c590ada15a42b792bb0b6a13ec63682bd0d1e1c5446c88db10d621cc20f83e506720df41e6407d98be31cc01b8c33034601f45d5418198e602a462f81778f9631b43d1874b18d5031e05480290ada15a406387c92421031e054802906ee18343078405006e30cc1258561018e1834307840518ba317c62c85af0b6231841d7837f07ce1f5459382bd18d9031e62e8c5f0b5e16c463083af06fe0f9c5af40a98ad2191202ac0a900aa31645e682bb005200dc619856904961914137827d18be31ac0638367056d031e6228c5f0b5e16c462e83b1070229b2054c05508c631645e682bb005200dc619860f0c1a15a42d885a31756046c125864504a202a41b28c5d080a031cba781d313a612241f38c60818f15a42b7817281532eac62c8c5f179a0aec0148037186616c42d18bfd03a2068cad04055805200dc61982510ad215bc063817318b22f3415d8029006e30cc04d8037186609e42b4803718662ff43078bcd00520d7c62e860d080a0db4639817718ca4aec27d874f028a08d40188c5905760cec5d5811b019a202c404885906360c641f3837d18c201548418c0c80ab31645e68bab02362f8c02a80a9070a04e448b41778ae6) (q (ReplayFast.packedGroup 6 0x36ca705181a16256328a6c42f06261734ac644078e4e18c40e084070a3528be364874292f70d3c1ad930e91ab419c96048af95a628bc5578a07115e2af457383cb0b9e10dc189922f261e235457248af940e173c3f48ae5229a57c445e88b315ce432410c915903c6113c4ae895f0f264a9c546831d23660f3c9a0910f21c210044bd826304ca40a4b498c27115e1aa47fd514d95ce39ce7398a62990b03ac4e14a2f945e3212853c0d12301321654f8a07190a2b92685c5bb24a132162e7932315cd2ff60c187970786530a593c2192e4a2cf2527c21929b528be56987e917fa28ba520c433077e173c5934a39885e0e22517ca2f1472290431886430e4e3ff45258a4f0ec60f042198e7497fb2af45578a9f15ce1c9c318879908663ff43b183132c292cce2e790cf077e26340c1890d1222208c87681ad02421932598c9c30aba538a596d341089e43841488fd312f7113c18e8bfd12f6428488781e3032e100442590292d261a8ca964b27931a11ac2f491e6964b027c5934b2387825732508c73b2331263686783bf233926265f484d092ef41a4ba04923a82a4a6a490c44d01e2483240dc5df042e062c0e643858c523bb2010c021002206ec0b84331928625ac20689488637190419a8331289e1d7cb54420d81f639dca1c820d043224845088923103625dc4be874701f604e473b8eef27e6151465184f301aa0c6c39a87d518f2342c742431b8cd60e1418d86a3072e0cd474249778cde08ec33e934f12ee04cc16687470faa3bbc39a49778022506c09c87451dde55dc39480e4903703ec73b892112460834918881b076e2c8c4c489770266506c369874527e610948c7898c92ef08ec9d082cd12ed2c8e07d8e771242248c40d9439041a08641f180fb1cee25f44908923103625fc1cb874727e525fe3a58284924708dc3ff897d0271206e49080fb1cee206c0cb892305060a043a2897d0a8e16e4a40492381f6248473b823912fa522409c481b81f612e449094391cee206c11c897d05121d142a384b104d5206e14182810da601cc4be897f1036248a508c171181a011409c44b98e8212e2490cb2d041a0864a1c80fb1cee28440998c0d12fa09f413f84d105ae08f4642892114e20f1473f4a119422285e11b823b1e0e0b3c4974a1181f604e459686e11cee284413893872621284607d813914220a8c783931b1a861512508cb2d01f639dc09c86d3041a0864a1c9231142203543a48ca2942329c45088a7b164a285c1e38b22964b29fc1e28b23886e463a508cb23164a284421b8b2f8796463a596c20d043203ec73b874d0e821cfc5968b2f289a3214a0d813905122cc406a829d1e0e29aa597cb2d041a086407d8e77165e2ccc642c13312fa134416b8976966703ec73b820d04321d34597873f0e8248c4a0d813905120a14598800b009209ac3578391073e1a0c3f787bd0ec12cc61068219287203ec73b957d07c52cbe07d9231046e25f409c930b0fdd2cb63a6873f0e82083410c943901f639dc5968b31165e08dc642897d03c604e44ca804702e2009490c8c14965f03ec73b9439041a1d343a0873f165a2cc410c8b2f02662d149e74b31843203ec918944d165e04cca0d914d0fdd2cbe09c84d105ae24bc4be4b2d81f639dc8538b2d12fa19bc3408788965b03ec73b820d04321d343a090a7289a1d8c39f94392462506c09c828907c64564abe8d1d17ca035c0248f0714e24e942048b33165e2cb47938b30a89b03ec11b8c850d5625f48ac81e3205204e4a3095671811429e07d8e77041a0864a1c8175269e25f409c93cf2616429a9e7ce8518f20a141c883e2a69f08f411b8e84a61732140238ffd004a48662ff9266a14f083410c934e990b03ec11b897d0272011c9fc957d08b13136542898bac062a420acc15913fd1d962ab9450841b03ec3b2820c902f155c500420da87203ec73b9231243232142dd81970a8617fc3088613041a313421284590fd205c433786810f0a08dc11e88171d0a26244bf898d27b6262a642c0fb1cee486498594392462082430981710a86169c1048603041e1a0411b8239279e37f43f490a70c8a32129e7c23b046e51349e7543981f6084c0c58209041e184c2a185a72e9e184c2a185a7273637f29e7d3cf27261fba9e7c7471e0e24ba9dece7712fa04f29ced6490c914e1e07d813901aa52549fb957aa69f48c43f753298a063702986d26709da49e2985c0fb0a8a151c3099598a43303ec01293f72432499a96bc60308093c763cb918c9b1b363415a94389b1b3c7415d8d8ca0eb176c0df96609e173c2c1569074a58b1d543cf5293843e0f84962528787b61ffa93cc00b002a0392925c0570d724f3a923c2ad19f9478e2d385a90da1475e6b18cab034636a28e2c7c1080939de23f8e76a2d33d441588db0a10736b41588f4ca0eb3c2c1538f169e373c6c7b1c2ad056a3aba78dce8f054e3a32787c47d08fe15042fd4f079ec63c1c15382bd1e1d3c1e78d82b31e0d3d8e15a82c1293937167b18da9057a37127b1c2c305763e1a7adc32515ed1976191865c9eb311f423f8f010bf53d4e558840f14f53c6637e87429e131f04afb4e6d816239b2780c5411d77491498d85429d133a247a482b51e113a2615682a71e2139de23e85430bf539d6189930e9ce759ac5034bff803a2ffa580cb0129ee) (ReplayFast.packedGroup 6 0x23b42538059293e5854260868908f107560f186270bae18f42b4831d032e1154a9a81d515fb1f0c57e4b618b721e6c9324731886e2d820eac1d50f3a1cc2accc1e709e22402acbc89902b909060c78240ab2722cc60f49d787820f1c4eb557d87965bf2abdc7812bf9559e39d97172ead552e19191ec9cbb05bc72e553da14e04e280dc165203554ce1c284b1130553de18e910c973b1cec5ce54e38e4e48b691696988e071cfc14987028d7b18fc3ce86bca977155439d94ba8c971cec325522d89e24fbc24581652ca90576274922c806300c40ae42fd84b60bf2a70c19904c60ec20ead02903aa1a0aa6ac221209550e6a1c9544a45b152c91653c782d639729dfc3fd277e100a4c6c4331319489e81492268c97153432593c697532ea4106464b917e192aa61c04f09bd327e64f86568a6317142a58530a8f348cca3c48d59e4a474446a54b5811654f2a4ec6292569256e1e8895aa9130f4c22c4edf9dbe02745a79509244604f2a3cc2210316435c91885fb28f152061ef809d256551ee1e895a8a8f344d401281691035518eb28820ca5f7179497d93549897180c30a8c4aa8b35604a2e95bca2e345c41ba426985260a4434180250f3a09a2a28c77d2d35513e2f095cea2f745ecae1544d82d209541b94b61885e10a45b0543985d65af2a0bc0fb2d414f3e2998810a65f156499742498c5209229d4c24b176e45c68b88372a73b08e411b828090b70664828898310b54e6e1328282a70f177c1108edf87be3b7a9b6c6670dc254628b7cdab1b6a0bdc6c8496582d22592725c629238d31ae68e949118d5327e3018208947b49bcade87171ff9217698380ff0049097e18485d5079610bc0c187971c9611ac51e903d10ee21e442f88b310460e34a4f936d04be1a2442e8c9ea20b01ec2a9812898a71cec2a78c5290bb505c42e4c53a75249625cec0ef28c501c6109939b0b4e56fc1ec809d031e435c5a78163167a234401283a101ee01c25b6d5b905112cb60f5822700110b465ce8b2d16da298c64e8aaf042a0b4456986250f6a441454f87970fda2b8c2e68411151a0f745738c53270a156c2ab89c32e8a2b22882cb2d16da446c5314b6d8fd22db2381c4f30e052db688289c315ca45bc54f8b6d15cd45be8b78b2d07ae113c23a8ae715ca11349ce516f955e2b9457384450fda4e1a882cb2d0fda2b8c57282d115a645bc8828ac9155e155ca2988b921a64f3c54f911315cd4f3e5908b2ca20b2b949e78a9f220a2b9a9e7cae50f6a2cb41688ad30c4a19945738ac9088a1e4c2e887ed29962b8a9cecb2d04464e1e9178ae2a617113c18e975122831e6c1d747078e0e0b3a89cc18d03a54486afd813c812305a4048511b842a5cfa812c7930aae538a805d4f52bad3b7e12594d4965b1fb45964e7380165a92598c79308864092596c7e915ca281c57185cf166239cc5738b2d26462a7a596c5cf05a22cb45468edf273939ce5738e7315c53b7e45e88b315ca4a9c3c98ae6973748bc1749258965b432410c845126820c741e79535221a2edc125879b0f060dcc3368b2c96f71844309840096632cc45cd87e916f53b561db930e973b1fa45724b9b97362cc43f482d115a61874a668b9c990b08643d64b9b96621fa45cd4b31955e2b8c5258b31153e1e5c629911b15cd2cc650382d115a6189476f8ae714c61e4c59889c30ab6538a598c2d115a659fc56d84431da91f963f28b278e7603bc890495fab262274ac442d18fda0b423d6c45322810b4627d8ae315a61eb44af8abd15ce2c9c7f0891121da0b444e194c52c5a2b242aa85e10146402c56d42d19662298c4af8abd05a22c9a598cae70f262394642895f157a2b9c7f081dd1ee62b94488883103ba5d342058adb1db229e2593c95f157a2b9c2168a070b9e103457286310e4e0f2c18987932946102c3d48a790ec61f6c308886b01b20c244e142d187ca0b442058a7892bf2b9c89c938714c64c2c4af895d0fd22b948078ac90c3e1e4c5938b30a70f2b9c3f48bdb15c944e698587e915ca1ed430f83e5153e4e1c53185cd0f2e104454683dd042a062c5738c53270a44e44e185550aba2b6c56493070bc257a4b3381cf007e058c9bd5139842a25744af97472c7644e29c3ca9f0fd24ac4572510583ba4412985cae70fd22b945038793088659ba593c45312ba257cb3f8b2722732b6c9358ac885a303641099139027e06fc3958f25042643ac16851398e56062c79280d9042644e2906c6010c22147289cd13905a30b4409f813b09b252443a642d1a0ce0b428f3c11b1d8122be01e80a48f5b2b4c4578aaf23ce2af490687ad13860c249858a6315ce10dc1c1922f08d62b941e3909315194c2e4e1864303d608b457395c9117253149ab8ac88f5b48343d68a632537084c86447ad8f5a2b9a93fd5df15191eb68f38abd086a48344ae895f0b9a1e4c917831315ca18c439383d9013a1eb41e38a8d062e3ff43b187a50da60a24143837104a249fc131802501a2147a3d6c7ad261d48368f38abd153e48345735219897e298a906c42f2d661e64217895d12be270c2e683c1097e298c0f1818b0426435cb50923301d203ec56d97570e763aac9c6890d15921b4c45985e1013e137c271848f094616b40129583062e139c5468c892c322b928f3cc9d0fd2298c572966d15cd46ce38c9662a33b)))) (q (q (ReplayFast.packedGroup 6 0x5fb673d8f9b0ae63ea242ec23b268a242204cc18b23da026442e57eb8bb2028480486e520465d225bfc55d0ab62dfa51dc1eb147559fe3b187692cfe0b42bf4ce931551083e07d90ab0b76083abf3c8a123114a163b79284a73f199c9cf57e58ede2af2bf1c7b10f762acab30c1b92cc15f869fa8adeafbf282c12f8aa2a4e70f2493947e58f261f92924d28d24915f760329002af63188cbd857dbafae0292becd1c70e8e1e32bebc06100ca40da645c0eb1bdd071e64581c6afab18f4578959509aa210a34bca93141a05d434b57d3927a2aeabe8d0a70a3d5f3e2ef92b2af9b29541de8a56af972a4c1e48a0c9bb72a441de8aa29a8f376c6a3811b1f452cc63dd8b3096ef2e5c5218b7706222d9a8f3ccd723ce35cabe4ca910d2e282abe3c44508962a528e0c79723815f1620b89b4af4f118cbd357c3936a42044e157c18ce219cc3e34385870a2b5a427c39b109d5efe2488b60af7b13c4069949caf77047c68654ff889653fabdccc412f6f1d1c78751118ab24442bdacf8d1b56047468757b39dfe3b3c0908ce2af63189456957afaf562bb2bd6d35115195eae20b8a92994b046408f8ca4af5304746a857a794162cb44fa57a58ec61da4b6089c2af47156456757a18a8e15142d385ff0cad5e76b88800914a50e7e333979c873b0e741cf579f8d4e0b2c39a579d8ce21cd284fc167213d2e462a7855b1721594e0969652af3730cc0f4565183225942bccc6f72f3223829a6c01526990a6e227829aaf331f044e9579787ca0cdabcac75529a55b761628be8972b110c5ca471580165b72389c2a30539196e389865b0e295e4e09993c888ef011c619817108ed5e4605882c5268d5e3e30b8beb01763472830c06120c15e3615180dca3cb180c8f248e98c0223a296ac60325a94246b5b9090866750d4199547189da51c2bc5d51b174a1d0abc4c6291ff55e1e0518228af0b283403d8ace838f071c0da85be90ab41a442a9066af0718b4347574bae962b02bc0c7c72a42553c3af837726215dfe151829a8ee305fc3b856b78c825adabbed20904215dee3638742aef302dc103810aaeef1d6cb9356eba9221bf44ea96eaae7f0a0c3659518819b5cfc14440c9a0a20ec2001c0c900060332775c4c31dd51c463498710aeeb12dc24e5773821a0402000c001090d5dc61628d42aedf29d42a68a76ac4301a444b488789fe2b121aec35d110e58821cfc39f0b7d214641f887510a13bae27f8eeaa0bb00d408f850120ba0332bb6c6a525411ece05093a50dca1ecabb1d763140d038615180e0aed703bc55d57698e622a9c21d8a96ae9b5d34bb3c429086e2ad2584c6ff2c69278658480eb01e22782584c9cd01de2c22bb2d6ad15ad5d8e50696ad14155d8607580f113815d7e52f8a5d0906298a9a1c42d0f760f2c9a1575995b2120c5675755a9de2822ba8c6f713aa039c150574f908a185aba6caa708862b0aba5c769157942964ea90a4ae8b1bfc3e34b0780ba2c32582cb05160d46b62ef818b235956ce1518ffd0fb63ebc783552982e256cca9456df807a5b7ab9fc03d25515c96022803f027d5c8e22996aaae2f086486456cf8cd65b3ab89c5db05a15be62ed91cb2df25b9aac1c44d01e2560ab81c14d126d48b69e3922ca25f08540c5912eadfb543ca0256f38fd229f2b78c0b91cd11fc62ed87f0ad674f2414454f99306009481494f88fe31fc487b56a981b204ea9b9c44b26e51ce62b48738a3a7438c9e885ab23a6500aaf4d0292bd15a962288474ad471144b55569f8292500a886c79b06564432b4ed6bf12192d865b094eca7eb1cec2a780ef27e9560e39d95828933176c0c7849921ee1e6c3ac83ae8ff71e743fd4a398f2e060c51c438d8efe0e32b4dc24f26d95a4e3cb83c10f5554f627692672a79516618e93a8a2f7093c16b514587b2176c8bd9144a4ef18c439384ed26aa471c7fe945924ed58ee3bb963aac3f0baca505369aa12587c9b452d38c621c9c9aa8ed1238e4b4c3ed4fdf84b60a0a3dcc4831fbd0e1e35987b9070d5a362fd80fb1ced58760b1831f23d9511ea23961c935b038c31689acad0b4c2416b567f8c5a23fab32c24b204d4aae0dd92aaacc706e414455fb801a57ea7aed0f920d12d4e393874c870f0b943db838684bb1e8c7ae418784ba061a1c6c72916a5061e0c3838cacab028c806564fae2648eab1dc325176d58ce91596f1103558c63cb83c120794a8e3b1815525454da69b4813cac072434bab55fda57e1372afdc4f12595565eacb882eabd34d9420155e1a51256522cac54d0b294c562259314abbf0f44b4949d987a258ca4ebc9d713b1526633f949899473c3c65155cf81a2418aa40c2132901262eaf0898a81230f740484f45825a3d12063c6a3018d05de34e8176aa1f0d9ca8755238262548a900c02f240151ae346946a957b0b4455e53c78bb64f1a64ac6051929566ea0d959a877717541dd41a18ba20682ae6c3c52e0556fe2b8969ea62f0f7c98b429787a20a5aa6fc3db29bd56e621b96b2969b16dc5a649278baa249a9acc4372e45224e2a588929b034d64b4281151b0156a631385d705ae0b3c932c0b12c1922263ce8b6090c72c6427147f18eb2126239ccfdb2c1917beb5f847990f2243402cd0cf0bde1e4c21987e3079611ac0c186390baa5d5c39c82e52bf2218c42f87f11112) (q (ReplayFast.packedGroup 6 0x1e1c80d94ff0512025c04581b92cee180424c54ff8dc255fcb8591a8a67b3c0c63c81b93051494e4d8966d1391459e0ca987f22272a845328aeb151e444c22594ff24a60ef448685d110c22b2c8b386e526795f36be6982ab0ff61fc52b966d154961fe30f86eb0b9a2a4c8938a54b0fb26c44db91dd13912f163728bc4b0f70dec0a68374b0f326dc4d598718baa261c99dc797117a4cec50a58698d7e2ad42269868af875f0c4d554f9aa6a093c12694f8b02f0b44311824b032a0b44c0b87692a321b4cc38891a974311245d0923ab0df271cc3789c8b0ef2f6c10a89aab0eb299c3288a54b0e71144a9a90292bd20c949ef587182aa2e22b9dd4c52bae3f8c5668ad72e760b42c37c9c51356451c4da586d82aa2e0ac35d4cd13f9238e30f88fb15525724471585f96860b42958caed154a4ac455a5569b0be2a0a5edc9b91362271c4e28bdb13912c562249569162961a655a8ab1245e2acaa9bca67138e54dc576586782fa49526a2cd45279156163c987692b0a481ac32c60d232e1b24b5b53758c3a4dd2c31c61d26596006334824f3001617630e9738832b0654c2dc3d507b601e41f087e9076e616c2ea985d08220c42c2eca9530ba2acac30c947082225ba9a7d577269d617e54988fb14a9617655a984126ed616e1ed83e1141627e4c2cc41113f9615e5328aa118622baac2acab515622a548ee8a58b0a700740088237047654ec06f872b059d6146222843f14ad4d7621f935d0b2e4ddac27c44313916136c2084431549612e4fe8ab5228e2a0a188caed15462a441888a0ab0932a044fc8a930b9e4472c23cab3152a1bac541584588225334549584395462a542088a80a4d32a8c54a92691549610621d8449156960fe550843b156160f65748ab108222a3abb0c36b182938e64d889b713922704bb08e38b0772a44b568a92b01b079c00d980c8af317242bc552b8eba54aac1cc44d2ad160de22496ac939711344e550b1a1621e9ac1acb3913f560ce3c992a6875b1e4c3d883acb0632bb45338a0b27062a8a1d6c769075a239a884c18508964424889582f954a1bac549582d8b9a53fa9a4caed2692299ac15c5cd26ed4f465528a93159e2b643cb85572bdd4dce9918a56a28f1e4c8a35349acd6282a880c5cd0c92261c2f585e915464dcc57641958fda1914c1581e308a2065431787c1220106561f0807907aa0edc0ca8aeb1542282457491d38baa474a0cac3e100f20f549dc8195154627ec8a3d349254d06561ea83db00f20f84c15864508e6451c9dc84512a6a078c87193d127ba16ac0ca8b59016e55ccc168897132a1bac8a5cad70c3a060c8a5582d92fa525409f582b8fd20f8403c83d5076e3fac4fa8a5714ca299c53485cf23a711249bb4feba4a617348e9817f30562a8c7f58aa4b0574e0c3758aeca4a72bac5508a0924a62ba28e9ca0d13f653fc50551478dd6282a880c40108e60f841ed91d30c89216e0c195b12202451a1d7d535049e0934a87979525de216c1d7582985121b848d4539b8e964e6c3f951a9aa6a1d243a586db1e1e1a0caf49029052646a2c13c3351e3d3f9ea9a82d305ae0a44149824d0d0641443fd499b87ba05b47f3899b052d59dea9a9676904f173c0bf88270f213d761b28f5d0b1d60962279535052e39dc787812f0e8e54b2c11c51b184e147299ec0a3267960868ad837a8e3b18c438e562b97121b4c890813d2c560a1abffc2292df52db6128809716da5ffac0fc3cf063a45c422790e128b23d644ec581d808200fc1bd553da59a54f25e2c0a31789603e3f98703301d286e2ed88c312ca286abffc1692ffd461e42b84b1230d606e22a9534b03329243d9474f8316084c3a757fd82aa4d42a29c55728a552ee07794ba8e0f1c1c16b56ff84265bfa87dc0fb21f530f661e922ea1e75ff43c19434974f2e9c87949a78016005c4d358178ce62e94a1a5815842a1eb2c09c04701bd6046239828897fb2ff412d91c0b01f093c34156b3aa6a57a43f989950dc2093cb5982d6b01b0a445ac48578ad2215aa31d40507f92ea6ad784748323518c2dd81911751518e07d90d728c5602e2d68eecb013092c1bc5807a83a453ac02c131045d5a168349684a4c31154930514186424502c01c66904ae60063928be4afff09441bd57fd8ce619e4a8c874b17c95f663b1815506f5285645e88b30786285487856618bb65982bcdc6292fb157ae1e495eaabb702bcbcd4ee189e23b82a71cbdd29c52cce2198b32a7ef39dc9fb53f99cee4fe28e0c3c323812876aed8a1caef30a8caa6471180ce5de215cc2b90e2121be0cc886e8e071f1438157cf8fda5b12986d30d0e2931ce10c8c72aedb085cbe74c65a2323192adfc5172ed9305e60b800484d308ec13449a7934e05c2accc01d2b3154ce23e9532a3c3021c8f04c4580363112325c61d0c95538e9e394e29acf13ecadf48d5a0962352629c0ef18a52cb62318b2c8cff19fc6b34c7388a631ca2b0c6270ac15fee228824b229e55b40ca9250aff313b49338eed03c2077c09b8024a2cb13b48029165238d133e26788bcafef0f0453645358e7614d22ccc4390b3151cea0884a71fc60ada296c72b01b24b52294c52d0a5204a25fac0d528e52e1e2aa8b868b3321dc2cc810921a617ac2f48bf4afeb282ca778a66afe7087c8d157f18b864c8abf7c18b2285) (ReplayFast.packedGroup 6 0x398673f834d069e0cf47304e819d020cf474350a581d603bc53048f59a360d1467448a591ea2292850c24f049a422a83cd415236a0b5a807c18f2e1a0c74870831728a251341344fdfa3821b4c7ef41258fd204927fcc5d5112d315e86e935e975f03ac2268e20912f0f249bb4499abaa5f6490543af84963f7a0b7c19508e904963f6812509322ba40b78ab3138e25bc4b583af032a2bb4a9b98010f26455c0cb8453299a24448a087fb0c3a43b43418ad709de5cea24cc12515d2271c1d781951546126444b8a0a893304940b78ab3075e43cca9b416f8fda049424c8a0b138e0ebc0ca8ae9112e05bc55148978baa508c99d8acd1fba3f8cc2f8ad689331fb41d7812515d205bc7fc43af8fda04945748125075e271c24c8a0b15662a445768c57032a54dc22983c90f26173c221915706263e0c486891112f6208c87681a50242520a24cc3af18ae04945748ab315da271c4b7896b0b9a1e4c24c912f201e176c56682d10aba110cb1f4499938e4d2c53343af875e049457443af98ae0ebc0928a91032a5a44a048229221a113c72081970ff604944b795e9049e282c57691590fe61b845d78499059e0a249f482d1112e2654a2f43af98ae04941d78ae89fcf572445043af889e065464e9691024a25bc4e38aed1522299c1d78ddbacea0b4262bcc571bb604944e38aa315da2ba45488a0b0f32508c5668b432295315e6ed8125032a3fe42ed896b12de271c5518aed1566315c8c5821503164acc48788fd2d2a073c04b88991fce2b327fcc125193a315a7f3c165173a00949838ade9bb704941688a9115462ba46ed92b886230c445594c3da14a0a825fec3c315292f1678f907918f12e864fc83c315012e26833851b05964b2a5afcb7b30460ff24efca81089629524e8c08f2a09272ec068997a052260c0128401065e57a2092c7ed024923f6045913891eb11244e548a593be111c4e8487f895e3fe23fcc1b527f51afe23e847f0bf659e42a14499a2f63f9a1d7c4990d7e0ebc78146bf8bb6406c0c787fb0932093ca7c91a904c64aac8ec4295a57a2434459882310c22ff2092c8f530a6092c0ca8997024a259c4e28aeb0f261afc558980122ae110c486890f116622643fc8a090baa23f4532819708a645043fd939b0d0654b416782950dfa564456580cd173a1b4c56e95850f4a4fcc168876301fe60823fcc12515d61e4c47a9853132e259c4e286bf1562455c4888831302a1fe453246bf8f261ec41258195063a51ec14b931f0ec60b440aa86230b8e4ea45c4887f26a2228445286d30e0a434c40993132a5a496403980c105d20bec0914125932e23d40ca861f024a05bc35f88e3032e114c8a0986b0baa57c446288151172434c0b7861f245e2d7ca6692590e6e48bcc29824b032a251c9cd82fb17365644bf44b5fb09e26e2471c22918791afe47a899702de049430f819d302a2f143c986bf30ee17b445c90d311c6455c52c46bf8496065462a91a3084a0b44c00986d26a105bec29824b032a113c18e947b21424c7c3b1815511e60b440b6829715fa51d43c0816f0bf646a483594de824b614c1258195139225cc5af8ab530021afc534819708a660548a087fb27361a0c4c3952d059e22f446280c10dfa223440a95912f0a2b3c066855d0da604948cf80e927e62b825afc195063a0a5c98f921305a1265e47a824b032a265c5af8ba115d62ac45508a09277210fc8c5818307864d6c486876310c244a41ba4ba196be265c47a81952202187c934986b0f326104b374b5f932e23d4879985530ae265c47a90f30c3e2e845af50f38496065410a97ef300243ca5d0d85530a24cb25afc99711ea0654552879716be459cbf7981696bf08548b3499791ea2d7c4cb8aeb15421ec450481951741265e5af88f5032a494c23a8451132d494e30f824b032a08a4a0498792ff64db40399101245e17b445c88c521a6205492c8737089224fcc3982fb29760ba454e8129095e156c3c68a9aa2032a94c388a0c96bf44044e28aeb15421ec43c98c9d16be2992880cc9d132f61f44cb8e3b8b9a48bc2269372932f29a45528997220123d671d9253138a2bac547983d23a62a842298195032e1fec3b5879312c6259c886915903c63274af487f301d22824370824f0baa0f2495382d705124ddc85c88f5018201cc17494e8a3a70ef49ae8ab1193a474c50452539c76187c9409253042a6114c255253832a494cb5a8e3aa50306549298e3b08a639040cb87fb221a45640f18c9d30de4ac44c3879329fe22e449c90d32bd21fcc94086e1266153fe64e81e30c3e06542e689870ed622f44599833261e247c12394bb05a2281407e96b2a56306544b98a93141a57a43f995eb0dc2093c16882cf27d20a44b598896a4a738ec0ca92532562085461e933ca563187cc2384113091494e64e982f245e494c2248a80a4a7261c37588bd13f622ccc195167a56229a271dce3b307a38ec5478aeb12c627144b38a6522ce0654b48844f0452063c24c87fb049e0ebc78195e903ae257a71dce3b24a54cf655a84111525494e5ed986930e938ee8b381952d2208a40ca969130a6113c30f92531c76063c3fd892d14aa29a4a5d849914c20ebc781980e9c770654b48844f2cda494c0c787fb30a625cc54980eb0ed612641d78f03301e2b8408380ed2daa38ea24cc18f267a))) (q (q (ReplayFast.packedGroup 6 0x3d6414b44778f6216521d7c125075e11dc537841114d511de1d78477024a294cb368a7e88ef049464e8a6b14fe451c4fb43af875e1492071c47701c5149620d841315050ebe3e48125089e205c64e91591312472c1ea8525075e491442a874c9313205c8ac81e32e2e065c320844f0ad20494a9a83d50ff6443444384d11e0e225e071862d104d221e3a3874b1e1e0a248d9906f28be4e82413c0b72636404430b4525a39609c43708525294e209a1d7c3fd28020ca41d74855824a472c22794fd001a003c83683fd28020eba388c5690c5a035caff465187aa063c3fd85db2aae3904092885509a2038c328871090ab176c3a3874b281a3c3c14491b3014606e4b6d858e904f162c2c786030d3a533a40bc41b104e2a4a328d73d0ca11c469e38711094313442508f068e235cf42ed818f1c8215a48d9940d0f3a1af48a083b3212a145c5e44651a45a503487a444586ce3d7221ec9891e0d0ebea879419134506568e58c5e82df29bc0b78a52832305acae3416f91f629fa092c1910fd21fb457481910fda0ebc57587b1024a05bc6428a65032a2ac4baa81910fda0ebc575812502de321453287b1032a2ac4222923d1216405410f8b0f23462b2c58f82d123122b520cac1910fda2bac3c9812523b205bc6428a65032a2c84b488a09304a11340bf94a51fe20b4445085eb303d0ebe0c8816f0fda0654550843d22f62bacc1f92bd121a22cc43086511412092c1d74651887a45ec3f490f302dd10f63f6819114ca2a840b78125032a2bac22592bd121a22cc430824b075e1c4450443af9fbe43c20c8c16f024a1fa40ca819104321eb48bd91d5075e2bb455985cd247a24448768b55159a2c7c87e8ad6875f06448bd8125032a08640b787ad23aa187c21e8651163e205c1d787b124d24af43cc8183121a22cc43083c31fd20e243b1830f176d0ebe0c88125032a05bc8bd82190f5a187c21e8651163e205c8ea8aa515b22b3c1e194530aae22e478e885f0da60ebc8e04817941a27f440b97388ca306440928195043205bc3d68b54887b06448bd8125032a08640b787ad23aa5aacba397ef0ca2221c168419190aa04943f481911566299c0ee816f087a2bb43c994dd088a24448a590ed1416087c58791a3159a0b4458f932b0aae2b5a21ec8550fd206445338ab302de0654551843d112e28645054897824a31cc0c8c12510aa064410f8fea8323065442a96911fd604940b781950321215644b885518ab315462e922e98ab1104519485590aa049444b816f043e2c3c8d18c55163e0b4421288878b86187c3b48e3b0f621e4cac2920718864e1448590150aea130c4434e3b959e3c9c56c4c7382de087c2308c54912f187c0b787ed024a065442a8b212d220c74c1282d114963f8c45d90152751215642a8e3b112d2fd6226844914ad205e40b8a0296ab092c96097eb20f9225e0b7819514d22a9486e8a0c90ab05bc0ca81250e23087c0c8465181b24b04792872b2d52215483382d30e22450a0c8c24b013a55b409e416f83221fb454781910fda1fa45748125032a05bcb91816f03221fb48e98aa082df1fb40c88aeb02de4764532844d112d05be0b781910fda28220b7c125043e0654949815503221fb43f4816f15d6444c21293512e26555a0c8c7e90ca22a4430f8651024a065454987b103222a045aa8a832ad2086463990db17ea14b422191a896ab1944549917b104f59b452a41918ca22d544fc85cf024a4e0c3cc8a5504320644545917b150610fc9c285510a9a3a1a328cb55024a1fa4413865115662bb4bf19089233e08640c890db15be14b439d859515ad467e3f497f4a113209c3f4865116aa0c42328c125104e065484486510432467c63980d5012604fa8cfcb55104e4cf48ea85cd08224ddc1e489fca113209c5aa933d089a2e64c2c482796aa209c7f5d17b0fd24d22413d17b16aa209c4fa914714d1209eb3681950fd21fb430f8b55141a5f2c4b889731fd61dac3c88827089e22f403988b3254e1e9c3c786d321120a24143824d049e09944cb801b29f12d563f4919f152204943f4821f013a05bc212919f2c0a2d5458791a9950e2a4c54485cd0f261ec4a65519f824a1fa4929821f032a027458796472c0a467c8d48ab3159a2b5c4b785cd0f261874a72855705a252f49098a66a35304943f49253233e4a4c0aa91a92236555c2ed82d1082229642269350a35304943f4821f013a58145879253233e618494091d5024a1fa410f8195013a591c949815523524d4490982d0a503467c3d8861f2f8e4a02929d253024a1fa410f809d1642591cb02929302aa2a8c4b78aed15ae4dfcb8c82d115be05949b45253824a1fa410f816f084a2c8464e91a90c3e049410f809d161e5814590816f084a494c3d89281b05a49a654c8a9b0b9a4ee4a655253954a0ef49e8521383164b7a8ecc1250baa17445048b0f1595474e3f48ae923a62baa8ead84d30822a528d4ca6714aa5f34534519fa67a2bb262ec44d08862962220ca6908822ad24efc9df18b945ee09281952d45459e0f382912389452e0bf89a51fe11e563ca89f4a28318b4b73508194aa42044fa5139941a4204549512f801e008c0a680c898af315c3c8512987862a92519cab5141a28cc53450dd888e28662e68a19105a22f4afa91d498bb29545478c5d15253a1e5438a491511) (ReplayFast.packedGroup 6 0x29f24c4c45503c619042b4862f1465139e5358a71078e29b4aa6919086a729ac4d98a7b0c5a2bf4538822f2df2205c9e389b315fa29c41e3892f12620d4c5369159203603a4a158a772a9a15544c4846b09a710dc53f435383c6176c2e689b30c8215a43758a7d0f82322442b89ad09ce29dc2aa864d117222f444a88b325d21d8c2c690f5037606e4539835323ee043c2694afd842a016c4fb8a6d28462d0c5394a338f824c7250cca79030a2864825821b1365286650c979d2e092866529970514f206144d9822113ee29e4b888a7f133756acaac890d0ec6208cb879070830b06145298a192e0a085c86c84b70c4e062ca5997110bae5c1c94b816d1335286653f89f72e221fb453889a3879652ba4ced69d21bd0616b82818514fd266e20b8a6a830b5c44b8097112b56243441189111062266c4878899082e07ac4ce817d030a0434b8887c90bae189c31e8569125e5e9c4988a6b14da0c5c0b68c8f11862bf450d88372b2a29cc5ce81e7244e52a453b499da64e5c424cdc43902fe432c483498990ee21ec44a90ed290d24ee26a84d70b7d238e78382cf14e1234635a8ed68e5f18bc397489787360e541fe488784764d9242ac403071e471240bc40914dd1c2e2078415154d19d606884f110d5051e0a38c6507b2099436d82828ccb2f244f18b2907de20e20a3c79d0ce6063c2ed91190c5e15a439481471ffa16343ed8b490c0e212c1ec83b0828f0f643ce818f028e09941d8414784ca1b6c3ce818f076619d433281250c822fec1438147013a1c2c5fc46758cca0494394879d031e0b4c13287fb17f60ec2332c5690bb6063c3ce85bf0966212c36186770cea19cc88c862f07b20ec4143809d102e19940b28b492a1a1f0439c4665831e15a42ed879d0b7e12ccae586770cea1994317858b252e143ca8681512859205e2ed818f0ad2212c1ec879d07621fec39486730ce2446416983ef11a60a8239ec73d022204646e1473d9c62047c6a9470b8fce08b2332c62f031e0f6409144f98ce21af427c43cf9586113452d428d854e35842b98d9a81c70aec1588e6b0ae63d3202dc05b024a038c14683cf0fd229f4548840f15651946aaf8ccc851b1fa41464549ace20a9c637428d81c6016c0928ab30a92114cb9189c70c8229f45768307088653341468c7b0c32414c14c95f725b515262a4805b01c62accbfa8aec8a93446c071805b14ce2acc4b7896b15da54dca6e821f0cca267404e92931216244456682d102aa4054876861b241628b4a2b8ad715222b7cb9281632a7914a60988e7712f90ebe239819f833e0ad41608eca833f3a3c15e8e9c81c71fa402d80e32e2e4d2459080e3824a190c0719341033e5ffc88c82d10b86186c385419f81c604949a086432ffe0494071934100b6113c87083cf221e531c18e9155166a2dec2a4899b05a22bb44e38adf0c3652ea071c7e9089e016c092864314fa2bb4548896b07aa0ebc505819f281208a4320819722b244343fd8bf307920b4429480e310aa3712294c56907aa04944438e89112e13420cfc05b033d0ebe1ea805b12de25ac4e3812514fa113c0c78c9d0ff65c3453383af0a52472c8058307175e2b5ca5692eb2366147a294c12500b629f43288dda875f016c64e8a6726ae2b34a7a94c4833f43249a4419185623d2a0b7cd71056a35b2091c5db0321016e02d819f075e048c1e7972302de04942318b211425048e092819f14d6048c2088a6e8247067c09283af14d60b4409189f72dde4f5a0cfc3af05a2067c3b485c30c3e3f8c45c88bb117a434c86188b308262ad43d89334833f067c1d78529075e0b442e1861f0e173f8c45d9015303d14a616887690a521ec416887690b86187c7f188b9117622f43c990d3218622cc9104529941a54fc479419f80b60ebc1eb818f043e048c23a84250a4a024404e955725263a5439e815502c60e840cf912111a1067e168935112e5048e590805b80b60ebc092881708c6446c509405b91c6205c88d83af05a2262402d84131569016eb9587691fc6231440a88bd116622ec86188b921a6170c2b3861f0c6a1ec4c35879324b24c3c3e6819f0f4a068c38582c3057a22ac091893b0a52016ca0f498991c6104c4dc48e3902e446c1d782d10b86187c092934122b203a47f188bb117a231480a90c311662054be191390f621da447987cd08360b0c15e89f90246068c9874817824a205c52989b314fe0ebc6ed48178c86262411488172df60f3c4714989831e0ebc1688769075e0b4440b87c90c8623cc0aa898913462f6a4c4c3cf2615205e1d782d1102e3f8c45c88bb202a4204be195c92271205e1d782d10c3e3f8c45d88c50ed2430c40a88f302aa570420d89b515262a1c3d887930aba1f3458b94c8875f04941d783cf13122864b91881702df049430f816e943326241d7861f024a28649a08a7f299a29ba50cc989075e187c3e481250c8605bc1e7844f133659a24c4c3af079e2624b918989075e114c1e781970ff6605472081252682187c4c388b9118a434c40a8413128e2ad44dc89fd245e49645cd94bb05f636e47498aad15562aa4a2d8b6093130ebc50c89892fe63152220cc5d088128661d78989079e2864471c6430452238c23a8425146528661d78989079e1f24321819d031e450cc3b89a3882661a452c4989824a205e22790e12a6a)) (q (ReplayFast.packedGroup 6 0x3c0416944d38fce134c0098023003e00644b9937b125a259c3f4894b219a1cdc78744d38fd2134c3f3896689a7004c011801f003225cc9bd861b0b9a252c2fd8fe3118222f44628947116621f42698939212624fc1e08433166e11ac48f941706122462509c4c31a6927de3d8898c936719ec00f829d05a90b4e6d082d300e126967d8833d1f690bb67a58f3905da388249ec2c923bd24c63ea878685ab0b545f68070925f13bc846851a915b22b421a8b6a915b2c0c21b8afe902f17348c08986901b21e487347b3a20e3f8a35dc3e3050d06862e7807b0aba531445e88b3111a208c0d0930e89a71e4c899438b8b86186c59b864885eb1d8c8b14243a62a0b8c8b64075aa36508414e407180ea29c4269807080eb01c403a824314a6086453f903b14fe1124038424394fe11340384223a9e24704878815504b61b4c45681aa80e301c43f68a7b0fd2090c53e407180ea29c40388a7b2e2228641118a7f2d5a105c1e58a6b13ee177c1108ede844701d40388a7b14325c44538946713ee0f2cb568a7e83df0efc7fa407183de190c538807500e229bc1218a7d14fe088c5298a3b06261e4c3e085cd125e0bd41db83c714d6446418b8a7916da3f8c86688b90e6e1ceca508a7706a703a465142f58626173403a918f261e1b4c3b1916314ea5dbc2ab8b2514e5088e53e87c100ea078c1118fe505ea456422a80fb025e100cbb7931b03810bd653f8793062627dcb0a876314da22c459b8a75056f18742f64243a45e29fa038ca7100e229b42068075097e294c3cb83c10b9a29fc1118313247a4cb48c7930f13ee243430d86890306208c43081ad07120adc0d4407194e20bd44fb807114a6103453e8a7f081223ec535861b223229e2038c075126224bc12183c700e229aa17aca710796090e12185cd126224bc53f8313247a4cb48c7930f121e18642f3861d0c361b4c3b1889914ea29e43938b5321ea1f6c39b8a73101a14bc5e98a7683df07bc53f4243881a29f20f7ca7100ea090c17a8a5303de27dc607822283df173c32688b9118a217c869887d06a607bc5369261247a29ba1a9c7e10fc61ec43dd879914fa29bc8498a6c83df060c1df81ef2bf10bd63218a7103d60d4c4fb822b0b9e4e444d2864d122222e43f0954501d21cdc1c582f514ee151498d8eb686a7090c1a9922f14f90d4e538842b14de0c5c497911914f2186c2e1932b219a449c45c873714da55140c780e9071629dc2a385a712ca328a121ca7114d6090c536835314a617342cc864d117250e4b6343538f264d4c03a822313ee173c3268409117229bc86991592eae5c6a121ca6b00ea1e64ae683b913ee090c539835314a657bc111435394d60ee403a931504b61eca121c79900ea172c0c2822314a6512498a82e50d75088e1098fe4830b187ca6b4075830a29ec03a822314da016c116835314f229c41218a7d081a29bc40b8a7e848729fc4d9818514f6088c536805b14e20c2403a822d06a629e47f188c510fa186ca66843714de11ac123909314d5088e03a818514f617344d9822314a608b48728109117257c4b794223830a29ec03a835314f23f8c462887d1366088c076c3c12c7101d60c28a7b0b9a03b429389b3048629d42ad942f117222f486988b3104624f4538805b14da29fc8c591dd14de294c64e90e313ee05f4a118fe921e2129c34480750892507c91a493d830a29ec4d9824314ea156c2e6942f117229fcb168a6f127a5724529493d830a29ec4d990c92b7229b2121c1850486118c3f789b3030a29ec49e8a73298a22e42ae80ed0c621c9c9aa8a7f238e0124adc962d2b924bac5368a6f22b2294a49ec18508c603b43f786310e4e4592121c18514f603b4538805b14da1e5c1218a731da25c7453e874914fe1124b37965f13ed090e0c28a7b14e226cc2ae96f314e2016c53687970b9a187ca0988bd1166586403c8a7f08ea1ec4a814185ae0a29fc121818514a65c4450c8817882e29ac21b92612fee5ab20c2d7110f9226cc0758435081a29bc53f95b52b921ec48b68417076e22845368a6b063a257c0c28a190b8e2cb49a885eb22e2177c0c7815503a24844137879b0761088e5388215044503b60768a7e84470d4c50940ed94ee26cc077873b01da29ec2aa853317ad03b64d980ed13ee1cec07797110f62205c2a990d9042e088c5298a7108724dc4490c89d2af1205eb8887b1136603b44fb881721b2085c52989210b3a24f240bc9b30e7603bc3c9919881db03bc39d898914f603b452988171466154c57e4a3381de1cec4c48a7b01da294c40b8a3323322bf686c821d14e2553421b83cb215928ce077873b131229ec0768a53102e166c3cc8b3b14da10dc221819714e229bc10e90e2931315542e785332375205e2f487b12e2252ec53d40ed8e7603b40bf8a7b127a1ec4b88474f8aaa10dca5d85e90bce2cec2cd925e89cf084c3a782051679133e03d94c50aba133a1a9ca7b13660d4c2738a71045e446453e8817081a4984537481794f60d4c4d984e7045e446453e89871172434c5388a6d21be29fa273c33b0b9a085402d8afd13ee29b453a8fdd00f24cea1a9ca7b0b9a26cc535835314ea575c45e88b31046139c10a805b13ee29b4ad886eb28464ba40aa8a7d190629ca273ca7b13660d4c53a95d7118a21f45358a7109ce205c5388989082e) (ReplayFast.packedGroup 6 0x9a251ec01314792c6e00990a6962f004c5e94b0f802646ca581c01323c1245e009891695ff004c58d47f380261fca38bc0130e2d25f6009897c95fb004c9664a7f8026577a53ec0132b7929ee009920894f3004c5a649d98026276253bc0132b350a5e009829694eb004c6c54a7380263b9a480c013120129c60098b92932b004c4ca4a6f8026422a536c013292929ae00990508cc3004c3304a5380262ef2528c0132505286600994549307004c4c149b380264ff24d3c01316791b8e00986e29333004c8cb4993802644d24c8c01322b5232e00988ca9233004c8144909802624223cac01320551c7e009871e8d07004c341402580260092188c7ed151e087c092841b00e1087e3f68ae8841f1e54011801f024a01c402d821f041e11442928310841f004c0928071003e1fac02d8991004208643c9820f167a264c548831114162b7c99f90e327ba0b442d580e90c5a125c83284491d562464566499384320494038801f00b6106c5d449919546106c540421f8f2a1fac10f8a4e92e7481c9b191c0843f25cc02d85cd0f26109422897e30fbe24344c88aa307b6087a4c8c45112e6016c10c812500e2264c2098a9492e7007c505801f00b660d24b7c0130c5a15a4b114795803e1fac4b7805b0f2925be3f5896f12e62ce44c849938b9a0f6ca6d8425240e087c486499180b6295a4b9d66b0fd525be00f896780b660c23f5caed0fda1fac575409187b602423f5c05b305e007c02d83db2201008e56c8ad700461fb456a40238fd60494038841b1512016c09280710836175454d81830892442c486807900451fae00f8a0289cf5ab456643e18c46569a111c3c32d59024623a8425003e1fa43f68a0915d22bac2ea9207121a024453284531542087e0c180228123007c5048475084a0494038817f00462a8422784131561008e430882311660f0c111401f8026087c1f0809d2c8e4a4c23a89670046016c230801f0122058c273813c80470f8410f8475084a1fa43f680232526055454787eb236e0b424b3c21f07c20274b23929302aa1fa43f68475084a113c00f809102c646dc168809d0fd6186c4b38aed16de004c890813d004a4b34b338adf24d62b324b3c0130c364ee43b4962a8fd72ba49a88aea8047259c1f0821f2d22259c011805b06760494b4080710a4a2ba2011c33b00460f8410f84750fd6113c092805b1ea5259e19d802292a70a9ca4d494f9f4a28647c3494b984e341a49fc2a719c924e67d282c31b6124d600997d0925b0acc7a6492b85660af47a7491faa9e157a21ec125087a01c248cc5bb0b56137214ec2d505ae0a7220ac41b082a2b023eec12528dd0ec642583b085573184155834286ab31fc6468c00869718b4a06859084074f7472782031fd90aae1aa834b05550d0e1a18d64851f0a3cba74729aa16294235fc5850c6519ee0928be885570aac7bd466d9ea20aec6cf45fb8e5201c2010c0210bf62522010c0210cf624d2010c0210d7e1f7448c866d2c1624aa48cc91912851f7601086bf033a24d432185fb123e08ac3ee892a923f24644c9866d847608f43364919881224d235fc6bf126a24ac11d823d081219b44a146bf926a008411b823d123a0f1c3ee89710d7e1d8c35a47dd878e08dc11e897126d61afe2e684391ce91a069c980708cf7105c4b5466d83c64712010c66d12c61f9c33d8021209633e233dd34f126919b649a866d047a08dcabb8f1e8cdb24d411b823d1e3e08dc11d87d5059d191e11d82372a764e8403842cf859e3c1c03845fb824a01c449a87e9047608f42fd83fd0836103c4c845fb8fd224d409280710d0208ec11b823d1e0e11bca068f1e8ad718049f0447d802608ec9a2447b80261fa449a847d15022a1425f85cd0f2e29540c590d7288e2a3430d847b0c8e22e48698a85027a03ec5459757152511ee09e80fb151615442a68a8730322a22011c3e1013a4e7400fc21f024a0f84949809d0046007c23d914e89a742145a4875f0fb511f63f38a8e88f75364a534023802600544d3401f850e52dc140401983060f0ca3940138032008c31785fb0c7e11ec2b5847d0fce004c3f48f0f12ce1cdc2e6801f0c3a134c51d805d0c92176c45c858b21a606c42df878f0cda17dc3ee89728cdb008c3f387e912ce173400f861d09a6192445c81091cee03a49b081f3086a2662269c0132d1a24b200fc02317ba254a009c0130032008c33d801f05424bb435f4013af6e004c00f802317ba11fe06f82d28047008c3f7866d09a6008c00c85fb0c7e11ec009847f08fa007c2eb8af11872189cb94904b2ae60da41b885431e1e089c0fc82010e8e30ac383936e8cdb25bc3368e7701d23c3c39b968d003225cc496925908722444418922f26be259cb94891e8cdb008c4a544d3af721fbc011c4d30046049433d866d0e6a3eb44b3801908f65cd44d944d3803217ec23d862d09a5008e02d81250cf619b449f893900461cd448c4023803211ec23f8022927300642fd801308fa007c7d680dd2e7a42ac48f892d270625ca269d7b71ff5008e316851c80335edc2698c410cda17ec78787370e924ce449c80130046007c00c894f12a625cc9bd8a33a4b2251e451918889a7259c4a384d3129625bcbad8972928f251c4b34a198f463ea24a3c93900b60b444b997f1127d24e6269896e923304942fd847f08fa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x169c96586110e8e1b4442c8b0e817f1c9c27d80bf02622414851c0750fdd02fe07b80bf01e6429c84a8511027e086c85150a78c52146409f90a38432428639387eea12b19049e68237004a2c6c85140bf8e4e180405f964101424e9428b9013827e31b610c87ee817f429c3088237017e1d1413e86db18da425453d80d101e604e205fd0a70c2208dc32080bf0b7616f453d80d101e604e4809826f214242ae3a386d0a1431cac35386150c22180438c823712025dfa05fc72b0d4e18443938237017e42543a38c6c817f429c30a86110c1a180432086731096428406880f3017e08445f59744a14f184430080472147013c28e50a18c2a1844300823704b200941b582872142419c965943f1e1e0822850c237132211148f6436b86d60d7c8f65095961e12d4bbb50919dc62b0455e935115853b8e20c840b15651ace34584c30d663b8a845d61b0e6931de09d8c77027125be85e9136802718b4a2d84ed24ce517431f891912de004c8634c41917217b25eec79d206d21c63c985cd10e10a8e1518c4081bb0a8c06e429585462f72038c29500e13c261518f08a1130a8cb675085a2ce01c2413c2a3104d1cbe3978070a0f341e40384bb7976e01c2443c88700e12ebe5d78070832b0a8c0ca44a185461282840d2b500e1265e4cb80709397272c038507db00201c2837d69b00e12e265c48070a0db614c0385053a74e01c25cecb9d00e12e4e5c98070a0a346740384805900a01c2383c70700e12dae5b58070824b0494038504fb01201c2826d68500e140ee1519260873f0a8c1cf503385464a62818d80300e140aea9680708a5b14b4038502985465b7a808c2a322d5403ebde80709cdb0a8c736500b854650ea38ac2a30e293fd6151979885370a8c14d4ff18546576a770c2a31dc13fbe15194a69fd70a8cb7c4c65854631927f2c2a324e93f7e1519780935b0a8c4d647038e0601c27eed6a900e13f66b3280709f635d240384c4b989601c259acb3500e13ebeb0280709f5b563c0384fa5a89a01c27bdd45900e13dd6b1d8070871b0e340384f5da63e01c27acd5a900e13d4e97d807084d309a40384f51a8f601c246ac8d500e13d36151906c9e9752740384f47a70e01c266cc2a319b13d1615192229cdf0a8c7374bff85462ffa79cc2a326193c9e15192789d770a8c75d4f0185463c024bcc2a312f1288e1518a229e4b0a8cb9a4c098546302278ec2a3268d274e15189d29e1f0a8c7a24ed99db201c2619c2a3186531161518c449dcf55440384e118546384214fc2a3053d2fa61518be886330c640384edf8546550248dc91b00e126864d080708fe71fcc0384be597ca01c2755c2a320dd3a7679280709d2b0a8c8274e938546472a743c2a32631391672280709cef0a8c9884e4185463eba71dc2a32bed29de53b80709bbb590c0384ddb85464c6a6e1d2c100e136e615193989b430a8c9b74d95a5e201c2524ca4900e1362eac58070915322a40384d6d854653f26b0c2a32aa5238615188e094db29b40384c0b8546302a510c2a31441354e15192449a870a8c8264cf985464baa672c2a3216d32a61519032991f4e8c0384c8d854643fa412c2a31049235e15188d6990b0a8c6a148d391a601c246fc2a311bd320e151903098ff0a8c808471f8e3e01c263dc2a31fb10b2e1658070849b0934038425584aa01c212cc2a304b10b16162807085930b2403840db81b601c2163c2c700e10a4e149807098e70a8c7f740d381a601c2125c24b00e10a6615182988e371c6c038472b8e5601c239ac2a30e69039615180e485af0b5c038424f849e01c2392c72500e1095e12b8070859b0b3403840cf819e01c206ac0d500e10a46148807098df4ea403845e58bca01c2399c73300e1317e0cb95ca81b303640384c5d889e438262ac4fb00e9310630786090c2a02bc511916b039530ae21993d4855f0494038858f055d037638a80dd130602c42014c0f885e428a59dc54f27ea166c59d4c01acfa00925fdc029054e0ab461b4bf9ab6602c41674bed8c561f6a5eed7410329103e207841b0fd22aca5edc2bd1bb915962b28a8e879b0dfc464886707992f5e6b882bd1af52f4e5e98da7054e36525e9c2bb05623d1a5decbbd15eb2bd415d82a719512ef65e982bb05622ef25e9d1d7054e365c0d18d60977b3d240d18e6a95eb32ac1588cfc94ff0acc7a5431194fe0c447d24a7f854e0af47ba471d846e049403887c11ffa1c748688549129f11c4a0042af85a20a3614682bb057a37446f085731ad1038e0718da4851b5fb416182ae81c7038c14682ae8fd7253c15987119eae3d243d18f5086230acc7a8429584960f441b9421fb0722bd2107c125033e01c203ac20f0e221fac10f83110fda29943f68963003e28243c9812507b652c455882951542113c18e90e114fe294c14b807506e50a5622582948e230c4410c80908027004c3884bb780264282443c013110d2ebe009900e932f004c4cb49cb8026272a5d4c01330c92e76009980e9737004c8c34b938026543238ec0130e392db6009942a9437004c50d4b6b802659da42ec01310b92d8600997f88133004c04c4b5580265efa5a6c0132121032600980c89687004cb5b4b3d80265df259cc01316c12cd600995e8964b004c93b4b218026489a444c01311112c7e009959883ab004c0ea42698026) (q (ReplayFast.packedGroup 6 0x177c10b818b2e0e327c32b904b0c06464c2128099131e24a4a974099884a03fc0c582170bbe08ec8d383ef0132105c546831712ca11f204cd3b9031624a455283c127564ed40aa80992eb124a6b56892926a120ae8a19231105626ac4e483cb0baa10dcb9996ad26ee243448989c3136a22cc43e86270bae4c3c3b1846b081a5afc18289b91ea226da415d143105654bca5783cb233520ae8a183e51056268e18a94af141a097c552482b8476456405b80ff13463d7441594af2f553d7653a878103a9268e4d18f5d295e3d7450695eb225a2a4c0aa903b218d3d761db83c7079627e4506903b063a10dcbfe8f5c93472b9c4d18a06a28748c457689c70f260c2421b914314160f2c2ea846b207a528c43b87631566097c86981e315465cc422a87af08020c741948a9128161dbc572514395da48c44e388ab0f26177c10b97072096195c56b8ae50c06464c8a191a715460f04a279147842e412c5728ad7159a58cc4f6855922ba3eec1ef8a90a2872bb42318ab32c6a11647f084092b02242c5488acd202a47d485a48ab8bf2282c2ef82170316327a2fcc3090796528c559825f22b22a8a0f6c5d10f261ec431c86250ace462445090d30bf222ac0f69206a273295c4fa51358b764afc0918bfc9cf35d9456c44e789ce2b3a65bc2b5196d0d7689a8117022a3e8c73c8f171f3a0d747cb5135a26a379c7118e2d1c060d74713513582420ad47044bc5a26a3e7a456ccbd02323432405c117022a3e12087c10f11590cb64058bc5065a3c7a678ccf1057a0b046734cf19a2e0ad4678513585823c5a899c4ed0e4629c20b7d133057605ba899c16f057e3a3a892c4d109425b340249788a2371bdc34d8734a2271de4b60510d989a610c5538ac126ba2b0a885c4af22031b6c9474dbfa17a2af24f4cdbf1a4627a47da4fc99f923cfc1728f8c93d327a47d950ff82a20dda76fcedf058d43f66eb82bd1b5d2c0e3538b02a1ef09646b68b02a1e708ec4ea8d1d054215142a0951b2a3a01ac4c88af09b4302dc6d08ce4a1cf1ccc28f50e5815a01a401250dd805e1aca652c98308092f366528bcd00a5436e6ed8616994b2f3465250d98a3a422286bc41713f1432e38280cf2055431e18e8070a16f0c3c82750ad94ae1e4c1e58a67086e5ab4b378a632096299252bc3cb0baa0674533846314d21e4c115840d14b242b453185d70c4e267452b84372e663fe4486841914aa22cc8928f50a15b10dcb56470b8e162a0c2058a84a14f3aac09c50a39aee0afc74c5095a1224924052509180be5f72758c109117220bc44c95010b2647c21c0ceb107023aca82ec5db2dce42fc87b50138ebe1f1a7eec1b9045d317e3208c5e9fab130c6934c738bf631ca7d7c4c30d16417223bcac315822ae455f847715753da608c81131955043e08b810e915b523c09097a88d0b1c943f989190ec110a645684290d0903160628fd498e71d54a0641119d8e35dc0888df698db4234352873497fb05940124a7f82a60092520cfe31519043e5e6948f021e36ba49ac6a11cee0b4a37dc6fb1f220a9c7b446fb857a29fa37ccae923722afa33acbfd13f914b6aa591fb08b114a633884ef14a102fe05f86f9024a3f7410d87ef0df214b411b80bf18521cac33a8b3d01b204e47ee8e9d0a52028413e906716a64584169955d23d91be605f8c6d0e4e1bec09c851f11d23a4c8a986f88df731b411b87270cea02fc61489350fd204cc7d78e930d5a290430a89990f822cf436d8b530df60f4422c4a4198da3ebc7498727017e143c33a89350266084c3f386310fd242548a987db20ce1d8c91286e5083a3224809840b18e62ad44fe8a95060a2902809ca97158627fc9ad8aa69f5f31b43938935026618c428d856b09de1f6c11b8c0906da29f436d86fb16a524d605f8237126931b605f823718da24d609d80d1126930a6023804102712c0e350874c926b59449de46f98142419a2f1c4030b810dae3688682817f02fc318862909f6428a05fc0f301ee08dc05f836b004a013c49a436b846e02fc1b5874d0db61a842f1827d01e603dc007825901b23ebc1008c288bc703dc07980bf0496094411b802503be19042b7882704960b4c097854886d702fc07d80f301ee08dc2f186f9049609446a9802505a60dac7878a498e861bee36d956e8df3178c05f80f301ee08dc37c860b0df6049412680d914f6009480986db0d921b2c3638b4314924f645818213050e0f8c1da8a771b29292674e8125017e1be4308820111aa29243f790670afa1f6a809c5e301f61d0a614c9971b291bee07d8e930a3e39dc33387428df32014749851a8bc703cc07b86fb0df242522e0cee3154e104c56040bf8e561c9c05f87ff1ada010485640bf8e961c9c07980f7046e0944012836b03be02fc2d187190e5619048098517025e33349d287af214e1704aa58fde8b8316ac0ef820b084a170439587270e0a03ec0aa81670bc61fb484890c9216e2af42b38c29172e2b7c5218b670c721e4c91d818312224ec45c250bd95820f8456150b788322b7c5728acd15da282c94f8aa2a14f058c9cb50138e4e02fc85385dd0142404a853c0bf046e1c9c07980f704a200941b890a704de42b609f8c6d843631b21b8c3712a1e47b2853c0f301ee00940ef85a30e321c9c32090a7132247b4aa58591064e1f1c84e50a78b52) (ReplayFast.packedGroup 6 0x297c5318a5d128e481a342c009159a2b5c2ac88488a7b1f9c4e389b10ca60022273c077016e02640eb80512ac60a74080806b24c658d438987e7295a0bf48a1863d04761c1c3a687410a7a092c1278b9d123215b4bc783992f8a271a1ccc3092f690a7603b80b70132075c028810100d6498c38994c72ac60b1c4bf41d785fa01dc05b862909da3d2c7a691c680a30bf404c914300ee03a43f3805104421a12028c1d705fa01443a582d70fce1ad414e86d30132450c1cc878702ea49fc13d97c90d2e139c2e2958489cf287c273439985fa01440eb874b20550c0e197815283af376c78085ad00ee02dc7a68ce500a21ad407c82fd0132450c074863d047613443f3868504f608843298dc5104e0f1c0eb898304a2207a14ec0510d6a0bf403b809908c61f9c3a5829d12463c94268429d8bae189c347889f016e08ec83c82d715fa413494b897704e2543cbca827b0296052487992ef1759014635a807701f20bf405b823b0732014431385d70fce412c2c594d5187204c44c890f32a3a1c4c181829d0e9a41e4355853d130629c2181c077016e189c3f3951d0e264be4825809908c608ec1638725114e503c63989190c2614ec5bd8c93118640da028c077016e01446a98f4d0e99014635a82fd0132450c03b80e908c60a2c11d8051058e1d3439b94910e821f9c3428131044220ac0ed935f105e2134181825b1f620a1c5ce87871e060f8a342d50912d101461cc86b505fa02648a18077016e03a411d8c8f20a60b5c4b68051027e195c2ff874728ba15043f985b912d2264c18b832f0f0e1a12028c221191e04c4829914301d2118c1448285076e3284bb181db02fe4d7c41689ed1046174c0d680511f8a132c7e149ed89ce2b22028c46302620a241428ca1076e03e48a180e92ebe27b49af8417105a0e14411931322ee09ac0aa945d00a2184432e8afc92db0bf403b8c8f0132450c07485df0caa25a6231813f22b601cc7fb81da87331ad417e807720d2248c829839905ae175cae24923a0d202dc7a684d087331ad4834807705fa0264231823b209a323c14982d700861c94ae2809b027e189ca6a889f114e14ec4b487790fe60e645bd836312450e6622f83ef0d7a0e64a3a49698c261844231863d18e6503c2df8b7b1926230e1d38284914f1c94a2e8a710fe6075c3bc881f2272105c5768acd167e282a40fca9313f2295459f8a868d6b01dc07c82fd016e0264231823b0bba560438996350d6a04c482590390bfe4b843a4874720d64aec14e46b5ab021774a55959f0d3e1b8c36c86b5009e1d2c16b46b5932e526422f45f18e923b4217ec077013255ac05b82fd09da17c4a6397912c121d2414245f1825e03646a9923885fb01dc04c80b7203e04bc3f3956b0be203540228ddb1e02229c17e45f180ee026405b901f025e412c3f380f921a255ac8a1847d05fa177c0c481cd1b0e074cb818787076e3b5c1c2d83b15190bf6231915483b742b4534407780ee1f9c0ed83051bb63ffc566809914ce15142a18c8503b2450c6a180bb144216b417e89c725fe295c1fb838485fb04ec11089071415076e20c807683b3106457640778fce0264231823b05fa16ec2dc84b1095201dc5348aed00125eac0ec8eef0c5213b4402900f1e96089c68e831717250766567846304762b6452b89c92d8a283420683cb156a0a440ec916115cd0766bac912d276a055486393b880ef1ad43f3809922860bf425484630be2299c4b4896d15ae2b3452b89c72d8a282c3c994a502fe52c489d83cb167e207ca089035084207640ed802b00ee48fa2f8c7930d6a18e404c914305fa12a425884a30b7216ec3f384630476481c485890d1222405441888c31c52089c89c84170be210344fe8a03140227e41489189140e45864c8921b2faa04e22f8c17f0baa17c48d04e2988c6322c00490ad22b5230e04c914305fa16ec2d388c3209624a40048a629187067404c91430d6a0bf425485bb0b4e08ec3298221082e38a446183b71fb2259412591609ed33da465d51618e0e1d1c11a816319453f660b681232a8d230eb5694af138659844614e2994aa459c5448a8714af0c2452b46b58132450c17e84a9096216b42d387e708c608ec777862909da2414402900f1e96608c37e822705425e445c980db2a66260c4ca831707f64b44a4586b502aa5eb45484a5781d6156471242ff849a0b5a17ec0990fce150c2ff89d50a8e1d048b087470e92450c32b846305fa067452b822705fe5ebc5f3c3cb22762a44c1d899b2bc50bfe305863d2056092c0998fb105124c4c650826b16f601b41928be685fb02643f390030a8617fc27a85470e6e45843a387492286195c931846305160bf45348a0d15da2b64110841713922a4c18492ff01d6117caae8e251c520f4c7d2850301be354217ece3d121e213417f8a6713ea105c1108a5513623f6418482fc85ff38f4487884d05fe45948b38417138e0884505516793f208844da5165a2ca26acad0829d02663ec4144931304b60edc98a89faa2cb0f7c12582892f260b5a8b0c6550bbe1f9c04c8463191645568ad915500ba29a28adc05d13e94556231805d2159322ebd39155215a322c59689c699170c24645515593925674534514b9d8e3b2c27f8ec4a28710d421b8a68905728344fa8a0b1402281c50196bd2fcd02663f391431056))) (q (ReplayFast.packedGroup 6 0x3d3405d86f711c208ec3918a710c7a2c7c05b8015304624143f687470e960e4cb83853d0ad2122c4e98beb251a0fec0f685348a7b02dc8ac87c90fda5c1c31485210e961d1c31e86f70e462c7c05d801b001a5084afd8ba50956138c29e83e304e609e436883790b7a23ac928453d8f922e948ac97070c5214843a587470c7a14f43398235242209bc1fd92af0da114f618d90f7143a3c7c18189b48727376c31485211e9a089c1c995fb0956028c2714393844e376c31485211e9a02dc47086f7304618f42b4848b13a62fac1fd8393036a07143fd8e390832278455d8ab7079e154c71a453587265c1c8ac92510b7a1b4412d853d08322aec5618ab713fe0c1c29a453d8832279c4ee89af076b11244b943938c7a089c1c98e390f3a1d9a1c9c10f083227841e78cbe83db376c31485211e9a02dc47085bb0b721b3c1da92511c72075c14240998fce02620accad30ab22e02091cb8d0ab22e1204cc0770f0e019c02887ed16a202642d385ab0bbe195493193070542432429e409980a21fb44dd807716a21e1c03381ed042e05d409180770f0e01443f68b51137607b4033821702ea026431e9791150a056463c8e85180e3a2c73e83e3072604842df91bf199e12c445741ed80a21fb44dd807716a21e1c482868501624f24bd9409980a21fb44dd807716a21e1c033863d0b7a16bc2dc9263013217fc30186290ca6150c2a09307041658d43a48455083e1a149e481ec8d0b35f477f811f1d9d14f650e95dc813301443f689bb00ee2d443c380670476195c10b817501325e44091ca8502b23a2c6b5811f1cf9026604c888907c631e454240998cce19ac3cf8a8518f20e54742407780ce18f411d85690c4e175c3f3904b042e01dc04c9263024614f40cb85bf11121e6cb0d85610f421c4c7ac97950d5a30e229ec0510fce019c3f68627024626ec04c92630bae01dc932904b042e15a431e8a1d07c6501c18180ff23b658d40fe820105fa16fc200874120590bf62a0854704022dea091c09924c6175c313806700ee499482585690c7a08ec09180b701fe476cb1a882703fa264453a8f5d0b7e552c578877927f62db449280431f61048e2a387412dd6456411d82fd1d76092c09143038e7a36a470f81131f090bf682585d70ad218f42a38b5d03fa16fc96280ff14e9048e75d874705ad02662eb862700ce01dc932904b042e1fb4028823b0b7616e425884a9095e048c3088ddb0e0214ec27a89d524a245641f7826b0132264411988370d050266af083e3050e02641404123895e12c42dd85d70c4e019c82585690c7a08ec09182fd03c62fac30b8211123214fcb0d868f0e990bf61508d1d0dfe49342a24123895212c42dd806700ee412c10b86270bae15a431e823b001a006c05b929710ba328c3d08beb0e8e28844bb870680ef412c313823b09da608ca2d945d092e01dc5cd86ff12325dfc80782a080ef13b4a2e823b2006498c78080b701fe58d4100899680cf019c27687ed00ee412c1138123002a424425894712c125e6c3a481edaf220a12091c4ed0a7a18a4c11849728b6517411d96270a8a1bf43a386831c9602c40128d1d02ca0794181407780ce13b4314982309021f9c0288ac31582296c4dd8abd2e96572431185c72c25019e02881ed157a01443f687e705fa01dc033823b0c4e2b0c5608a5b13760f3c3c987b101d6239492a916d154e05f42cb8a97203615d45429377076e106c0918291289e0094b3094b88aeb52a431385df02da20dc1e98b391fb107b63f687e700a22b0403b85df0fda019c0288ac31376296c3d887930ed215c4bd885c72b92257c92a88a10bea16742ba8ab903da12048358ab685fb01dc2ef87ed0fce014482586570bfe14f417e89e713ca27344e1844d125114f62dd818d2c4e150a17ed04b00a22af43f687e700a22b0403b85df0fda014417e8a5a89cf017c23e42fd95860f3c3c987b130ce24a203bc07700a21fb4113904b0fce019c4dd82fd016e531cab18fb10f0e2d44bd942fd853a4f2c088c11105fa352c08f8dee85fb0464a18429d910a3b1c6fb811519b901de3f6822700a2376cb6680771e02005400680b70952029414e816e80ef376c6a1960880cf1fb43f3806700ee0bf4a56874b0e0d0bf617e87490a8d0bf63a484af0b7216ec2d387e700ce01dc3a58707001a0b5c9e480451eb2014411d85452f42184438082270dc20bf21cccf971f9a0b947a042fd83a20edc34189652b861e1c3b0830f1586296c17e93d316cd0bf68848a9680ef446c892406780a24c840338ddb04fa3c0425896270539019e17e80b70202019c03b42fda642014404c429d83ae26ea04cc6e504fa09ec125809883af043c0298bcd1ed1026655c8ab713762a14087855923ed01de3f38051047602dc080956300d6498cb1a93c30db609ec1258b9d00ee175c2ef8787196a089c72c8a8480ef15b4080806b295a558c350863d169a5e5457f875d113e117c65a913f03a2089c32b405189ce1b9403b81d700a202dc04c84e70e925bb43098611053a040403592630e2652b438386a12c6a019ca6387e72ac60bf41cc86db110d0e66a56904d2286118c13d824b0a7a3c0c22f839913ae27a229ed50f2f2a2eb2273c29d00ee026405b81d700a252b4ab182fd228652ac2738627093614f431394ab0fce194c3428a6914ce) (q (ReplayFast.packedGroup 6 0x1c6439186e500ee17743f387ed021a18a431e851709be136c80884ab163e17024a3c6e500ee01ac80281f30fce1fb408686290c7a1a5c3a685212b5a5a64642978d09420784bc588e5203a1d0c4a384ab04f24f0a4a3d7790fd5239601482a70566321a34bc4f11bb6215a07ece1f1a1a045c7c24077a01e1cac03590050bba07cc08686290c7a1b944e8906d05fe56440128a7b0ade077c80e87432ef64732035c1f3021a18a40fe81f901fa1cac807906d05fe01ac2ee86e513a25644012856f2c8a1d047fd91bf1dda1234444902c80d703f439582ff03e608040fc81fd2e0e043494580770d2e0f4432a806b0e9224cc7d8469783e607f40fc820101fa5c1c086872b05fe4a2c836900f11ca0b5c16780990d2e0a1436d86e10caa251a472c1f30fda5c1c0fe81f9040203f403b83e30e560bfc127827b0e9a1954839895f17ba23924afc6290c7a09245c4860b09de2496bbd85be80ef24941258076924b07ccb83810d0e560bfc945900f05ae0a0449280cc80ef1f9c0f987ed2e0e043439582ff251641b4314824f00ee365416d8a1d0ff6239412496450d2e5582472c1f32e0e043439582ff251641b4314863d0ad2175c035901d20e61d0c444903685b7248c16d4077849e1cac17f900f0fce07ccb83810d11ca01dc16296451e96147c5bd849f2a1e502a472c62908060ff430887c30f8a2edc7eb856117110b6e4728d231a1a0b1416d8cfe9247262c49142ff81b60bfa491c9ff00f62ada035c72b0e9a1b8436d810d20da403c3f381f30fda5c1c314863d124a251c16982cf183a036c125827b124625a400b806b168655fca0595150ad624bc2018aff12bd25a60868105132e13b42a085b90766257e50e974d1f9204847c149238e560434491494783e60434314863d00ee0414005806b128e146c24f8569206e40bc30b86ff15fd251e30584ef13aa2d0c341875d16f52496370827100d20b3c03b810492473404491962100ef01dc1244923924633cc68c82e119f5248e6878d3905ca33da490cadf0aa62b32472c0532f7632b207ec10d11ca33e407e84a112373aac9d048eb95da282c4c68aa28bc70c8c19483e281fb07cc0fc80fd0fce5c1c2f1841915be2bb4abe8a0a8bc723ac0f981f90402178c3f387ed2e0e2af42b38415150a5d2c4ff8ac11586294c2e48623152e060c992925d00e601ec25193c3156d23ae3f387ed0b8123960f981f901fa222e086888a90af0b4c78e82ce8fe32aec2a98ab68bc703f4086888b0ad21f9c3f686290c7a1fc430b84ef0bc615a431e89d28fe3043467c85d70ad21f9c3f686290c7a184428e848b104e4e840ca844507fa170207ec7e703e61fb4b83810d01fa215c3f88cf90c8e26542e047f18bae003c72e853fabe6502a07ec1f301fa1fb408686290fce14fc00887f1009229cc2e047f189da18a48e3851d1e9a123c83393a08a7f13b43148cf9259612a4bcd41f38fda07cc2f884ed021a18a43f388eb0bbe241403388e50e56403c7a580db20da3fec16789212c12419c3a4853f200616e42588b9302ca41c43f895f3194a11748ff8427123607146268e81134a316c1a781191c5d246e89a83b71316443229fc5690bbe18f429f9617169a4394bca92ab20e1239603385f109da517431488e5238e14749d090671fd6444c3238b0e91cb13b42f8806711ca13b4a2e86290e7e1d1c7fd8521059e402c356906712363faa490c5f109da5174314872b201e3fec16796090d5a419c39f891ba2261a0a475c6290fda23ac48d91c691d71fb447590030b4e089c48248eb815a1fb42f884ed0c525bb4a56874700ce089c67c88eb059d17c62ee9005095217c4271956b2f35246e3a38227247123ae8258b8891cb5bdc77748b789da18a484a488f8ba2223a453c0a3278507ce45381f3116e1f9c3f68b96916f1f9c0f98b1311ca1e4c45b48e5914e07cc3f387ed161922de3f38adf115f113439d89210fc5229e3f381f316262bb456f8a6722861e4c39d89212ead07ce45388af03e65eac534840d215e2ad45528317063a106453490af154a0f4c4b8900f1f4a17d601283d3049652d20f9c10d115e450c85288a70bbe24140839207121e213420c900f03e6298420b873b061229541808e2b0496096c3a4902683e7481c20c89111062242c80a87930f62105ca42916d03e607d42f5817d0b2e17d44ab8a8b155a2a7418b831d07a6286c6378ada8beb07d42ce81f30bea560a457c10d0fda278445388af15762b0c1e787b10f261f7c39d8920915f177c45b8904910b2adc55d88851585229e08687ed0fce089c82591d1114e07b4b70881f157a0f3c85e481f903e5e9a453c72b021a089c0838111053a036c052941d00c6229c13c827f059e1d3437e87430cce2e9424f88af157a2784b038df91bf637dc7758df4915f5e9c00481da914f229c125891b0505229e11387871cb2322c54248a185a635849d048858f621e4c508484986ca3582417ce9d20ce370a415c9b9138626dcabd81d4903f2cb40ed479f817e370a3b3cc7915e21e1a39ecc791e3e05d40a6940a8d6b26d45428a91295e2a4a34bd64521c914f61fd974485830b0461b82bd187d0b0615a82c1190d07b63148ddb304607b405883928a6b02c43148ddb30460e4e024978c83db376c31485211e9a07b42ee85d72bf507b66ed86290a42) (ReplayFast.packedGroup 6 0x16ac82587e703e61fb455e806500d617045618fed08aa10941118a9680d7014c00889050b4e168c8e8904b03e61fb4314863d0e5601ac27690032f36498c7fd824901fe419c3378b9311c62f945f593d880d7019400887ed00a64744bb5888480cb1f9c3f68ac100a7004448285ab0fce07ccb83805307ca3fb422a89a32fbd014e0298011120a16ac8e8904b0fce07cc3f686291dc60cc44c5872b00ca082c9ec861325aa2e4c28d80db00be01a4a8a8fb080cb1f9c771872b00a603a400891d1120a412c0f987ed2e0e18a4212820500722bb45668ab31fc2019448791c71e96043c44c89212e2901965598acd15da1cac06d80651ff61f9456f4039881a00e2032c50f123e127a029c011120a16ac8e8904b0fce07ccb8386292482594463e82090c263b8c4c5872b1e96036c28d93c11712127c96883790cd606041bd4039955e2ad44fe83cb2d59004603b806b03e61f9c3f69707021a18a400880390e56403c8368a7b00a6019413f81e324a20fdc08b80c101fa602c801411783ae0b5a07ec05300721f9c0f987ed2e0e01ac03b872b201e019432a827f021a41b40088a7b058a03f43a6947f050903f61629251084a0a4c8ac81e307ca5c1c314863d0da60b6c305850f0d86045c17c82ff076e03f4bb189ed03fe174c56f8aed271a07b217fd807256d0be608683e3143a05d43b386b4822f5e0c61c86830eaa1de481b811709690b6e28d8beb0ad2545213fcd1d1dde17e413f840d03fe03bc556427faed607fa032c065021a01dc3f381f30fda5c1c45b806b03fe2bb44558ac083ff221420681ff155a45644d141ff8612268c71291590aa62aa20f6cadf15da2b3452196b90aa61cec9e74065821a01dc3f381f30fda5c1c45b806b00ca0f948ac80fdaed6268c34a40658072019407e87e703e61fb4b838077002204340528063116e014c807872b00d618a468e89d50e9a146c369827f09b21204a3a97db0f1e42a40f6974d0d2a1f2c61a8f9083db5dac34a840d15522ab42528553111d06962068a9513fa267455a410f95be2aec2068aac80cb00e4127806481fb1f9c0f987ed2e0e043403580fd189a456450e86b481fb1f9c0f9970700ee0434944801100a600e4836900f14f61cac03580fd2552398439e86e120ed03f63f69707076e09fc07e8d1d0e9903f68ac925107c60fbc73f405380721cac167810d03e6403c008807700d61f9c3f697070632092c08780fd00ca014c491915907c628744058e3080cb00e41258655021a07cc8368011201e29ec39580770fce5c1c052827d00ca4a243a6895f2fb65e54838410f821a07cc01c906d0e56004403b806b0fce1fb4b8384ed116e400c2a293f904922e6c39b873f084a07ec4ca87af2be6404c4918c4d131641c44ff815515861f84486882303da069207ec0390e560b3c125807700d607cc3f387ed2e0e03f41f1915913161fc207ec0390e560b3c3f381f30fda5c1c03580770022403c086906d063203f41258a7b021e1cb4484925128165e5482d97d7143a0b6a087c0390e560b3c3f381f30fda5c1c03580770022403c086906d063203f42b4824b0caa0b4c314863d03f6045c08780a50ce219e4a8e8b21280a248c62688ad03db0d4419e8d20821f1f9c0f987ed2e0e00e439582d3059e092c0fd81170ad20044807810d063201dc836865514f618f40878a490e9a1b0c34184b5206e42a43cd875b194a116208bc5690c5218f400b88090a7e2cac578410f84fa5f6cbbd874c81fb00e41258655021a07cc8368011201e29ec395807700d61f9c3f697070c522e243c381750c16184c2778b3d021e03f4052827d00ca257c3a640fd822e456450e88ad024203f208bc923189a22b41a8834f199d043e3f6970707c609ec1cd874d145e2d0a01cc1f30fce1fb4b83806b00ee17040f1810d0c5207fc38c8039021e191c899811703da3d3456f8acd269a154c83d411783fe01ac01c8969274209bc3a3896d05760ac47098f5505f23cd201cc1ff0e321c8c0f987ed0fce5c1c03580770b8245640f18011021a18a427d863d0e2a402c61390292f1a56fc8998b1f0db6045c8a78f0b050a0f8c51a903f28422e941ae88eb023200e208bc1f30fda1f9cb83806b00ee17040ff87190c5218f4391810d00225e3458f86db2b7e40a461384fb1e4a50845d28747022e014c17f80399992344468c8d1500721aca08bc4fb0a6a1a5c08b85631f3a3e8c13687a301f91a5e7158e271c4a43747114563822e3cec7d04535822a04841538e1685ff0a9c08c8cb883ff07cc3f687e700ee17040f18011021a18a431e86970942148428d823720ce5e4438a86ad1d2615a42eb89ad088a265448c87c507fa1b6c0ff874d0ac62492008c10d0c52003417f80110d2e215c29a8520802304343f381f30fda5c1c03b82ff128e01ac2e081e300220034314863d0e461c647a68969008a011c024851115e23c2c48086db174a0d74475811912ff491c6734969821e2bd24a3c00d205249ec02089179e9a4e8217fc72b05fd23ae65b8cba80ef1b9403b85dd00d607cc3f387ed2e0e04344a387230e8e25a447581ed0bf32bb456085f9141523ae2e0915903c6191c08793a115ea4bcc137804104b2274448b802506460dc46528da50f5e25b415d974b083223aa4b6c96d054e2f524b6cda31b260bac6a74969928e)))) (q (q (ReplayFast.packedGroup 6 0x598c5c540538f62481c4858419121e204c48688b3202a1e4c19d85df033a18e42b385c700a61da4b5683e12b0a13f48c495d302aa0edc23487090286121427f850502b6207443a86d70d6e16840be927d03a20884039812b115226f203bc0390bbe01943f38077021e03f4af1876900a6105c0aa8a8302ae295421c95ab3076242c27590152b86028cb2595d282af177c10b818b210e109449440fd8072177c31380fd0cad045e3138af12436551c83484d120f103f6313806500ee189401c85df042e106407e907115e21d8c08b8439082e310c382907902ad045e20b8a5481fb00e410b91430c7a1f9c01c85df00ee019431282170376045c0c0816b0c4e03f40868011240e105c4878a5511324bdc3838a870f164c0c3ab8a8b0e72014416941818ec61c1421b8c42822f00e40b28c0d02d6085c07e80770bbe01940088c39082e29540ab95ab0e964c2448794ab09c6226408b41578072085c07e810d00ee01940088a552b56243c44c870720d2513c45381179516128cadd410f881a01da07ec0770072177c0ce841722ce26d400494d514aa195c546818b0c0624a4212919280ef00e403287e708c62a443c983c700ee271ca6a96c515ca299c310915d2d2e2e8c56640778fce2a441e387930072177c00895b514ce085c0c586572096186457296972882451a01cc7e701fa00e454880770f2601949218ae508122acc89d81db2e6e271c2eb862707961754bef843718920c2422a8adf207a01443b1946281fb01dc01c87e708c60f2c20b84370d6a0e144cd973703b501de01c87e721ae282a01cc065007201dc3d8862501fa2474087973713ea10e4ad5891310fa106420689fd022e3d446c590c70ec626448658c42822f27ec18a8243181d043e03b8039209603f44d580110832118c11385d70c4e56847ac961b081a27f40ea89a281fb01dc01c810f2e6e03f41e5840d295e26e207ec039021e03f40ea915908aa43843348781016e256a087c03900ee1f9c08740fd80ee00e42eb86270fce069407e810f9336076a07ec0392e6e01dc2eb862707ca26744d189b680ef00e43f38a0b00ee1f9c07e8ab329de076cb9b8309138d03f63f385d70c4e03f42f78aa281fb01dc3f383cb0f260c1418490c71ea2271c0aa87632e6e547c85640778fce0f2c2eb8627120e076ca518ab303c610dc235887710f2434cb5f923b15461ebc0d7403980ca1f9c21b80fd022e188401c8a0b0796171c3c9807715665f8c7f09183121a1b4c45996150ec6102c087407787961e4c0ab903b00ed055e86392a31ea100e6032811701fa10dc02983e102aa1c348638038822f03f421b87e715ca281c3c992070f620f2c2ea890d230622cc36984192c2a1d8c087c24b07a24c4c1bd981d13d503f621b87e701fa2b945038a9f0f260c5490387b10baa060c4b9890d2306096c459882310c21b4c20c961507121d8c187904f02aa06ac0398fb081fb10dc3f3846301fa282c5b78aa3062a060c0878ab31fc24d6c48685c10ec6208c4308bc10712055485b410f8fce282c55185c7062a045c0ed8b6f07ca043cbef89c6821f043c9188ade822f55649e9890703de1d8c187830502aa413a087c10d0c72580c0c185c70ace22cc41188610b425854a4f8bc1206a4704252876d02ae492a07ec437062a5ab2032c7e7002201945698ad72f6203f450183cb086e39e207ecad70b8e105c54485df01fa085c52f8419087256ac73c890b081a0edc1e0901515563dec54d40fd80a6055400490b514be2a6c0c584331251019607e87e700222b5c0328a03082e2a24b6083df25ed019600887e715ae03f431383cb1336297cb20806481fb412c0088ac50ba21f9c56b85d70c4e03f4b30821714be56ac20b890d151222cc0b696c104821d8cac68a9a81fb004450183cb1336297c10d8065a95e26fa029d35108ca4df2008c05300ca00443f689ba80a701943f387ed158203f4029810f0fda019408b8abd02fe1ec40f58181156e17c4be9418182fe1da4311856703d617541e7925d2b0a529425d9612822f03f4087805302fe1e4c3f6915f0f6201944a48aa700265f4a087c7ed00ca043c55e973714b5043e3f680650fce2b042b886290fda03f4032863d021e296cb20821b03c620bc48285a30b563fb463e8425104e5b841f0410f8c521fb403287e7021e590452d410f8ae2170441740fd80ca1fb4561406b8e8e1d2c587928f0b761fea032c06b00ca1f9c0ec406b8fce0194029806b00ef076c182890680d7014c3f3806b00ca18a4b209737246201dc5668ae515be12942b3846324622b7c3c985d50c725d5c48685a103062a8cb6185c080ef1064032406b80ca00443f3807680cb00443f3806500a6067431489c71392207c1e585d5086e4ddcb5689b51386175c206899d1055019639587e701b20194576902b2f55019602987e711aa086c0ed84391b86092c5f340538fce1fb4029806b01fa01946e18a0b082e56844fc406580ca03f6035900f0fda014c00887e728ce5c1c4d889c7139210e4ad58417121624344da9015116610344dc97a5062e03f44e185c70c465ab4ac683b71ef626da07ec915278e00940c68a1a80d71fb402980110fce01aca3380778832271a035c7ed00a61f9c20c8a0a80cb00444d54053802227fca3389ba802307cc3f6970700a627fc0298011120a) (q (ReplayFast.packedGroup 6 0x1fa400f842b151e2a4c02d95af2d4a277a215c1250a4a2a421c4d5c9117217b42f585e92c9d00660c1846b2c6221dc43c887b10be22cc41190ed07121eacaf8868900310fde219846b10ee21ec86990ed2716433a1f0c7631f590e6e2e79107266d0c060588712841b556c9f682ce83eb0434b6641dd80225b3209bc4e90a9a10d40788eb103ea20a42ce942480272a4c09b8a550042004c54181dd003a2a3c2158c0511f63dcc45c861d0c362a445448a8d2c1627e4a718a870aa2531454589b508163b62009ca9307362a4c09b8a55060203ac4da80f1151603a42cc820d13f210e40108013117222ec45e96bd28724054446873708d63bbc80085470a8a0edc5448a87094612c42ff84f50aae133404e91351519004e0108fe3151a004c15b8a88860304dc52a84392a8a22e42f685eb0bd256dc9b042d7abe245d42cb921c841b04dc52a83e12c162a3a09bc20d15020f845478a930f3210cc09b82d713f2173cb378a910f822cdc18986492b1a187424242d7826e078c1068a81152610cc3cc83e1151e0fdc2318213282e5a849198a8b01d21cec7b697571512243c3cf884d060a0c0412d809d08f61fba09bc2d7026e27e216bca93041a2a042318a832316244487683e1151e0fdc2e786490e1618743cf8a88826f2a4c1068a811506462c48890ed07ee0b5c09b861515162444876890d11660f84547820d1502118c2e6958d0fde5404242c76322c62a221fbc9b5041a2a041f08a8f2b722a4a1e7c5cd2a0104de0c58213246243ec5478137150d0836549820d07370074547420d841a2a2c3a789b507362a0c8ac90c901d204bc079864b151202fc6e1891700710e6e1068a8b0e9e26d41cd854d151202fc2058dc287371eec216820d15160f3c4fc85cf07350f3e1068a8b07ee190c1068a8b079e065c01084632536084c5419767134e082c9ec87ef0f762f840058a8916361c9c96a420d952600745478437032e0f3c10684851369083607d82110e5a07841064485890a0f3c1848a870aba3e32242c643032e00842318485151a3f8c45c90d31fc22a0c8ac90c901f6513c1174485ab0212521e7c197004211545498a83079e2a1c1f08a8f090a2a2cac08fe1122243b47f18a8d092b15a42ec94ed0d7a1e6c5aa86e320d51216212845507c22a3c5498a830f76519448890ed14822a4c22a8a830f760f3c54383e1151e1cec2ca8a89004215a42ec8c5f1316122c87a817b0b121dd4277868287ef1d3c4da43e1803a2a4a1e7ca93003a2a4c22a8a830f7610940cb8a8f079e0f84545873b28ca243c488889921da14bc2f3945687c32a0c5499625026f4c1c01094c50eca26d454480fb09da0824b289267026e00921e7ca8f0b962a4c22a8a830f761094320802103f608041d68a8b079e57c47f1876515222a3454484b90ad2516c2768a50879f2a4c22a962515050eb62a8839b9fe651921cad159300a4322194c19708aa4564201840100be0ca442e432db0f60cb21c2c6690a510d761e98bae8663182c27c4319803644ba17fc7c110a90be68a183ce85b70df458a42d7803e5bfa166d445059d0a6e31183ac84ff3b840924249804226ca121c75f0a79088e09796f4807700ecad141ff847243920f9c29b024907be38d870283db1c4c09241db872a54aa0ecc23d0eb21a0a0eac0470596145c07241ab8c4e298a0d2c3d11ef50606ad98ddc82fb54d459a41578ade3112095d5c525764b6401c410f83b627d203bd59726bd01963a0910a80a705fc21c94a5092900e626882d6803b004401c85df00ee014c31396c129aa412c00e8065021e4bdc0b691130c4e177c4bb96612a8e0dcc120967a821f00e41ef8076803b007411b823b2c1a02369d082cc80cb019408786250f6200e403b805320965b043b186270ad2177c008863d086e0234a0a91b5240e242c86187cd0256106438281b705aa3e94028955b24ad04ae2ef8964811b00e403b80530c7a00442ef862722260c5c046812b021e412c0b688370ad24a5c4c1802502fa12ac36c84e3036a055a0bec91909ee1a0a0abc03900a601dc21b80650c4a1ec40b68af12d821d8c88980112faa510c3c79333240a242c861921f0f9904ae31396c10022063c1e992f71fb1043e01c805300ee412c10b94d500ca1f9c008896b138e299c3c98439021e2a8c0c785752fc1043e85789c6811b05b40058015252e2c6404695d104824fc2029c0770072177c3f3846300a625ac087831702565b14110865714ce180ca3c412b807201dc08783170fce014c3c9896b00ca271c0958a67086e085c0c58c7d27ea2b7c0a1cb4f16d904ae3f38053138e01943c984392fc21f9c02989c7021e2b9403b803900ca3f9c4e385c70c4256d485795c9076e2a8c408831d18de513c061932f1599043e23187e700a625ac03b803915663f844888831021e271c0958a6703ba4a42095c0390316085c3f3805308c601dc4b5810f138e2acc21687930bbe019464f86570c06464c095976d235a00fc0b18b6d2fc104ae2319488821f1f9c2ef96c50442299c32b88cb0c060f4cb7f40fd8c024b5a029c0770072177c03287e701fa085c0c5843700a62574087831718fa52045a789c316da314c56d410f80ca00e403b84370fce014c4c740fda28601dc01c80650fce118c008841900a6298cb62800907be092c98b87070e96) (ReplayFast.packedGroup 6 0x61ec0a68f1f043d02462ba812501221bdc3f487350d4e13da1cfc12508a22382152c7d31cd102463f48091054a616a1b8c371158a15744df43718ab6155c4de409188ea1d2c092839f054a15d4b6882ad2c22024402d858108c204ec09f805f008208dc58e80f3258600941b88da50af60aec1588f4e8af758f423d439f8b2e0492152c1250aea0a942ba8125211218a435386950e6a194411b839f12325b44b08813f027602440118087194a0c8c57e92c30af63b1a34ac0410aea049409f96d08ca3049410f8c7b1ada003ca698da508ea2d6c15546298d4e188c328862906da1e12328c6a70c46003c1af83d5066918a607e85f08c4704941ed82588bf304941fe940106be35b42f8c08d024a5064027804b0bdf038c16845eb930602d450c90ff03d1165e1528575824a15d4b6681331e1e1d1c2cb826f1bd5165e09296cd0aea04cc5ff803d1cda165c23a874b0fd20e7c03c84532a31165e943846f134e01e22c0caab08262b5a2bac5750fd25e7c092839f2d9a17ac3f6804701ca02bc8688f270e0a1d2c1439121043211c4011960f04d6016c2c085ef0be2165c3b1825c8be3189457445ef973e104c5be425d84ba0a9c7c78f950f463e0a2bac12517fe17ac3f4839f211217bcb6685752e4601e22f7c6f7127a1a0c02286a3089d15d609287e92d9a17ac7378b2917f601e410c912108ea04f44128451040a113c9ca85748bd7309c092928708e63c6a2f4c361169116264bf82b50b110de61bc8e85043d162649f8ce68af70a9c75b456385760a9c6cc4079824a0b3c04680790faa15ec2b1839f25f213ec28c85170bce01d42c445e782da5cb22c4c57b0ac60b3c04680790faa049497c874b17f62ca42c48c5d024a1c54619819b019b0f6c14180cd0bb2212a2c4c08d073e19cc3388bfb16521f1c7f88ccc8af70b3c03c86a30faa04945fd808d16521e1c3c184bb0eae1d6428c8ccd18aa288c5c5846f07fa3fc22b1c125059e01e43ea8bfb011a2ca42b185750b123154167812516522fec03c87d50fda158c35187630e0a1cd484686190af61604575859798862ba22c0c4252c1e2c022bdc2cf00f21f540928b29011a2fec2b185750b121a8c39a80231cde42342c0857b0b0a186400f87630e0a016c2e6859712ce1ec462187cd084a240cb0788b31daa4e522cbc125059e3c2c2a685570e962b3c8358ae08b130494b668779024a402c58745758d4650349778ccd2111158e09282cf0fda01e45fd808d1652180c30a8563144615d428b972d0b1208a415645898d461c640ec8b4b06e515d604696cd0249158e2b182cf00f21f5409286a30e6a547419d808d015e1d2c072803d17c5158e16780790faa31521f8c08d024a0b449e083f080f3049403c8473055a0f6c03cc2cf00f2023409296cd0e32145c28c874b0fd21fb45fd8b290ac60dec1ba8a2320260fcc23a8229037260422b1d6cd043e158463c9141141e3f92227c37b18f2087a1f8cf632c0d01e62ba83f106f6158c03c43f18aea04945fd808d16520b3c2cb846f06ea1fa43a583f1073e4224227943507420a0a227c44f2a310fc606887190b120fcc1f88ccc8b2f15d4a6d808d0ac60b3c099874b17c516563f48c548b13404c3284575843e158e00f808d024a0cec2b084730559158619d8f1f177231e229fc7c101b903ae07580ef1621080e6ed8e11130231fc101453d962627bc4e745358146127a297ceb3056235ca294c56f0296427212ecf6b04ba3d9a292cc1b17ee15cc61644fd8186271a26cc787299e19ac2b044cd9bb62fac07344bba11253ca25ac6f70d4e1cd223dcd97054e36a2215c2a71b61039e6ed8e3b01ce0a6210fc4850fda087a0f6c6f703d9087e24284cd09b2087c23d808d09fa1fa4a0083fd0a5212ec25a8125085604341148c332d9a518428b852489fb1214238852888f7087c29484d9099a12d424281251d2635b43ff800f08e204941fe940116b20cd43f4861321b1087e29484d9099a12ec25a8485024a0b3c1698e93181239dc333866b0e3a11c4a0084fd0df611ec10f4529899a121409282ad8a920ab415d82b5054e3a343ff8d6e855b3abc15882ad1ae21ffc747452588f62a3a27ec48500f211d425d8c03085511eeb73847a899b121403c84cc89ef05bc09244d19fde19ac7eb44cd890a049427b8e9309a212d4215830709f213f46dc82590cce19a43708713002a02c413582870a4a06e42664525824a0a34b8982ae89fb13dc21584d109760434a568097008e075a27ccf4d001a398a27bc4850fd22a3c25d84f9090a049421584d1021a13f427b847a89fb1214092847102dd13e626884bb096a1214092842b021a11d43f48a8f08f615a42ed84f700722f247a6874b002a453c3fc902689ef309cb6693c70941136625d84b5150629545408c31152511ee25a848505a22d5c2e1847a89a312ec215810d0452121409284d1184e02c438986691cee067a268c485024a10ac18384cd1e9a00346b6816e899b04946b882c31d9512ee25a8a8f150212143f48a931522173425d861f13f2447464e8a82897712d454085cf090a1fa49918a90896b12143f68485092b016c547444d8e7626221c4c44d071110ae215848580262a12219c54d239110ae4da8433085511ee52a8a93224e2a02219c2190fda2a3c00f805b13be2a4a215c9b50fda))) (q (q (ReplayFast.packedGroup 6 0x1e437b856913a5080e1d7800f064e18b42b482a3024a080c03c86f706c243bc19985a508ea0c6c1f7875f053d0d8628b816e866718b42c8814d06c22d140b74203801e18b40928333073e080a199c641001e18b42b4823d024a023428885171dca43bc5dc85ab0f5a0d84871943308ea19cc33c875f0abe18a41028b61027a1d0ca688dea864f0a8c1d7812507ba12541f884750ac2309c03c8e8908a60ccc5d0832727820dea1f8c3af001e125428b85110a320f7416882a3024a0fc403c883907f6215460c81570c2e4f0429243f188de0ebc00784950a2e144428c83dd054604949ec83f110aa20e41fd8e4e892b13dc1eec2a30fda0ebc007847307ba309c24a837b13d60134a5f8580892b04942bd817518f212545d0484d9d5608421eec4730546049403c808d0432158461993c110990cce228845306650c6e23a83ef03e60cca151c3af001e0a8c28c8513297e160427b42a3824a0a8c046831b07af0fec71d431b875e0a8c04686f7024a2f2415f89d285470ebc613800f0a2e0a8c0928b2900f22fec4978c9d199a1f4480942a3803e0494301861302a2215403c808d042a0a8c1eb83dd0635215630a86090c1e180c1fc829e875f04941d782cf087a0fe41fd80390162049416089e3089e01147f28825003e27ac31690da909b0dec10f47dfa3ce1f7a41bc0411ad900ae015924a905713fc569481f9b8214049948fbc8fa71cc43e9436b8b5a15b41b5444d81de11323f1d09d18d91f7e3c389ab13b6267c4e147c58962260a32dc4f50049124e40f865a87ef4d645ca8b74870f0f645dc42f590ca0bd4555861d100a2a9c55a837d2ed225044a287990b9a0f048c783130bda56341fb86891172434c3ef83870fc50bd64028aa7156a1e641be976909262abc2e18fe327b622e445e8ab321a622cc3ef87af05ea5632249c82b1372201455a879906fa5da44a187c5156659bc4fe849313522aa2415c62d100a2a9c55a837d2ed2250c2e6922f06262accac6882b0e4e1d8c88b482f8e4e003a402c7ed15621fa455a805b152a173455991d527b506863e289b9002218b42ec85db155227f45588ab52846068454a83cb00b62a9a3e2c7e9154e004455889430c5a20bc402879f0c2213bc52c9163097e28ec3e28a94905f00443f487270c5a573c417877f223228ec52c80bf2b6520be3f4870a9057433c48890ed166653144fe94e3155105ae0b58bfc905302749e4481f91ba000a40ec0470d420962409c8450541204654b8aa7275e296a405c14b126d1fee0c592e687930f1c1e489fe8ff30f1c1de8a968fe300744e447e1a92224cc86494c68fbb1f7474183571e451f761a383451ccd105620a84848fa728dc2218a448f9b302416947c78176411a3e2c77b0eea051c34147ab8de61f1a3c4c3491ef91d6e69c88b51a6d1cb67fe84d28e532f1415e82b51e611c5e38b87da8d6b15a4276945b28ba29422b1c5630d691c8e02094c28e3b2b04ba58ab915865ec4a75470d808e40ca384ce610e070dcc10f46dd828e1e22361c7c11c811a6e3e787c68ceb2e4456a466d88c2609c10f4651938e5d6c4e44629808a288c316948c8bfb3f9422745f986ea087a177cb7f05dd17c6a109210857f18a415d82bf186d168e16685978dfa1bc4167452188222a9a236c4372d61107602f802480330f2c2e6842f00310d060458024815302a413d827908390cde00892ba8153165c19b804f0ad24aec11b860b0ade17f4054846d06821b94143808f0a4202c4012446d8152165c19b8569257608dc23686e5050d11b6305856f0bfa023c5c985208153165c19b85692576182c2fe85b521020cdc2d685af068211b485580a88b2f16b42d1827104de138a2bac31d11c111b619b83410dba02a21a0c569005223942da834087cf089c9d9822a87ab0f545ec82bd17a10f5615d82c3190d0d0e014834185620a9c5e843378b5a168c26e827d09b50b862b4913c85572f0c15d8c1085532384092422585c21a6a061c2b10cd902461558c61068602441548f8106823e2a048c2ab0ca2371a007c0c3024a15d40488597044a087c844940d011a22846d286a704b20f5400785f10556253c19b4225824a023435382590fb21f542f840c3812215d42cb83e70fd20494844808d0d4e1cd437980c3044a086400f847308e21d2c236896715d111b6046812505761a548b484130bf211b433a46b795460f0c50540c388e2030a2b1c2bb2105030e09284fd011a1fb4061805b08e611b42098a2a81872b5406189c48323158c0c8469585760ac47a44651855635941a08dbc87cf1d2c09285750b2e10ac1f380910d2a19441ea847b0fda11c43f490890bf2087c3c283511b4917e602d812513b21e8c6d28ca911be0eaca92826f048217e21f3c09108e20f9a34dc69b1b1d1ad684182a71b350f9e09285970aea024434a865107aa11ec34b87e90e96422439a86f308da1ad40928bd306fe0f9c54a46b5824a10ac3f4847b2a1e1e8c6d2442b8856367a2fccbbd0e5111b609283fd28024efca87836523d20b4495d80e287ab11b4311985b07aa17e40078d4107f91a6e1538d908d2f158c6d546958d4e19462cb8575011913f627e8ad68c532f4415a8bc68b2f1bdc04885750fba1a9c34d86a30b0304946c68d890f4611cc2bdc57b057e0aec788457b9b520ad46c14461889e) (ReplayFast.packedGroup 6 0xa9c7af4327961e003a190cac3152e112c52d431b863634cc7e184c71f8d0c6e18d8d3109963f1218dc4c514250bc63ba877b0d050b6e16d8aa085530aec65942a3857a0b0c65540c3857a0acc735407f818601fa14fc2d3059e011c6dc893502ad09861538d08847b0b8c70d420f9ce20a9c73d415182a204920abc7eb057a254a0a8c413100901fe03f8fa881870af41538f7680ff0acc7ab40579e9e0ac46d7402f818610aa000c7e9005e04940a8800101623c7462a90d0805f0544000831b024900060928549001e13ec0a8851700d63c6c9438157054e3adc75a800119a2048401784c500ae3a841388eb90d1643741ff8ebd0a4e40fa02bc02f00ae0e0403f8801100641fc44082610cb2121a000c27d04de3ae4750868b09861ae41c086d7119a233c83f8881000209820abc1250a92054400784fb0a2e3b14763874b0e8e3b2476690dd02ae334a0a8c12502a207ce0f982bb05623aba0f9d6d31ae1054609282ab15e60544081806b02de1a9c00786f704fe083c3f6823d0c0244fc9ef81ed03e602dc190423d97d6147423a804f0c45083e09288e10205054609282970207040c76582bb1af5040e1618bd681d70d9451340cda5764744833406b819a0544063806b008e08f40578025024a003c2ca8714819b01ac09280c7001e033442485191dca145c28887ff250e08f414f831d063e20e407582d10052185c84687e91fbd03ae41c800f0a323b9428b812501d60054131871512fa0a8a075c63f0c7a19040928b1b02060b4402d820f01d6271214fc7ed053d00a601482a706a90a7e14f800f00d6031c3ff928705521d1c77742a9824a3ce4023823d015a33e401280bf025e0c8ca73429f818e0494007806b008e4a1c14f80ad1e1e33e405f8fcb05471d2c143429f818e049400780cd00d6309c42485191dca0b4428b874b041e0a7c14bc7e9052d0a7e3f4874700d60494063800f019a212428c8ee50a2e14449438719053e11c4092825d05ce0bc417d8f54853f0b4423a8525053e0a8c1f9853d0c2e1da461742a3a0263144b1786170232304a14fc64108a2404c30b420f841e0a9c7168e230ae6379a107ce151c3a15cc6f2415784de2e9a035c7e9006b01ac2388125018e00d4027800f02ae0d941af80cd0e961fb43a3820f05460c9414f90672c220aa41cf8ce50643044462842a988e20c8214fc2a30ebe055c192856d024a031c00780cd06be00d4035874b08e2144c60b829f05523692151c125018e003c066815706be0d9401a804f00d61d2c3a3820f054611c4063835f06410a8e1f782a2864304946d28125055335e43d1852e841f003c38c850d0a2608f4092832103e60e841d183a5161e2f3c1a182870da224ec2d390f9259501ae063815706be003c11e820f064201aa112c2d10ed2282a107c0c702ae0d7c23a8125006a003c28984fb0e961fb43a38719041e005400d82252026447c19c86730eba0aa45e787e303c202d4777826b050e071c03a8228844b031c0ab80350e961fb43a3820f024a003c1b2835f019a08f41928b0f044a0a5e62a800e844b003c38c823d0a26079c8998475024a143414b92f3020e2d041128bbd0322283422489fa844b09bc0c883270e220aec1124327854e0ac48b7429783ce0494121855f21f2419c05484ab1d0e5e1c271420f801e0d7c23a804f047a083c1928323161e009425982670da20a1c2de808b12fa017c9288228841f049476f8203a3aa06460c88696806b031c0078157052e0d9409280cd05a2038c10180351bb61472101c575024900d6063815706ca049400780cd052e0b44071820f05460fbc0ab80c706ca049400780cd052e0b44071820f054608f435386f70d0617fca2e885506be3d3423a812505a2038c3a387ed0e96003c3828015001a02dc01a82191682494452585ab0b76136c05281d713924e044d589b7142a0f0c101403589f601d423a82d109f608a419980350a7a0c9c628433385a20494b3f8a6713de0ccc2b98e2305763552199cde705763522193c769214a00d67218e471abe394472680350d650a8e19c801b1dbd0a5e3169054841f055c19282a884070a6c7f189f282af003c0638125019a35b4b718d611d2617bc27c8124819b32a43ac83670faa401c749834a818f049410180c7011a00e415f8bc90dee1f5400786a303b22e94121862d13a5031e1018759024a031c06687d5041e11d43328c2700f21144aba87ab02ad083e3ea8363281d033610780c78406049423980c7001e5b3479381330fd208f414486e1208a41dc21e8297229d031e1018759047a049406382cf13c60b0405882a307f60fe438984ef01990a8e063867b059d03363348617070a18b43c140c7840604943ea85190a2e031c41c8b2917f60334666892f2a41033641c80790432049405790110e966042063c125018e21540f18078818f145c28c82030d461f54238960f03b21d2c5d292f9018e179c00283690546162c03c85ab0432033218dcc27033d0a8e41c83fb1999080e1d7800f024a0c9c2b4862d040611c4151864104320c6c04685171dca011451190ef19f21854914431b84060a8c23883af001e0c9c316812510aa0c6c87785ab10990a8e19383af00f20a8c18dc12510aa003c31685690a2e14345e4861707f60aa2151c079024a0f5c19383af001e18b487785a5024a)) (q (ReplayFast.packedGroup 6 0xc1c71082f71c19065610181248323016c1298151046e024448c81078db61d32048c0e302a20ff4092840103ce350c02d83db024a0544071840103ce0ff47a680911b8a094411b89830cba4f7c5bd89d90fd210f40c8801f0116314408381d68323071c35b873b17ea48bc56e40e38fd2016c1af815100d60b4c1fd83f9024a37141ea847100020c740718c17032a07b412382191bb6185c31682af03220b4609281c7089226dc54d83072e410abeb6c83c31451091e07181ed00b60d7c0a8806b024a3714238831d024a071c5fa820283db016c1af83650bb6111437280a3257e417a0cac0e300d60b4c02d836706be0d940a88323024a065400f8c9d2e12176c027844521f2513c3b984fd0a7a11f46a882bd1ab5065602d835f02a201ac0928dc5063a1ada071c12500b60d7c0358dc505a60d940a8831d087e013c356849f2b221b9446b828701461adc092805b06ca10fc356804f093e054418e82d32b22235c1af86e5050e028c039848105a2440c50493251541024609280911b6a0af46ef409185860aec7d3405b8fd2087c02d84530249016e10f819505a21fa4092805b0122112c1238dc48123038c0928e931ac235b400686450f0e04940f6809081c7049474994fb09a2038c27c828c832b06540928519089637143f48e930bf2164402d8c83055e087c2ed841a8bf304947f7866b1fae165602d859188a6087a0cac1250a32112c6e284710fd2054489f8feb032a549410f841b88361ada28cc7e9024a3a4c0a8800f1ac218b42c8950f08e214741fe443f824a0b44824828c84c31e8c181420f841e098468b420f85660af467e40c38186083a207c2a31a2d0eae1d582c321f90eae7cf82bb1bad080e1018190864f17f415982a71f0d080e16182bb1f2106466d582bd1b9105463f4815100b60c9a0a8c1250322054423891d50df505460928be9024a112c0c88dc50fd200040a8820315da08544f88a6684071fa40a886b68323080c0c8425d9cc200d478f4203881e04920c8c82f001e0494225847100d617e410f87190e8e1d2c12e859503225dfc1d5820283232014092815115d22bb44e3805b04de2a8c0eb843f1d56064212ec25d064f0544574425d9072049402d832723aa0972193c05b100a003c28c8517046e049401a862305a21de414a93ef064e478c209826f23aa0c6c56646238c36104c55188f115d917e6035844b024a17e401a87088bfb3d2415e8f6088e311c400040198f2e00622f7c4ed28ba0bc496945818e4e3c1c2c045e78bce39941a38f208bcf0d5c9dd45e38cce19cc36e45af872e0e8438444b3896616fc03686d08b4b13b425880ff0a85162e2dc886e8b031ccc167457b8472099453e436b86d6185a2bac7ed0fe226ea2b9c9990fdd0d0618b83408ac30c144dd452f8ca22712294c0b7040a2fac61e45259bb64b82290c4b710d1144e34e81d888eb0f1c10f427f846e035c068847504fe419a23ac6e51922417c88a8163163109fe00891190fdd071e5758a0d00b644a203cc011096901362048484806b1a8c65480790c8e02345e482bf0dee1f5439a85130a4a148413f803517d61e1c1b78475174a1e0c3a587470a3a246458f875510d201342948ed1163205cc0e3905e806b01e43ea85130a4200d40008471227d1486654807911c2023228ec27f0a39144e6548079011a1bdc3ea86a30e6a0afc5e4851310d24834290858513a51486654874b0a5e0a246548079011a14847558f4d027606e4a1045138a4a144c297c36f1261144e2898525995201e404686f70faa1a8c39a82bf1792161c2c2920d13a5144e654874b0a260a24290cca900f2023437b86a30faa1cd40088fdd02dd144e6548079011a1bdc289809f28421c4a289cca900f2429c04640798faa32a46138b2917f6148428986a30e6a145c3a592f9174a0dbc2bf852f0d461f54290873519521c5403c85248a5f059c0b68677008a2c6c14186cf09b64aa2292c0110faa1fba290c7d50d4619e4379871912f216143c145138e96144c010836f2609144e3ea86a30e6a14646548c2717f62ca434187571446144c03cc07904320002289c7d50d461cd4288c0110fdd14363178e690abe001c0ca8b2886d716bc1b544f78e4e17ec02380e5015e20bc3ff80072d9a08dc39080a90dca4e94050943d1d5a3a542558998892b178c230439f82e64842180cc4d13160e7a156c04704b219a418082ac890f1144b6680112f22121c1178548890f114478e80af2d9a5e4424a8487228215ac0759163080a1702243c451008e33e478e80af2d125b3400884951fba02cc32082371d261ab40b6849f0dca417c05484ab090d12560c596cd08a2011c24a8e930a2a1ab488a88ff093d1256b6680110ad6458c3f7448794a21fba228c2cf00725b340588c7f22c600443f78451007111ce78f85f888df0cac7ad44519e0e02c4228445388362ba2228c5fd089711cc000443d8476150465184b108f910ae3ca83fd03c6117a20ec17f25090ffe2ed91b514f10fce45f876487e329ec63e43dd8d8e55221ebc03d015a1072062c03301890ebe05d8812874b08ac05f822e87472ae46ba8abc873f148456043818ce619ac4cc85e486d316a49724363803a2b9c506877114d10d86576801d15810d5678186828697006c6ed80e718fe079430b41ed824a07b414643339f0a) (ReplayFast.packedGroup 6 0x1f043e7815707a20f7c22c835f0df6405c1fb87d301d21cc44dd83fb13122de421d8b6887f700045b8843b16c90f6e28b804909410b0628b83db05820f862b480a920cd0f6e00085170a1e145430b80071d26278a1e6c3cd1d3e0d6c72943cd86b20d5c72f42ad833e0ab408143c380022dda1dac3451a3d0eb60008948873f47bc82e437f80022b0a1bbc0012405027e04f804c86e70f44125828304ca221c16d41c7838e0d8e26f804c86bf0004213845b0df50cd6535845e864f028c02643238b9615441d6944b0c9906be0f181ae862b000402e430784960a22168c001062a0b4217bc2890372113a16dc24b0fe60b3a168ca97078627fa15bc3cb14710abe0008aba853f095401c404d809a2b3a14bc00108b101ae000845918cd0136035801d009a01ae0008ab6809b01345658297159a01ac216932d0812186c009911915910136026806b80d62aa2026ca011fc2244441890c100020a5c0358aa9159a29740268aa91fc224448768acb055e0a7c50042af9fc22444876890d116619044a6879315961734b0a8fe3236219242058763159218746258ac50d6a1e7c563855513790a7e88c8fe315910a5e0358acb0c3e2304554425b886e0972112c43706125aba035c06b03d60892035ca5d159601ac56789bd086e56e41848383245e11ac54c8acd078e424c009422580d62b2c5678a5d071226f2035cacf15960894035825a84bb1e4c1e58313070611acb0a830507c1096e0008acb14ba10e49178acd097e2a6402e8a3b07b2096c12e80e9025e52840e088b9056e2b1212ec00124ce02743e08a5d129a18fc5658c770a86151495f8737008a43344c18e691591096e000843900ca48bc566894d0bfe13b42798ac5147a187424285ed078e22e4a1c812480d7505c07d9159159e1e4c2e68a011532006421b932306260c14566961507161d8c0358ac8844b2b2c563825b03d608945678acd04ba5d4c562425d8f82458c05f879f0ec6160412e8a9922b243240978ddb038109768a68aca84b72b3c563879314ba091e07888ae845f1da491782298b9a187c23290b2844b08945638a5d04522b3c5658a012eba4cda114cacb0c3e062c5678417002608a454c83d3118248bc554842524a2438494d9621221d08a65678acb0b9a5cba112c01d159d0876000822e843300f40208038842b0004560420380021f043f741ed8ebe1d5c1bc41c79e163c342658588837b50d433641a380021fba0cac1d90f29064600e836315d9056600086750ab62e1a0a8c9d505a5049621c859908d5048e0008ab8822715d43f3801105a64e8458187352b0241a4792951b1b4a0374071c0c7003a5e8a06ec00102461da40ac40c78022007456c40c380020be2048c001082901fe0c4816303a101d6000804c80d718bc7d6405b9bb6148a01ac23704761602018c7891f29008e0008456803f3eec7df85051b81003e4108578800311c400f8000800b378415e8db6800300d4007800100621fb4002805b032a04941ed8a4f04a605444ec80e316f60ff43f482370322024446b8d531232555436485430756008c96182da806b1fb40028001001e1d240c84001800a0004868801f8fd213ec03a8030800300d4092844b053e049401a87e9000a1fb40a8847107fa543c03f940100620004099844b046e0d941928253018601ac3a686db003e24643419507182901ae09280050fda054423883fd0fd2543c225874902ad00d63f6815100d6037200fc031003e049411283270346083a002c7ed08e200d401c812505820b3c08980b102a20014018801f024a112c063913f16f60dcc412851b28ea0d2c9e04035824a112c0638709006a11ca089c47102a2087c018801f024a112c063913f16f6097478f8e61007205d42c3851b191900c609280310896031c3848473006a00e402284a081bb11c41fe403188e200c43f6815080630494018979107fa044c4ec8c83008e094c11b80dd123204941fe806b08961b6c0ab41138062011c11b81250fda39dc335979118660ff429f8595066900c63f6805b04a6054404887c30c2a038c1fe89d906760f943f481ed000204940de8ca90f0615c4114819d00621d1c6d081c702260aec6ec8dcb1aba046445241139c563e4c7d088a5022636d2018c44b024a118c6e28195040608541618f7f006239ea10acda7079a358a018c37f0061080e09282bd024a0aec6b48dbb06fe408443388c8837b016c1298151046e024448c86db01c6181c30681ed0002112c1bb8229036306f495581b1109507b60008125043a08540a880e328120ff46d08001043a054404887c301c60ff402d89d904a2094c10a9409089608dc0928fab167a49442d581ed11ae1984143934d000208740a880e3227e1fa402d8215089604941cf8747052a122c6e28195055e0b4435b41ed800208740a892510b7a16ec02d8215046e094c048891913b2112c0c881c70e961b4413781d7136e26ac1e18fb91f120b9c71941c782a2038c1fe8125012218546d08203038e342c0f64203852e06420f6c19102a2038c1fe805b04a604943f4913f001e14743a580910dfe1c4c00a86151b4208dc48c87c307b627640e38c9d24a217c42de848b0da24a3412d81d7136e26ac4e483b5138d071e0a880e307fa016c1298125046e024448c86151b421bfc389887f13b231440eb826f214a))))) (q (q (q (ReplayFast.packedGroup 6 0x4060088037295601e407187e70e6a1a9c3528eab038d038e02686f70e360234017906915ea131c2b140798fce1d1c01b94ab002256fc03c8c27038e011cbcf86f51e8a151203cc747022615042ff80370fce0b2ca0d8079015a0b2400881b50fe6038c32b812f04462dccb068e7329e60de408086130c2207f4100833108060ce2071c001006e1f9c165941b036a1fcc3a381130a82184403c80ad059252acadf80c1009a1c1400885d70bbe478ca79806901c601147e9948d13d648c46528ca108520c6a071c0010bae177c8f182110caa1f9ca55837b076e038c2ba923100ba32840878b0b1ef1038e32a85df0bae1f9c026801101c508463f3821f02ea1d9c742839115ed06d63a381130a82184c308860b0bfe00dc165941b00f20b2439294ab2b7e06d42d485d70bbe08cc0ba821084670a2433983d12d0d084600087e7043e1e1c180876708de1d820dac001015a1f9c008863d0cae04bc1118b732c1a06d42df81fd044e07240c78709046a518422741b5800219ccb2e875d0f2a0c02089c0370596506c03c87250e3652acadf87470e0a169c25884af0fe6044c3018657025e476a089c4af096216ec3f3941b015a52ac1428289076e06d406a8afd025e09ac8258847022619fa0dac5bb0b4e02b406087e7009a00442ba8fd315e207b4b148653039a038e0da801d01c62b9cbac97851a7506d655e8d67053501e601b94ab0e8e151c2a297a1096212bc2ff86110c2613d4a0d80010fe616e42dd82cb05921c9438d95bf0fce0134008807901aa29b41108289036a227c51a8195060106d608988590cfe2bda089c78706de07640a9407980021fcc2dd85a705960b2439287e70e0a00442ba960d1fa601e4113821102261c2411a9077089d044e00084250fce0edc089879506f20c043b1807100021f9c6df9763003a01ec8d58aa4822700041db84250fce00441c78dbf2772007456c8aed01062b9a03cc0010b76169c3f3870503a20edc03c893106023c0c06ec403084a000410f87e7002236fc9dc801d15b2457493f40798b4e16ec1ef81d0806f004401b803d0e8e00fc03c945f16e641b4651407983ba00fe09681332f4100de03c803f058e01043a387250bf608cc00880dd006e4ce4052928b0962151a01bc0110c4e175c01b89772bc100de000904b044e4004970803703f2184412584030601037601f80410c8e1d1c03c85fb002203748258627038a06d40dc966120e21dcc970950f0c2613d453f40dd807e01e439285fb04661c14125821f01ba007420b8aec81bb191c13c857501ba085c000826f1b7e0c8421288892ac90376000824b16a21e1c342403f80021d1c03c87250bf608cc2ba870500220234028803f20965e8499c805f2082589c0f1809901ba12242128dbe81bb01342648705249e2af411a83b722220a6a01fc08d00a2191c3a380790e4a1c6c2fd82330aea01cc38280110caa194c089803f00864194835809900ce013411a8217076e09cc1e88abd01ba0a6c2418398853700045c7829b17190376000804d0ab2037451f91ab16c5044e089805f2a46476c820847d14e2184432e8098822740042a3854509622754052967300cd01e608987470fce1954329864700f20e949d040798c8e004431e86a7008220dc13c80790e6a0d0c37a958124c642342a28977096207e425d85ea82271d1cbd081130d4e246a089c747046615d43f38011209612ec34287350dee0234017827902261e8c19942338002004491887470fce106c35382330e6a09e403c86f52b020274a3485451e4a04c425d8da500ba043c585423388361a9c32387470e0a1c6c3f38233003a2bb412597aa8467000402087e7246210ecbe7805d026212e42a3854504de1a0c2dd85b909ea08cc22e8429049609e41d9821f1586101c1e1443b800248c452d441b8002191c3a392310e0a023402886f7074a1c9420d813100ba296a20dc08d00a2191c3f3813b097215141108683017a27540498233800215143088547096216e46518997065e1094119821f1586105610a840780023fe44ff4233800208cc6df43a58dee1c4c755800d0036328a1c9c00113fd0d7e000852f13750b060b2862d02d62e4c83140e78002039c393851081cf0b0496a80010582184c1af827f059e1824307860300220e4c0738213190a1d343f79591074a2fe42038beb08b621a48a243a5800209fc789835f0726004416080e704260be2073c001059e182430786030456078c073439384fe067a1afc2c1015e0e4a13fc0011d260b0402486150c2600441af84152ee21524099827f0749105600080110e9a1fbcac89153080d0d7e057978c8583000400890a100020b04474835f1d26004420a86e520ce454c3f74415858223a43a6800106be3a4c00383e1009e1ab4160801105a61bf40d1943d13a50d7e01c82c186be145428b95cf0582105463f82ce882b000428b835f0a2a573c1608011017e1fbc3e086c307f7117421486fa87b700043e787ee86bf0b0400883db046e1ab41af83f79332068a1afc0010022145c16083db2f220d7c74986db07ee1b24363972718661c541fd83d107be0db4243819a87f700043f787cf02ad0fde36d85170e990d7e1ed979107b61ab411b82c100220d7c00086db0ae50d7e00083db0b561ab474982370582145c28780110e9a15cc39b945d0fde) (q (ReplayFast.packedGroup 6 0x18401b810101fe0b4c0088061192a1d0439f825701ba18f4a4882550131040601b810084af0374030805d046e00dc008863d01f21d343f387370e7e1d0464a80fd025e0b4ca48824f049a0a5212ac23704ae095414ac983120103f6918904b20720c540268a5f14d2299c5198a6281c7228c92c40dd80c2004406e80f501c6018402e803701210376030805d006e004438680918e9a354c169406180c202440ee80910aea018402e80370e9a03f411b863d05a6075c1ea8ebb1bb62fac02085bb09622424033409180c2017401b874d0e821cfc3f380fd046e004404882d3027204ec02887131bb60274050865503ce29c4834829504a60372048d77111ca30a411b863d01223364129891880c303f403081e32462017401b874d0e821cfc11b80110c7a093c125824d1202026427a847e8003000421542f380020bca1d1c00107450bbe00082ee8837000438e440780021582202c00109290fee000850c87cf000452643e3800220421e4c0010ff50f0e0008bde86c300041b043b580020f221d9c0010ff10e9e00083e6872b00041ca43a580025daa1ccc00108ed0e460008fdc869700043854339800214b219ac0010b810cce00086f8866300045e54325800228ea190c001084d0c660008ca08603000458342f980022782150c0012e990a6e0008b0484a3000458542498002451211ac001060108ce0008afa846300046fe422d80022d42003c001000d08ae000822c844f000411542118002089a0fec00107c507260008a42836b0004553419b80022afa08dc001152d045e00089ba8227000422e410f8002296a034c00108bd018602e80370e9a1cfc07e8237049e093403085430f8a29c2030c001021e03f402e80370e9a1d0411b8b9d0ada093c48c824d04961cfc3f380110c7a184c27a853900d20144bb881130f0e2d44781845f0802265c197875d00c216fc32a93bd0d0a15d2030c00100c201b40c686ba8227000411b889f2f2a076481b833516f5043e000805d2956028481c9655044d040603382d281fb017401b80110c7a1d343f3873f0e8203f416996eb0542275451085a70b5a12c4254800d0176195c30b95212a9e227c0809231042e15d405281d6820300dc169805100ce088412580dc81fb000401b80112dba03f4b66923107f503f6000824b0fce0c0202ec01100ba579427a80fd0aea09f4c0981d681fb000402e95e509e6184c308860b00221a8411b863d246212e413e8c290272434466c86830fce092c034830080bb1d2402e80fd016e040432b85a724c61c4c1258098820303f402e863d00ce02640fc80ff040204043088ddb13aa095432e8b6a820315042d68827049503f607e803705a503f602e80110157011ca13405d800248c43f380ab025e580402e810f14b5038e02380e48157000401b87e701f248c411b86e504e20044350863d05a60144055827d027e195411086db04f60374a0a889f022e11f412497952a3a076450c8319192658d206ec001043e0d8455e95eb072502ae815825107aa376c1a5843c80f304bc06f40378e9600da034c001080a100c195845e806f00040088037295601e407187e70e8e1c1405586110c2603f43538735058e01a433984af0a8e0374125910104da087c180878b080a100c7eb845f24625db41008a1d0fbd0376257867329561b443ce800100221f9c026824b050e0c043c583b701b901a600080fd002200dca55807901c61f9c3538735058e02ac27a86130c16191c3a3863d0fe601a4125824d050e0c043ca81951e061d74197889f15ee05e401285df25ba12c40e44069849600041808795065e09340128069194503f605584f50c22182c2ff8011006e52ac03c80e30fce18f404687132ea21c941428101013204fc09c82210caa044ca06907701fa2dea089c011113e57141084101806e0a1405585ff0c7a182c03c808d0c225d4427a80112956038c38980510fce1d1c026870502021b340da8289076e046c2eb95c5157a044c241829a823712bc2a38657023619740cd41b5895e151c308860b035e0c740338b7b027e195408d419b895e151c31e85bf096607f40cd8f4700cd046e00084af0402117c3ce86bd074e1b42080c0ab0bfe18f43058079011a1844ba884f5002200dca5580e30e26191c3a387f3064a2dec08d810081fb000407e411b8b4e151c14293132591040600085ff0c7a195c08080fd840203f43cd845e8203023409c854700ce12c48ac93e481fb0004305853b040216fc461845e8157000403c86470fce1d1ca2e854502021c9405589190602092c82940aba8ba01e432387470a8a04043f98541096216e42d387e701560b1c000824b049a0c0407e898306560cbc2018b6d08bd03f63b08ca501fa50543c340ab80021d1c2a281010e4a150425885ad0b76169ca2e80790c8e00dca55804d002218f40468051208202dc1428289083e0e441cb83d1132e100410f802703c602ac08990bf05f2179a089c08d00a252ac026811b036902ae08980ab076a33ba055c4c3015633b41428289068a107c1e8821e836b361469e8caf1a2234ec67586d50461046e046805129560134ac38113036a1b542658f971b9a3cac08d91f2836b0004a55804d011a0144ac381131b9e3e647e7811b05ca15d47a1923105123284174831a822713142638f9d1baa3cbc08d869923e5) (ReplayFast.packedGroup 6 0x354c292429581ce41a2148c6d90099097630086f31332422a12dc6310d861f6a12bc22b0205095610e810284a30db4bb0422d86fa3b04761838f072e3afc75183451d1e09ec16287ff04f23b247578ecb19a61bb434396e50fee1c3a088c13b0222004a09ac1351b02004a111c69109fe220c90041fd862a298a0eec015015a059a0e7cb2917f61f447ed41c9925a3e6a0d7c3d1297106ae36d868282cf5944600405586b20152066d04b0199054e3ad8d348287183461e412b9bb6146a092c4c70099045e0468bc9057e3fd207fc24b03f903f682f804c81bb1db401540aba17646c2052c4a90099004e2ba835f022e27142e680a51392004c21b80ab13560874b05825d136218648648649166e26da055c117139210dc4e285cd014a245406e89b7097e0f044d880ab138203f42368313231e101cac686d307be092c3b182f681fb062c18b814318f9037608b89c52232270c30d89c9086e02943e08915035e0f4c18e89b104563f8c86688b9117622f439d90d32872405444689c126ae3ca491d8125164a01341b885f725fa26fa009c0a5022e27244e2801301ba26ac5f989c30c5e096a06ec11700260f1c4e48793138a173405287c1122a10dc06e831322924c3c4e18763253a038e31781470e2d037608b8013078e02ac4e089c90f2602943e089c5136e12fc4d881e326ce513c4df804d06e245749ba89c30ec618bc1cf40ab822e27243c989c50b9a02943e097532eae26fc486959322c5029608b80a5002610244dc40a59372045c4e280a51386186c46089c8814b045c4e4842d138a0294c3189be814b045c88c89ab08161dfc00389c90f7610b487a85e5009a1854a9c89c5122a46c42a886b5138102662ee804c80cf0a4c1488a6e80bb05b41204051aa021534ba188ba8083105c10f403fad7e20b4b2c401f903e007a01bc011006e010402e80670aea0b3c0288039025a00fc09987370fce02642a185ff01f90266825923109520134180831514be29a4531825101c65752033c067009a043402e8041006e004401c85dd0952596c6a24067821a017402080370022019c04c80970e0d0266020803703ba00e2033c4b7021a5a9c01c406187ca0b3202ed00d009a018402e805100222af43f380670da60dfc055821480cf029402e80990b4e1d04b7587e70b561cdc0208011050a193c32a80fd00ce1f8463e40abaf621da43c980aa8133029404c84b10b5a16ec806804d0e6e018402e8051008218f43f38749050a17449fd931305120dfc11683b721720d8204cc0370082029402e8099246203743a096eb0fce1cfc030823b0c7a1d2414280ff02561e1c357835482571d2498940ff80d224cc135854300da182c5bd83dd0b7d026601b8041007202943a0805d002202647398749050a4c4c13540dda01a0184008812a814b018402e823b00820044052809900ce037407f87e702a60134ac084a90bba567c862900120721b7c3719635271e2e0c23782fc82a701743f3806100a22af401b801106fe1e4c10a97b10ed2496c05541018f822c2206ec05d014a019c0308051006e17fc301862b0a824b842dd804d0ca6082c21280dd0429037e40d8d8702d2009206ec5d1157a0dfc92d958481574c042418122814b029432980a50bfe4b8431586192462018402e8051006e004418a8a6903560a6c128879324b64c02052c041006e0294308803700ba1d34369923100c2014400887e7015640e418a8301157a29a414d82512f625762055c0370fce017402080a51bb600e406a874d0da62754309923100c2014411d80110caa088409793ff157a291c2a38ca30b76128c0558787208a19740a9842502aa08549a8837e815710142308b7b076e10941bf85670c721e4cb5693b714ce05fc0e440a58a8215142d38657025e00e2030c041006e004482585d700c2567c8628749200200e4097942880c3010401b80390c4e1f9c2eb904b00ba014411d8011016246d490d80e504463f4c25c94d500c21d2434795e50a8e328c4ea84b102ce265c10f837f084a1052030c04d0c4e00442e8805d0162486c7e994d50bae46d43f3856900a208ec02080370c7a1d3414287371a3a01845f5926713220a2410f952906fe0edc3d7912b0ed60852030c0b11a3a0044825921b1fa6535491882230972175c31391b501ca184429c8061187202943bc8781110d02962eb8627236a2d14a94814900d20ea481b40618a7218440588d1d0022486c7e994d52462175c31391b50476010424e91f90cd6018410f952906321cf2030c5d70ad218f453a806d206e4ccc1ce917280bb010401b82ce80830104030805d0ca604fc02e865300c200dc16980990206092a020c06100ba180c2ff80370082150c2dd865304120b4c09d806680830104030805d0bfe5174313862b046e00dc02f827d0e9a0244169873f049e092c05b94910d0602643c3899724623c0c03440618022017431392bb0bfe018491b945f2b3d0186008805d0bfe18ac026806128be151439b80a5246204cc18a8a5f14d2299c51981aa814b01742ff8011008e0184a2f8543096216ec2d386272d9a037c052824b04f2283c32981ce80c3018491880ab025e0c54534801d021d02ae030805d0ca604f2030c011008e037c056805d0aea194c14e405d8022018412b80ab00ba00dc06e874c81ff085cb0040dd84ae))) (q (ReplayFast.packedGroup 6 0x5ec303800707621f6a0bdc0bf035606bc472802903925b3442b8fdb0c2209fc0bd40e5808e00a438a80e4835f06ac0149790835702fc0e483d500720b4c6ed8f090fb61f9c35581ab001a02ec12c80070c2d06ae01c81c905a63c243ed8ca91bb600a438982990cf20954632943703960f9c11581e30abd045e61381c6817f02fc048c7270392024408b40bf8e961c9c01480130fce02a40eb80bf2576319410e81259d5607ca05fc01309be02f418582bb05de0492054c72701235b34014c0910e9600a204dc27d022d00a60488029015204cc05f95bf0a2e16d402486a51d5a026c2d984ab17fe17640e4825d19b104ae68284c30996340a068cf711ede131468340bf805202a409980bd054e137c0268091017e034409584c5184e3dc2095cc271edd034609982a7129502fe09982a709be013405f84c30996309c68140bf8266309c68240bd89be013405e80bf05fa344a05fc4c30996344205ec4df017e0132054c0a90392045c04840a9817a02843f380bd01520244323802903921f443ea87270e46137c1b481391ada4aec00380d1213e176430b80b910c5034600381f9044e17841ef90e90bd502f606880910faa02f46d2812b04f21e8c34a847a8257034405e804d15ea132c14a82b0817b02443e88647005207243f380bc81a31f9c06840bf9f3a02fc68a40d1839200a404886470fa200bc05ec0bd214d02fe2628f98817b20dc04e826f000e089c7a681e1015f1a9c37b80bd0e8e0daa048c0af01a202fc04880a1027102fe3f380af01a200e405f8e93274902fe057803904fa04ac0e480d10f9e32a405f82d307aa00a4003836d0efe4aec09c829b2ab6185c0fc82270bc257f2068c0af007202fc0269069041e0344161827d05460eaa095c0af01af0e4416940d189860eaa05fc0af01ce147a057c029026606ac06b80d1059e02bc09580bf059e1f343e78367142e073c65283fd035e01a2095c1ab01a20b3c0e4812a815f034416781ab039202bc095cffd017e073a057c12b01a20b3c40e8a170eee02ba095c0d103561efc3a4950681a306ac0688a170392096c0958c090eee07f407380af0e02146a0fec1ab190a2d4a095c1ab0632072409581ab882a06aa0e7c11308821bea0d5c1c9059e011c472802902663c9c072834b000e33643de87bf0816285c3e780af0552055c12892ba815f1a840d54029805202bc2a440e5859e285c0e487c11ffa0d9c65240af80520aac05790d1033d02be057802905560afc0e48ddb04fe146a057c54900531c9c155840f007a039449e81cf0d4e028413e827928d21ffc003809d015e02cc7938e6f1e1e10f40e487d10faa3f6c1fd85b12782059c01481fc839f07240e7440f8556103c21d443d806a2ffa21dc2ab087656fc890872701ca011c3a581c688770aac20782ab09ee3c6a15ac2b51d2d10ae74d82b51d91109e74c82b51d8d0aae08181c915e607cc1558ff48563137c158804c881f02c47a642b1881e04941588d04881f37541588f7086cf0d9c6dc439183923c243ed43118ce615b452842b38246156c0cd41c98fb218bc31883912576109c0e482b3087a013416184c3041d0b0e49c82bb17b50ace3ec8631084e0e4431792bb03920aa421d90d102661522154c4df009a0a8c86882b3062107263ec862f0c620e4495d842704fa10f4026827103920a8e10784c5081e0a8c154420f88560aec1618f9a839309f402390d11e8a083c3a484c503920af461a443d872210ec317863125764e9221dc7d90c5e18c41c884270c56004c214804d0dca004c214804d2d9a4aec12a80a309bd10a62ae855915a90e463ec82be851b0304b6b828d0722040a213c631084e10a2216d0d10a9110ae6d682bd1ba110a63ec83aa824b37346588dd509be0492213c7d90817102c20ad0d1057d102e4958c62880f190c0d143bf806e068a10acaed042a0e0e00e81a284430884009402b8b9e10bc0c183bf1cea0e0c8c780590d122434488882310c243b42538bc123821934265802a880b092c10f423f81b208fc78282c51e6e0b74707812f1d4908fe67b823f050a1b94370804d25423cf42628f3e87bb338c6ff8ece87632fa460482ce8753092c166439f8bc201321cecec71dfa0b7c75b4371857e00e406c839d28860dc4a2f82cf01625e4c50b832527d625f413b804d2ca2297c532914b0aae37dc1718ea8873b00e415f80d928be0b3c058979301aa285c3a6839d14f60fc4635439d80720dc4192874d0b2e0afc06c945f059e02c4bc9839d1bee3b1c1718ea900c634748f5895b0af6068a1ceca65057e00e406c8a5f0b2e0b3c0588a170aae15340268a61097248dc0d185ff14fa06021b8c2bf0072036416780b110510afe01c82cf057e33c4058839d20210afe167803901620afc02484a10632039215fc2bf08a20e7c1b842bf86e20ea41cf82cf007202c4b668fe50c5a0afa1d4c3a9059e00e4058951b0e250ea616783a901ce376c0bd43a980720b3c05880e500920dc4b66839f8e5213149d2804c873b04cc0cf43719e2a0af478a82b51e590ace26584c31a7e0acc681436189be013466184cb0986330218dc31b06c50d7e2e685c715c5003e2e4800e8683025c1a043558c36485218cc0e71b850c5616e82df19890c063ce83b085fb3e5c2638f9c85ef138402642bf95e25cb410e819e8537) (q (ReplayFast.packedGroup 6 0x2af41bf80c30ede3f8c3c983130f4a22e4369933103e101460d180050042051c02887c1253a1cbc34181ef011f0dfc157805b8f26091a028c1a3028e176c31780050bf6087c010805b00a21d8cb8f858d0fb6134c4cc86ad11a1016e47681b5180a0dfa028c1a3000a17ec3178005004217340f581b506fe4c3ca4288fb076e03a430e812304920b0426994e10116162a018c00513320242017c04f00b64aec356827b006241a42ec82370052001407f802f253a014444b82ff0c12079c4c18a6b2a8501460028bbb110d00be02d92bb04f641a42ec8029005e16cc271402f80b64aec13d90690bb227440148237009e0f8495d90690d5a50f4018805b04a209ec00280ff0fce023c4cc802f182a0bc43ba871f0bb212049f384a9014603047ed809b004a0c940578a6513ea297c53085cf0c3a0142057c1df203a1d32051c2d301021f1c380847d051e47b4085408fa576013c356943d005e305402d827b006241a42ec83e1046e00a4255928f18be572c1d38a6b0332064c0518135011e325405a82a48147013c356943d07c21f3c7ed402fa576013c356943d00b6094401890690bb20f8411b800509ca1e84404802f2b96266433f80918e3e1f6a02dd0690dca08dc35692bb009e50f483485d907c200a402d877f0faa1f3c1438bbb09c60da44e882f10b6602447ed88630e9a16cc2dd901d130621140ef82332045024642082d280b708dc356804f287a00a402d80570fb62664366828680b74aec02786ad287a41a401880050bf6016a040c1d700f304e4009405b846e176400287db0c0e26642558843049600ba018c029009e0f8495d90690d5a50f4018805b182a176411b807903a21dcc2db8189004a024405182d280f302bc95d90690bb201e42d99009066101e60148237009e1ab41f092bb20d250f40188c1500b602bc03c82d30eea1764ae180b30dfa4ccc04040b3809e1ab495d943d0062016c13d874c81031bbc1784079810202b403c4081800a0b140db826d182a09ec02d85d92b86067425b823728fa02cc05c82f116e60434875905f0b661d3480e898300d20c848218081100e21d417680bb1c3208fcb1b82d9047902ee7b282d91e7d02e62ec8bba816700140128a6d2d1e02cc19887cf1cd102be014804f257641a4356943d0062016c2ec8c15046e4de48e781cd011e028e3e783fe811f0b4c23e813480b71f5460a4031a0d21b9401884e5009e1ab4a1e83e1046e00142fd87db0c0e06c44cc4031a576059402790690bb208dc0148031002a23f413d886280634aec88c804f0d5a50f4834935709ca12dc1f08237005200143e4816b00b609ec0d9808f0596033ca1481dd0e5a1f6c7fe801307ba008c19086070f7a266425581c32666054c10f8031069204546f8408f800a04d405b85fb05a5016e11b92bb02d641a401490190b6e016c0478135016a5bc2047c2370f7e1ef437191ae80b74aec83485d900524acc80c823702d6013c356943d26ae139400282cb019e50a405983ff1ffa1efc3de83c908821b8c63382872ae20be46f940298052016c051906880b700a4021805b014647e202dc0290086016c88c80a30935016e00285fb0052028c014922b0c5e41d42c6872d08e500a602180050052015c02d808f212e126c33586a902ea02bc0ba82cf11a60de2057c0a127920b54057821d079a087a057d1950c7a18ac5f68ffd028502a602b8038811f015c0148043000a023c383409b8e722dcc3e7940281231f3c3e3408f8c5e016c01080570052010c00280a1010e12748fc904d14da19ac7fe8133043e118476b85e90799016e02b802900860014003805b093a47e4915866f0e5e46542b4862f0f82023c167902b010e02c453a8370811f5a9c9a68c3d05a9016e02b802900860014050870680af00142fd4029800a17ec014402fad3e3052014d069014200bc83480430d5a50f495d802900ae1f3c57785d90e71015e8348029257609e4009802f09aa176402186ad287a03349e4945f2d1e02cc2a187cf0e7258bc5df8158805341a426a80430d5a50f495d8237288600143ed8c150c0e266401485d9108605241259402805f41a4050906909aa010c356943d25760f84a21802f04f2023c02b877f076a087a02bc01305a60c0c273810105a602dc3a696270ea6077c64c402f8bb208dc00287db182a2664125817102925c9c014c6c70e990016014802f00ae024401780570072001435680bf0432319429a4005805e015c16981c900b60012048c7e704a900160178057007202fc04882791b8a086412c800704fa0b0c1ea82d3142e00a40e487e704aa319404587a3000a1f3c65483670f8e0d0460591ed04ad00161468004812300bc02b80390d5600bc06b805780ae02c405f80292021015e05f802f043200a40e482cf11ca09f402b978d1fb61f3c13c815680af00bc0e48607000e0392017c057005e238202bc0a900ae02fc01487270fce004c214832702f500be04880bf106e02a43238029015e1f9c017834102f500be05780a900521f546d280bf013600bc1a18091106e001c13c87c1002607240f3861701720982057c0bf012220dc003826f0f82026c054864703923d3405d80ae80af015c15d82a71b39026e05480bf0392026a08eccd310da04746b8417b843a07ca072cc090fb502fe05f82bf035602fc0e481af01ca) (ReplayFast.packedGroup 6 0x22f480a88b304822abc8b8831f278207c460f8ab48483001412580a900ae0b3c058877f0c5e06020d0c005049602a40e981511562017430e861b15562abc0d080d90efe5c7c24084ce83a706d40a88ab100ba09045568ab52ece1134ba9873b155638f448890ed1fc64cdc55782150332074a120c0a5048206d40a88ab100ba2ad4bb3829b15561e3439b8e3d122243b47f19337155e08540cc9354853703a40da805d02a22ac42e7819d0c3a192445c954514b203ec10883090ab63b1a120c1b500ba054455885cf04822ab405285470a861cdc2768ab52ece2aac30e9216848305440da805d1562067412080a1038e01e406c8aab2ea62ad214cc0a10279090610880ef0aaa37da117c4ed0455074e00280d903ad059604c865682a32ad400e81b482171da42b387971fd246ac9da88ed00e612f42408927094606aa05dd6bf1019017602e8ab4816b2c9c05a405d93fa017455881510542004401b80af15562cec556405d93fa054402e81d314b1017655a810b038e250c3218151036a01fc54a81650542089491783b7078e0854541961d00ba092c5578fe3117222ec8698891015202ecb98828901822aac2f987b9031105960da8151156a1d3c556410b956a042c5578151036a0a84112922f078e085488c8a82821705440da81651fc622e445d88bd21a640544598ab52d0608bc541821507a600143a79731155a1ebc193824b0216126455541d387122ad20b2c64302ca2a520b4c0a50a8d059603f81b482a305440b2816902c60a640da807f152a02740e389431342092c131829b0545059604e8299036a01fc54a815100ba2abc1e981c7156209041cf8fe31176405412582a3093203645554151836a0a6403f8a9507b22a0c14c81b500fe2a5404e8ab10552059455781511556074c1098a591fc601e445c80e92a8a2ad20e9c18f03a653941cf4151836a105c10a81b702a207020b2c2a9038e0594555862d1b29059604e8299036a01fc54a85db25c6084c52c95c302ca0aa40e382a5049a063c5588943026e2ab4089956104c6009407a807885530a94541809d038e036455580cf049e093414c81b500fe2a54558894305520a1c13182ab155e425ca7283628557176c0b595c285530a6455881c701b22aac30e81b50da606242ab83c7231a1e4c55a42a5813a071c5418299036a01fc54a8ab112860a0414482630da60a8c06c80d5019e2aac012832d0ec606243b283c721610a8e04e81c720a601e202ec5db00b90a6e067802485330884b00862b04a32ad41c181b483fb1aa40d941cf829216fa03fcab100fe56e455a407f956201fc14d821480ff2ac403f8aaf039e27f41c58ab4839f2ac4151807f155e2ac47f188bd1166170c51881cf0426062c0e6807f155e2ac47f188c506fa094455594e505e907361cf809f0399073e558807f155e071c0aa82a513fa07f406c81ce84a306dc8ca8298839f23cc12887630902073a152c5c30f6507f655881fd054712fc52c41fd82aa01fc5578ab11556482c04f839f0546062c10981d306fa0dbc0fe42a382aa2ac49bf8a8283fb07f414c407f85460a944fe81c70bb601fc1be8ab1097e29641098ab123aa2ad414c88710ec607f2152cab100562ad2151c1c71562085411a82a313fa4cdc1cd88b902aa217c40b8763209e0c3c15b42a39562085411a82a3234a2962151c21307be5fba14dcab521be244c20b82f480ff0df41db83b915060274125816d00fe4e5214cc29723250a5605281ae851b22e445e885f116647049078b4684ff0134a3b81aa845702942a1410d821a5b2a070c10d01c104160868104843b04341154211821a087209fc10d0421004e09f8012827704ec009413d827a004a04ac09500250286050801281130224009409f813e004a06cc0d9002504be09780128127024c009421b8436004a043c087002504b6096801281ef03dc00940f981f2004a07dc0fb002503ce0798012819f033c00940d581aa004a099c1330025021604280128427084c00940f581ea004a098c1310025019e1f7806684c31cec19140bb89da02ea12ec40b0755096e661836284b300d4188425783be0ce212ac005071902d622480b484a3170c1aa42498da60d82123c5e325f108fe3ab869a847b1874219423383c60ca2107c67d070907f60028c4a83ef00147ba41f1800a3b9a0f5c3f9075d079e25a82c683c300141c041dd85e60f0a0ebc00521cd07460028fac839f001472241cb800a1a020e4c0050e69071e00283348387001484241b7800a1cca0d9c4b7093d06c625b849a809b138c02641af89b601320d5c4dd00990666245804c8327123c0264095812a01320c4c6e500990286050804c82f712440264159891a01320abc4d700990226044804c82a717640264149895a01320a3c4ab0099050e010868282731e5c42d4135846e2e7208ac0351649042e0028f52820300140d140ffa27e2d7a072c6110c26556c20140d7832607da05fc147000a1f0494e872f03de1a0a05dc0050bf616945c9886a8173016c52f40b58e76470a04ec09d002502be3d880ae8167153c9e240af8fce0852051c7c90345026e02881a30123446400283ad06fe2af48ee861b1fc6046c47d88b907a606d41ae8317063a10940478fa503e2528439b835280a3014408d91dd06fd01460d1821f00a200142fd85cd03d6)))) (q (q (ReplayFast.packedGroup 6 0x32603580b500421a744cc87490022000400280db01a603640db851305e217bc0a181b30cc61d548f280ff032a01a416281f507b2032413b81d280d702d4010869d13320044170800501b6034c06c80010c62087c0db864114f601ac0f18fed07e2083c776819507de041407382c5196a1f7408ec553023901ae05a80210d3a26643a482e10002001406d80d301b206dc02e812105e217bc166819f04f636cc03541218c82001406c8011043e18c40db8021275a13bca83820f051e146c16281df0a4215f45c992dd03b502d6010869d13321d2400882e1000a03640008631043e06dc10e8641016a0a8409084ef2a0e083c147851b058a07ec29085e68243087c00880010d3a0b840108999016a017400280d90e9217bc0df40b5800a036410e86410da61d8c31881e31912083c776850f0a2603fc22a83b30f4e23dc87694c515d62b7405a8aa08003062431881b7000a00843a681eb05e21d0c31f9355238e13b4117819302b207640a180d304b2202c0a280d9000204820a2d1ed028904860f480172ee500060db81eb0e9a18c43a1935502b2076411791c700420bc4008821f26ce07940f1880b00020f5c10e800b024233541a38cc683d718c40db8219275900060db874d03d6001416280db0d56004410f87c900424d9c9aa81ef1306078c0cc81d9196a0874061800118b60edc11641eb843e06dc01085810072165c78c82f126ce07ac1fa880b03c6030c2f34219833249c20ffc21100150446193811083eb087c0ba81db8422395a0eac39f0bb606ca0e7d23d06fd053e010814f14d651820e4c61724ae31620dfc409033f0abc3f2837e833b4afc17b416187be05820c6c18902c30c9c183415f81420624183415b81aa0a7a0a2cb6d045d05062ff92a4826b06340e7411fa2b2103402e411d8aba2b72088c147009904361f2905281cf18bc3ed877505e2221c380852902250386005811f023a0484009407f8142004a03ed77501aa039a03dc1230a960aba033c22515b1010e07d813c8017009c00582cf0e8e0e72016c14920c20132013c00b1d6e3b1c016826d004d00b676380e1005a0934125800b1d6e010c138802680873b740cf81d3050e07fc10f834f067a47f472d402d9d8e002c75b826f004f0b64754400b8016044476380b7001603840cf805f004e524401681050e821d1c01c821904f2092c09a84e71dba087c197833d1da500b6005819f01c2024c01682790496093c76e821f06a20cf41a78eff1da6396c033964c805b1d1c01c40278016067c0708d771dfa018c74c80390066010c7788699004e47cc17284691d5209cc76e402781c2002c0cf8063016e009c77e805f0059018e163827d0e9900b6005819f01c200e408680430489009e0cf805f01c2093404980a9077e0412005c0b100c63b1c07082c505923a6477d802d0016009c06a8045007a0124748807d1cb63374778883b107e20643fe81052ee601fc77e8125057201ec241816080ff52443a0874921924f92016c1411d8e03841648efb058a3a6434980630162308ca2f875100fa33744b0821f005a20d441d91f321362064439825108ce11a41f28ee91dba10841f787cb1da63bfc1b78e5b028a056c464815f0ae212f4a8b807e82833b1c07082c91df60b1474c806309f601f44b0883b107e21cc3fe82b91dfa52441f284210f9200440d1407d86760d641a28357069a3bfc7698e5b1dba0e1cb264063816208ec6108c251d8e074c03180e1007a0cec1628e9906b20d141ab834d1dfe3b4c72d8edd029a076c012865f0afe4182031c0b11bee08ec6138efb1d8e074c07082e305d60b9c10c82c51d523bf47748e9904e6018c13b807d0b465cfc4b080251da60f941be8c47106904360868141016e04420a0c19d21463a646bb823b004a05040e48e5b037e05340b1833f043d0726019835718e9010e0cf8e991aee038435280430e56510cbba946d1df1067e436801281cf004c05080932ee9038607080e7033e07240f9851700fe028478782a71d6e04646f641c9984e3aac088419f81ce040c2a480b11a8604960c4874c81c3039c0708125085a040a092c0e701c200140f381f3031207d405081d306c602b40ea40e19e3605bc0cf80b10dee07240c486a5022e00f407080a081cf039c09282531e36067c37b81c90dc20a72129c0e7024a0a6c08182ad0546011c12997748537039c092800503ce1a9c0f980472eea0a9c75a84c3098a3ae413e8cd0824b001421382bd054e3bec0f38eb681cf039c15e82a705763bec75b8c271aed039e14d812501ce0a8e15e8bab1dea09f42628ce0824b0a8c09281108547145c3a582a70546309c75a42a38986309c75c429b82de067c28b874b05350a76352829b8856130c15a425180ba3a6477d8409081a1a4c4b0883f0ffa1c3c37382cc848b3a64778874b0e8e091434c8ef910a23bf208fcca719a6004c08f8cdc823b0474009424181621d420e9c29d027906d61fe805c8343052413f40ab8aae35fc0ae82eb05f602aa0a8c1af0052013203fc18906c501760a88ab100fe2a0c02e8bf3155e094455a87930c5e015c00281b5078a074c4a1843724da41f44388aad0ec62c5c3ed407f80ba054455885cf00fe0854af888b921a606d4b998ab480ff01740da83cb02a201fc54a83d11562173c0ce8005049602a40d086491176) (q (ReplayFast.packedGroup 6 0x1720c9c32b00b905e618e805c82270f94089417188aa0172011c3e5004505663be800082af438402e40d981b20044080815680bf017c09880f327b200920a1c0791d56050a0abc72b0269053e03c820100250536113807e828f0a4c02e4145800a106410a40d981b200440804143817a0a9c019413f873e027c0d54135805e147a095c4b101f2150a090c21d0015044602e83d907be087c20483e281ff473c01240eb889e07642f3870281b71a9434f874c81a3299455080cda1920172027c84f2a2611ca017c021007100b601c82cf00920902013c0b700be0412010c021049603fc06880272816006c02780eb005e087c1da8011042a087c3b5875101023f0413c8d46804f03fc06880cd004203ac09f86530d5a013c013863d049600bc1f082370b0e5bf4bca92ef23da04440c4802d004a1f1c06d411180225dd207fc33701a103ae125802f01a2033410d8215043e105c073c08f021d0346125802f03450086125802101a1036e652823481a34aec06d862701a2039c60a81bb2c01039e1f086ad009e5dd406d863d03aa092c068802f2f2a04d419384e510364be41ec8237046a01a44e540d18d5a013cbba81892576036c313824b0d5a013cbba8327005e085410f81d5046e0a1cb00804d04424afc3b5808109ca3f041d982351e06034206dc24b005e085410f8417049600bc10a821f0d5a013cbba832703aa08dc0cd84110dd6017408d83d92b86139478180d103120a1a068c26304ca260c4438795074205f2017c001005d023e01b808e810300dc04080c7003a153c57040818246153c1574055881a0852025c08f021d010620682ae80770b14a488080806703441b1400380060a1c0018cf51a1a1d2402a4003806609c407380db195a00ec001880f10a6012c67f8033058e34ac2498d0d060e0104186403b809633fc0738033058e34ac06d8cad0a06349a019c0db195a039c01c872b01d600cc38484730076139441e8d25101e000c2808d2681d7036c01c8d0d19ea1d1c02ac2e51a5900ce0258cff01b600e437b8ce91a1a039c4c28d2308ce1fd406d8cad0066039ca3580551a5234bc362851281b7039c0258cff01b20b241628d2b19d20a243a486931a5a1ba414080eb0f921c3c46c9057118e332c06d8293007626141508d22807733a447a84730076139469240db81ce012c67f82c91a56343416282890e9234b43748ce90d2603ac3e4870f11b621cc14086c50476036c10f842314fa119c23989851a4503ae0258cff01ce0b1414482810d8a0b2469586d301b208ec10a87cb1a5e1a7469387a711da23bc869901501fe036c34181d9043e1c243bc80ea81ff0a4c02e82a1081a073a075c15509ca28944158d2481cf03ac0738cac81d70aec68640e7809633fc68682bd184e34aa025c04b054e3432025c0e70e9234a414480ff1a5e012c06c82cb1a561f2c10a802f1a4a3f541b1404b8516039c3a4828905a603fc69781210096332c1ad81108097012c1b2814d01d6087c0b885db0ed608540db802f2e3d048607f8d2f01ce1d2468d834902230c1c10f40ff8516039c3a48289046e2ecc5d886ab060e093414386cb01fe0b4c378814303b21d543ab8d1b07d601743ca8ca503ca087c037806d068e16fc665857f02f103fe68680ff05ba32f2073c0e71a5903fe0978cd681cf0b7c68640db99d20d6447a85131a5d034609580d080a3087c1e3819b00a2043a05ac1230566153c01b82ae80c70a5c30a86070c1a180437f84cd2c6a30f406d80b1006e039c3f3823f048602d411a806307a20dd2073c08105120e5c14240db8c0e180430a860d187a02c437f963501b6020405481a281b7181c300860d0226065c26680ff0c0e180430a860d187a02c483e80e701b5041eb2488c081ff181c30086150c1a30f400d84cd071e2614b64824b0505039e303860d0c8e1d1c01c827904de54c418083f681b71d34064c057034502d6be08f1880d7556c9f682d28063080c20040278132175c0d940218022068c000c0010db6009c0eb81b703820504000939f0afa125c27886050c160084169874d1a3a1b1c3648b430b7e053c535806916f5009e0008c690cce004410f8631036e001406c80d301b6009c14881470062146c0cc939f1162060402e806b022201340ba821104f23962035c1d502ae0844bd984092fc900c60008c69004e051c14881b70282143c9cf8153035d009e00081b7000a036c06c8667002218c4010811d004e4e7c17083db03fe29e42ed81070d8e1b2406485be804f004400280d9023a036c06980010cce06dc01088b122c615ac01886db0e9a1b1c0358ba903aa0844013406b8542198c85281131c6900c6458800501a600040db85811a3a041a000c631036e008400081e11162458c01887bf0ad61ab41664001836e0084000806b03ae070427782f103fa013c01c406b8002004410f81b7000a0364035874d016a19a427785970e7e0b8408e80e7191206fc02e40e7843a009a064c6410cc642945f840b5836e01ac3a6800501b6000401082f103fa4d543a1406b80421a744cc874905c2000400280db01a6036410f81b7016a01ac06180c90226039c17885ef059a198c852827b1b660ecc71740e78c62044c00280c301a6087c0db84ef2a0e146c16285210bce07740e440c980421a744cc8749036e001406482932a0d) (ReplayFast.packedGroup 6 0x5e40eb818f14ca258c002926f1e52070c7d281e9004a016c0f28add0c2604aa008c001001a089c532896315aa001c001821f078e10d420b821515d61e4c02d8add017e2b8c1af862122621dbc47680d32c3e40f2006c007042628241e585d500062bac31c8793034610dc0068aa10306004410f81eb15c6159c23c88b3104621842d08fe92d262f0425395f909820372008c4370796525c02c890d027222cc4bd400d8002000c0dd8213141206643208ad50392074c0b880fb043e01748bf8e6915c5001e08a810f011e066a001c1c7000e07dc008810d03ee001c008800d0e921d2c36980170006008c504934315d5000e006874b007204cc001821301ca0a02011c00103ee1b4c0118a03165e2b62011c5cd0c3a23043248ae1141a22e41e588950156062200bc061007213cc0978544800f086c01b87e700aa012a001c00d0e960004006827104ea09dc0c4821d0d8a00e4167806101aa033c0ec86790dfe5dd4003801700de098c03696e9037a1c2401a80030fae1afa001c0610cf25ba438481bd03fa00340198039059e1bfc37381d9019e000c109819f004600ec0bb8c9b176a325c61d87c920b100ee1268c810021000e11382d12a221904001861703f63edc7da82231f6500d631e82210436194c32a9511033e40ba003c27504e20874362823904d6009423080350fce194c0038784806b09c413a8239004a1184362826b03ee068c00887d700ea001e2b78007063e185c0a5807080671d14122400d807600cc09980390e8e003200ac1230a9a0aba006c001007600cc0998039011a094c0068725002a5dd40504015806600d401d8133011a00e4129801b001a02a400a8283204e01043d08173146a068a020c001007600cc09980390e4a02340ec81310a8a00d4031856d04a6029c00680a9042a07b40f1833b000e1f1c32986330b1e0104088815280c704cc01c808d04a602a40f180010eae15b400387790f8e194c3194035807600cc0998039011a094c00d80a90c8e03143f99797043e303497c8e84802b00e404682530036003400a87250e3602a4339856d04d60274139803503ee03ac0f181730ef230e40d14035803600340318985049e16bc3e384730b0a05ca019c03b006a19e4339866b00c201ec09780d50e8e00040308c2700ae0a140198ead2eea0524135931303c500ce1b180bd062a00ca01dc03b0fce092c0f1403b8042032c064874d007600cc1f48011021b1024202401180020042065c0a10002092c10f81e308121f9c091837f0336155cc2e4035a83600d40658074806b0004a0d8123006a1fcc3a68245004200ec05e803305a60b74097825b0492392427f8e3e806b00040918671006a1d34030874100420dfc1578b3106c500d602b803503c501ee0868078806b506c03d81f7006a0084165831b029e044a01ac37f00ae0a1404686cb0d9e04bc7568547006a1cec15740cb80f60b6c338825500ae0152062c07b0266092c046407b841e032c03d86fd0d06031410a805704a9031636586c90e821cdc3e480c50042103401ac00102460abc1bf8399166200d2062c7b505061034157837f018a028208ac21b0335031600081231c6e0f4408d407b8002032c0988133041e1d3402b825303ce085400680a7022a010600081d90a8a0cec06281190d1a313c02082eb12ea01ec6ab40419b5e01046a8411982323c5c0208e028233000417582e505d238247028d4d1c0209cc4c28faf0e1211cc2728e06818b083c00080a12eea046434680c51ba6130c6ec4119800201ec799411583b2151419d811101410106295804082230004bba8111022a0bac000807b1fa10456000807b1f3904467058e3f1ab21a6462740cb82221d340658c2700f104460e081e1019e01e203dc40d00f5036600082152f62064455e8393083a043a069c8ed11ee434c8768e3d0c922baa008c12306fe618c0cd4001802200040d14035813206ba000c005036e04d4069800120a20cec318803501b20044088824b0b0206043bf877702b206cc3a68245022a08b4128947f0d625cfc14283df06de594c0ff8211023204746fc8de91dee378a088c0050002092c00281b7026a0004828811101a618c40c081b382b200043bf81b70c6200d436d818914fa06cc9384111802200140db813501a6000419d8631006a03643a6824b0b2e0604122877f0eee056453e811504a21ac4b9f83df06de07fc1088e55023a3b2477b8e8e81cb0f94088403b87ca00ea031c3e500c50176072805c84b353dc02e40bf817e0172018c03100b909561f283a884a70f94a9341bd87ca06f2128c37300b9093e1f282f2849b0f9461e424587ca168a121d17300b908ce119805c84830e5402e423fa18e017206bc0d700b908ee26c805c83a3074402e41c787ca071a11bc3e5066507be0f7805c846b552c02e422fb03601720e1c1c300b908b6443805c843b0f9483e421996d60172107c3e52061080e1f2976683fb0f948ea41f787ca0a820bec17d00b906960d2805c83eb07dc02e41eb84aa017208ac11500b907a6134805c83cb471402e41e387ca08d20f0c3e52921077e53b805c83bb494402e41dba53a01720ecc3e513a9075e18b805c83ab260c02e41d3a12601720e7d08700b907268ac805c83830f9468e41bf8f8601720ddc7c100b9067e1f281e88333078c02e41958802))) (q (q (ReplayFast.packedGroup 6 0x734022816b004a2b6c0b183ed043d010632185cf0c9222e48698e3d0e6e0324092403f80060a6200ac557002900ee01a861d000600ec07d8ae1007e0334812800300fd00fe0008035007603ec570800d086e03cc0358003153a01fc3cc895512b2190430e85570b961d9457c93e32712061445d88bd0be61ebc3db8199042a22444598e69000a2b6c24196932132141a01dc003027500d62a680158006002a006c001001a048c08d804103360054157971906fd005600080150082066c09180030016155c04e8189014a03f200ac001024601040cd861d001a046c0018393002a043c3c888b9117a042441184a700e604f4074803a802b0004020819b0726173c01f80c1075a048c0068003002a00d415780fb000e00f49fb8376806b1d9445e888d1176224445c88950aae18742748035259e142c07487370e0a04f48be874c802b01040cd8003002a00fc1d6800301f6001c1159651007a022432d4041801a046c00187e72096085455e837f00820b44c1b40418002003400187e7042a412c55e8037055e00fc060812311260264020821f06fe0eb404f813d015a010c06196ad08360edc0c6404381ee037a020c00106fe171c08d879702460ecc921841126ee0e4c2128029839e030a00fc001043e015c0548029076609e400f403f801a000c009813b008200dc07d819b007e027c0a640418002000c09d80e9002601cc09182af0082412c55e8531014101060cd8015802a002a01ac3f302b900be0008005020607cc0f3816e8057155c005400d8002000c091800d019a065c1bf802b03361f9c01b904b042a0abc55e879322ae2434459841308222cc4473821f076e057a015c00102461874b9c80150aae03ec104861304550036000810f02460dfc073819b0c3a17b445c90d32982026c1c940078086000e000800d005e000c003802b0c8604bc0e48227021e0dfc091861d0bda22e486980350122562410a402b801a046c003837f00564774087402b80020034015802f02360dfc3cc8007024618741d680cf01aa04bc001821303320e4c59e85cf030610943249719117222f442f88b310460b4495690f1094e48d40c386890982507a01fc00101d2048c08d87651172042444a815d055e03ec087803b888e595a017c02f001a001c01f80a9007601e201fc02b049600d201dc00101d2048c10a837f0c9648bc15780fb018500d6001800d043e00d43b1876b0ede085455e862f03a100d6000800d06fe001c091861d0c86173432488bd1166087c98783b504260142017c09d000202840988073001a001c32180030246089c1c98765039222f408d8823094d005600080148057001420380068033045c0a1400d800e000c00c8213018600349178215000a015c0dd802b00d200bc0eb815b043202141ef824b134241bc13381f5045a072a017c02b000e003400c8213018648bc10a83130006087c275968310e21d8c0e8862f24322a7a015c001000e003400c8213018648bc10a8057142e000c0dd8313005e087c1e39683005621c4569876303b6038a017c019000e003410980c3245e085402b8a17000a000c0eb817902b6070c2fa402b8032084c061800d000e173430e86491172434c71e8737245e085402b83c724b6463a006c0010032084c00385cd000600344b88ae115b229a430e84bf0c922a9445d88bd202a22cc04e83d9080e001405f8ae7034a087c1e3876f145a57b4a72896f02aa1b4c1cf84810339008e1ef8306803300040158ad90056001c01182d100321d9445c8895005e02ac506402f800e00643b288c510fa00ac0118aa5085e303c57080070c861d9445e8823116622e442f8557044e18d407d8a0d077647041718bee8057001c01182d100321e4c015861d0eca155c45c918d21a61b4c21b8007245e38f401a82148047000400c8003000e190c11381990b9a0724120817101d203ec07980f70202008c0178ad1006310dc130402f8f261d942ab88b9117a225486988b302ba2814b9884370796527c3d78fb50da6077c0ca402380022b846388ad8803300040118ad9000e00642e6861d0a9a540445d8891014206241b18481047a142438280c1075600ba011c019000e008cba9802b8002280c0158a9a804700642938003000e190c1138199039208bc1208171025e0404011803b007200c4010874305220d8a01dc0572eb60852018c74d00721a84148803103261a0a00cc001000e190c11385cd000600640e480fb15a2281430e8649117222f486988b315c21e4c21b9205293e38f410a86d3006b1cdc02b874c8033001c00c8a9d140a00ac57040198002001c321822705a2000c2e680fb014a05a42a187370bfe00d456c8aa5141a187400c842f0c920c14050828d031200841b14035806a08540e88763086e21c201ad0d5130d00360008a69026e2b62003c007001a088410d801d14d200dc5068ae1006a175c313803b007e2a9201dc00d000e088410d801d14d21f9c01b8001141a2b8456c821501865eac20c80f100ee0f440af4035800e003400e8221141a0f2c001821b14d21f9c10a863b01b22b9c10f912d02aa00cc0bc841900e100ce0008ad9154a4ee404180990215008e0a3871b05a500463a582be801b001c0068a6500222a84575801788620f04591931505c60b94b2b889d1c7900460d1800d044e000c0088aeb07a6) (ReplayFast.packedGroup 6 0xc184801d01022b8407780090cc63892004c001000600dc00e8ae101de0204063830900124b1c44d8815220a04a40938a0d00e6030410b80e0801300040018037003a1f9c10a80810612026400582170ca628341e5800901762a9408f800d004e517c04682791f0900360a28217042a08040fc840d000215a404c863d00ba185c0df800d020a006c05b815728061e8411d400d8ad2423c0a4879d035605ec0be40098002007400180810016085c50683cb013200dc5708637018e1f9c10a8ae722fe00cc896840d043e05c40e4815502f206d4445823509ce068423e40078002000c00483b707960f1c10f800d001e2b6450695d7117640540a2824b000e1264573911902da0854206823e801f00040068009078e087c1db8003086e48bc10a800500ae092c01c82cf01621d440229295020e08fa006c00100120f1c10f83c1076e000c1688a9b154a575c45d9015028a092c0038499153e44640b6821506f648bc3b182288013000c00488f721da575c00740098012000c321800d0022003caeb88c510fa05140108013044a1d8c00195e714d20334108801515ce5c24b73821f0c5e1dac10a40158ed21dbc10a81d3043d004e001800f2bae231443e81f7224500460088002801b0024001800d0023003caeb88c510fa004400180ed154900461128002801f00040338002801b000c11280010ec6000c3218ad92bae0c24462887d2bce11ac53482030c8206640668211001a087c3b5876f042a2b9c02b8141037639a2006c3d30485002600085cd0006190c98787a70f522b64369878f0b364ee4aeb88c510fa002410f83092bce11ac5348203019a09641e982108013000c0048215061200040018ad92bae231443e88bb202a22e444a89710c8611ac20484252286065c0ee80cd01d20844ad28ae1017e2b9c89b95d509020e7c14a40098c86028a003c18902c1000e000800d0006005400380e900122bac56a800f14ca10e40098019028a0044504935f1066244c71e800b0e6e00c401284ff098a130c670874b19bd00c600080db00f9009666d8ec509960b942348ef31d4e09d476d4011800200640088013001a00540048aeb001e299421c896315aa001c0748003005e03d407c8025239e2b8c0d885c50906002c3c98cdb1d8a5284265846922f100be0008ad515ba524c252873b002d006604e8007025a01cc009800d002a0024575800f14ca10e40748003141205fc2e9935f005e20b441181a7035a05541db88f9078a319c10f8113047d004604980030021004e0018031012a004600980d5008e012415f8011003100c600a8009001e2994575803100b62b72018c00d002a0024575800f14ca10e44b1800701d2000c07a80f900820094504935f105a0424419882310ee244c8a894dd00b205540ea80d71541003e00080150012258c56a8aeb000e03a4006800301f603cc07b8add086e1cec71e890f1132057403f814501aa00949ec800d001e11d4000800f076e001c00a800900060034575843701f62b7439d8e3d121e03a456a889902ba01fc7a2815e801f000400380f701e600540048963004a081c001800d15d610dc07d8add0e7638f4486890f01d22b5444c815d09d214dc2ce859300fe517c251886112164054007803104ae264457186210aee12041b186d3271900c60008003001a0054004800715d610dc07d8add0e7638f4486886101d22b54487889902ba13a429b84a30b3a081c07b80f312c60094007856f1046164c03f8f45040a517c018803504fe0e7c0ba4035800219040a98b430356013436080210b061394106804f205d00c60e681a91411003e2b7864115d605540e6825723da15941878ae31856054ca898aa08013000400380e9001a000c3f380372096007456c821515c22b9c4b887690c4a002453480f301ee00c400980730a62027c04a8a0d00be00941e59273043e095c0aa800f0b3e5a2a018c001000e003400e80030fce08540048a6901e625c420c80d514f6412c573803715c22b64060889302ca180c10580f7004a103420b80cd043e2a9497a8256800f000400a8003000e2b6457587e7006e412c09d821515c22b9c0608893007d001e00a80310f260004006801d12c62b54001803f2ace2b740038093010e00aa018c00d003a00540018a65027a01cc04e80531411005e8c28e3c802b000401a8015002e2b4456c800d006200fa01ac001002a005c5688ad9006a000400684370e7638f448890ed01ee03cc3208951000609847f180a103122b4c00983630ad2054c0248f45004a29ec01093d905120a141cb841e806b000400a801715a202e456c40178002005456c8951001a00d407480fb14be450caa288b91fc60b5c56982150c5e0014a428017173207ac0e881ef1536280c12382f0806b000400a8ad912a20034001813b027a00f4039809d010e280c015805314bd00ae9fb8166802b000c0158035002a1874006800301d2450c01d897114d2002c2ab804118ae2832020c00101f203d4052809f073e04fc009804d009203fc8de403b801a005401a914301d21874001800b0aae02940508189009a17b4020839f117255144fa4035802a00d430e800d14c22b8401d80e92a8a310201dc003005700ac01f40158006005401580a1000d005601d80350c3a0034001895715c210dc00a803f015a03dc0208a050316)) (q (ReplayFast.packedGroup 4 0x1d3436986e10db6463434183b7077a07d410f400d8002001c01b819b02461d9445d9015075a02fc0e983a3043d002e01b80a50346000400780098002001c091800303fe1f9c10a8037055e314c1bf40078002000c004800b085207fc00080090006002c2148309000e1d2c3a481a31f3e09747d087c9001a3c5c0e580a920b202c44148d12801b092c13d821f078e3e12003c001001a087c00880970012000c00584290242062c0038aeb086e2b541848417081208540dd8f8d04660ecc00f8f8528be071411840118002000c1848145017a105c010821500ae00b2006c00d028a008a006c0010012000c00584290612001c1ef800d15420f047c2400d80020f7c04b808b0012000c00584290242001c5758437005e258cb0e806516da07240158ca303721cfc11b8a7d03e1002e000800700122b54001800b0a9e2b740528011001a0624193804c801b0024003800315d60c24504800d120e2992006c009000e28240068aa10006084457583092d760332006c001002200240038ad50006002c2a78add014a2bac18489f7001a0852008c00700122bac0018309073e084450489072d76097c068400b80020024003800b15ba029400181a303fe003e1cf800d83120542005c001000e0024575843715aa000c39d93f50b36005a004c001006e) (ReplayFast.packedGroup 2 0xa000400380b500050016000800706fe048c0018009000a0abc1d2873b0a6622e400583cf0335002e000800702460dfc00180b31132243c0579465084a110c01440058002001c01b819b0016172c091861d00060484004837f075a1e4cb9c80a3042a001402b81ef001a046c22493890e6e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44513 : (runProg 6 (evenMask 217) (s44513,get4 s44513 0) p44513).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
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
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1854 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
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
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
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
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4169 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [6, 24] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 39] [40] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6271 := (m.poolC false [15, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h14 h16 h23 h30 h60 h64 h78 h84 h87 h88 h104 h120 h124 h127 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u20 := (R u84 Z989 84)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s44513 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3351,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z758,(R (R Z4912 u14 14) u78 78),Z758,Z758⟩,⟨(R Z1515 u94 94),(R Z6186 u88 88),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u109 Z2316 109),Z7068,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨(R Z166 u20 20),Z3633,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R (R u84 Z1036 84) u88 88),(R (R Z5115 u14 14) u78 78),(R (R u84 Z1036 84) u88 88),(R (R u84 Z1036 84) u88 88)⟩,⟨Z1731,(R Z6468 u88 88),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z7240,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z347 u87 87),Z3875,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u23 Z1173 23),Z5263,(R u23 Z1173 23),(R u23 Z1173 23)⟩,⟨Z1956,Z6810,Z1956,Z1956⟩,⟨(R u113 Z2726 113),(R Z7388 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z521 43),Z4423,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1362,Z5755,Z1362,Z1362⟩,⟨Z2198,(R Z6934 u88 88),Z2198,Z2198⟩,⟨Z2992,(R Z7641 u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3433,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z821,Z4983,Z821,Z821⟩,⟨(R u30 (R Z1544 u14 14) 30),(R (R Z6270 u16 16) u104 104),(R u30 (R Z1544 u14 14) 30),(R u30 (R Z1544 u14 14) 30)⟩,⟨(R u45 Z2334 45),(R Z7110 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u84 Z186 84),Z3707,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R Z1094 u87 87),(R (R Z5133 u14 14) u78 78),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1782,Z6676,Z1782,Z1782⟩,⟨(R u113 Z2552 113),(R Z7307 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z372,Z4062,Z372,Z372⟩,⟨Z1284,Z5437,Z1284,Z1284⟩,⟨(R Z1993 u104 104),Z6837,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨(R u120 Z2771 120),Z7436,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z573,Z4628,Z573,Z573⟩,⟨Z1397,Z5903,Z1397,Z1397⟩,⟨(R u43 Z2225 43),Z6967,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u60 Z3054 60),(R (R Z7675 u88 88) u104 104),(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3498,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z904 u20 20),Z5015,(R Z904 u20 20),(R Z904 u20 20)⟩,⟨(R u23 Z1586 23),Z6336,(R u23 Z1586 23),(R u23 Z1586 23)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7155,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z247,Z3762,Z247,Z247⟩,⟨(R u30 Z1113 30),(R (R Z5155 u14 14) u78 78),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1847,Z6741,Z1847,Z1847⟩,⟨(R u113 Z2603 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z406,(R (R Z4145 u14 14) u78 78),Z406,Z406⟩,⟨Z1310,Z5596,Z1310,Z1310⟩,⟨(R Z2043 u104 104),(R Z6869 u104 104),(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨(R u120 Z2819 120),(R Z7546 u104 104),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z606,(R (R Z4761 u14 14) u78 78),Z606,Z606⟩,⟨(R u60 Z1420 60),Z6032,(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨Z2242,Z6994,Z2242,Z2242⟩,⟨(R u109 Z3141 109),(R Z7757 u104 104),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z960 u20 20),(R (R Z5066 u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨(R (R Z1624 u87 87) u127 127),Z6418,(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R u49 Z2496 49),Z7191,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z296,Z3818,Z296,Z296⟩,⟨(R u23 Z1153 23),(R (R (R Z5177 u14 14) u78 78) u127 127),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z1887,(R Z6775 u16 16),Z1887,Z1887⟩,⟨(R u120 (R u84 Z2667 84) 120),(R Z7358 u16 16),(R u120 (R u84 Z2667 84) 120),(R u120 (R u84 Z2667 84) 120)⟩⟩,⟨⟨(R Z485 u14 14),(R (R Z4169 u14 14) u78 78),(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1336,(R Z5662 u127 127),Z1336,Z1336⟩,⟨(R Z2074 u56 56),Z6904,(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨Z2942,Z7593,Z2942,Z2942⟩⟩,⟨⟨(R u109 Z659 109),Z4861,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u84 Z1456 84),Z6116,(R u84 Z1456 84),(R u84 Z1456 84)⟩,⟨(R u107 Z2277 107),Z7032,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3372,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z772,(R (R Z4916 u14 14) u78 78),Z772,Z772⟩,⟨(R u30 Z1520 30),(R Z6236 u16 16),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u109 Z2321 109),(R Z7076 u104 104),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z174,Z3649,Z174,Z174⟩,⟨(R (R u84 Z1041 84) u88 88),(R (R Z5119 u14 14) u78 78),(R (R u84 Z1041 84) u88 88),(R (R u84 Z1041 84) u88 88)⟩,⟨Z1755,(R Z6480 u88 88),Z1755,Z1755⟩,⟨(R u49 Z2524 49),Z7255,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z351 u87 87),Z3881,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u23 Z1209 23),Z5270,(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z1965,Z6814,Z1965,Z1965⟩,⟨Z2751,Z7413,Z2751,Z2751⟩⟩,⟨⟨(R u107 Z542 107),Z4450,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1383,Z5762,Z1383,Z1383⟩,⟨Z2202,Z6941,Z2202,Z2202⟩,⟨(R Z2996 u124 124),(R Z7649 u88 88),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3460,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z825 u78 78),Z4989,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u23 Z1574 23),(R Z6280 u16 16),(R u23 Z1574 23),(R u23 Z1574 23)⟩,⟨(R u109 Z2357 109),(R Z7114 u88 88),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3715,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1098,(R (R Z5139 u14 14) u78 78),Z1098,Z1098⟩,⟨(R u107 Z1815 107),Z6718,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2556 113),(R (R Z7314 u16 16) u104 104),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4120 u127 127),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1292,(R Z5453 u127 127),Z1292,Z1292⟩,⟨Z2002,Z6843,Z2002,Z2002⟩,⟨(R u120 Z2775 120),Z7464,(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4732 u127 127),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1404,Z5976,Z1404,Z1404⟩,⟨(R u107 Z2229 107),(R Z6972 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 Z3075 60) u64 64),(R Z7683 u88 88),(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3506,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z5035 u127 127),Z908,Z908⟩,⟨(R u23 Z1590 23),(R Z6356 u88 88),(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R (R Z2458 u16 16) u64 64),Z7163,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z271 u14 14),Z3773,(R Z271 u14 14),(R Z271 u14 14)⟩,⟨Z1131,(R (R Z5159 u14 14) u78 78),Z1131,Z1131⟩,⟨Z1854,(R Z6752 u88 88),Z1854,Z1854⟩,⟨(R u113 Z2613 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4150 u14 14) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u30 Z1314 30),Z5603,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨Z2048,Z6884,Z2048,Z2048⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z7568 u88 88),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z610,(R (R (R Z4767 u14 14) u78 78) u127 127),Z610,Z610⟩,⟨(R u60 Z1429 60),Z6044,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u43 Z2246 43),Z7012,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3158,(R Z7805 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3582,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z982,(R (R (R Z5072 u14 14) u78 78) u127 127),Z982,Z982⟩,⟨(R u30 Z1636 30),(R Z6426 u104 104),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u113 Z2507 113),Z7200,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z300,Z3848,Z300,Z300⟩,⟨(R u23 Z1157 23),(R (R Z5185 u14 14) u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨(R u45 Z1892 45),Z6783,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2682 49),(R (R Z7371 u16 16) u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z499,(R (R Z4181 u14 14) u78 78),Z499,Z499⟩,⟨Z1343,(R Z5671 u127 127),Z1343,Z1343⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6913,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u60 Z2958 60),Z7608,(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z665 u78 78),Z4868,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u30 Z1468 30),Z6128,(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u45 Z2300 45),(R Z7053 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3392,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z776,Z4953,Z776,Z776⟩,⟨(R u30 Z1526 30),(R (R Z6246 u16 16) u88 88),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u109 Z2325 109),Z7091,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z178,Z3672,Z178,Z178⟩,⟨Z1076,(R (R Z5125 u14 14) u78 78),Z1076,Z1076⟩,⟨Z1771,Z6540,Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R Z7296 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z356,Z3885,Z356,Z356⟩,⟨Z1255,Z5293,Z1255,Z1255⟩,⟨Z1979,(R Z6822 u88 88),Z1979,Z1979⟩,⟨(R Z2757 u56 56),(R Z7424 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),Z4546,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1388,Z5769,Z1388,Z1388⟩,⟨Z2206,(R Z6947 u88 88),Z2206,Z2206⟩,⟨(R u60 (R u43 Z3002 43) 60),(R Z7663 u88 88),(R u60 (R u43 Z3002 43) 60),(R u60 (R u43 Z3002 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4997,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1578,Z6296,Z1578,Z1578⟩,⟨(R u109 Z2363 109),(R Z7131 u104 104),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u65 Z226 65),Z3722,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1103 30),(R (R Z5143 u14 14) u78 78),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨(R u107 Z1828 107),(R Z6725 u104 104),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2575,(R Z7321 u16 16),Z2575,Z2575⟩⟩,⟨⟨Z384,(R (R Z4132 u14 14) u78 78),Z384,Z384⟩,⟨Z1301,Z5458,Z1301,Z1301⟩,⟨Z2018,Z6856,Z2018,Z2018⟩,⟨Z2779,(R Z7475 u104 104),Z2779,Z2779⟩⟩,⟨⟨Z592,(R (R Z4751 u14 14) u78 78),Z592,Z592⟩,⟨Z1410,Z5990,Z1410,Z1410⟩,⟨(R u107 Z2234 107),(R Z6977 u88 88),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3108 45),(R Z7706 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨Z87,Z3547,Z87,Z87⟩,⟨(R u84 Z923 84),Z5049,(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1601,(R Z6380 u104 104),Z1601,Z1601⟩,⟨Z2474,Z7170,Z2474,Z2474⟩⟩,⟨⟨Z277,Z3799,Z277,Z277⟩,⟨(R Z1144 u88 88),(R (R Z5165 u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1862,(R Z6766 u16 16),Z1862,Z1862⟩,⟨Z2626,(R Z7343 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4158 u14 14) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u30 Z1320 30),Z5615,(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨Z2054,(R Z6889 u88 88),Z2054,Z2054⟩,⟨(R u49 Z2908 49),(R Z7573 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨Z615,(R Z4783 u127 127),Z615,Z615⟩,⟨(R u84 Z1441 84),(R Z6054 u88 88),(R u84 Z1441 84),(R u84 Z1441 84)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z7018,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R u128 Z3186 128),(R Z7834 u104 104),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨Z139,Z3601,Z139,Z139⟩,⟨(R u84 Z1019 84),(R (R Z5092 u14 14) u78 78),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u128 Z1661 128),Z6440,(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u113 Z2511 113),Z7223,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u23 Z320 23),Z3860,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u23 Z1162 23),Z5211,(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u109 Z1925 109),Z6789,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),(R (R Z7377 u16 16) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R Z4186 u14 14) u78 78) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1353,Z5710,Z1353,Z1353⟩,⟨Z2155,(R (R Z6920 u16 16) u88 88),Z2155,Z2155⟩,⟨Z2965,(R Z7618 u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z747 u16 16),Z4892,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1504,(R Z6148 u104 104),Z1504,Z1504⟩,⟨(R u45 Z2308 45),(R Z7057 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3317⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3417,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z811,Z4979,Z811,Z811⟩,⟨(R u30 Z1534 30),(R Z6264 u16 16),(R u30 Z1534 30),(R u30 Z1534 30)⟩,⟨Z2329,Z7102,Z2329,Z2329⟩⟩,⟨⟨Z182,Z3684,Z182,Z182⟩,⟨(R Z1089 u87 87),(R (R Z5129 u14 14) u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1778,Z6616,Z1778,Z1778⟩,⟨(R u49 Z2532 49),(R (R Z7301 u16 16) u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z363,(R (R Z3980 u14 14) u78 78),Z363,Z363⟩,⟨Z1278,Z5432,Z1278,Z1278⟩,⟨Z1989,(R Z6826 u88 88),Z1989,Z1989⟩,⟨(R u120 Z2763 120),(R Z7429 u88 88),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4588 u127 127),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1392,(R Z5837 u127 127),Z1392,Z1392⟩,⟨(R u43 Z2221 43),Z6963,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u43 Z3018 43),(R Z7668 u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3491,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z5006,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1582,(R Z6304 u88 88),Z1582,Z1582⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7149,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3758,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1108,(R (R Z5149 u14 14) u78 78),Z1108,Z1108⟩,⟨Z1838,Z6735,Z1838,Z1838⟩,⟨(R u49 Z2579 49),(R Z7327 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z4140 u14 14) u78 78),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨Z1306,(R Z5502 u127 127),Z1306,Z1306⟩,⟨Z2034,Z6860,Z2034,Z2034⟩,⟨(R u23 Z2805 23),(R Z7504 u88 88),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨Z602,(R (R Z4757 u14 14) u78 78),Z602,Z602⟩,⟨Z1414,(R Z6006 u104 104),Z1414,Z1414⟩,⟨(R u107 Z2238 107),Z6982,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3119 45),Z7745,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3557,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z934,(R (R Z5062 u14 14) u78 78),Z934,Z934⟩,⟨(R (R Z1620 u87 87) u127 127),(R Z6402 u88 88),(R (R Z1620 u87 87) u127 127),(R (R Z1620 u87 87) u127 127)⟩,⟨(R u49 Z2490 49),(R Z7178 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z289,Z3813,Z289,Z289⟩,⟨(R u23 Z1149 23),(R (R (R Z5171 u14 14) u78 78) u127 127),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1879,(R Z6771 u16 16),Z1879,Z1879⟩,⟨(R u120 Z2660 120),(R Z7354 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z475,(R (R Z4163 u14 14) u78 78),Z475,Z475⟩,⟨(R u30 Z1325 30),(R Z5642 u127 127),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨Z2062,Z6896,Z2062,Z2062⟩,⟨(R u113 Z2928 113),Z7578,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u45 Z631 45),Z4828,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u84 Z1447 84),Z6086,(R u84 Z1447 84),(R u84 Z1447 84)⟩,⟨(R u107 Z2270 107),(R Z7024 u104 104),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u128 Z3198 128)⟩⟩,⟨⟨⟨Z152,Z3616,Z152,Z152⟩,⟨(R u84 Z1029 84),(R (R Z5096 u14 14) u78 78),(R u84 Z1029 84),(R u84 Z1029 84)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6456 u88 88),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z7232 u88 88) u104 104),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z333,Z3864,Z333,Z333⟩,⟨(R u23 Z1167 23),Z5248,(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1939,(R Z6800 u104 104),Z1939,Z1939⟩,⟨(R u113 Z2718 113),(R (R Z7383 u16 16) u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z510 u78 78),Z4319,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1358 u94 94),(R Z5716 u127 127),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2178,(R Z6927 u16 16),Z2178,Z2178⟩,⟨Z2982,Z7630,Z2982,Z2982⟩⟩,⟨⟨Z752,(R (R Z4908 u14 14) u78 78),Z752,Z752⟩,⟨Z1509,(R Z6172 u16 16),Z1509,Z1509⟩,⟨(R u45 Z2312 45),(R Z7063 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3352,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z761,(R (R Z4913 u14 14) u78 78),Z761,Z761⟩,⟨(R Z1516 u94 94),(R Z6188 u88 88),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2317 109),(R Z7070 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨(R Z167 u20 20),Z3635,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨(R (R u84 Z1037 84) u88 88),(R (R Z5116 u14 14) u78 78),(R (R u84 Z1037 84) u88 88),(R (R u84 Z1037 84) u88 88)⟩,⟨Z1742,(R (R Z6472 u88 88) u104 104),Z1742,Z1742⟩,⟨(R u113 Z2521 113),(R Z7242 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z348,Z3876,Z348,Z348⟩,⟨(R u23 Z1174 23),(R Z5267 u127 127),(R u23 Z1174 23),(R u23 Z1174 23)⟩,⟨Z1959,Z6811,Z1959,Z1959⟩,⟨Z2731,(R Z7395 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u43 Z522 43),Z4432,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1365,Z5756,Z1365,Z1365⟩,⟨Z2199,Z6936,Z2199,Z2199⟩,⟨(R Z2993 u124 124),(R Z7644 u88 88),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3434,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z822,Z4984,Z822,Z822⟩,⟨(R u30 (R Z1545 u14 14) 30),(R (R Z6271 u16 16) u104 104),(R u30 (R Z1545 u14 14) 30),(R u30 (R Z1545 u14 14) 30)⟩,⟨(R u45 Z2335 45),(R Z7111 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u84 Z187 84),Z3708,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1095,(R (R Z5136 u14 14) u78 78),Z1095,Z1095⟩,⟨Z1784,Z6696,Z1784,Z1784⟩,⟨(R u113 Z2553 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4070,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1286,Z5438,Z1286,Z1286⟩,⟨Z1994,Z6840,Z1994,Z1994⟩,⟨(R u120 Z2772 120),(R Z7438 u104 104),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z579,Z4644,Z579,Z579⟩,⟨Z1398,Z5956,Z1398,Z1398⟩,⟨(R u107 Z2226 107),Z6968,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u60 Z3067 60),(R (R Z7676 u88 88) u104 104),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3500,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z905 u20 20),Z5019,(R Z905 u20 20),(R Z905 u20 20)⟩,⟨(R u23 Z1587 23),Z6340,(R u23 Z1587 23),(R u23 Z1587 23)⟩,⟨Z2435,Z7156,Z2435,Z2435⟩⟩,⟨⟨Z263,Z3763,Z263,Z263⟩,⟨(R u30 Z1115 30),(R (R (R Z5156 u14 14) u78 78) u127 127),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1849,(R Z6742 u104 104),Z1849,Z1849⟩,⟨(R u113 Z2604 113),(R (R Z7335 u16 16) u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4146 u14 14) u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1311,(R Z5597 u127 127),Z1311,Z1311⟩,⟨(R Z2044 u104 104),(R Z6870 u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R (R Z2839 u87 87) u127 127),Z7547,(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨Z607,(R (R Z4762 u14 14) u78 78),Z607,Z607⟩,⟨(R u60 Z1423 60),(R Z6038 u16 16),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u43 Z2243 43),(R Z6995 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3150 109),(R Z7797 u104 104),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u84 Z970 84),(R (R Z5067 u14 14) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1625,Z6420,Z1625,Z1625⟩,⟨(R u49 Z2499 49),Z7192,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z297 u78 78),Z3823,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u23 Z1154 23),(R (R Z5178 u14 14) u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨(R Z1888 u104 104),(R Z6777 u16 16),(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u84 Z2670 84),(R Z7359 u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨Z488,(R (R Z4170 u14 14) u78 78),Z488,Z488⟩,⟨Z1337,Z5664,Z1337,Z1337⟩,⟨(R Z2075 u56 56),(R Z6905 u88 88),(R Z2075 u56 56),(R Z2075 u56 56)⟩,⟨Z2946,Z7595,Z2946,Z2946⟩⟩,⟨⟨(R u109 Z660 109),Z4863,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R Z1462 u124 124),Z6118,(R Z1462 u124 124),(R Z1462 u124 124)⟩,⟨(R Z2294 u124 124),(R Z7037 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩,(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3375,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z773,(R (R Z4919 u14 14) u78 78),Z773,Z773⟩,⟨(R u30 Z1521 30),(R Z6240 u16 16),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u109 Z2322 109),Z7077,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨(R u84 Z175 84),Z3652,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1042,(R (R Z5120 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1768,(R Z6484 u88 88),Z1768,Z1768⟩,⟨(R u49 Z2525 49),(R Z7281 u104 104),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3882,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1215,Z5271,Z1215,Z1215⟩,⟨Z1967,Z6815,Z1967,Z1967⟩,⟨Z2752,(R Z7417 u104 104),Z2752,Z2752⟩⟩,⟨⟨(R u107 Z545 107),Z4462,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1384,Z5763,Z1384,Z1384⟩,⟨Z2203,Z6942,Z2203,Z2203⟩,⟨Z2997,(R Z7650 u88 88),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3462,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z826 u78 78),(R Z4990 u127 127),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1575,(R Z6284 u16 16),Z1575,Z1575⟩,⟨(R u109 Z2358 109),(R Z7115 u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3716,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1099,(R (R Z5140 u14 14) u78 78),Z1099,Z1099⟩,⟨(R u107 Z1818 107),(R Z6719 u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2557 113),(R Z7315 u16 16),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4122 u14 14) u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1293,Z5454,Z1293,Z1293⟩,⟨Z2006,Z6844,Z2006,Z2006⟩,⟨(R u120 Z2776 120),(R Z7468 u104 104),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z589,(R (R Z4733 u14 14) u78 78),Z589,Z589⟩,⟨Z1407,Z5978,Z1407,Z1407⟩,⟨(R u107 Z2230 107),(R Z6974 u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 Z3077 60) u64 64),(R Z7685 u88 88),(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3517,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z920 84),Z5042,(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1591,Z6360,Z1591,Z1591⟩,⟨(R (R Z2459 u16 16) u64 64),Z7164,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z272 u14 14),Z3774,(R Z272 u14 14),(R Z272 u14 14)⟩,⟨Z1140,(R (R Z5160 u14 14) u78 78),Z1140,Z1140⟩,⟨Z1856,Z6754,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4152 u14 14) u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1317,Z5608,Z1317,Z1317⟩,⟨Z2050,(R Z6885 u16 16),Z2050,Z2050⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7570 u88 88),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z612,Z4772,Z612,Z612⟩,⟨(R u60 Z1432 60),Z6048,(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u43 Z2247 43),Z7013,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u30 Z3176 30),Z7815,(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3583,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z988 u87 87),(R (R Z5089 u14 14) u78 78),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6430,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2508 113),(R Z7215 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u23 Z308 23),Z3854,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u23 Z1158 23),(R (R (R Z5186 u14 14) u78 78) u127 127),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨(R u45 Z1898 45),Z6786,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2686 49),(R Z7372 u16 16),(R u49 Z2686 49),(R u49 Z2686 49)⟩⟩,⟨⟨Z500,(R (R Z4182 u14 14) u78 78),Z500,Z500⟩,⟨Z1347,(R Z5692 u127 127),Z1347,Z1347⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6915,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u60 Z2959 60),Z7610,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨Z724,Z4874,Z724,Z724⟩,⟨(R u30 Z1471 30),Z6132,(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u45 Z2301 45),(R Z7054 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3395,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z808,Z4960,Z808,Z808⟩,⟨(R u30 Z1528 30),(R (R Z6248 u16 16) u88 88),(R u30 Z1528 30),(R u30 Z1528 30)⟩,⟨(R u109 Z2326 109),(R Z7095 u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u84 Z179 84),Z3675,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1077,(R (R (R Z5126 u14 14) u78 78) u127 127),Z1077,Z1077⟩,⟨Z1772,Z6560,Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R Z7297 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z357,Z3886,Z357,Z357⟩,⟨Z1267,Z5296,Z1267,Z1267⟩,⟨Z1986,(R (R Z6823 u88 88) u104 104),Z1986,Z1986⟩,⟨(R Z2758 u56 56),(R Z7426 u88 88),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R u107 Z554 107),(R Z4550 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1389,Z5777,Z1389,Z1389⟩,⟨(R u43 Z2212 43),(R Z6959 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u60 (R u43 Z3005 43) 60),(R Z7664 u88 88),(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3467,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z5000,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1579,Z6298,Z1579,Z1579⟩,⟨(R Z2381 u78 78),Z7134,(R Z2381 u78 78),(R Z2381 u78 78)⟩⟩,⟨⟨(R u65 Z227 65),Z3733,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1104 30),(R (R Z5146 u14 14) u78 78),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨(R u107 Z1830 107),Z6727,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2576 49),(R Z7322 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z390,(R (R Z4137 u14 14) u78 78),Z390,Z390⟩,⟨Z1302,Z5459,Z1302,Z1302⟩,⟨Z2020,(R Z6857 u104 104),Z2020,Z2020⟩,⟨Z2780,(R Z7476 u104 104),Z2780,Z2780⟩⟩,⟨⟨Z594,(R (R Z4753 u14 14) u78 78),Z594,Z594⟩,⟨Z1411,Z5992,Z1411,Z1411⟩,⟨(R u107 Z2235 107),(R Z6978 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3113 45),Z7741,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨Z88,Z3550,Z88,Z88⟩,⟨(R u84 Z924 84),(R (R Z5058 u14 14) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨Z1604,Z6388,Z1604,Z1604⟩,⟨(R u128 Z2477 128),(R Z7173 u16 16),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨Z283,Z3800,Z283,Z283⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z5166 u14 14) u78 78),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,⟨Z1863,(R (R Z6767 u16 16) u88 88),Z1863,Z1863⟩,⟨Z2628,(R (R Z7347 u16 16) u104 104),Z2628,Z2628⟩⟩,⟨⟨Z455,(R (R Z4160 u14 14) u78 78),Z455,Z455⟩,⟨Z1322,Z5623,Z1322,Z1322⟩,⟨Z2056,Z6891,Z2056,Z2056⟩,⟨(R u49 Z2911 49),(R Z7574 u88 88),(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨Z616,Z4802,Z616,Z616⟩,⟨Z1442,(R Z6056 u88 88),Z1442,Z1442⟩,⟨(R u43 Z2251 43),Z7019,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3189⟩⟩,⟨⟨⟨Z141,Z3602,Z141,Z141⟩,⟨(R u84 Z1023 84),(R (R Z5093 u14 14) u78 78),(R u84 Z1023 84),(R u84 Z1023 84)⟩,⟨(R u128 Z1670 128),Z6442,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2512 113),Z7225,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z328,Z3861,Z328,Z328⟩,⟨(R u23 Z1163 23),(R Z5221 u127 127),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨(R u109 Z1930 109),(R Z6794 u88 88),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R Z7378 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z507 u78 78),(R (R (R Z4188 u14 14) u78 78) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1354 u94 94),Z5711,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨Z2175,(R Z6922 u16 16),Z2175,Z2175⟩,⟨Z2971,(R Z7619 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R Z748 u16 16),Z4896,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1505,Z6156,Z1505,Z1505⟩,⟨(R u45 Z2309 45),(R Z7060 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3318⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3418,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z812,Z4980,Z812,Z812⟩,⟨(R u30 Z1537 30),(R Z6266 u16 16),(R u30 Z1537 30),(R u30 Z1537 30)⟩,⟨(R u45 Z2330 45),Z7103,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u84 Z183 84),Z3688,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1090 u87 87),(R (R Z5130 u14 14) u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1779,Z6618,Z1779,Z1779⟩,⟨(R u113 Z2549 113),(R Z7302 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z365,Z4020,Z365,Z365⟩,⟨Z1279,Z5433,Z1279,Z1279⟩,⟨(R Z1990 u104 104),Z6829,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨(R u120 Z2764 120),(R Z7430 u88 88),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z559,Z4592,Z559,Z559⟩,⟨Z1393,Z5855,Z1393,Z1393⟩,⟨(R u43 Z2222 43),Z6964,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3041 107),(R Z7669 u88 88),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3493,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5007,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u23 Z1583 23),Z6318,(R u23 Z1583 23),(R u23 Z1583 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7150,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u65 Z237 65),Z3759,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u30 Z1109 30),(R (R Z5150 u14 14) u78 78),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1840,(R Z6736 u88 88),Z1840,Z1840⟩,⟨(R u49 Z2587 49),(R Z7328 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R (R Z4141 u14 14) u78 78),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1307,Z5588,Z1307,Z1307⟩,⟨Z2035,(R Z6863 u104 104),Z2035,Z2035⟩,⟨(R u23 Z2807 23),(R (R Z7506 u88 88) u104 104),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨Z603,(R (R Z4758 u14 14) u78 78),Z603,Z603⟩,⟨Z1416,(R Z6008 u104 104),Z1416,Z1416⟩,⟨(R u107 Z2239 107),Z6988,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3121 45),(R Z7748 u104 104),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3560,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,(R (R Z5063 u14 14) u78 78),Z936,Z936⟩,⟨(R Z1621 u127 127),(R Z6404 u88 88),(R Z1621 u127 127),(R Z1621 u127 127)⟩,⟨(R u49 Z2491 49),(R (R Z7182 u16 16) u104 104),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z292,Z3814,Z292,Z292⟩,⟨(R u23 Z1150 23),(R (R Z5172 u14 14) u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨(R Z1884 u104 104),(R Z6772 u16 16),(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u120 (R u84 Z2661 84) 120),(R Z7355 u16 16),(R u120 (R u84 Z2661 84) 120),(R u120 (R u84 Z2661 84) 120)⟩⟩,⟨⟨(R Z480 u14 14),(R (R Z4164 u14 14) u78 78),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u30 Z1326 30),(R Z5646 u127 127),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨Z2064,Z6897,Z2064,Z2064⟩,⟨(R u113 Z2930 113),Z7586,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u45 Z633 45),Z4836,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u84 Z1450 84),Z6092,(R u84 Z1450 84),(R u84 Z1450 84)⟩,⟨(R u107 Z2272 107),(R Z7025 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R Z3209 u94 94)⟩⟩,⟨⟨⟨Z159,Z3618,Z159,Z159⟩,⟨(R u84 Z1030 84),(R (R Z5097 u14 14) u78 78),(R u84 Z1030 84),(R u84 Z1030 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6462 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),(R Z7234 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z335,Z3866,Z335,Z335⟩,⟨(R u23 Z1168 23),Z5251,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z1943,Z6803,Z1943,Z1943⟩,⟨(R u113 Z2719 113),(R (R Z7384 u16 16) u104 104),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z511 u78 78),Z4332,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1359 u94 94),Z5741,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨Z2193,(R Z6928 u16 16),Z2193,Z2193⟩,⟨Z2989,(R Z7633 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z753,(R (R Z4909 u14 14) u78 78),Z753,Z753⟩,⟨Z1510,Z6180,Z1510,Z1510⟩,⟨(R u109 Z2313 109),(R Z7064 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z764,(R (R Z4914 u14 14) u78 78),Z764,Z764⟩,⟨(R Z1517 u94 94),Z6220,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2319 109),Z7074,(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z172,Z3639,Z172,Z172⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R Z5117 u14 14) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1749,(R Z6476 u88 88),Z1749,Z1749⟩,⟨Z2522,Z7246,Z2522,Z2522⟩⟩,⟨⟨(R Z349 u87 87),Z3878,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u23 Z1203 23),Z5268,(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z1962,(R Z6812 u104 104),Z1962,Z1962⟩,⟨Z2734,Z7403,Z2734,Z2734⟩⟩,⟨⟨(R u43 Z531 43),Z4440,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1371,Z5759,Z1371,Z1371⟩,⟨Z2200,Z6939,Z2200,Z2200⟩,⟨(R Z2994 u124 124),(R (R Z7646 u88 88) u104 104),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3437,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z823,Z4985,Z823,Z823⟩,⟨Z1572,(R (R Z6272 u16 16) u104 104),Z1572,Z1572⟩,⟨(R u45 Z2337 45),(R (R Z7112 u88 88) u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z189,Z3712,Z189,Z189⟩,⟨Z1096,(R (R (R Z5137 u14 14) u78 78) u127 127),Z1096,Z1096⟩,⟨(R u43 Z1789 43),Z6713,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2554 113),(R Z7312 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R Z375 u16 16),Z4072,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1287,(R Z5442 u127 127),Z1287,Z1287⟩,⟨(R Z1995 u104 104),Z6841,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨(R u120 Z2773 120),Z7442,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4672 u127 127),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1399,Z5960,Z1399,Z1399⟩,⟨(R u107 Z2227 107),Z6969,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7678 u88 88),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3501,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z906 u20 20),(R Z5020 u127 127),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1588,Z6350,Z1588,Z1588⟩,⟨(R Z2456 u64 64),(R Z7158 u104 104),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z268 u14 14),Z3764,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1127,(R (R Z5157 u14 14) u78 78),Z1127,Z1127⟩,⟨Z1850,Z6745,Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R (R Z7336 u16 16) u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4147 u14 14) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1312 30),Z5598,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R Z2046 u104 104),(R Z6871 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨(R u120 Z2867 120),Z7561,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z608,(R (R Z4763 u14 14) u78 78),Z608,Z608⟩,⟨Z1425,(R Z6040 u16 16),Z1425,Z1425⟩,⟨(R u43 Z2244 43),Z6997,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3151 109),Z7798,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3579,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u84 Z971 84),(R (R Z5068 u14 14) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u30 Z1626 30),Z6422,(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u49 Z2505 49),Z7194,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3830,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u23 Z1155 23),(R (R Z5181 u14 14) u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨(R Z1889 u104 104),Z6780,(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u120 (R u84 Z2673 84) 120),(R Z7360 u16 16),(R u120 (R u84 Z2673 84) 120),(R u120 (R u84 Z2673 84) 120)⟩⟩,⟨⟨Z489,(R (R Z4171 u14 14) u78 78),Z489,Z489⟩,⟨Z1341,Z5665,Z1341,Z1341⟩,⟨Z2102,Z6906,Z2102,Z2102⟩,⟨(R u60 Z2947 60),(R Z7606 u104 104),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨(R u109 Z663 109),Z4866,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1466,Z6120,Z1466,Z1466⟩,⟨(R u45 Z2298 45),Z7040,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3376,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z774,(R (R (R Z4920 u14 14) u78 78) u127 127),Z774,Z774⟩,⟨(R u30 Z1523 30),(R Z6242 u16 16),(R u30 Z1523 30),(R u30 Z1523 30)⟩,⟨(R u109 Z2323 109),(R Z7083 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z176,Z3654,Z176,Z176⟩,⟨(R u23 Z1044 23),(R (R Z5121 u14 14) u78 78),(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1769,(R Z6486 u88 88),Z1769,Z1769⟩,⟨(R u49 Z2526 49),(R Z7294 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z353,Z3883,Z353,Z353⟩,⟨(R (R Z1227 u20 20) u56 56),Z5275,(R (R Z1227 u20 20) u56 56),(R (R Z1227 u20 20) u56 56)⟩,⟨Z1975,(R Z6819 u88 88),Z1975,Z1975⟩,⟨Z2754,Z7418,Z2754,Z2754⟩⟩,⟨⟨(R u107 Z547 107),(R Z4466 u127 127),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1385,Z5766,Z1385,Z1385⟩,⟨Z2204,Z6944,Z2204,Z2204⟩,⟨(R Z2998 u124 124),(R (R Z7661 u88 88) u104 104),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3463,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z827 u78 78),Z4992,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1576,(R Z6286 u16 16),Z1576,Z1576⟩,⟨(R u109 Z2360 109),(R Z7116 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u65 Z221 65),Z3718,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u30 Z1100 30),(R (R Z5141 u14 14) u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨(R u107 Z1819 107),Z6721,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2558 113),(R Z7317 u16 16),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z380,(R (R Z4124 u14 14) u78 78),Z380,Z380⟩,⟨Z1296,Z5455,Z1296,Z1296⟩,⟨Z2015,Z6845,Z2015,Z2015⟩,⟨Z2777,Z7470,Z2777,Z2777⟩⟩,⟨⟨(R Z590 u16 16),Z4738,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1408,Z5980,Z1408,Z1408⟩,⟨(R u107 Z2232 107),(R Z6975 u88 88),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u60 Z3078 60) u64 64),Z7693,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3540,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z921 84),Z5045,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨(R u23 Z1592 23),Z6372,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R (R Z2460 u16 16) u64 64),Z7165,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z273 u14 14),Z3793,(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z5163 u14 14) u78 78),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,⟨Z1858,(R Z6758 u104 104),Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R (R Z7340 u16 16) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4154 u14 14) u78 78),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1318 30),Z5609,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨Z2051,Z6886,Z2051,Z2051⟩,⟨(R u120 (R (R Z2889 u88 88) u104 104) 120),(R Z7571 u88 88),(R u120 (R (R Z2889 u88 88) u104 104) 120),(R u120 (R (R Z2889 u88 88) u104 104) 120)⟩⟩,⟨⟨Z613,Z4774,Z613,Z613⟩,⟨(R Z1434 u20 20),Z6050,(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z7016 u104 104),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3179 u64 64),(R Z7820 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3585,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z1017 84),(R (R Z5090 u14 14) u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1657,Z6434,Z1657,Z1657⟩,⟨(R u113 Z2509 113),Z7216,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z309,Z3858,Z309,Z309⟩,⟨(R u23 Z1160 23),(R (R (R Z5192 u14 14) u78 78) u127 127),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u109 Z1918 109),(R Z6787 u104 104),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),(R Z7373 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z501,(R (R Z4183 u14 14) u78 78),Z501,Z501⟩,⟨Z1348,(R Z5701 u127 127),Z1348,Z1348⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z2960 60),(R Z7612 u104 104),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨Z736,Z4881,Z736,Z736⟩,⟨(R u30 Z1473 30),Z6140,(R u30 Z1473 30),(R u30 Z1473 30)⟩,⟨(R u45 Z2306 45),(R Z7055 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3399,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z809,Z4961,Z809,Z809⟩,⟨(R u30 Z1530 30),(R Z6253 u16 16),(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u109 Z2327 109),Z7100,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z180,Z3680,Z180,Z180⟩,⟨Z1078,(R (R Z5127 u14 14) u78 78),Z1078,Z1078⟩,⟨Z1774,Z6612,Z1774,Z1774⟩,⟨(R u49 Z2530 49),(R Z7299 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z359,(R (R Z3978 u14 14) u78 78),Z359,Z359⟩,⟨Z1275,(R Z5306 u127 127),Z1275,Z1275⟩,⟨Z1987,(R Z6824 u88 88),Z1987,Z1987⟩,⟨(R Z2760 u56 56),(R Z7427 u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u107 Z556 107),Z4570,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1390,(R Z5782 u127 127),Z1390,Z1390⟩,⟨(R u43 Z2213 43),Z6960,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u60 (R u43 Z3007 43) 60),(R Z7665 u88 88),(R u60 (R u43 Z3007 43) 60),(R u60 (R u43 Z3007 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3488,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z5001 u127 127),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u23 Z1580 23),Z6300,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7146 u104 104),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3735,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u30 Z1106 30),(R (R (R Z5147 u14 14) u78 78) u127 127),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1833,(R Z6732 u16 16),Z1833,Z1833⟩,⟨(R u49 Z2577 49),(R Z7325 u16 16),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R Z400 u88 88),(R (R Z4138 u14 14) u78 78),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1304,(R Z5463 u127 127),Z1304,Z1304⟩,⟨Z2021,Z6858,Z2021,Z2021⟩,⟨Z2785,(R Z7489 u88 88),Z2785,Z2785⟩⟩,⟨⟨Z596,(R (R Z4755 u14 14) u78 78),Z596,Z596⟩,⟨Z1412,Z5998,Z1412,Z1412⟩,⟨(R u107 Z2236 107),(R Z6979 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3115 45),(R Z7742 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3553,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z926,(R (R Z5060 u14 14) u78 78),Z926,Z926⟩,⟨Z1610,Z6392,Z1610,Z1610⟩,⟨(R u128 Z2480 128),(R (R Z7176 u16 16) u88 88),(R u128 Z2480 128),(R u128 Z2480 128)⟩⟩,⟨⟨Z285,Z3810,Z285,Z285⟩,⟨(R Z1146 u94 94),(R (R Z5167 u14 14) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1867,(R Z6768 u16 16),Z1867,Z1867⟩,⟨(R u60 Z2642 60),(R Z7348 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z459,(R (R Z4161 u14 14) u78 78),Z459,Z459⟩,⟨Z1323,Z5630,Z1323,Z1323⟩,⟨Z2058,Z6894,Z2058,Z2058⟩,⟨(R u113 Z2921 113),(R Z7575 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z617,Z4803,Z617,Z617⟩,⟨(R u84 Z1444 84),Z6070,(R u84 Z1444 84),(R u84 Z1444 84)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z7022 u104 104),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,(R u128 Z3195 128)⟩⟩,⟨⟨⟨Z146,Z3613,Z146,Z146⟩,⟨(R u84 Z1024 84),(R (R Z5094 u14 14) u78 78),(R u84 Z1024 84),(R u84 Z1024 84)⟩,⟨(R (R Z1672 u88 88) u94 94),Z6444,(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R u113 Z2513 113),(R Z7227 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z330,Z3862,Z330,Z330⟩,⟨(R u23 Z1164 23),Z5242,(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u109 Z1931 109),Z6796,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),(R Z7379 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z508 u78 78),Z4216,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1355 u94 94),Z5712,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2176,(R Z6924 u16 16),Z2176,Z2176⟩,⟨Z2978,Z7623,Z2978,Z2978⟩⟩,⟨⟨(R Z749 u16 16),(R (R Z4904 u14 14) u78 78),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1506,Z6160,Z1506,Z1506⟩,⟨(R u45 Z2310 45),(R Z7061 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3320⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3420,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z813,Z4981,Z813,Z813⟩,⟨(R u30 (R Z1540 u14 14) 30),(R Z6268 u16 16),(R u30 (R Z1540 u14 14) 30),(R u30 (R Z1540 u14 14) 30)⟩,⟨(R u45 Z2331 45),Z7105,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u84 Z184 84),Z3690,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R Z1091 u87 87),(R (R Z5131 u14 14) u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1780,Z6620,Z1780,Z1780⟩,⟨(R u113 Z2550 113),(R Z7303 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z366,(R (R Z4050 u14 14) u78 78),Z366,Z366⟩,⟨Z1281,Z5434,Z1281,Z1281⟩,⟨(R Z1991 u104 104),(R Z6833 u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2768,(R Z7432 u88 88),Z2768,Z2768⟩⟩,⟨⟨Z565,Z4596,Z565,Z565⟩,⟨Z1394,(R Z5862 u127 127),Z1394,Z1394⟩,⟨(R u43 Z2223 43),(R Z6965 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3045 107),(R (R Z7673 u88 88) u104 104),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3495,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5012,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1584,Z6320,Z1584,Z1584⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7152 u104 104),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3760,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1110 30),(R (R Z5151 u14 14) u78 78),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1841,Z6738,Z1841,Z1841⟩,⟨(R u49 Z2591 49),(R Z7329 u16 16),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R (R Z4142 u14 14) u78 78),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u30 Z1308 30),Z5592,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2038,Z6864,Z2038,Z2038⟩,⟨(R Z2808 u56 56),Z7539,(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩,⟨⟨Z604,(R (R Z4759 u14 14) u78 78),Z604,Z604⟩,⟨(R u60 Z1417 60),Z6016,(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u107 Z2240 107),Z6990,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3137 109),Z7750,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3561,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u23 Z953 23),(R (R Z5064 u14 14) u78 78),(R u23 Z953 23),(R u23 Z953 23)⟩,⟨(R (R Z1622 u87 87) u127 127),Z6406,(R (R Z1622 u87 87) u127 127),(R (R Z1622 u87 87) u127 127)⟩,⟨(R u49 Z2492 49),(R Z7185 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3816,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u23 Z1151 23),(R (R Z5173 u14 14) u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨(R Z1885 u104 104),(R (R Z6773 u16 16) u104 104),(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u84 Z2664 84),(R (R Z7356 u16 16) u104 104),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨Z483,(R (R Z4166 u14 14) u78 78),Z483,Z483⟩,⟨Z1327,Z5653,Z1327,Z1327⟩,⟨Z2067,Z6898,Z2067,Z2067⟩,⟨(R u113 Z2934 113),Z7589,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u45 Z634 45),Z4839,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1451,(R Z6108 u16 16),Z1451,Z1451⟩,⟨(R u107 Z2273 107),Z7027,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3232 u64 64)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3619,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u84 Z1031 84),(R (R Z5100 u14 14) u78 78),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z6464 u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2517 113),(R Z7236 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z341,Z3868,Z341,Z341⟩,⟨(R u23 Z1170 23),(R Z5257 u127 127),(R u23 Z1170 23),(R u23 Z1170 23)⟩,⟨Z1949,(R Z6806 u88 88),Z1949,Z1949⟩,⟨(R u113 Z2720 113),(R (R Z7385 u16 16) u104 104),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z512,Z4421,Z512,Z512⟩,⟨Z1360,(R Z5746 u127 127),Z1360,Z1360⟩,⟨Z2195,(R Z6930 u16 16),Z2195,Z2195⟩,⟨Z2990,(R Z7635 u88 88),Z2990,Z2990⟩⟩,⟨⟨Z755,(R (R Z4910 u14 14) u78 78),Z755,Z755⟩,⟨(R Z1513 u94 94),Z6182,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u109 Z2314 109),(R Z7065 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3359,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z767,(R (R Z4915 u14 14) u78 78),Z767,Z767⟩,⟨Z1518,Z6226,Z1518,Z1518⟩,⟨(R u109 Z2320 109),Z7075,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u84 Z173 84),Z3641,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R (R u84 Z1040 84) u88 88),(R (R Z5118 u14 14) u78 78),(R (R u84 Z1040 84) u88 88),(R (R u84 Z1040 84) u88 88)⟩,⟨Z1754,(R Z6478 u88 88),Z1754,Z1754⟩,⟨(R u49 Z2523 49),Z7249,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R Z350 u87 87),Z3880,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u23 Z1204 23),Z5269,(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z1964,Z6813,Z1964,Z1964⟩,⟨Z2742,(R Z7411 u88 88),Z2742,Z2742⟩⟩,⟨⟨(R u43 Z532 43),Z4445,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1382,Z5761,Z1382,Z1382⟩,⟨Z2201,(R Z6940 u104 104),Z2201,Z2201⟩,⟨(R Z2995 u124 124),(R Z7648 u88 88),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩⟩,⟨⟨⟨Z35,Z3439,Z35,Z35⟩,⟨(R Z824 u78 78),Z4986,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1573,(R Z6276 u16 16),Z1573,Z1573⟩,⟨(R u109 Z2356 109),(R Z7113 u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z194,Z3713,Z194,Z194⟩,⟨(R u30 Z1097 30),(R (R Z5138 u14 14) u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z1807,(R Z6715 u16 16),Z1807,Z1807⟩,⟨(R u113 Z2555 113),(R Z7313 u16 16),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4088,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1290,Z5443,Z1290,Z1290⟩,⟨Z1996,(R Z6842 u104 104),Z1996,Z1996⟩,⟨(R u120 Z2774 120),Z7451,(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4692 u127 127),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1403,(R Z5968 u16 16),Z1403,Z1403⟩,⟨(R u107 Z2228 107),(R Z6971 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7682 u88 88),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3505,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z907 u20 20),Z5023,(R Z907 u20 20),(R Z907 u20 20)⟩,⟨(R u23 Z1589 23),Z6352,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R Z2457 u16 16),(R Z7161 u104 104),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z270,Z3765,Z270,Z270⟩,⟨Z1128,(R (R Z5158 u14 14) u78 78),Z1128,Z1128⟩,⟨Z1853,(R Z6748 u16 16),Z1853,Z1853⟩,⟨(R u113 Z2612 113),(R (R (R Z7337 u16 16) u88 88) u104 104),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4148 u14 14) u78 78),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u30 Z1313 30),Z5599,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R Z2047 u104 104),(R Z6872 u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z7567 u88 88),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z609,(R (R Z4766 u14 14) u78 78),Z609,Z609⟩,⟨(R u60 Z1426 60),Z6042,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u60 (R u43 Z2245 43) 60),Z6999,(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R Z3153 u127 127),(R Z7803 u104 104),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3581,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u84 Z972 84),(R (R Z5071 u14 14) u78 78),(R u84 Z972 84),(R u84 Z972 84)⟩,⟨(R u30 Z1627 30),Z6424,(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u113 Z2506 113),(R Z7196 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3843,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u23 Z1156 23),(R (R (R Z5182 u14 14) u78 78) u127 127),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z1890,(R Z6781 u88 88),Z1890,Z1890⟩,⟨Z2681,(R Z7370 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z495,(R (R Z4172 u14 14) u78 78),Z495,Z495⟩,⟨Z1342,Z5670,Z1342,Z1342⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6907,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u60 Z2949 60),Z7607,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4867 u127 127),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u30 Z1467 30),(R Z6124 u88 88),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u45 Z2299 45),(R Z7041 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3378,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z775,Z4924,Z775,Z775⟩,⟨(R u30 Z1524 30),(R Z6244 u16 16),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u109 Z2324 109),Z7087,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u84 Z177 84),Z3656,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1067,(R (R Z5122 u14 14) u78 78),Z1067,Z1067⟩,⟨Z1770,(R Z6488 u88 88),Z1770,Z1770⟩,⟨(R u49 Z2527 49),(R (R Z7295 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z354,Z3884,Z354,Z354⟩,⟨Z1254,(R Z5276 u127 127),Z1254,Z1254⟩,⟨Z1976,(R Z6821 u88 88),Z1976,Z1976⟩,⟨(R Z2756 u56 56),Z7419,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u107 Z548 107),Z4529,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1387,(R Z5767 u127 127),Z1387,Z1387⟩,⟨Z2205,Z6946,Z2205,Z2205⟩,⟨Z2999,(R Z7662 u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z829 u78 78),Z4996,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u23 Z1577 23),(R Z6288 u16 16),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R u109 Z2361 109),Z7129,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u65 Z225 65),Z3719,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1101,(R (R Z5142 u14 14) u78 78),Z1101,Z1101⟩,⟨(R u107 Z1827 107),Z6724,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2574,(R (R Z7320 u16 16) u88 88),Z2574,Z2574⟩⟩,⟨⟨Z381,(R (R Z4130 u14 14) u78 78),Z381,Z381⟩,⟨Z1299,Z5456,Z1299,Z1299⟩,⟨Z2017,Z6846,Z2017,Z2017⟩,⟨Z2778,(R Z7474 u104 104),Z2778,Z2778⟩⟩,⟨⟨(R Z591 u16 16),Z4741,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1409,(R Z5984 u88 88),Z1409,Z1409⟩,⟨(R u107 Z2233 107),(R (R Z6976 u88 88) u104 104),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3105,Z7695,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3546,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z922 84),(R Z5046 u127 127),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1599,Z6376,Z1599,Z1599⟩,⟨(R u128 Z2473 128),Z7167,(R u128 Z2473 128),(R u128 Z2473 128)⟩⟩,⟨⟨Z276,Z3794,Z276,Z276⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R (R Z5164 u14 14) u78 78) u127 127),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z1859,Z6762,Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R Z7341 u16 16) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4156 u14 14) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u30 Z1319 30),Z5611,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨Z2053,Z6888,Z2053,Z2053⟩,⟨(R u49 Z2902 49),(R (R Z7572 u88 88) u104 104),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z614,Z4782,Z614,Z614⟩,⟨Z1440,Z6052,Z1440,Z1440⟩,⟨(R u43 Z2249 43),Z7017,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u128 Z3185 128),Z7824,(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3598,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z1018 84),(R (R Z5091 u14 14) u78 78),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u128 Z1658 128),Z6438,(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u113 Z2510 113),Z7217,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u23 Z310 23),Z3859,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u23 Z1161 23),Z5210,(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u109 Z1924 109),Z6788,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2692 49),(R Z7374 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z505,(R (R Z4184 u14 14) u78 78),Z505,Z505⟩,⟨Z1349,(R Z5707 u127 127),Z1349,Z1349⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z2962 60),Z7613,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R Z746 u16 16),Z4887,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1503,(R Z6145 u104 104),Z1503,Z1503⟩,⟨(R u45 Z2307 45),(R (R Z7056 u16 16) u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u128 (R (R Z3313 u124 124) u127 127) 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z810,(R Z4965 u127 127),Z810,Z810⟩,⟨(R u30 Z1532 30),(R Z6256 u16 16),(R u30 Z1532 30),(R u30 Z1532 30)⟩,⟨(R u109 Z2328 109),(R Z7101 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R u84 Z181 84),Z3683,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1088,(R (R Z5128 u14 14) u78 78),Z1088,Z1088⟩,⟨Z1775,Z6614,Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z7300 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z360,(R (R Z3979 u14 14) u78 78),Z360,Z360⟩,⟨Z1276,Z5431,Z1276,Z1276⟩,⟨Z1988,(R Z6825 u88 88),Z1988,Z1988⟩,⟨(R u120 Z2762 120),(R (R Z7428 u88 88) u104 104),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u107 Z557 107),Z4572,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1391,(R Z5788 u127 127),Z1391,Z1391⟩,⟨(R u43 Z2214 43),Z6961,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R (R Z7667 u88 88) u104 104),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3489,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5002,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u23 Z1581 23),(R Z6302 u88 88),(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7147,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3756,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1107,(R (R Z5148 u14 14) u78 78),Z1107,Z1107⟩,⟨Z1837,Z6733,Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R (R Z7326 u16 16) u104 104),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z4139 u14 14) u78 78),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1305,Z5494,Z1305,Z1305⟩,⟨Z2022,Z6859,Z2022,Z2022⟩,⟨Z2787,Z7493,Z2787,Z2787⟩⟩,⟨⟨Z597,(R (R Z4756 u14 14) u78 78),Z597,Z597⟩,⟨Z1413,Z6000,Z1413,Z1413⟩,⟨(R u107 Z2237 107),(R Z6980 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3117 45),Z7744,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3555,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z927,(R (R Z5061 u14 14) u78 78),Z927,Z927⟩,⟨(R Z1619 u87 87),Z6396,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2483 u104 104),(R Z7177 u16 16),(R Z2483 u104 104),(R Z2483 u104 104)⟩⟩,⟨⟨Z286,Z3811,Z286,Z286⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z5170 u14 14) u78 78),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,⟨Z1878,(R Z6769 u16 16),Z1878,Z1878⟩,⟨(R (R Z2651 u20 20) u56 56),(R Z7351 u16 16),(R (R Z2651 u20 20) u56 56),(R (R Z2651 u20 20) u56 56)⟩⟩,⟨⟨Z474,(R (R Z4162 u14 14) u78 78),Z474,Z474⟩,⟨(R u30 Z1324 30),Z5641,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2060,(R Z6895 u104 104),Z2060,Z2060⟩,⟨(R u113 Z2924 113),(R Z7576 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z618,Z4826,Z618,Z618⟩,⟨Z1445,Z6072,Z1445,Z1445⟩,⟨(R u107 Z2269 107),(R Z7023 u104 104),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u128 Z3196 128)⟩⟩,⟨⟨⟨Z150,Z3614,Z150,Z150⟩,⟨(R u84 Z1025 84),(R (R Z5095 u14 14) u78 78),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6452 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2514 113),(R Z7228 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z331,Z3863,Z331,Z331⟩,⟨(R u23 Z1166 23),Z5247,(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨(R u109 Z1936 109),Z6798,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R u113 Z2714 113),(R Z7380 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z509,Z4318,Z509,Z509⟩,⟨(R Z1356 u94 94),Z5715,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2177,(R (R Z6926 u16 16) u104 104),Z2177,Z2177⟩,⟨Z2979,Z7628,Z2979,Z2979⟩⟩,⟨⟨Z750,(R (R Z4906 u14 14) u78 78),Z750,Z750⟩,⟨Z1507,(R Z6170 u16 16),Z1507,Z1507⟩,⟨(R u45 Z2311 45),(R (R Z7062 u16 16) u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3322⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3432,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z820,Z4982,Z820,Z820⟩,⟨(R u30 Z1541 30),(R (R Z6269 u16 16) u104 104),(R u30 Z1541 30),(R u30 Z1541 30)⟩,⟨(R u45 Z2332 45),(R Z7108 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z185,Z3694,Z185,Z185⟩,⟨Z1093,(R (R Z5132 u14 14) u78 78),Z1093,Z1093⟩,⟨Z1781,Z6640,Z1781,Z1781⟩,⟨(R u113 Z2551 113),(R Z7305 u16 16),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z369,(R (R Z4052 u14 14) u78 78),Z369,Z369⟩,⟨Z1283,Z5435,Z1283,Z1283⟩,⟨(R Z1992 u104 104),Z6834,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2769,Z7434,Z2769,Z2769⟩⟩,⟨⟨Z568,Z4624,Z568,Z568⟩,⟨Z1395,(R Z5868 u127 127),Z1395,Z1395⟩,⟨(R u43 Z2224 43),Z6966,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R (R Z3047 u124 124) u127 127),(R (R Z7674 u88 88) u104 104),(R (R Z3047 u124 124) u127 127),(R (R Z3047 u124 124) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3496,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,Z5013,Z883,Z883⟩,⟨Z1585,Z6334,Z1585,Z1585⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7153,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z244,Z3761,Z244,Z244⟩,⟨(R u30 Z1112 30),(R (R Z5152 u14 14) u78 78),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1843,Z6740,Z1843,Z1843⟩,⟨(R u113 Z2602 113),(R (R Z7332 u16 16) u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R (R Z4144 u14 14) u78 78),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨Z1309,Z5593,Z1309,Z1309⟩,⟨Z2041,Z6865,Z2041,Z2041⟩,⟨(R u120 Z2816 120),(R Z7540 u104 104),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z605,(R (R Z4760 u14 14) u78 78),Z605,Z605⟩,⟨Z1419,Z6020,Z1419,Z1419⟩,⟨(R u107 Z2241 107),Z6993,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3139 109),(R Z7755 u104 104),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z954 23),(R (R Z5065 u14 14) u78 78),(R u23 Z954 23),(R u23 Z954 23)⟩,⟨(R (R Z1623 u87 87) u127 127),Z6410,(R (R Z1623 u87 87) u127 127),(R (R Z1623 u87 87) u127 127)⟩,⟨(R u49 Z2495 49),(R Z7186 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3817,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u23 Z1152 23),(R (R Z5176 u14 14) u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨(R Z1886 u104 104),(R Z6774 u16 16),(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u120 Z2666 120),(R Z7357 u16 16),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4168 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1335,Z5661,Z1335,Z1335⟩,⟨(R Z2072 u56 56),Z6899,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2937 113),(R Z7591 u104 104),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4848 u127 127),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u84 Z1453 84),Z6112,(R u84 Z1453 84),(R u84 Z1453 84)⟩,⟨(R u107 Z2275 107),Z7031,(R u107 Z2275 107),(R u107 Z2275 107)⟩,(R Z3234 u64 64)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3620,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1035 84),(R (R (R Z5101 u14 14) u78 78) u127 127),(R u84 Z1035 84),(R u84 Z1035 84)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6466 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z7238,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z344,Z3874,Z344,Z344⟩,⟨(R u23 Z1172 23),Z5258,(R u23 Z1172 23),(R u23 Z1172 23)⟩,⟨Z1955,Z6808,Z1955,Z1955⟩,⟨(R u113 Z2725 113),(R (R Z7386 u16 16) u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z519 43),Z4422,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1361,Z5753,Z1361,Z1361⟩,⟨Z2197,Z6933,Z2197,Z2197⟩,⟨Z2991,(R Z7639 u88 88),Z2991,Z2991⟩⟩,⟨⟨Z756,(R (R Z4911 u14 14) u78 78),Z756,Z756⟩,⟨(R Z1514 u94 94),Z6184,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u109 Z2315 109),(R Z7066 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3339⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44513 ok44513)
