import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s33994 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 57349) (lf 57349)) (node (lf 128104984289445) (lf 9371657641756916432920) (lf 128104984289445) (lf 128104984289445)) (node (lf 8560262142083443753096) (lf 9298167931624653324364) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803273) (lf 103365234393126) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 900803497552822404) (lf 3490127) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11216124835161333661736) (lf 9150359766565317345310) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 53331750395977) (lf 6051162634893771505672) (lf 53331750395977) (lf 53331750395977)) (node (lf 13503584177088541540430) (lf 7010510435711887654948) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 1677910035) (lf 3408255) (lf 1677910035) (lf 1677910035)) (node (lf 1107989974220161190) (lf 9297978760649094119464) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16711950553) (lf 1044923083876270092) (lf 16711950553) (lf 16711950553)) (node (lf 139104933028069) (lf 846774597889441834) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 105563922088088) (lf 2031736) (lf 105563922088088) (lf 105563922088088)) (node (lf 175926223028280) (lf 136352327729216) (lf 175926223028280) (lf 175926223028280)) (node (lf 1990891) (lf 87970862792724) (lf 1990891) (lf 1990891)) (node (lf 139105067245805) (lf 13153894456) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 4630585349) (lf 4630585349)) (node (lf 15704875146) (lf 100065759117336) (lf 15704875146) (lf 15704875146)) (node (lf 59928551661581) (lf 9396019212) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 11409817642) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403045515) (lf 3539297) (lf 10403045515) (lf 10403045515)) (node (lf 100067639189650) (lf 7600869293167915466782) (lf 100067639189650) (lf 100067639189650)) (node (lf 1008921229322191048) (lf 1098966279136378888) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 62129856913489) (lf 8707655926492527198244) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 6715326495144419672198) (lf 136349643374616) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 9371954888128416448552) (lf 35737953542169) (lf 35737953542169)) (node (lf 1826971) (lf 765688906225369100) (lf 1826971) (lf 1826971)) (node (lf 8523800679) (lf 127554758180906) (lf 8523800679) (lf 8523800679))) (node (node (lf 125906229469349) (lf 113261912113206) (lf 125906229469349) (lf 125906229469349)) (node (lf 1459221259950268420) (lf 139654620758136) (lf 1459221259950268420) (lf 1459221259950268420)) (node (lf 15638241445) (lf 6494019607249497178132) (lf 15638241445) (lf 15638241445)) (node (lf 115457101795695841518534718) (lf 16376103028) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221798021) (lf 3408183) (lf 13221798021) (lf 13221798021)) (node (lf 130304007577771) (lf 8264961083723387158552) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 1004399485067329574) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727060930605) (lf 104464342564920) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1171471) (lf 3162479) (lf 1171471) (lf 1171471)) (node (lf 11363446580124630417428) (lf 8265006123018195828766) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 974937) (lf 93467615510536) (lf 974937) (lf 974937)) (node (lf 132507057856721) (lf 1062952877159186468) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 7969714099905612644488) (lf 139648580960286) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 172631513251882) (lf 7527091331768779194412) (lf 172631513251882) (lf 172631513251882)) (node (lf 16980353229) (lf 8707664920497642422284) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164280) (lf 12617908272) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 126456052383911) (lf 138551887888456) (lf 126456052383911) (lf 126456052383911)) (node (lf 1035941177416278150) (lf 9150666023434607001652) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 16577798375) (lf 9002812830075578630164) (lf 16577798375) (lf 16577798375)) (lf 3318163))) (node (node (node (lf 11208417415) (lf 3522881) (lf 11208417415) (lf 11208417415)) (node (lf 6936768500368374268044) (lf 9298275989428408090648) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 131405666967695) (lf 127558314950712) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590605) (lf 1062957274937262148) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10403111059) (lf 3408249) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 105564391079976) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 2023623) (lf 6272559594774731063308) (lf 2023623) (lf 2023623)) (node (lf 16846315699) (lf 96768163708966) (lf 16846315699) (lf 16846315699))) (node (node (lf 1288081174635470862) (lf 109962706092076) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 69823350956063) (lf 123157382692916) (lf 69823350956063) (lf 69823350956063)) (node (lf 1013431976714764496) (lf 129751768203276) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 8523833459) (lf 855787295239290930) (lf 8523833459) (lf 8523833459))) (node (node (lf 26940786647049) (lf 136355548954736) (lf 26940786647049) (lf 26940786647049)) (node (lf 110514274869385) (lf 9298276005921082507318) (lf 110514274869385) (lf 110514274869385)) (node (lf 108807751488355205487820872) (lf 747687708834709540) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3178773)))) (node (node (node (node (lf 1161938600137375748) (lf 3178789) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 1044931881915957412) (lf 7379454317788934766616) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 13893214411) (lf 9298276019115222040654) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579048063176) (lf 1098969579281874982) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 900812294652502148) (lf 3424599) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 132504104607913) (lf 105563719991326) (lf 132504104607913) (lf 132504104607913)) (node (lf 12396716465226540220488) (lf 720657313366704136) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 132507192058063) (lf 6567806592340562624548) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080563219) (lf 3539327) (lf 2080563219) (lf 2080563219)) (node (lf 9076653868811560468630) (lf 8855301938875533361192) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711884953) (lf 6272631652368769122316) (lf 16711884953) (lf 16711884953)) (node (lf 136905641205941) (lf 97867943788586) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1008911880453079192) (lf 105565196386356) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 106115691421857) (lf 136352864600136) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852597349) (lf 1062937482922655764) (lf 7852597349) (lf 7852597349)) (node (lf 139104664395965) (lf 15838576696) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 2483200005) (lf 3178801) (lf 2483200005) (lf 2483200005)) (node (lf 59926672416811) (lf 131951596797976) (lf 59926672416811) (lf 59926672416811)) (node (lf 130306155323595) (lf 122607358967856) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726059) (lf 936845490254381104) (lf 15906726059) (lf 15906726059))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133053122240658) (lf 9297969747952281223198) (lf 133053122240658) (lf 133053122240658)) (node (lf 1080987069898653896) (lf 738665109437841416) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129722695729) (lf 846774597486788644) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10330428896601853558792) (lf 94568603549726) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 66524279119897) (lf 100067101294636) (lf 66524279119897) (lf 66524279119897)) (node (lf 1126021967398912154) (lf 9002776796880513089548) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 16712130791) (lf 801737494453698608) (lf 16712130791) (lf 16712130791))) (node (node (lf 1026915284316102788) (lf 139650191573046) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13490495621) (lf 8264961099116549947444) (lf 13490495621) (lf 13490495621)) (node (lf 16443547845) (lf 8707628896098669903892) (lf 16443547845) (lf 16443547845)) (node (lf 140204310388927) (lf 127556503011396) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617319431) (lf 3227961) (lf 2617319431) (lf 2617319431)) (node (lf 103915460059277) (lf 8265006119719660945432) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 122608164356138) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 110016382146554406048989228) (lf 134151156957240) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 113810124955787) (lf 3408241) (lf 113810124955787) (lf 113810124955787)) (node (lf 103915996995733) (lf 9298086841542593069086) (lf 103915996995733) (lf 103915996995733)) (node (lf 679959) (lf 7231916385199915925512) (lf 679959) (lf 679959)) (node (lf 1085498367919587536) (lf 8707718976887310499876) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 972865490711117960) (lf 105564391079976) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 139100905971885) (lf 8855337969871575646252) (lf 139100905971885) (lf 139100905971885)) (node (lf 778271) (lf 1044912086343680012) (lf 778271) (lf 778271)) (node (lf 13872496542763149099064) (lf 107763951239216) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1384489) (lf 131955086458956) (lf 1384489) (lf 1384489)) (node (lf 57729796874309) (lf 7527136373262611120182) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911015) (lf 1098959680723943444) (lf 16040911015) (lf 16040911015)) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3227973) (lf 40134926082057) (lf 40134926082057)) (node (lf 8707709974640019669132) (lf 6715371534432717832222) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8781650092566125297862) (lf 129757338894444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298240007368016167116) (lf 1098992669026058320) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1220629) (lf 3539321) (lf 1220629) (lf 1220629)) (node (lf 34638441930803) (lf 136350717116456) (lf 34638441930803) (lf 34638441930803)) (node (lf 1777753) (lf 9002677717688710758412) (lf 1777753) (lf 1777753)) (node (lf 66528306159669) (lf 12617826342) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 105014166282383) (lf 131952938975276) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823216672799) (lf 139650057355316) (lf 69823216672799) (lf 69823216672799)) (node (lf 1013431976446263456) (lf 765699907113009166) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 16980599027) (lf 127555295051826) (lf 16980599027) (lf 16980599027))) (node (node (lf 57727112224777) (lf 139654620758136) (lf 57727112224777) (lf 57727112224777)) (node (lf 128107132035269) (lf 9371864829330008408128) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487591464) (lf 90170691354660) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3293461)))) (node (node (node (node (lf 1138823) (lf 3326245) (lf 1138823) (lf 1138823)) (node (lf 1044931881915941000) (lf 9371702677753190219800) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1053955576194228362) (lf 1044957718224109576) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 9150666052579047833768) (lf 93469226237994) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5033271307) (lf 3490139) (lf 5033271307) (lf 5033271307)) (node (lf 131954281685160) (lf 131951999451166) (lf 131954281685160) (lf 131954281685160)) (node (lf 123709085573321) (lf 765699906710355976) (lf 123709085573321) (lf 123709085573321)) (node (lf 1144046262788374758) (lf 8707628904894762926116) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 10671562903) (lf 1245208) (lf 10671562903) (lf 10671562903)) (node (lf 66524279136309) (lf 8855337967672552390696) (lf 66524279136309) (lf 66524279136309)) (node (lf 1007691) (lf 846766899294666764) (lf 1007691) (lf 1007691)) (node (lf 16443547829) (lf 1098971775351849002) (lf 16443547829) (lf 16443547829))) (node (node (lf 24741763391493) (lf 123157382692916) (lf 24741763391493) (lf 24741763391493)) (node (lf 106115624304816) (lf 139651667968076) (lf 106115624304816) (lf 106115624304816)) (node (lf 7315693637) (lf 6493992585651732906004) (lf 7315693637) (lf 7315693637)) (node (lf 1139548161054572732) (lf 1071961177536184382) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 10000343173) (lf 3326257) (lf 10000343173) (lf 10000343173)) (node (lf 26941055082509) (lf 6715425574329711493144) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 1004393987374891044) (lf 130305886871693) (lf 130305886871693)) (node (lf 16846250155) (lf 11812470832) (lf 16846250155) (lf 16846250155))) (node (node (lf 112711552835723) (lf 3211625) (lf 112711552835723) (lf 112711552835723)) (node (lf 64325255864371) (lf 7527091324072197799966) (lf 64325255864371) (lf 64325255864371)) (node (lf 134155184308420) (lf 8707601867903835865096) (lf 134155184308420) (lf 134155184308420)) (node (lf 13577312605488242360368) (lf 97867541135396) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 88520954929301) (lf 105563719991326) (lf 88520954929301) (lf 88520954929301)) (node (lf 66524279021593) (lf 131952938975276) (lf 66524279021593) (lf 66524279021593)) (node (lf 8389369933) (lf 846773496364531724) (lf 8389369933) (lf 8389369933)) (node (lf 17114783975) (lf 97868346441776) (lf 17114783975) (lf 17114783975))) (node (node (lf 1324087979945549830) (lf 131954281152576) (lf 1324087979945549830) (lf 1324087979945549830)) (node (lf 1630279) (lf 9150449850652492824628) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 792714902036152340) (lf 1892455) (lf 1892455)) (node (lf 1148553160883421374) (lf 134154378182736) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 4765048839) (lf 3506491) (lf 4765048839) (lf 4765048839)) (node (lf 97318390243469) (lf 8855337958876459368472) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 122607358115888) (lf 1695823) (lf 1695823)) (node (lf 139104127639725) (lf 114361827065936) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 113260302033034) (lf 3359091) (lf 113260302033034) (lf 113260302033034)) (node (lf 134702322573461) (lf 9371954882630858309662) (lf 134702322573461) (lf 134702322573461)) (node (lf 103367511432038938879508502) (lf 1044909887320424456) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085497268139327664) (lf 127554355527716) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 19059081228) (lf 123156577386536) (lf 19059081228) (lf 19059081228)) (node (lf 138551150149804) (lf 9371864818334892130348) (lf 138551150149804) (lf 138551150149804)) (node (lf 1826975) (lf 12617613324) (lf 1826975) (lf 1826975)) (node (lf 1121531563521933528) (lf 129754184122416) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 57727112241189) (lf 123159127523406) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874249) (lf 9371810780636921724982) (lf 57729796874249) (lf 57729796874249)) (node (lf 1908841) (lf 12617678868) (lf 1908841) (lf 1908841)) (lf 3178765))) (node (node (node (lf 9740205152083657170950) (lf 3408201) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 62125695672361) (lf 9150341752166807830558) (lf 62125695672361) (lf 62125695672361)) (node (lf 8781650092016033906830) (lf 1062972120357503038) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9298226494919463764140) (lf 15570567272) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 93696104703966975552176150) (lf 7084360464600666636328) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120901705) (lf 765699906978791436) (lf 8120901705) (lf 8120901705)) (node (lf 13724918087124272316468) (lf 6567833617236861780010) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 8191210140627843104918) (lf 1474612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 140200686117023) (lf 123157516910646) (lf 140200686117023) (lf 140200686117023)) (node (lf 942183) (lf 93468018163726) (lf 942183) (lf 942183)) (node (lf 1144052860663513322) (lf 104466221613112) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 57728185999369) (lf 6641539518842936737816) (lf 57728185999369) (lf 57728185999369)) (node (lf 128107668971721) (lf 9371954901322555981888) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835915977) (lf 1044925284241702948) (lf 136904835915977) (lf 136904835915977)) (lf 3424537)))) (node (node (node (node (lf 1089541) (lf 3309863) (lf 1089541) (lf 1089541)) (node (lf 11544125578) (lf 8855211858086892765208) (lf 11544125578) (lf 11544125578)) (node (lf 59928551710733) (lf 122604942196748) (lf 59928551710733) (lf 59928551710733)) (node (lf 7315742763) (lf 936842191719497770) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 3440993) (lf 9597722763) (lf 9597722763)) (node (lf 3691405331) (lf 6715425577628246376478) (lf 3691405331) (lf 3691405331)) (node (lf 132505178579145) (lf 103364831543304) (lf 132505178579145) (lf 132505178579145)) (node (lf 1974385) (lf 792723698129174564) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 112160387203096) (lf 12282159251) (lf 12282159251)) (node (lf 31339772715033) (lf 8855364989270316662824) (lf 31339772715033) (lf 31339772715033)) (node (lf 2056413) (lf 90169349013516) (lf 2056413) (lf 2056413)) (node (lf 8121147495) (lf 8707718980185845383210) (lf 8121147495) (lf 8121147495))) (node (node (lf 10773348927599102173188) (lf 139650057355316) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1613893) (lf 139653010145376) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 7010501419716539875348) (lf 6778560549) (lf 6778560549)) (node (lf 2089087) (lf 13960183888) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074117765) (lf 3326259) (lf 11074117765) (lf 11074117765)) (node (lf 11068532859376786292772) (lf 9150395792063801491480) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 121510062301325) (lf 1004407181514620964) (lf 121510062301325) (lf 121510062301325)) (node (lf 68727060930667) (lf 1044932980823097394) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 918828891447050372) (lf 3178861) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 31339638464533) (lf 9150404802561591132190) (lf 31339638464533) (lf 31339638464533)) (node (lf 134155184144532) (lf 846767998537875464) (lf 134155184144532) (lf 134155184144532)) (node (lf 132507192107185) (lf 1062939679261130788) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 119307817394325) (lf 123155906297886) (lf 119307817394325) (lf 119307817394325)) (node (lf 4228276267) (lf 8264952087519248678956) (lf 4228276267) (lf 4228276267)) (node (lf 15101305037) (lf 96766418878476) (lf 15101305037) (lf 15101305037)) (node (lf 2039929) (lf 1062946276330897456) (lf 2039929) (lf 2039929))) (node (node (lf 100616656707719) (lf 113263120072776) (lf 100616656707719) (lf 100616656707719)) (node (lf 13490512007) (lf 8855446060660679245876) (lf 13490512007) (lf 13490512007)) (node (lf 7986798631) (lf 96766955749396) (lf 7986798631) (lf 7986798631)) (node (lf 3195139) (lf 134156257230956) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355786375) (lf 3375425) (lf 13355786375) (lf 13355786375)) (node (lf 130304007577741) (lf 9298167903037351002136) (lf 130304007577741) (lf 130304007577741)) (node (lf 100948774286038799349235726) (lf 1099000916437008432) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507057823917) (lf 1540256) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 10109185075051545919507) (lf 3309941) (lf 10109185075051545919507) (lf 10109185075051545919507)) (node (lf 134702322458773) (lf 94569274638376) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777815) (lf 114358336749576) (lf 1777815) (lf 1777815)) (node (lf 16846332147) (lf 6567806593440074252326) (lf 16846332147) (lf 16846332147))) (node (node (lf 156136825323532) (lf 139649252048936) (lf 156136825323532) (lf 156136825323532)) (node (lf 4362592287) (lf 9372026947921477763116) (lf 4362592287) (lf 4362592287)) (node (lf 1585320401457348696) (lf 107761535320076) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 8523849851) (lf 855781789896474674) (lf 8523849851) (lf 8523849851))) (node (node (lf 31338833174537) (lf 131956428636256) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485877768) (lf 9371864823832450269238) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 66528037642313) (lf 114359142055956) (lf 66528037642313) (lf 66528037642313)) (lf 3162383))) (node (node (node (lf 92919001325701) (lf 3457357) (lf 92919001325701) (lf 92919001325701)) (node (lf 11216124835161333661736) (lf 6715389548831227346974) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 62127843434573) (lf 15571083368) (lf 62127843434573) (lf 62127843434573)) (node (lf 69826572574799) (lf 16375873652) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12147957909) (lf 3506557) (lf 12147957909) (lf 12147957909)) (node (lf 135801968418983) (lf 9371756729744811786280) (lf 135801968418983) (lf 135801968418983)) (node (lf 1777865) (lf 103364831576076) (lf 1777865) (lf 1777865)) (node (lf 16712114419) (lf 8707655929791062081578) (lf 16712114419) (lf 16712114419))) (node (node (lf 106113677910169) (lf 1671244) (lf 106113677910169) (lf 106113677910169)) (node (lf 139650863194270) (lf 139650191573046) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925349) (lf 747685509006147604) (lf 1925349) (lf 1925349)) (node (lf 1711436586065756252) (lf 134153036005432) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 97318121824393) (lf 8264852997332330070040) (lf 97318121824393) (lf 97318121824393)) (node (lf 7969930299079227113608) (lf 9372062987713613070400) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789388489) (lf 765703206855852070) (lf 132506789388489) (lf 132506789388489)) (lf 3473693))))) (node (node (node (node (node (lf 90117) (lf 3440927) (lf 90117) (lf 90117)) (node (lf 128104447385737) (lf 6641584554839210524696) (lf 128104447385737) (lf 128104447385737)) (node (lf 5302231115) (lf 9150666036628746534988) (lf 5302231115) (lf 5302231115)) (node (lf 136905372803241) (lf 936839992696242214) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 900812293645844612) (lf 3342673) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 106114751766697) (lf 9371720695450234617886) (lf 106114751766697) (lf 106114751766697)) (node (lf 62127843418185) (lf 630578718380752904) (lf 62127843418185) (lf 62127843418185)) (node (lf 140203907735787) (lf 8560036937906308562980) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080579607) (lf 3441023) (lf 2080579607) (lf 2080579607)) (node (lf 1107989974220161174) (lf 9371765736944066543656) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 15101272217) (lf 1062937482385784844) (lf 15101272217) (lf 15101272217)) (node (lf 16980582645) (lf 7010564482205951082538) (lf 16980582645) (lf 16980582645))) (node (node (lf 123156108132504) (lf 2064508) (lf 123156108132504) (lf 123156108132504)) (node (lf 175926223028272) (lf 138551351017536) (lf 175926223028272) (lf 175926223028272)) (node (lf 133056612319460) (lf 103364831641620) (lf 133056612319460) (lf 133056612319460)) (node (lf 139105067245757) (lf 13959299128) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1409392645) (lf 3309867) (lf 1409392645) (lf 1409392645)) (node (lf 1417261) (lf 105563317338136) (lf 1417261) (lf 1417261)) (node (lf 100344827939109294114947140) (lf 14966439950) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 801737501433020464) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476787339) (lf 3162467) (lf 11476787339) (lf 11476787339)) (node (lf 133053122248883) (lf 8264952079822667284510) (lf 133053122248883) (lf 133053122248883)) (node (lf 1080978823360118984) (lf 10738532360) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 62129856913457) (lf 9002803831672416895012) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1253401) (lf 138548666662936) (lf 1253401) (lf 1253401)) (node (lf 66524816023605) (lf 9298239969427482083368) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056395) (lf 846770197829599244) (lf 2056395) (lf 2056395)) (node (lf 8523800631) (lf 9003074050948594499626) (lf 8523800631) (lf 8523800631))) (node (node (lf 99517413499013) (lf 123157516910646) (lf 99517413499013) (lf 99517413499013)) (node (lf 13758963909) (lf 139654889193596) (lf 13758963909) (lf 13758963909)) (node (lf 16443613413) (lf 6567806583544469602324) (lf 16443613413) (lf 16443613413)) (node (lf 140204578889967) (lf 9003074061943710777406) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 7231862348606289805445) (lf 3424567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 103915460059301) (lf 9150404799263056248856) (lf 103915460059301) (lf 103915460059301)) (node (lf 130306960629901) (lf 122606687027238) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129722466349) (lf 114359947362360) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 43432789794823) (lf 3285391) (lf 43432789794823) (lf 43432789794823)) (node (lf 11363716797751741530132) (lf 9150449838557864919070) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729111) (lf 6567833598545164107784) (lf 729111) (lf 729111)) (node (lf 132507057856689) (lf 1098981674178215972) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972865490711134356) (lf 1376296) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115557138605) (lf 8264961094718503436332) (lf 106115557138605) (lf 106115557138605)) (node (lf 794719) (lf 97865930522636) (lf 794719) (lf 794719)) (node (lf 13872496543863466033208) (lf 8707718983484380266544) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 126455112851590) (lf 139651399532616) (lf 126455112851590) (lf 126455112851590)) (node (lf 1646665) (lf 9372026952319524274228) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 97866467393556) (lf 15638257863) (lf 15638257863)) (lf 3350935))) (node (node (node (lf 13356032135) (lf 3547567) (lf 13356032135) (lf 13356032135)) (node (lf 8707709976289488486564) (lf 9372062965723380514840) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 131405532717255) (lf 129757338239032) (lf 131405532717255) (lf 131405532717255)) (node (lf 139104127590573) (lf 13154648132) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 3424633) (lf 12013723795) (lf 12013723795)) (node (lf 9002857884217955877012) (lf 113260972589096) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1630359) (lf 6493920523659648335884) (lf 1630359) (lf 1630359)) (node (lf 1126035163149394098) (lf 103365233541158) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 88521357615247) (lf 112161729380396) (lf 88521357615247) (lf 88521357615247)) (node (lf 4228309023) (lf 131953475846196) (lf 4228309023) (lf 4228309023)) (node (lf 8302034753247350751392) (lf 134149814779916) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 1040507) (lf 1062952878098710578) (lf 1040507) (lf 1040507))) (node (node (lf 57727649128485) (lf 138554572243056) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035271) (lf 9372062982216054931510) (lf 128107132035271) (lf 128107132035271)) (node (lf 108807751488355205487820840) (lf 765702107344224292) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195157)))) (node (node (node (node (lf 1106053) (lf 3195173) (lf 1106053) (lf 1106053)) (node (lf 8560081976655523119240) (lf 8264898033328603856920) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 15772262603) (lf 1004392885984198664) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052579048063144) (lf 11141382182) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1138699) (lf 3490135) (lf 1138699) (lf 1138699)) (node (lf 105564995944616) (lf 109961766567966) (lf 105564995944616) (lf 105564995944616)) (node (lf 114912858317001) (lf 6493920521460625080328) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735759) (lf 765702100364902436) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 2080563207) (lf 86871619387416) (lf 2080563207) (lf 2080563207)) (node (lf 35737953558581) (lf 9150449844055423057960) (lf 35737953558581) (lf 35737953558581)) (node (lf 761939) (lf 6493992581253686394892) (lf 761939) (lf 761939)) (node (lf 16712114357) (lf 103365501976618) (lf 16712114357) (lf 16712114357))) (node (node (lf 123158188531864) (lf 109963242962996) (lf 123158188531864) (lf 123158188531864)) (node (lf 106115691323553) (lf 113263388508236) (lf 106115691323553) (lf 106115691323553)) (node (lf 7047258181) (lf 1098966279941685268) (lf 7047258181) (lf 7047258181)) (node (lf 139104127525053) (lf 16375513144) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 4630683653) (lf 3211569) (lf 4630683653) (lf 4630683653)) (node (lf 24741897609229) (lf 136349643374616) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724082829) (lf 122608298491966) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846282987) (lf 1044931881311469616) (lf 16846282987) (lf 16846282987))) (node (node (lf 1155085) (lf 3342691) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 9371756724247253647390) (lf 1482805) (lf 1482805)) (node (lf 942163) (lf 846766899026231304) (lf 942163) (lf 942163)) (node (lf 62129722499121) (lf 7010564478907416199204) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10330573028832560988180) (lf 1294366) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35737953443865) (lf 105564659515436) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510321741) (lf 93467883945996) (lf 6510321741) (lf 6510321741)) (node (lf 16712130743) (lf 7010564485504485965872) (lf 16712130743) (lf 16712130743))) (node (node (lf 1026919682362613892) (lf 109964048269376) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 15369609413) (lf 9150404814656219037748) (lf 15369609413) (lf 15369609413)) (node (lf 16443547813) (lf 9002776801278559600660) (lf 16443547813) (lf 16443547813)) (node (lf 1148555360443678942) (lf 129755526299716) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 2617368583) (lf 3359035) (lf 2617368583) (lf 2617368583)) (node (lf 130304812884139) (lf 8855301930079440338968) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898132620) (lf 1099000916034355242) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 110016824868412175078228012) (lf 1310776) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 113810124955783) (lf 3457393) (lf 113810124955783) (lf 113810124955783)) (node (lf 134702859460787) (lf 8855446048566051340318) (lf 134702859460787) (lf 134702859460787)) (node (lf 974919) (lf 8560081958509419560968) (lf 974919) (lf 974919)) (node (lf 1085498367919587504) (lf 104464611000356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 10671579283) (lf 109962437656616) (lf 10671579283) (lf 10671579283)) (node (lf 105565801316524) (lf 9150485875051465343020) (lf 105565801316524) (lf 105565801316524)) (node (lf 1843423) (lf 1062926485121597452) (lf 1843423) (lf 1843423)) (node (lf 1121531563521933528) (lf 114361021104176) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 26940786663461) (lf 136353133035596) (lf 26940786663461) (lf 26940786663461)) (node (lf 44535120437257) (lf 8265006136212335362102) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577781927) (lf 9932570644) (lf 16577781927) (lf 16577781927)) (lf 3227913))) (node (node (node (lf 9740061028098481635332) (lf 3260741) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8707709976289488437388) (lf 7084306415907579953182) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8191291231262545068174) (lf 1540179) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9298240007368016167084) (lf 13959954512) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1677893651) (lf 3187075) (lf 1677893651) (lf 1677893651)) (node (lf 31339772796967) (lf 138549740404776) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 81373255860236) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867109) (lf 107763280150566) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 105014032031887) (lf 136350985551916) (lf 105014032031887) (lf 105014032031887)) (node (lf 11732696719620923899934) (lf 105565330604086) (lf 11732696719620923899934) (lf 11732696719620923899934)) (node (lf 843877) (lf 792721504877281294) (lf 843877) (lf 843877)) (node (lf 16980599019) (lf 9003074055346641010738) (lf 16980599019) (lf 16980599019))) (node (node (lf 31339370061833) (lf 139654889193596) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912455598217) (lf 9298086860234290741312) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205353373736) (lf 103365100175396) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3326229)))) (node (node (node (node (lf 1204359) (lf 3162407) (lf 1204359) (lf 1204359)) (node (lf 1400875) (lf 94568200896536) (lf 1400875) (lf 1400875)) (node (lf 1679437) (lf 1004384090159480844) (lf 1679437) (lf 1679437)) (node (lf 9150666052578913616040) (lf 103365502828586) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 2885804043) (lf 3318163) (lf 2885804043) (lf 2885804043)) (node (lf 1466419) (lf 136350046027806) (lf 1466419) (lf 1466419)) (node (lf 132505178595529) (lf 792721504474628104) (lf 132505178595529) (lf 132505178595529)) (node (lf 1080995317913796814) (lf 9002776810074652622884) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 10268893319) (lf 98966247473176) (lf 10268893319) (lf 10268893319)) (node (lf 35737953558569) (lf 8855355982071061905448) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765696389844770111562) (lf 7010501415318493364236) (lf 12765696389844770111562) (lf 12765696389844770111562)) (node (lf 9298276040563618513076) (lf 11408965674) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10773132750418941878276) (lf 131953475846196) (lf 10773132750418941878276) (lf 10773132750418941878276)) (node (lf 106115624304800) (lf 131956428636256) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693605) (lf 6567779561946705330196) (lf 7315693605) (lf 7315693605)) (node (lf 1139548160517701820) (lf 1098982775300456510) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 11074084997) (lf 3162419) (lf 11074084997) (lf 11074084997)) (node (lf 59926672416805) (lf 7084360455804573614104) (lf 59926672416805) (lf 59926672416805)) (node (lf 121510062301381) (lf 1004399484933111844) (lf 121510062301381) (lf 121510062301381)) (node (lf 15772246187) (lf 97867272749106) (lf 15772246187) (lf 15772246187))) (node (node (lf 112711552835717) (lf 3228009) (lf 112711552835717) (lf 112711552835717)) (node (lf 29140480991253) (lf 7600878300367170224158) (lf 29140480991253) (lf 29140480991253)) (node (lf 120960776175764) (lf 90169080578056) (lf 120960776175764) (lf 120960776175764)) (node (lf 13577312604388730732592) (lf 103365099323428) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 84122774184073) (lf 109961766567966) (lf 84122774184073) (lf 84122774184073)) (node (lf 94298575369917379513745432) (lf 136350985551916) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 761933) (lf 7010555458514021908492) (lf 761933) (lf 761933)) (node (lf 17114783927) (lf 103365904629808) (lf 17114783927) (lf 17114783927))) (node (node (lf 1324114369164148775) (lf 136352327729216) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 5302198343) (lf 9371810779537410097204) (lf 5302198343) (lf 5302198343)) (node (lf 7449944167) (lf 7010555462912068419604) (lf 7449944167) (lf 7449944167)) (node (lf 9408965512754617893054) (lf 129757942218856) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 9597689991) (lf 3522875) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577765) (lf 9150485864056349065240) (lf 130304007577765) (lf 130304007577765)) (node (lf 44535523139599) (lf 122608164405296) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307900154029) (lf 127555966599272) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113260302033030) (lf 3178869) (lf 113260302033030) (lf 113260302033030)) (node (lf 103915996881045) (lf 9150666011339979096094) (lf 103915996881045) (lf 103915996881045)) (node (lf 1827033) (lf 9127264264) (lf 1827033) (lf 1827033)) (node (lf 7852679219) (lf 9003074047650059616292) (lf 7852679219) (lf 7852679219))) (node (node (lf 156136825323532) (lf 131952670539816) (lf 156136825323532) (lf 156136825323532)) (node (lf 1135012671898681516) (lf 8855446056262632734764) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1843297) (lf 8707718963693170966540) (lf 1843297) (lf 1843297)) (node (lf 136905708339416) (lf 130853695766576) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 31339370061863) (lf 131955220676686) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135754527527676485877828) (lf 9150485880549023481910) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 66528037642343) (lf 8707718968091217477652) (lf 66528037642343) (lf 66528037642343)) (lf 3195149))) (node (node (node (lf 9740205152083657170948) (lf 3424585) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 62126769446957) (lf 9297915704756752678942) (lf 62126769446957) (lf 62126769446957)) (node (lf 1712209) (lf 13154017348) (lf 1712209) (lf 1712209)) (node (lf 9298240007367613317292) (lf 1099008062188847212) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268876947) (lf 3416479) (lf 10268876947) (lf 10268876947)) (node (lf 93696104730989123407757334) (lf 8264952085320225423400) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 5973286937) (lf 792721504743063564) (lf 5973286937) (lf 5973286937)) (node (lf 13724936101522781798452) (lf 792726996664057898) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 8191210140627843104910) (lf 1490998) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 140200551833759) (lf 131953610063926) (lf 140200551833759) (lf 140200551833759)) (node (lf 942187) (lf 96766553096206) (lf 942187) (lf 942187)) (node (lf 2072701) (lf 107764756545592) (lf 2072701) (lf 2072701))) (node (node (lf 97318121824421) (lf 6715326495137909162008) (lf 97318121824421) (lf 97318121824421)) (node (lf 119311039013001) (lf 9150666030031676768320) (lf 119311039013001) (lf 119311039013001)) (node (lf 136904835915945) (lf 1062939682751217700) (lf 136904835915945) (lf 136904835915945)) (lf 3375389)))) (node (node (node (node (lf 872488965) (lf 3326247) (lf 872488965) (lf 872488965)) (node (lf 15704883371) (lf 9150359763266782461976) (lf 15704883371) (lf 15704883371)) (node (lf 59928820162629) (lf 122608164110348) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255299691) (lf 1044928582776586282) (lf 8255299691) (lf 8255299691))) (node (node (lf 10403029131) (lf 3473761) (lf 10403029131) (lf 10403029131)) (node (lf 7717969971) (lf 7084360459103108497438) (lf 7717969971) (lf 7717969971)) (node (lf 132506252353741) (lf 936836692550746120) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856946281) (lf 846773497975144484) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10671546503) (lf 113259898847256) (lf 10671546503) (lf 10671546503)) (node (lf 66524279136297) (lf 8855446054063609479208) (lf 66524279136297) (lf 66524279136297)) (node (lf 1810587) (lf 91268860657676) (lf 1810587) (lf 1810587)) (node (lf 8121147447) (lf 9002866885365735079978) (lf 8121147447) (lf 8121147447))) (node (node (lf 99517413531813) (lf 105565330604086) (lf 99517413531813) (lf 99517413531813)) (node (lf 1459221259950293061) (lf 136355548954736) (lf 1459221259950293061) (lf 1459221259950293061)) (node (lf 15906709733) (lf 8707601874500905631764) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544902529118) (lf 15570796648) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292645) (lf 9371756720948718764056) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306155323533) (lf 1044957720103157796) (lf 130306155323533) (lf 130306155323533)) (node (lf 68726792478765) (lf 1062947379332612146) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 112161729912970) (lf 3195245) (lf 112161729912970) (lf 112161729912970)) (node (lf 64325255864357) (lf 9297978755151535980574) (lf 64325255864357) (lf 64325255864357)) (node (lf 729171) (lf 8560036922513145774088) (lf 729171) (lf 729171)) (node (lf 132507192074449) (lf 1098968476816965668) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 119307280490633) (lf 131951999451166) (lf 119307280490633) (lf 119307280490633)) (node (lf 8254906411) (lf 9150395803058917769260) (lf 8254906411) (lf 8254906411)) (node (lf 16980386013) (lf 801717703244398604) (lf 16980386013) (lf 16980386013)) (node (lf 66528440393785) (lf 1098975073886732336) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 127005875314855) (lf 123158724870216) (lf 127005875314855) (lf 127005875314855)) (node (lf 15503843527) (lf 9150593965840568942644) (lf 15503843527) (lf 15503843527)) (node (lf 6912794663) (lf 801722101290909716) (lf 6912794663) (lf 6912794663)) (lf 3252619))) (node (node (node (lf 10134610055) (lf 3408193) (lf 10134610055) (lf 10134610055)) (node (lf 103915460010125) (lf 9371954879332323426328) (lf 103915460010125) (lf 103915460010125)) (node (lf 131405666967755) (lf 14966718512) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104396091597) (lf 1062953976402378814) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10134659219) (lf 3342709) (lf 10134659219) (lf 10134659219)) (node (lf 846776247694688404) (lf 9150359772062875484200) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827015) (lf 129751499767816) (lf 1827015) (lf 1827015)) (node (lf 16443662515) (lf 93469628776486) (lf 16443662515) (lf 16443662515))) (node (node (lf 1302559) (lf 1409068) (lf 1302559) (lf 1302559)) (node (lf 8523358271) (lf 9372062976718496792620) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348688) (lf 114358605185036) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 8389615731) (lf 1062947375842525234) (lf 8389615731) (lf 8389615731))) (node (node (lf 57728185999399) (lf 136354475212896) (lf 57728185999399) (lf 57728185999399)) (node (lf 99135754527527676485861384) (lf 9150593966940080570422) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66528037642281) (lf 9003074038853966594068) (lf 66528037642281) (lf 66528037642281)) (lf 3293455))) (node (node (node (lf 110511187370117) (lf 3359055) (lf 110511187370117) (lf 110511187370117)) (node (lf 1369155862660481064) (lf 7527046288075924013086) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 53331750412361) (lf 15973736558) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503584177088541573222) (lf 6494001601647080685604) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12147925125) (lf 3539325) (lf 12147925125) (lf 12147925125)) (node (lf 105015642742935) (lf 7084369471799921393704) (lf 105015642742935) (lf 105015642742935)) (node (lf 2040025) (lf 855771899526365196) (lf 2040025) (lf 2040025)) (node (lf 136905641320629) (lf 9002803834970951778346) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 123705863954585) (lf 1687630) (lf 123705863954585) (lf 123705863954585)) (node (lf 139650796011678) (lf 113262583201856) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990885) (lf 765699907515662356) (lf 1990885) (lf 1990885)) (node (lf 1711436586065690716) (lf 1540152) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 128104984289447) (lf 8855148807692109463576) (lf 128104984289447) (lf 128104984289447)) (node (lf 8560226109437932765320) (lf 8855355999663247949896) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789388457) (lf 792724804620124198) (lf 132506789388457) (lf 132506789388457)) (lf 3490077))))) (node (node (node (node (node (lf 90119) (lf 3490079) (lf 90119) (lf 90119)) (node (lf 128104984289417) (lf 6715371531134182948888) (lf 128104984289417) (lf 128104984289417)) (node (lf 5167996939) (lf 9372026965513663807564) (lf 5167996939) (lf 5167996939)) (node (lf 132506789159081) (lf 1044926383753330726) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7379454317793297612932) (lf 3359063) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 132503030833321) (lf 98966650126366) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 8707493781512778776584) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090831) (lf 91270471270436) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1677910023) (lf 3473791) (lf 1677910023) (lf 1677910023)) (node (lf 1107986125593821334) (lf 7527136365566029725736) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 16711885001) (lf 1098966279404814348) (lf 16711885001) (lf 16711885001)) (node (lf 139104933028021) (lf 8707664936990316838954) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 1008911880453079192) (lf 2080894) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 175926222979120) (lf 139650862661696) (lf 175926222979120) (lf 175926222979120)) (node (lf 1876069) (lf 936836693356052500) (lf 1876069) (lf 1876069)) (node (lf 139105067180221) (lf 15570108472) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 2483134469) (lf 3326251) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 112160387203096) (lf 26941055131685) (lf 26941055131685)) (node (lf 100344237589254090412032012) (lf 122606553661476) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 96767761121328) (lf 16846266603) (lf 16846266603))) (node (node (lf 11476885643) (lf 3228003) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177462849682) (lf 8855247890182446678046) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1080987069898670284) (lf 6125057697579801018376) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 62129856716849) (lf 96768029491236) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 31337759285257) (lf 139648178307096) (lf 31337759285257) (lf 31337759285257)) (node (lf 31339638497305) (lf 9298275998224501112872) (lf 31339638497305) (lf 31339638497305)) (node (lf 1663131) (lf 7010528436916257636364) (lf 1663131) (lf 1663131)) (node (lf 16712130803) (lf 129753781469226) (lf 16712130803) (lf 16712130803))) (node (node (lf 810742502202318980) (lf 136351656640566) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 125907840344261) (lf 7084369478396991160372) (lf 125907840344261) (lf 125907840344261)) (node (lf 15906676933) (lf 765693304271880212) (lf 15906676933) (lf 15906676933)) (node (lf 140204578889919) (lf 129755123646526) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1105927) (lf 3506487) (lf 1105927) (lf 1105927)) (node (lf 95119232770189) (lf 9297978751853001097240) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 14966636582) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 68726792233005) (lf 127554087092280) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1215988393071165446) (lf 3342703) (lf 1215988393071165446) (lf 1215988393071165446)) (node (lf 11363716797751741415444) (lf 9371810767442782191646) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 680007) (lf 792708304966385672) (lf 680007) (lf 680007)) (node (lf 132507057660081) (lf 12617809956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 972861642219094152) (lf 98967321215016) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 139101174472885) (lf 9150404810258172526636) (lf 139101174472885) (lf 139101174472885)) (node (lf 778319) (lf 103363488710668) (lf 778319) (lf 778319)) (node (lf 113643491687329514818043960) (lf 9002866888664269963312) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1035927981128999046) (lf 113263388508236) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 57729259987013) (lf 9298276004821570879540) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 103364025581588) (lf 15638257831) (lf 15638257831)) (lf 3514795))) (node (node (node (lf 1122313) (lf 3178821) (lf 1122313) (lf 1122313)) (node (lf 8707655931444491223180) (lf 92369580261406) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405532717199) (lf 679992) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 1044949473497514064) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 1098981675319459988) (lf 123156577386536) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 2023575) (lf 7010429357724455305228) (lf 2023575) (lf 2023575)) (node (lf 2007157) (lf 1044926379994841126) (lf 2007157) (lf 2007157))) (node (node (lf 105014166282395) (lf 113261241024556) (lf 105014166282395) (lf 105014166282395)) (node (lf 8523341879) (lf 136351522422836) (lf 8523341879) (lf 8523341879)) (node (lf 1013431976714764448) (lf 738678309348737038) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 1007731) (lf 12617924658) (lf 1007731) (lf 1007731))) (node (node (lf 31338833158153) (lf 139654083887216) (lf 31338833158153) (lf 31338833158153)) (node (lf 114912455614601) (lf 9372080996614564446262) (lf 114912455614601) (lf 114912455614601)) (node (lf 108807456308923179341512744) (lf 792723705108496420) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3227925)))) (node (node (node (node (lf 1138821) (lf 3227941) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 8855193843688383250456) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 13758980235) (lf 1004399483054063624) (lf 13758980235) (lf 13758980235)) (node (lf 8855486620552901755048) (lf 792727003643379754) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 131953275011240) (lf 112160789856286) (lf 131953275011240) (lf 131953275011240)) (node (lf 123709085573325) (lf 738678308946083848) (lf 123709085573325) (lf 123709085573325)) (node (lf 140203773485263) (lf 846770199440212004) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3691241495) (lf 92369177608216) (lf 3691241495) (lf 3691241495)) (node (lf 31339772813353) (lf 9371810772940340330536) (lf 31339772813353) (lf 31339772813353)) (node (lf 1007709) (lf 6567779557548658819084) (lf 1007709) (lf 1007709)) (node (lf 16980549861) (lf 855777391849963562) (lf 16980549861) (lf 16980549861))) (node (node (lf 1351717) (lf 112162266251316) (lf 1351717) (lf 1351717)) (node (lf 106115557105825) (lf 131955086458956) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047258149) (lf 10738630676) (lf 7047258149) (lf 7047258149)) (node (lf 1139548161054703836) (lf 1044939579771912254) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 4630814725) (lf 3244337) (lf 4630814725) (lf 4630814725)) (node (lf 59926403964965) (lf 138548666662936) (lf 59926403964965) (lf 59926403964965)) (node (lf 130305886871749) (lf 1310803) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040943819) (lf 1062946279820984368) (lf 16040943819) (lf 16040943819))) (node (node (lf 5167751181) (lf 3506535) (lf 5167751181) (lf 5167751181)) (node (lf 31339638579237) (lf 7084369466302363254814) (lf 31339638579237) (lf 31339638579237)) (node (lf 679955) (lf 7010501413119470108680) (lf 679955) (lf 679955)) (node (lf 62129454063665) (lf 8707664933691781955620) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573028832560988168) (lf 98966650126366) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 66524816023593) (lf 112161729380396) (lf 66524816023593) (lf 66524816023593)) (node (lf 8389402717) (lf 6567833600744187363340) (lf 8389402717) (lf 8389402717)) (node (lf 17114783987) (lf 8707664940288851722288) (lf 17114783987) (lf 17114783987))) (node (node (lf 1026919682631049348) (lf 112163071557696) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 13758931077) (lf 9371765743541136310324) (lf 13758931077) (lf 13758931077)) (node (lf 15369543845) (lf 93468420816916) (lf 15369543845) (lf 15369543845)) (node (lf 1148555360443547838) (lf 127557308317776) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 4764852231) (lf 3391803) (lf 4764852231) (lf 4764852231)) (node (lf 130303739125901) (lf 9150449835259330035736) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 14966669354) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091627) (lf 104466222415934) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 86871016292486) (lf 3482023) (lf 86871016292486) (lf 86871016292486)) (node (lf 99517816152213) (lf 9150593953745941037086) (lf 99517816152213) (lf 99517816152213)) (node (lf 581655) (lf 96766150443016) (lf 581655) (lf 581655)) (node (lf 1085498367919390896) (lf 107763145932836) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10671579275) (lf 112161460944936) (lf 10671579275) (lf 10671579275)) (node (lf 138551351550132) (lf 9371846803936382615596) (lf 138551351550132) (lf 138551351550132)) (node (lf 1827023) (lf 9395699724) (lf 1827023) (lf 1827023)) (node (lf 136905708437736) (lf 127555160834096) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 31338833174565) (lf 138552156323916) (lf 31338833174565) (lf 31338833174565)) (node (lf 57730333745221) (lf 9150449851752004452406) (lf 57730333745221) (lf 57730333745221)) (node (lf 15503777959) (lf 855787293226024980) (lf 15503777959) (lf 15503777959)) (lf 3293449))) (node (node (node (lf 9740205152082650513412) (lf 3293509) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1450033) (lf 8264898036627138740254) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125297806) (lf 1540191) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855504637150434525356) (lf 1062977066146562152) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1677893637) (lf 3219847) (lf 1677893637) (lf 1677893637)) (node (lf 34638441930791) (lf 139649252048936) (lf 34638441930791) (lf 34638441930791)) (node (lf 8120967257) (lf 738678309214519308) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867061) (lf 114360350015526) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 105014031999119) (lf 138550008840236) (lf 105014031999119) (lf 105014031999119)) (node (lf 106115691372703) (lf 109963377180726) (lf 106115691372703) (lf 106115691372703)) (node (lf 876645) (lf 10738581518) (lf 876645) (lf 876645)) (node (lf 17114816755) (lf 129754318340146) (lf 17114816755) (lf 17114816755))) (node (node (lf 57728186064937) (lf 6198817661073102192664) (lf 57728186064937) (lf 57728186064937)) (node (lf 128107668906181) (lf 8855446067257749012544) (lf 128107668906181) (lf 128107668906181)) (node (lf 136905372803303) (lf 855774099891798052) (lf 136905372803303) (lf 136905372803303)) (lf 3375385)))) (node (node (node (node (lf 1204363) (lf 3211559) (lf 1204363) (lf 1204363)) (node (lf 1342130966025822218) (lf 6641602569237720039448) (lf 1342130966025822218) (lf 1342130966025822218)) (node (lf 44535388921869) (lf 122606285062156) (lf 44535388921869) (lf 44535388921869)) (node (lf 7449976939) (lf 855777398426681386) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033287691) (lf 3375457) (lf 5033287691) (lf 5033287691)) (node (lf 3691421747) (lf 138549069316126) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353743) (lf 801728703729385480) (lf 132506252353743) (lf 132506252353743)) (node (lf 1144046262788374734) (lf 93469494558756) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 12282175639) (lf 100065759117336) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558553) (lf 9150503887250951602216) (lf 35737953558553) (lf 35737953558553)) (node (lf 1827037) (lf 8707601870102859120652) (lf 1827037) (lf 1827037)) (node (lf 2023543) (lf 1062952877561839658) (lf 2023543) (lf 2023543))) (node (node (lf 10773348927599370633253) (lf 136351522422836) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 106115624206496) (lf 136354475212896) (lf 106115624206496) (lf 106115624206496)) (node (lf 7852564549) (lf 738671706507608084) (lf 7852564549) (lf 7852564549)) (node (lf 9335178535360133824700) (lf 12752224318) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 13221568645) (lf 13221568645)) (node (lf 59926672416781) (lf 7379508360984463310872) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323589) (lf 122606552809508) (lf 130306155323589) (lf 130306155323589)) (node (lf 9224444023324234301610) (lf 103366039699506) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 94567463469188) (lf 3309929) (lf 94567463469188) (lf 94567463469188)) (node (lf 64324987412517) (lf 8264961087021922041886) (lf 64324987412517) (lf 64324987412517)) (node (lf 134155184308372) (lf 6494001586253917896712) (lf 134155184308372) (lf 134155184308372)) (node (lf 132507192107241) (lf 855774093315080228) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520954929289) (lf 112160789856286) (lf 88520954929289) (lf 88520954929289)) (node (lf 94300641436780481776877592) (lf 138550008840236) (lf 94300641436780481776877592) (lf 94300641436780481776877592)) (node (lf 1024093) (lf 8707655913298387664908) (lf 1024093) (lf 1024093)) (node (lf 16577781943) (lf 855780690384846896) (lf 16577781943) (lf 16577781943))) (node (node (lf 1324114368224616454) (lf 139650862661696) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 13893181639) (lf 9150485879449511854132) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 8707655917696434176020) (lf 7047274535) (lf 7047274535)) (node (lf 3162371) (lf 130857453863016) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134560903) (lf 3244351) (lf 10134560903) (lf 10134560903)) (node (lf 103915728511117) (lf 9150503878454858579992) (lf 103915728511117) (lf 103915728511117)) (node (lf 61028331806735) (lf 1004407182319927344) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104396091621) (lf 129754989854828) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1204243) (lf 3195253) (lf 1204243) (lf 1204243)) (node (lf 134702859460773) (lf 9298239963929923944478) (lf 134702859460773) (lf 134702859460773)) (node (lf 1777863) (lf 12617580552) (lf 1777863) (lf 1777863)) (node (lf 111830139851395719213236274) (lf 129753378816036) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 19059671060) (lf 136350717116456) (lf 19059671060) (lf 19059671060)) (node (lf 1564735) (lf 9150593961442522431532) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 9002866868873060663308) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 136905574121688) (lf 134152230699056) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 26940786663433) (lf 138552290541646) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135164195684672269221896) (lf 9298059833138968330294) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 66527500755017) (lf 104463537258516) (lf 66527500755017) (lf 66527500755017)) (lf 3244301))) (node (node (node (lf 92919001325703) (lf 3244363) (lf 92919001325703) (lf 92919001325703)) (node (lf 62126769446953) (lf 94568603549726) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523156041) (lf 14966980688) (lf 44535523156041) (lf 44535523156041)) (node (lf 1957999) (lf 15839002732) (lf 1957999) (lf 1957999))) (node (node (lf 99516071190661) (lf 3441021) (lf 99516071190661) (lf 99516071190661)) (node (lf 105015642841255) (lf 9150395800859894513704) (lf 105015642841255) (lf 105015642841255)) (node (lf 8120901657) (lf 801728703997820940) (lf 8120901657) (lf 8120901657)) (node (lf 13724936103172250566708) (lf 846773498377797674) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 8191210140627843072142) (lf 1572928) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 105565935550622) (lf 136351656640566) (lf 105565935550622) (lf 105565935550622)) (node (lf 1594336947366314084) (lf 12617629710) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 14020088513050675347548) (lf 127555966140472) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 92919941079177) (lf 7379409281792660979736) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 9372026958916594040896) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108608430249) (lf 1098968479770247204) (lf 128108608430249) (lf 128108608430249)) (lf 3391773)))) (node (node (node (node (lf 1409359877) (lf 3162411) (lf 1409359877) (lf 1409359877)) (node (lf 128654404575370) (lf 9371720692151699734552) (lf 128654404575370) (lf 128654404575370)) (node (lf 44535388872717) (lf 1004407179904008204) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449960491) (lf 1062942981286101034) (lf 7449960491) (lf 7449960491))) (node (node (lf 11476770955) (lf 3490145) (lf 11476770955) (lf 11476770955)) (node (lf 11289920813158069854226) (lf 7379508364282998194206) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 132506252353737) (lf 1044923083607834632) (lf 132506252353737) (lf 132506252353737)) (node (lf 62129856946257) (lf 7010555471708161441828) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12282224791) (lf 123155503644696) (lf 12282224791) (lf 12282224791)) (node (lf 66524279136281) (lf 9150593959243499175976) (lf 66524279136281) (lf 66524279136281)) (node (lf 1827019) (lf 6494019602851450667020) (lf 1827019) (lf 1827019)) (node (lf 8523800691) (lf 104465013653546) (lf 8523800691) (lf 8523800691))) (node (node (lf 95119098552453) (lf 109963377180726) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953940561512800755716) (lf 139654083887216) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 16443580645) (lf 9002749779680795328532) (lf 16443580645) (lf 16443580645)) (node (lf 14093884496544902398014) (lf 15839232108) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 11074183301) (lf 3424565) (lf 11074183301) (lf 11074183301)) (node (lf 103915728511147) (lf 7084369463003828371480) (lf 103915728511147) (lf 103915728511147)) (node (lf 130306960629957) (lf 1062972118612672548) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930661) (lf 11946688562) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 918828891447050372) (lf 3244397) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 64325255864341) (lf 9371765731446508404766) (lf 64325255864341) (lf 64325255864341)) (node (lf 778329) (lf 91268592222216) (lf 778329) (lf 778329)) (node (lf 132507192074417) (lf 11006312484) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 119307817394313) (lf 136350046027806) (lf 119307817394313) (lf 119307817394313)) (node (lf 172631513350194) (lf 9371756731943835041836) (lf 172631513350194) (lf 172631513350194)) (node (lf 1810637) (lf 846774595876175884) (lf 1810637) (lf 1810637)) (node (lf 66528306077753) (lf 11811618864) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 127005875298439) (lf 131954818023496) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893165191) (lf 9298167918430513791028) (lf 13893165191) (lf 13893165191)) (node (lf 108203214782563847118569510) (lf 7010564470111323176980) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (lf 3285391))) (node (node (node (lf 11208351879) (lf 3440961) (lf 11208351879) (lf 11208351879)) (node (lf 130304812884133) (lf 9150666008041444212760) (lf 130304812884133) (lf 130304812884133)) (node (lf 131405666967751) (lf 1062972119552196658) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104396091565) (lf 12751994942) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10403094675) (lf 3252619) (lf 10403094675) (lf 10403094675)) (node (lf 1098981675319574692) (lf 98967321215016) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2023647) (lf 720657313635139596) (lf 2023647) (lf 2023647)) (node (lf 16846348531) (lf 792724797640802342) (lf 16846348531) (lf 16846348531))) (node (node (lf 1288081172555022350) (lf 98967589650476) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 35738356211743) (lf 100067638165556) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457315920) (lf 8707908114877520871436) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 8389615723) (lf 1098976173398360114) (lf 8389615723) (lf 8389615723))) (node (node (lf 57727112241161) (lf 138553498501216) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455614661) (lf 9298167919530025418806) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129453998121) (lf 129752305074196) (lf 62129453998121) (lf 62129453998121)) (lf 3326223))) (node (node (node (lf 110512261243017) (lf 3440975) (lf 110512261243017) (lf 110512261243017)) (node (lf 1369155863667154988) (lf 8264916051025648255006) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 62127843434569) (lf 16376389748) (lf 62127843434569) (lf 62127843434569)) (node (lf 13503521126143666995278) (lf 747687701855387684) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 810731505810817156) (lf 3359103) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 135802505322663) (lf 8264961092519480180776) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777817) (lf 882793497290637324) (lf 1777817) (lf 1777817)) (node (lf 16980549875) (lf 96768432144426) (lf 16980549875) (lf 16980549875))) (node (node (lf 123708011454623) (lf 1835104) (lf 123708011454623) (lf 123708011454623)) (node (lf 1581121) (lf 123158187999296) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 792721505279934484) (lf 1925351) (lf 1925351)) (node (lf 14020088513050675347548) (lf 1062953972912341048) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 128104447402121) (lf 9150296712871999160344) (lf 128104447402121) (lf 128104447402121)) (node (lf 8560262138234951729288) (lf 9150503904843137646664) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835899593) (lf 801732003874881574) (lf 136904835899593) (lf 136904835899593)) (lf 3522845))))) (node (node (node (node (node (lf 155655) (lf 3522847) (lf 155655) (lf 155655)) (node (lf 792726454291169416) (lf 7084306412609045069848) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12175328513094859710474) (lf 9298276018015710412876) (lf 12175328513094859710474) (lf 12175328513094859710474)) (node (lf 136904835670185) (lf 1062940782262845478) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 900812294652502150) (lf 3408215) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 132504104607917) (lf 100066161770526) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192777) (lf 720654014831771656) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735783) (lf 6494019616045590200356) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 3691192343) (lf 3506559) (lf 3691192343) (lf 3691192343)) (node (lf 1107989974220062870) (lf 8265006128515753967656) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 14564270233) (lf 10738565132) (lf 14564270233) (lf 14564270233)) (node (lf 16712114405) (lf 9002812842170206535722) (lf 16712114405) (lf 16712114405))) (node (node (lf 123158188531870) (lf 100067638165556) (lf 123158188531870) (lf 123158188531870)) (node (lf 106115691421873) (lf 112163608428616) (lf 106115691421873) (lf 106115691421873)) (node (lf 7315726437) (lf 1044923084413141012) (lf 7315726437) (lf 7315726437)) (node (lf 139104664527037) (lf 1099008059235991608) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 4630618117) (lf 4630618117)) (node (lf 26941055131661) (lf 123155503644696) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724082885) (lf 122606956314666) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906726091) (lf 103365905481776) (lf 15906726091) (lf 15906726091))) (node (node (lf 13624500363) (lf 3260771) (lf 13624500363) (lf 13624500363)) (node (lf 133052988022930) (lf 9150395795362336374814) (lf 133052988022930) (lf 133052988022930)) (node (lf 1080987069898670280) (lf 6493992579054663139336) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129722695761) (lf 801730897383931940) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 48932092846089) (lf 92369580261406) (lf 48932092846089) (lf 48932092846089)) (node (lf 66524279119913) (lf 98967589650476) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056347) (lf 8707628891700623392780) (lf 2056347) (lf 2056347)) (node (lf 17114800375) (lf 134151828045866) (lf 17114800375) (lf 17114800375))) (node (node (lf 1026919682631073957) (lf 138550679928886) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 15369576645) (lf 7379517383576880857140) (lf 15369576645) (lf 15369576645)) (node (lf 15906676901) (lf 7010528441314304147476) (lf 15906676901) (lf 15906676901)) (node (lf 140204578824383) (lf 114362363281476) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1006706695) (lf 3178809) (lf 1006706695) (lf 1006706695)) (node (lf 130303739125925) (lf 9371765728147973521432) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 122606955462698) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824881924623630630956) (lf 129753110380600) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1216014781350232070) (lf 3375473) (lf 1216014781350232070) (lf 1216014781350232070)) (node (lf 103915996995749) (lf 8855355976573503766558) (lf 103915996995749) (lf 103915996995749)) (node (lf 974931) (lf 7010555456314998652936) (lf 974931) (lf 974931)) (node (lf 132506789224625) (lf 8560145024297365651492) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 972865490711134344) (lf 100066832859176) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 139101174472877) (lf 9371765739143089799212) (lf 139101174472877) (lf 139101174472877)) (node (lf 1040479) (lf 855760899175546892) (lf 1040479) (lf 1040479)) (node (lf 13872496543862660726840) (lf 104465416306736) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 126456052375686) (lf 123158993305676) (lf 126456052375686) (lf 126456052375686)) (node (lf 57729259986953) (lf 9372062981116543303732) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040911047) (lf 1062930883168108564) (lf 16040911047) (lf 16040911047)) (lf 3178761))) (node (node (node (lf 40133852209157) (lf 3195205) (lf 40133852209157) (lf 40133852209157)) (node (lf 8707709976289488486540) (lf 6641584558137745408030) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 131405532684431) (lf 1826872) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127393965) (lf 1062963872007028816) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 801725406134829203) (lf 3506553) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 1499191) (lf 131952670539816) (lf 1499191) (lf 1499191)) (node (lf 1108007568620961942) (lf 8707529812508821061644) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 68727597867123) (lf 11140530214) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 105014166282391) (lf 123156845821996) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523341855) (lf 138550545711156) (lf 8523341855) (lf 8523341855)) (node (lf 1013431976714698912) (lf 747685508603494414) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17114833147) (lf 8707718984583891894322) (lf 17114833147) (lf 17114833147))) (node (node (lf 57728185999397) (lf 138555109113976) (lf 57728185999397) (lf 57728185999397)) (node (lf 128106595147913) (lf 9371846814931498893376) (lf 128106595147913) (lf 128106595147913)) (node (lf 108807751456828358694338600) (lf 801730904363253796) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3277077)))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 1044931881915957384) (lf 9150341748868272947224) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15772278987) (lf 122604673761288) (lf 15772278987) (lf 15772278987)) (node (lf 9150634525732254580904) (lf 801734202898137130) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 2885787659) (lf 3391835) (lf 2885787659) (lf 2885787659)) (node (lf 131954281685164) (lf 123155906297886) (lf 131954281685164) (lf 131954281685164)) (node (lf 132505178595533) (lf 747685508200841224) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203773452495) (lf 7010528450110397169700) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 10268893331) (lf 94568200896536) (lf 10268893331) (lf 10268893331)) (node (lf 31339772813337) (lf 7527172394363048755240) (lf 31339772813337) (lf 31339772813337)) (node (lf 680011) (lf 738667308461096972) (lf 680011) (lf 680011)) (node (lf 16980549813) (lf 1062942977796014122) (lf 16980549813) (lf 16980549813))) (node (node (lf 29140078370853) (lf 113261777895476) (lf 29140078370853) (lf 29140078370853)) (node (lf 869299194305052832) (lf 138552156323916) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 7852630117) (lf 6272631656766815633428) (lf 7852630117) (lf 7852630117)) (node (lf 1139548161054703804) (lf 1062953978281427006) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 9463472261) (lf 3309873) (lf 9463472261) (lf 9463472261)) (node (lf 59926403964941) (lf 139648178307096) (lf 59926403964941) (lf 59926403964941)) (node (lf 112713566560397) (lf 1826976) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943787) (lf 1098975076840013872) (lf 16040943787) (lf 16040943787))) (node (node (lf 9887797121270128132100) (lf 3178857) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 31339638579221) (lf 7379517371482252951582) (lf 31339638579221) (lf 31339638579221)) (node (lf 16443285653) (lf 8560027915313891016712) (lf 16443285653) (lf 16443285653)) (node (lf 13577312605488510992464) (lf 9002812838871671652388) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10330573028832560971784) (lf 100066161770526) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 66524816023577) (lf 123156845821996) (lf 66524816023577) (lf 66524816023577)) (node (lf 794717) (lf 792710503989641228) (lf 794717) (lf 794717)) (node (lf 16577880247) (lf 9002812845468741419056) (lf 16577880247) (lf 16577880247))) (node (node (lf 1368103) (lf 113262583201856) (lf 1368103) (lf 1368103)) (node (lf 1026932878649892996) (lf 8265006135112823734324) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9003074085041038983332) (lf 6567833605142233874452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1148555359906676926) (lf 129756331606096) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 2617434119) (lf 3473723) (lf 2617434119) (lf 2617434119)) (node (lf 103915728511141) (lf 9371810764144247308312) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 1004400585250062384) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127639757) (lf 107764757299268) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 113259295359110) (lf 3506545) (lf 113259295359110) (lf 113259295359110)) (node (lf 134702322573477) (lf 9298167906335885885470) (lf 134702322573477) (lf 134702322573477)) (node (lf 974871) (lf 103363220275208) (lf 974871) (lf 974871)) (node (lf 1085498367650955440) (lf 114360215797796) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 86871821664394) (lf 113260972589096) (lf 86871821664394) (lf 86871821664394)) (node (lf 138551351550124) (lf 9150503889449974857772) (lf 138551351550124) (lf 138551351550124)) (node (lf 2089183) (lf 1062952875548573708) (lf 2089183) (lf 2089183)) (node (lf 136905708437720) (lf 9003074054247129382960) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 22542605918217) (lf 139651667968076) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 9298023804341949300790) (lf 57729259970569) (lf 57729259970569)) (node (lf 9076870068535266164902) (lf 1098981673104474132) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326217))) (node (node (node (lf 79791760605869319544422404) (lf 3342661) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 35737416605737) (lf 8855193846986918133790) (lf 35737416605737) (lf 35737416605737)) (node (lf 8781650092566125265038) (lf 1827004) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9298240007368015970476) (lf 1099005863165591656) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 3556974613) (lf 3375485) (lf 3556974613) (lf 3556974613)) (node (lf 93696104730989123407855638) (lf 6715425583125804515368) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 6510288921) (lf 747685508469276684) (lf 6510288921) (lf 6510288921)) (node (lf 112434676557187077582389300) (lf 127554489745446) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 8191075032088930599054) (lf 139649520484396) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 140200686117047) (lf 112162400469046) (lf 140200686117047) (lf 140200686117047)) (node (lf 876647) (lf 90169483231246) (lf 876647) (lf 876647)) (node (lf 17114816747) (lf 134152364916786) (lf 17114816747) (lf 17114816747))) (node (node (lf 57727649128457) (lf 86871619387416) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 9150593972437638709312) (lf 128106595131529) (lf 128106595131529)) (node (lf 132506789404841) (lf 936838893184614436) (lf 132506789404841) (lf 132506789404841)) (lf 3408153)))) (node (node (node (node (lf 80273610948740) (lf 3227943) (lf 80273610948740) (lf 80273610948740)) (node (lf 129204227498123) (lf 6715389545532692463640) (lf 129204227498123) (lf 129204227498123)) (node (lf 42336231399437) (lf 1004392886252634124) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315742795) (lf 882798996190953514) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 3408225) (lf 5033517067) (lf 5033517067)) (node (lf 63225610018867) (lf 139648580960286) (lf 63225610018867) (lf 63225610018867)) (node (lf 123709085556937) (lf 87970057486344) (lf 123709085556937) (lf 123709085556937)) (node (lf 1144046262788341966) (lf 6567833613938326896676) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 10671546515) (lf 109961363914776) (lf 10671546515) (lf 10671546515)) (node (lf 66524816023607) (lf 9298077839840896450600) (lf 66524816023607) (lf 66524816023607)) (node (lf 1810635) (lf 9002749775282748817420) (lf 1810635) (lf 1810635)) (node (lf 8523817079) (lf 12617859114) (lf 8523817079) (lf 8523817079))) (node (node (lf 10773348923201055662084) (lf 138550545711156) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 106115489988768) (lf 138553498501216) (lf 106115489988768) (lf 106115489988768)) (node (lf 7852564517) (lf 846766899831537684) (lf 7852564517) (lf 7852564517)) (node (lf 1139544861982818492) (lf 13154877508) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 10000375941) (lf 3309875) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 8264952076524132401176) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724033677) (lf 122608164306980) (lf 114912724033677) (lf 114912724033677)) (node (lf 1941613) (lf 936846589766008882) (lf 1941613) (lf 1941613))) (node (node (lf 112159649513604) (lf 3342697) (lf 112159649513604) (lf 112159649513604)) (node (lf 64324987412501) (lf 8855256897381701435422) (lf 64324987412501) (lf 64324987412501)) (node (lf 134154915709076) (lf 747672308692598792) (lf 134154915709076) (lf 134154915709076)) (node (lf 132507192107217) (lf 1044925280483213348) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 88520954912905) (lf 113260301500446) (lf 88520954912905) (lf 88520954912905)) (node (lf 94300641405253634983526424) (lf 139649520484396) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1843421) (lf 9002803818478277361676) (lf 1843421) (lf 1843421)) (node (lf 9372063017957968363702) (lf 1044931877552980016) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 10847144912192706764806) (lf 112163608428616) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 15503794375) (lf 9371846808334429126708) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 9002803822876323872788) (lf 7449927719) (lf 7449927719)) (node (lf 3187075) (lf 130857722298476) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208302727) (lf 3350935) (lf 11208302727) (lf 11208302727)) (node (lf 130304812916909) (lf 9150593950447406153752) (lf 130304812916909) (lf 130304812916909)) (node (lf 100949364644900102929465414) (lf 1044957720908464176) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507057823949) (lf 134153036365940) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3422724115) (lf 3277173) (lf 3422724115) (lf 3422724115)) (node (lf 134702859460757) (lf 9372026940224896368670) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023641) (lf 104462731952136) (lf 2023641) (lf 2023641)) (node (lf 16577896691) (lf 134151425392676) (lf 16577896691) (lf 16577896691))) (node (node (lf 19059671052) (lf 138549740404776) (lf 19059671052) (lf 19059671052)) (node (lf 4362592311) (lf 9150666019036560490540) (lf 4362592311) (lf 4362592311)) (node (lf 12986944728738600517712) (lf 104463000387596) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 2056315) (lf 103366038847538) (lf 2056315) (lf 2056315))) (node (node (lf 57727649128487) (lf 139651802185806) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527523827993837576) (lf 8265060179407863906358) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 66528037642341) (lf 107762072190996) (lf 66528037642341) (lf 66528037642341)) (lf 3293453))) (node (node (node (lf 110511187370119) (lf 3391821) (lf 110511187370119) (lf 110511187370119)) (node (lf 1369129474381414440) (lf 6641602572536254922782) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 53331750412365) (lf 15570108499) (lf 53331750412365) (lf 53331750412365)) (node (lf 69826572574823) (lf 15973220462) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10268876933) (lf 3473789) (lf 10268876933) (lf 10268876933)) (node (lf 100617327796375) (lf 9297969753449839362088) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843417) (lf 87970325921804) (lf 1843417) (lf 1843417)) (node (lf 139104933028083) (lf 7010555475006696325162) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 8191210140077751713934) (lf 1638472) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 139650863194294) (lf 138550679928886) (lf 139650863194294) (lf 139650863194294)) (node (lf 1892581) (lf 738678309751390228) (lf 1892581) (lf 1892581)) (node (lf 1711436586065756268) (lf 129754989428792) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 128104447402149) (lf 7526983234382605828120) (lf 128104447402149) (lf 128104447402149)) (node (lf 128107668906121) (lf 9298276011418640646208) (lf 128107668906121) (lf 128107668906121)) (node (lf 136905372803301) (lf 11007164452) (lf 136905372803301) (lf 136905372803301)) (lf 3440925)))) (node (node (node (node (lf 2483101701) (lf 3195179) (lf 2483101701) (lf 2483101701)) (node (lf 128654404575370) (lf 98966247473176) (lf 128654404575370) (lf 128654404575370)) (node (lf 59928820162573) (lf 9395920908) (lf 59928820162573) (lf 59928820162573)) (node (lf 8255266859) (lf 1098971778305130538) (lf 8255266859) (lf 8255266859))) (node (node (lf 13624254603) (lf 3514795) (lf 13624254603) (lf 13624254603)) (node (lf 133602945179827) (lf 7527082316872943042590) (lf 133602945179827) (lf 133602945179827)) (node (lf 8855446076609906966728) (lf 1062937482117349384) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 62129856946225) (lf 8560081973902582349860) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 12282159239) (lf 131951596797976) (lf 12282159239) (lf 12282159239)) (node (lf 35737953542185) (lf 9298167911833444024360) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056415) (lf 6567806579146423091212) (lf 2056415) (lf 2056415)) (node (lf 7986896951) (lf 114360618450986) (lf 7986896951) (lf 7986896951))) (node (node (lf 125905692598437) (lf 112162400469046) (lf 125905692598437) (lf 125905692598437)) (node (lf 1459221259681832964) (lf 138555109113976) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 15638241477) (lf 90169885884436) (lf 15638241477) (lf 15638241477)) (node (lf 14093884496544365527102) (lf 15973449838) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 13221666949) (lf 3359031) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292621) (lf 7379517368183718068248) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 14966620196) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727060930637) (lf 12617777208) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112161729912964) (lf 3342701) (lf 112161729912964) (lf 112161729912964)) (node (lf 64324987297813) (lf 7600923336363444011038) (lf 64324987297813) (lf 64324987297813)) (node (lf 729159) (lf 765686707202113544) (lf 729159) (lf 729159)) (node (lf 132507191877809) (lf 855787294299766820) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 720660063086346376) (lf 138549069316126) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 172631513350186) (lf 7379517379178834346028) (lf 172631513350186) (lf 172631513350186)) (node (lf 2072797) (lf 7010564465713276665868) (lf 2072797) (lf 2072797)) (node (lf 13872496543863466164312) (lf 1062952877964492848) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 100066833784966) (lf 136352864600136) (lf 100066833784966) (lf 100066833784966)) (node (lf 15503777927) (lf 9371954894725486215220) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 8707664924895688933396) (lf 16040927463) (lf 16040927463)) (lf 3293443))) (node (node (node (lf 13355835527) (lf 3506497) (lf 13355835527) (lf 13355835527)) (node (lf 130303739076749) (lf 9372026936926361485336) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912858267791) (lf 14966734898) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507057627309) (lf 936856485370658884) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 12013707411) (lf 3375481) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675319574676) (lf 100066832859176) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826967) (lf 6051198665889813790732) (lf 1826967) (lf 1826967)) (node (lf 16577880243) (lf 8560081975002093977638) (lf 16577880243) (lf 16577880243))) (node (node (lf 1288081174635470870) (lf 100067101294636) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 69823350956087) (lf 105565196386356) (lf 69823350956087) (lf 69823350956087)) (node (lf 123709622460577) (lf 127552744914956) (lf 123709622460577) (lf 123709622460577)) (node (lf 1024123) (lf 11945836594) (lf 1024123) (lf 1024123))) (node (node (lf 31339370061861) (lf 139653010145376) (lf 31339370061861) (lf 31339370061861)) (node (lf 128106595147973) (lf 9371954895824997842998) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500509225) (lf 134150351650836) (lf 66527500509225) (lf 66527500509225)) (lf 3391763))) (node (node (node (lf 756688309476966532) (lf 3457359) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1369155863667154984) (lf 8855211861385427648542) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 62128917192783) (lf 720652915320127496) (lf 62128917192783) (lf 62128917192783)) (node (lf 13503584177088541573198) (lf 846768000416923684) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1237015) (lf 3383707) (lf 1237015) (lf 1237015)) (node (lf 855784546461073558) (lf 9150404808059149271080) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 15101272265) (lf 936836692819181580) (lf 15101272265) (lf 15101272265)) (node (lf 139104664576181) (lf 801734195918815274) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 123708011454617) (lf 1966192) (lf 123708011454617) (lf 123708011454617)) (node (lf 35738356228145) (lf 131954281152576) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990887) (lf 801728704534691860) (lf 1990887) (lf 1990887)) (node (lf 1711436585663037532) (lf 12751192120) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 97318121808009) (lf 9297870665461944008728) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 9371864833728054919240) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899561) (lf 91270202982438) (lf 136904835899561) (lf 136904835899561)) (lf 3359007))))))
set_option maxRecDepth 524288 in
private def p33994 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c2c151338a12050a895c547225544c647f8894a1f3151c87c512f8aa20db4896c11d02e144ae2ac889511fe43e63ff88fd21f144a628490e8a223151c88850fb8a6a43ea88bc54b222d449e1c0889d113e217a892c5050c021d4a891c895224323fc47e511f8a82196c3c9511d8a8e1c8c1af879ca237151c39183690f3943ee1b090faa23313bc2ac511789f614dc2b251158f3a444e47e88ff10b20e02888c52d21b243fc47884c111e6225c2ac510f8ebe44362a4810d052a0d8c19e884d11e620040af510b8e460d7c87f50f78a9643da884c3b507fd441e7f98778a20b23cc47851038a920d640af510191e621c2879c50921e543fe2a3875921b21e7487ec8f111e6240287dc5470eb2436447888f31002240487cc15f099e1e7287bc50121c543d63fb8154a1e705e4878c111028543be2df87aaa1db1de42ac8ff39fe623c2875c7270a9e17b42c1876f0d061eaa874c1150285439e3838ff90b05439637b87010b05201644f88048feb23cc3fa50e38a761592473c89d113e239a870c35d1f8a0e0486fc7ff21bb23fc42c50db822a1ccc18150d98eb21de286bcfc521ab0554869c7ff21a323fc3f946738a9619ca867c727219b1c2c865c4fb0e9d43260a68170a18f00b40cb50c58a7a0e8c25950c3813a405a409c06d102623ac3e350c18b9a172c27350bf8c5e1a4285ec7330f591f0e2e687c2a177160407282a6a17300dc05e50b7813a02d285ac59b0c1542ce2cf83ed0c1d42c62cd866c843f0274124821ea15f18a404e824d043d412e13b904b101542b62e29074a15710c413050a98b921a42853c0a50a5102fe2d18790817702ec00680bea14b141427350278b9218bc81381c6a14718a410d50a18b521c4a84fc61d212d42762e281fb209d157e26a84d70abd426e2df8690a133037c168901aa12f024c10a50958a6e12d2849c72b212314143038750a11f028c10e508d8a7e1e42845c0b500160332436c89310d910c621884430a510d4e3c38352a113037c843c03701f9421630c864aa10708fc10f43b98772005a840c57d0b02071c00982a8a0ff202c8258278a0fb004400a81c70afe0aa283dc4f909cd41e62ce860c91b71ad430647c380c607123aac7c311b51d363a684d70ea922ce46e88b2a0ef188c335507580ba071a3e9c8ed0fa541ce2a08790a0e320843dd9012a0df160434847b58f6a0022836c81311d641ae41482768f731ee400450698b4e19aa833c16d019941963188528a0c7237445e48d591aa23b44585061a07a09fa82fc5950741236601e82d3035910f621e842d0a5120ce3f087c191d620ca3cbc7c111b11e3e3c785190f2d417603184e6a0b716fc30650598b7e182a82bc3a10de6415643588d79186235a829c64704f21ef682588ba8f6f035c369886510d61edc3de88330fce235c14e86f1063a03c2828c03904b60692824c6192091413e02e81c2a09b1f4c825c8ed1055412604784210c92408e45c87b7204522fe3e188bea08f23ac4095045808216b40d5504388420e8240bc8b90c911eee3dd8816915715d43e188aa80bf017c23385c70781410633486258c4a189c294503f84f240f640988eb105140ee08f8306a07316ac36d81ad001e0a9281bc6db0e2540d640a881f91da207a814c1f3206a06a42bb8579205140d6005800d038615f410e50338c52087241ac7bd106940c641988eb108d40be595828915b11f4640e87d0a05b01042d683aea05713ec25b47e981e21f063e087e8903b23ac40e400783b60bac2008007053940a60e1902780220872227c4d9060d1126227851708911f5e44987d6a04b23744345023903a0852810c0410b5a06a280fc8bd101b2374406501d8c66029c10f501b8db60a9a80cc5ab0db60a9c00781ac914b1eec4528574a02f18bc10e501585420a8c007857b035919ce29b84f70ac519be33785790ce5404e02581b4a02323fc3ff500f8b3e1822069c5a50f190346068801101a5120e808900f090611d44e95011a01e26f423c89b8a01f27144e4847d136d40360248b4b8b6a06d256dcadb0bba2d2a805c20f040e16843045009814e14a2803c0a30c520882309c8e311ca21722afc54b0abe1eac29184688c23184c2bb8610a00b152c27b84e6995f075c0e58caea007152c280856488df15342375001813a08fc05a43ed87da0f7c2734c1d983a139a7ffc7a90d293ff6318821c8dbb139c29486dd0b061dbc39b4fd59faa05dc7fdc14d002d10062da81b687f7100426a83fa9ff318b431585289fef141c0a245eb8a0e051a2f4c5eb0ad617a27fac7f51fe723cc44b4ff1880610927f7c7290e4a1dac2c148818a9e139c3d285288f8b1f144404fed81f205127f5c54d076a1024245846a88df0ed42374fe98a96125c29c85609fcf1b8415346978c5e088234ac6970afa1a527f2c7ff11fe1fb27f1c73306f13f8628481469fbf1e747eec805113e241a0a4c7350b0504fe0a484d9027d3f6e052821e9fb318643234fd78b66187433e4fd5822e052c0bb4fd38b3a18227e8c3230701193e3278fcf8cc2160a7e2c5491f893f3632886630b053f2e18583571f930a5417742c3852a0b0a7e3c4f5063a1d0a7e2c35d1f813f0e7e28fc3179a0c3c5d84fc5949a290c1858a389f870c8418a8baa9f8304340af4fbf8136027c2944fbd81be0a927ddc037016d) (ReplayFast.packedGroup 6 0x233443c4827919a209a268c8e509a1224e47288e2907b239441e488791e6221a06cc8f301b121de4798876907723cc41d46d591fe1b52444c8ff1111212e47f884a90af215c462489190ae22da441c857110521be42b886e8fb7224c3ed47cd91261f323f3c8c30fcd2236475888c8f6b23ac3da488f91d623023ecc8eb0fb11b5646886d48b7b22b42de4575914e15d2446c8a30ae9222e45485748a2722442894889911a144a443c88f0a25134644484d090eb222c26847df910e1342203c875080d03663ef80d8a4ab1c5c8de45558a861552929c10d02bf15240af525189de155e2a18556a49f086c2c08219249b0054153515189f214f48a8524b822205c27e3c71b1f8d43be2a790eea3f714248fd50c98aa24322871c54f21c5417e015905ea0330b3c80c5039859e40e22b3c54b0acd15962a585648ac7152c2b145618a961582235c54d08d515a62a5856888db153423644698a9a11a2238c54d08e11ece2a787b28f57153c3d547af8a9e1eba7f0c1151fc105d62a8817482df15440b741718aa205c20b9c55102e51eb62a787ac8f63153c3d852498ece47328d6c36f235945563969154a05308ec8144fe989fe3fa28bcc74f0e9a47443929178a48f1dbc3b6868721d644ec3a641778aa205da922c63f1f11490e1db84e6a483121431f8faea47f1024225523d8c021d2a91dc02f00fd48e62bf860aa1df1cc487752378e1a1bf489a52358ece42f2326c64d233d48ce2a683b509cd48c615e82bf1d6548be4268800a0c7047418148698c92418c434522d8a6a055289ec72b227945ee2a5917aa2030ecc7f883d5220221da915c5a10c1948a608a81448df71c9c3a787530df643aa88cc5432231489e1cc86e5096147be27a833100d2177c8f752258142053a2acc5430ab1488e3af90ec8253451409452218e2e1d6429a86ed11e21de290fc8e10e7d487607c91aaa41f1c9c907521b8a92040c0af52198dca04ac90bc0e9096948563b587690b0521ce4728872a41b19549065213863e3dea3f8c7f111ca21741c052118e56483e381874e8ffb218c3fe51efa3de04b2906c64d0b05482e29d9198a34f151c3b191a691fb23fc2a388fd0f3948262a590e2a40f239c3a352058e561c143a752038ec6151c1b287230f39480629791ff8ec647f61b3912ba256130c2608fdea3f71cac3a951f98ec60d948c451f789da1d8c1b3912aa3eb0c6c8f9c71b0e8d472e27e91caa17b15441b990bca3e3152c0c08564a3df133c3a34b498bb6177c5a4514189f645028f6c5090e9d47ae3a985c309cd47a6393874e8f7f0adc0aa40098012224c3df51e78a5e45be2a4916ea3971c3c8e551e5820604aa8cec53f2339478e07481549f8315241b48fc0a2bf0ed48af487b91fe21ea8f0cfbf23bf00bc05a51dd8a76231e2a5817b0a061592097c8c70d6104a609784c30251231e89088c6a3b714340aa51d98256475e8b3885c9197233446551d589b213943a751d38a82196c3c651d18e5217b43a551cf8a821e328e6c54f0e4e1eb28a0c7032281472e29f9186a39315043c9489d913a227c42f8384a38f124c23748f18e860c0618088f0a38b0d6408190df8702437c88151c3a20a216a8e0c53501de46fe8bb90d5025546f63b183671fbf151c7ef51158a8e44528ddc6ed21d946e629f8794a36f102429451b581e6005a8d9c6fd0b0546362a1852d0eb24632180c8f311c10bfe17f84e5060146c63fd889f11f146be3af86ed0ef13f7e7ef815ea35b1ccc8ca51ab822a46a627e8142a32b153c8ca51a78e2e0d6c88a51a588c2034286ed0dd070544b627e91528a2b146c28a912ca1ff1c5c87f50ed8a8613b429690eca3470bbc8d0c33d10832104426c8f3109920fe47f883e910b23fc44284d0a33f1cb43988582a33b13f425a519b8dca1d0a8ccc54b093a13fc2b0486190c621828cbc90510ff233443f51958ece1eb2846c70f2119464e37282de9fbb15241b48fdc9f931c6c1888fc8a32313b42978558a31f150c38d876306ca46363ce91230ab1462e1ab8380a3130a5419e518781f212d28c2c4f10bb21d1a2aac4eb090e15528c1c5c50c1946067df8016a2ff1da43c843d989960f628bec72b0e9d45ee29c849b0ac145e62fb91750b0545de0778154a2eb19343b5878ca2e716840d350f98eb20d9c868c15521a243e28b8c55106da45c40298174a2e315441b6912f2192052c00b4fdd8eb23f747e051418a7e12d288cc52f22311ffe42c885f11fe227c3ff889d2282057a8b7d119020622840af880790c6201a8b6ce3f1cae0aec6f5516b8a4e1e42421c8e5108545a629784ef223204ac44c916791ca1fc288dc7290e4a160a7eecfdd2235459647988f10ef5458e3ac9112a2c3216447f87ff02bd444e1af91132239437686e88fca2bf1a2c234515d8a9e0dc40b885270f5944c689887fea2b7118434951598ede1db42c15157806e03f400a80bca2ab1db437151538a7a12d28a8c3a30961453e296854310b2225447783830ab61aac3bd514d8b3619aa8a5c89f1139452631186b52161451e06f82a0a28b055486ac7f50fdd3f9608190d502bd02267f2812a810f021c0058088a28714ec3c850eb8bee43aa46dc5bf0b36236a8a0c4c30ab144fe7b28ec5055a3dea89ec5d10ea544ee37d87090b0544e63af8778a26f0a547b051358d06)) (q (ReplayFast.packedGroup 6 0xa541b191a11f914b0e961856509ae13648ae52c38a3614641b892c3277f0dc43d653bd8a8e15144eb53bb8c7e1d7c3bd4fc9821a3f229dcc5810cd94ede2088528908b201442253b58dda488a7e4c3631f914ece29688f0a763144c47c4089821a022492953af9a5234dc1158efaa75b08649d247d5901a1f52478c6ed11e14eae29688c4a74b4e949d693ab1de94eb611282311a454eae1158d30a74b3a6c9d28e8ca75308941198f14a74f08b479f53a5844e3442694c225046234a2090c0db02414e8e01e93a18b5606b29cfc365273b0d9c543539b96ea4e661b18a92a72f040c044921a87e30fc41f184e68b87170c2e084e6a72b3e847b282b51d8923f647e8556a727169c12f81aca72315442a7837aa71f041c095538da296155a9c5c4f51126459c3a384cf02554e26006821ca70f12542b353858a1a3f7a9c1c28304d54e0627f856491e323c48d74841820e0a541b2872323f22104177481f903e20aa9bfc53502ad4df62769312a6f714bc0aa48e386ba04344718380a6a314bc9a888aca6f301f408a85eaa6ef03bc4725375917e19229a3c0ef268d4dce3fa8156a6e31cac89248fd91fa22529b7c15526db1fec428536b86323dfa923c7270f5a491c3d853698b8a071a9a8d351112d4d9e92e9365a20a20029b1c8f90ff6230a9b0c00d01014d7e38b91bd820646f29aec73d1abd4d6e280917c8e0314ec2808700a6b31b948f45357807202d29aac59b0e9941a63149068a6a7225c3fa922ca6a31fd40aa534fa45a4d367fa9118a6970d14382839126934d0c3c75347861e04aa94dd29b11294d16187829502560bbc41f87eca6871b0c3a6534185120e4299fc68b08d11c063b3872724921eac1c491e90ea61e4c38086f70b7e4cd299ec72b23d20dbc3a987ad0f621c2499dc5bf22b14ce63d687b123d21d4c3b7876d0b7e16742c15337807206b299ac6230b051a3e399868f265d4cce3038752a663056c0c1532f86de45643d6532d8352002c0e1532b83c23cf2994c86f10214c9e347868d0b054c9625a84b10f1a03dc991c5a5075d03260a680c902dd4c861e084e6a4db0434936531f89a2240a98ecfbf01694c6e2ce8fd3263315fc3895317867a214c47d5315881a1132474c80711d14c4e7fa8558a623452c2ac530f8db21c4a986c11301054c2e32d8655075d4c2604c80b4a60f04540a35305876a11a2981c64f260348543c652738fea441493952378a7a454c25986e5073248da97fc89310e648da97ec8f925f7452c2ad52f98d161eaa326c6550c994bde2018888a5eb1ed445c52f389ca050a978c3b322c14bbe28492ed8c061d4a975c6030e994ba639e8e46902f223440b46178c2e2222973c7270ea54b9645785e2a5c744c42ab52e18e4e1eaa96fc4d509c6051296ec72324e94b6e2ff8582a5b314240a252d789ca051a96ac87f11354b4e0888146a5a30d8c92952cf8c4619b2966c05704114b2e1b98170a59316fc34952c780760eba43ac547020e1c8c43a89070f35465e22b91970f354b168218210a58713940b843d590e60f52960c11d0e660dcc181528d89e61b9425c839907b64a341ea52bf8a4611322e7c1bb0e6a173a95ec03501014aee39983730f65466e8cd84b4a57321e43fc52b78c0e17fc1d752b580a60202959c759254f1c5c95352b181024abe00980fca55b485429452ab865204ac954c4cf0e854a9e33c879aa54b13843a952a3806a00bc22452a1806e02d294fc40b0b054a76397829f0dc54a6e8088fc0995f13dc657529989ea0ca491052978c2a161c2f28649114622c294ac7170f354a4e0188080a523005407e50178146405a947c7b510114a36266873d02594a2e8cf87aaa5131d8c943c7170f39485e3729216a3e70c748f95285876a11aa941d1d1242a1e42940c107063a04b293fc717231949f62d1866aa4f714042b448ff823e23fa93cc5010ac10576081815c919f448c2ac47c588ae1abc3e288cea4ef1c5c93ac7590f3949ce8ed8778a4e316a41d7526f881211a2936c76306c63f7a935d07f032d49a62e481c6a4cf20340cb5265897240b417252638ece1eba445c0091115498639987aca4bf167c1d7525d8a6a44e281dc1b92075496e04e80bca46f48dc39f51918c7e1aba8c7c893231e46441cc86e5097149663da87e0a4af01042d681aca46f132c1e951918bb21d228c7c873112617641e984cb0e8d45c63b387aaa2d348dc3d551618806115a8afc4b1096a03ec1d750f9807e0eba873c40908d5431e30383faa0af1cac3a8504981d2454a821c031006a12ca806c11f1fdb01642734fe5875612c27eac0e9096d32be29b856091ff046400b48f38df2439a37dc5090df523b608e917091d714d487c48e58a8645a2471c54322c123762a48fe48fff150c3ff48d18b2a415a3dbc2b10f6d23362a88fd4918b13b48c748c38a6a45da460c22f209122ee249915e916f166486348ad8a864642454c5912085229e0ea8cae913f0774806486389fa3fb20b0c54902c115762a1855c88b3151422c455b8a86156a3cec5470f3905762a4815c8f3f151c3cf479b8a8e1e6a3d0c5470f41115e2a2845690a7218c4294513913e144a43ac89f10e91fee44f87fa8fcb23743f247cb91ba1f2a424c8dd10911ee647687b890cf23b443347e391da1f8a405c8ed1015228e47688ba90f3) (q (ReplayFast.packedGroup 6 0x36346fb82b91c9537666ec8ecf05723e0aa29c4fb0a7e1c0c258545187561112956c5412559512628480f922a6512425b53ff8b36168c3a552ff89d611ec2ab52d581ba028400b479b89d64ffa25fc4f10bb24bfa22bc47f0cf212fc3cd84c10996155c96a8456897f2414483887f2296115c25f8556a89f14bc8938558a89b34c474d82371e7d3f267e4821aa8931cac08a94478ea20514a21c0350b3e0fbc1d7543d8c52169c123866ca84b091401c80bc9e030c3c5ed4cb58b4a16a43c74b5796ae078c0eb81ef19492d5e5ab81e903a232d25a4cb491e812d5ea128ca696933b141188d5095b72b645a48adb16ad25764ae8767232a135c0694ea988d61a4a69ecea91e0208ac69e4ed99db23b12a1dc2e501be0aa24aec95d232a1d9c3d7919f0c46507629f87929a77507469d8d23045a344269dc22f1a7550766a78ec104563c52a0dc6b52169058e0b180a101994e6609b807ea6e7169c0d44fcf85060e427acc3391e2d3d1e0bc81709e3b0c6c9034f0d891a158276ccd5104563c5a753c17f24113a262d581a69a8f02b44cf4d3b846e3a32597c03903492576924834512ba2cbc5b24b45a6e62002597d43b052a2cbc4ae943b068e0d149248ea7168a2cec1878a1a968b3a9c7a38b2f12ba50eca0e838d235a0d149f88347232a1cc439687670f5e49242a78d3b05da2d14a148e89283602ec2a08fbf1a8d3a26398872d09ca3b6483a8177029a351c68f8231046a3a24a238f049a8f02ec05a80391f9e3aba69dc7670a9e34ec6a390c31e0534ee11282291d56511c7b34b459a762d12753cf4712ba50eca0e838d235a0d149f88347232a139426b87670f5e49242a78179289225aca0d93991a8f34fc7818235285a1e2c7b34d3b861e0d8c4fe4b4586c62a9a597c95d287650748d6834527e20d1c3b387af24922d14597838d28792d1659d82951eb20d8c540817d02f22d12597d1ad068a4fc41a3919509ae1d9c3d7854f1a762cbca1483391a8e02ec2a08dc09a8f348411882351d16511c7534b2fa8863c346a3862f043d2576a1d941d071a46b41a293f1068e465427284d70ece1ebc2a78b2f02f2512478e8f3d289e25726a3cd47046208d4a26544fa89e50a469082250452343ca238d4aa89f089c11882351d4e511c75e544d9d6a511c7be495da89a3d6414a895ca89b0d8c53b944b852a3d7a78ec3111e3a2572a0dc229044e506ca238d40a89302ec2a08fbf016a00bc01b81449e3b0c443b387af28523c74a22c36315092cbe1a291ad1b762cba753d4291e1d34ee7538eff0c5e087ca168d3b0f165112a23c6230b4e467aa22c2351eb52cbe5978f7ea887089411482271d6a3df49c98d46965f3d1ca1d941d235a0d149f8834706c6510c59793c986723c4a597ceff1d4e29d45938a1302fa13d408393c9165d3a9e1128229044e3a9c7ad93931a75510e3b394290f5d3d1ea0e838d235a0d149f883470ece1ebc7a3943da85250f27a3d1ad068a50741c6943b27e23d1c1748f30a8833efc950543f9e623cf415882af055a3d546dc93a31d49034e29f870d01a612c2a1ecf291e6a0ce4779541f8ece1ebc8ca8683283d50ee8d689729da746b41a28b5c9d273a4c76982291d45345e68b8ed3046a3a8aa1bcea51a3208d476a541da83a0d1c3b387af285250daa1cce75045e3882a18d42f067250c2a1bce5d286b0ce47105433855a37daa18cf7f055a3b2aa17cf13055a3a52a16d01d0c5e3f6e7ed85289e3b3c74a15cf47044a08a41138ecb1f4a4e4c6ab54298c5e086aa13c07900ea005aa0fc53f0ece467c386941f0f1950960ee8e7aa40f13b42ed92070ab1508e9a691769ebb07fc0d24b559e623ac41198f6c968b286c5aa93cb16893abe7578f5d1e5a08947564f5d845208b474b4eaf9e0a3bc41198e889b833efc8b480b49b7736ec18e8311143d36ee510832916b9364e6dd8dc11d5e0af46c94dc185760ae46e04dbb9eba36ec15f8ea6a8433d7c7b7873d1ed1507e26b84b10b4a467aa0dd41b1a1a0894696541da35a0d149f88e3ca83708ac1138e96a833169c0d350758b9241d2a0bc5c10e6d50562768558a82714fc32a870d0f1950463d787b10e624562a07c52b0aad503629584850aad502e01d9409813202daa03c4a1280b1b4423086caa80700f425c5385807a0104259529b821a1c6c2768369270a4a6c2ac464d8f2619343c852199126459c90c54018a1e115a9ffc52d0aad4ff627a812aa7f713dc29b8564a43313d490c8fc6a7f3144422b53f7912646129fac5a30e254fce27b8537233712c48cd84b4a7e30a8c37086df0f594fbe38985a909654fb625a84b101be466e01f80fc81131c6c27a92d11006022444980e923354fae90a930ea7d343040e350c589f243128b4c037007612ca326c7670c9a45a27fdc59b0415046e08b817502e6046c7fd53e7a33e1ec29c9c03927254f9604c80cea7c7124c34586cea7c317944488810a7bf148c22244e389b2138c1fe53dd84663a3a9edca9f08ee2a829ecce351b060acc6f5414b8e46463208bc14b022e05c29ebd32907394f563af91a0a7a7005410e4fcf8c463f3a9e8c231046e36d29e7c5e500da4f363e688b4a797041c9bb53c981de14bc8df53c788c212929e2c10711c94f0e1318fc984d6027411048459f92211496853c1a3f221344809202a343) (ReplayFast.packedGroup 6 0x55461b78390889f135c227554f85122b7aaa6d4ed03364b369668080a5130d9c944554b89da156444c889322ce4aaaaa4c02f071e0c1c0fc954780ae020aaa2c5ab0e25550e2368471076a12a2932c4b509f24992aa0c057038d0f6e39e83daaa7f06841724141a0860502180c3010e8154f62ec85db129554ee005800d019954e627f8491221154de37282e4aa6b18fc3bb553389ea0cbc3a355318bde17ec8ac4f639f1e3c5419c8f62aa5f08742bc81aca9af3af479e8f8529ae35327a7cf811f1210846a64e939d263bee77d8233044a3c8a77dcf4f045a3bea979c4d725e5337e6738cdf0466338aa86c1152a1a051aa77c35929dd2746029802f010511e6242847913a154b6480884d067901ce41a857480e301c400080728e831d042608748aa570b9416d86db055154a631f864514fd53be1ab835b157951ee11b947aa8db075ca364f1d8e363c729ddc53127754d1e0839346a90b18a4a774ae395c62b9aa40c22728c94e6601893989f9f0d0c7e753a783ce5212940c1e129013b0e15e8ec2a3e708949d346d589ea47ca256c4f52501036625680d8895712ac36a550f868a543a88ec7592239506e2df941a9e1b14e47864f4782223d1aa41c0552905509604e94249ebb00cc7ae552781460862a92c50123d14b2e08e92ca9177153c45d48a9804e22a2a73c4f729cd3a9e2818ea6a58705f496153a385b24e8aa91c53b24f154863b1835b250d547e8028caf08be017c2e3849d0d25547614983410426099c1638264a8c70454a31551b862e4382380c70121ed546619e8851109a201448095048d671554243889b11961acaa8bc17f27f55456398872d22b244d43d74463a00a171c23186928a9340442a4875f220613244445513822a01f4431551180b20f841e0550f8e0a1e3aa86c4d70609542e0c79436a71b4e3447c4775920244143ba550989ee14dc258550786860e5a6e4c5011b3b14e42b24ccb8e4e521a099c13309cd32ee6c98dc9055a36725abc1ff0351229e5ab8ccb114e3a0c0f08cba89c7138c2f5550586ce1e74267815eaa070a24301820eaa0353fc78782331de553fe112822d1e7153d639994f4a9fb34bc6a582291a4153ee32e83490f1d332e5ab8ccb1d3e073c76f54f98402537aa7bc4fb096553d608a84e6a9e7044489954f1823a0c1aa77c2410cd953b60cd828304213cce28491e89e170dbc1544d45846608b411b8f331e163514841c09d210553ae19793fca9d31fd488291db0ef9539e29b84b2a9cb048406d800b01f94b6e2f992daa9c716fc31585828eff140439393388eef1ddc286877e81130d8c18e808898a744648919202989315342a5896712ca11ec4b04c2f98a630bc624532d8b8a07cc2d0932ca9c3086410d800d29c140f6025903c986f015c03f4c2f844a30da0c4c189185d31a66348c53046630da9b9c03926e553862bc81a8984f309c6124c29813a0862613cc29044a309aa6fc5a129bb00e40d454db8a96137c2a884d3030e050aa68cc39183b136c26e84df09a6534460e54d998a208d463154d58b8a070260dcc1b29aa30daa6bc1e304622b62a6ac23118a5533e2d0820318c300cc0d44c1183fa533a607cc11186a303c0f48c60a9a715f433654d1846e31c2a39c22728e530362e481c488af100c3ac8456981753446058c3303ca3032605c1eb03be302aa68cc51186a07846074c4387ea020a620c363158930c66188c51186607346204c31a9a230c40ef8c42a9a3074c0e58c349183164446054cf8b8a015c0e254cd8c320852a65c5c90381531e02e81bea977531ca5d54c98c2a19221b4c36106d22daaa63c54f0aa20d641ad8a96a92f153c2a89497152e30ee1b18b78982330440f881e51875304660881e7181553160188082a987015c0e154c180ae06faa5fc81f04f952f602b94b18b8a070a571c54d0a9e2bb433c8ae2a763011c0354621a96231ba30fc61f0c424ec43be4193905a20340c9526d8e4649b2a5dc54f0aa22a241b38b84a2570d643b1852d225552e61bc8302a3fb14d43af91fca96f0124a4e54b583f252ce02b85c9038552c61a194af8a9615440c38c2ea95b01240db54ab8a9a153c34a54a98c3a0852a53c6a3294b16cc2f254a380965272a50c54f0aa20de2a4fcaed06ce2992611c54d0aa20344611549d8b6e06d2a4dc54d0a9e1ad434a54998c3a51c2a4bc551273d525630e948c8ca7194c2c14b4b80962d2aa49c0a30d2d054e2978152a8931c2ca2454918bca523e448881aa91b024ca38d47104ed522e2e4904e832700940c94c5798ae318462881e3186952262818564a90f14243a94ec385723b0a62bd48718ae079c619548783be07b461d548583c607a466240858a0a1424042548382660482a40c22528ff007c0cb547d8c520904847547b8b2651e480fd01f0c914f862d993e0a8e7023ca3953e18b1a4f84a3c515b8c46172435b915aa8f300940cb5477a05a0ebc01a8210a8eb0fac81654738c3a09eca38c81f042951be29f8528a8db012ca36504d84f64134057546d8b6a40f613d903d036951ae2b5856f0c9151a6036946790de1f3aa32c08f042921061878840a8c7140c0bf8142854b1b6c1525461805e5022a2fc59d0b7e18bc7e986f90b05517615c82af1d2d516ea2d82b9055e3ab2a2dceb905663d6aa2cc6230cd1515e2548468a8ab)))) (q (q (ReplayFast.packedGroup 6 0x3f92216c42d2b1118ce3199590a0fb0bd483e9081044148de2789236a4330c7490c518f89e2463a30fc6190c3d4aae27a92aaa64b14fc992543f8a6a53a2997c2ab287d4406399932e88eb11d488056858d9e10d43654635881618d2aaac52d2aaa57da908c4fb24215a0e296965ea54b13549525505a24240443b195048abf028c2af568183f60a422fbc5f70ea159fe3ac830b22255616133958504c1344611a8d10acfb1ca43a9567b807a06b2b3bc4af2ced58069d096010359238e3ac877a88130c5447143bd88120ef2b3cc4fb22a54bee97d8906acef49f422656758b4e066c336566d8cea59b2b39c137041d5996b3289aaace3102cb37c5c70d2559b62ec86aeacd711342248409094d59a674a8ed5045e3462b33c1152971599624389b0acc7196c24c8444acc31024236565f9fe61deab2ec3592be11f9e3f3886aacb71d7cb2cc6410ef5595e3208f9c891f1024247844aa36f15348db43ad875a12ca2fcc5f911315956862909922a1578e27685d92c6e121c44c95e3231d594e7f58608aca3219c45852078662481a245c40909164c12b0ec73306de1ec299fc409091e4cfa97fc31b1c950f5623d83d525fd4c4e297961d0aad054e297931302a50eee1dd84e6ac9f170c30555cf8aae239cae7564d89fa4c1ab25d15522694b5e26b92d6ac93174435751f58bb647d2b23c767223d545625a84b909f240b2519d5150f59281eb238a07064e28cab23c32906622bc2b22cdf70396382ab21d1152c560e02b20d1212a4158fe87795bd1fa61e32b1ed38b10b958ee1498304ac7308dc71647ff8ffe0e0ab1bc4870ab958d642b881aac6712cc93884b4a6234c4442f5631807a06923cad29d0c9e1e52b17c323065a0cbc501562d994637dc0e78e0aac57216c3fa91daac531ffc1c056278e1e4e1ab12c6e5270d588e0ea94b686ff0dfc71351b98e1e46e2932c53f24c958863b391d28667211c199561f81d248b2b0ec8972c371fd49bd56198b4a168c25851b18a6a1914b0391b10ef5585e1b1916eac2b4d349bf56138afa19aab08c8930e7d583e47c914b161d583631b94fd045e08d4779516f8a5a45ba917d22f067d01ce039829cac17007c0cc5609911a234ab03c533015a055ab02c29306791fa606b87e8ac071c44b00c3ab09714136113904cabc703a49c555cd9cf239c439e8e4a8fd31fa441b509589ee5734372909501d248b43fa885b2bc5573629a95cca5e309cc1c252b9865e392a2afc05d01990ea68b480b680870ea48219169270a010a234c55f0d16125428b851908d213843d54bfb88ea4bc2419c0f110660a72212c40325721092587c4ed2bed177e5878bfb0bbe2c4a587c5db0bb22c3aaffc0e926a157f61978a1e8ac712342b155fb875654221eac3d5113157e6291851922a20e8c98785a3088957de2968558abeb14a47fc8410abe7245c23e891aabe31bb419187498e920e02954c4c325511d263a490deabdf23ec92e50a18966428425a55ed86fa57ae1a68e58884714c43bd8511084557a68d88156ab9338c465181e11bed1d2642e84c32b91132e2ec84f111261d242659184abcf09d41c255e5862e0c8c1978a30abc70d641c04fd186b23f42ae7c3272b9d57864c483111335577e39a9242a4b7091492d507ba08605127fbc54f022a1ccc83d83e11fed57763b395db86ea1eb2aecc11500fa3fdaaebc32306b2575c26190deabaf0d641918fd121be572442e55d5892a32baae9c323234d574627f84910ac1489e8169227075d573e2ed8740ab9b0d6489c91c30701572e3198410ab93224c95455c7a6ca4b424b6c63f0c8625b29c3c4f72129489e2d282628e93224c4398749244e0f4a2afc68b092a4e1c2af8560ab8b44d43d555c38e661eaaae0c03f264556fe1128ec4976749545d955bd8b361822409c89f0092204aaddc35d16e11316201887b111213148b04bf186b20d9c5f855b98af219641108264a63315dc98c5317a62e44e2adbd0c1038956062bb9580ab6b170c30455b3a986051aad8c0992b5956be0ff95708483090433755ad80a60332ad5c30705fe1cbc15355a9807a06aaad3c5a3290956961fa86108bf303a42fc55a3807a556aad0c19b05c950eea1d82dcab3f0264066559d81be0a9aacdcf391d7208c46a55599a05a5422acbc1bf03820184860559589ee425493894e6ab270fac82183aeab23029c11053b98af64ee2ac7d01d0a513f1e5718c7a91d33f1c47492d0a4cb1c3c932558d8422081c2e28fd2a4bf0fa492f558b8b5a2362ac4c5a50c4e19a2ac3c31d175928561988a14ab0b169c0d555838c5219a2ac0c57d0cd155fe1438396aafb0c747c4557b89ae136418155798db21dc2abbc5790b021c4aabac6d90ee215e49874c3b86ce30eaab9c05300fd1dd63ac8774a4c30dbc930556faade391aab8c5ab04a25372ab7cd89024a327aab6c2ff060e0464153556b841255041085569847e496aab3c2ad1b7d559639987b08eeb1dd493b44d389a614a2ab1c6db2a8955862d185a50971557e2bd85810cd1552e376954aaabb11dca07555b8b4e06b2aacc83d0589555e31b8266a7c716ac0d5528b86ce2e622fcc31d0e36224c4218fc705de1b9414982de88e31a2c2fc43bd877a11c245dc7670f2517e645d93e30a46103c2fc928aa59b4b3410855559fe644e2aa9c2870721) (ReplayFast.packedGroup 6 0x523c2f146698b3619a2bcec53d07461112818c2b120615e6e7de86e10a5117ae03e85ea9fb740743148fdaaf330d14387853f2c4e32bca84878f0f2203ec2d284350ed60ebc8cc866ca24f449c88c52ab81de1bb4955579781d24e1abcac31722255e4e04d80b6af230ab47b5578f840a04fabc6c115060e051c0a1978b80ae5312bc4c11102dd2ade5528295156d5e1e1ac8357150d53d62a794f4af0b17744df4fed82263fb2b05d60b1bc95e0e1178e86ac2715dcb09560b9c1a08ac679405987ca01641e045978b2e582ab37c4e71ff259babc0c34f1ef54ea61b08759222a133c86f51f38e564332285c107268e03bc3f687ef110a1fd42858154a14b047439990bd06e6149c3b795652a3e05da760d69f28521eaa74dc60d0c161cac8524e8d9d1a4ea48f98ef49d1b3a6c76082291d19170627d853f0b815dfe18c8f7aaefb3dec76281cd1dd15a6e03e969aaef702d4bbcc0bb0a823efabbbcfa10e7a3e6abbac3870716396273fc1e503b239fabb9c43b017548c66e292311ef14c161009172a51b0dbc399928d21b51a163429304aee3521c2ce8f32aedf0c2c870576d8a124ccabb5c16901a140c619b90312e195da61278f5caecf164c11b9478aecb1cac181576389de4632bb0c1150605158e29c8562acb314d4b2c50fda1fa4eeabafd10526fe0cfc117877aaebb4414b2d575b86e205e408897599e8e05d48ae940f89ae5b3a7f9cff3281d5b46b688174aeaf1d8c1b39518ae4b142408a872b0a964d6c0bf94632e4a521c7f0909907e216742e1830503fa18329a7c0ef269d54b614a952d24055d563af833caea70c2c1c0527f89da49faba8d3110705582619096090de15d3e92e80e905261b9417057458eb25cfab30c48d2cc15a4e0bd85032e8a5a4aba6c72306be590aba5c7632e7d5d2603181c2ae8f43ac3b692e0ae8b5b3c0b8574384260992b7dc52d09de4c44b7d53b38e364eca98bc75f262d5d063af8295262d17063c8874d0e9e170490a412b820e0c74095573f862a444ab9ec717065e4452b9dcf9d1d8a08b478b5739865e469a8dfc0ef064246fa1eac4eb07660f52b9bd0432c655cd629b90432b295cce3849354816702c40598016ad3311dca07969911290dfe726837f1c7d5cc613c882d0f76528a838d071212d5cbe39387b0ae5b558425c84b5088213e4963572b9b06395c15e8e3ea0ab165482a57298c32425ab93c41b07960e72b92c5030ad152162209484a0ab0e7c82a86f4ae470e7c82a86f0ae431b1c1f88610ae3f0acc15b8df4ae3b393419c8e128f87045428395de838b1f0c0e2806109cd5c6e36190b4ae330fbc1dc571799ba1e5c67a5715816a026c0b757138022003404157118022003403f4dd78d3e5322014c029005a375ab87c0d701e15c36369829cae17165c15f802903315c26049909f018e1f6c41157078b1a0662b82c2eb2dad5c0e40d8825000b06d40028214ae03396472e83871c615bfe08e87b32dfb149c0bb56fb862a462a9c7c315271d0ee62cf860e80ef141c1dc801700ee0fe2b7cc37112b95bde02993e4adeb15fc153548982fe5222212c533270e54240748399084a0542986c143261a04faa1ace5d286a38f2b79c25b29bd5bc61169084addf1b0c308479781ae1b4c07887970de51f9e07887e70741234636988d0addb5bb415c82b31ebd5bb66e582ad1b855bae6c682b31c795ba67628dd105663d92b73ccd5079e3e5a168c2d11f795b960098015019d5b8e83a85c901a21a5434990bd0af245627dbc6a30d523edab70c0dd029d5606ac090b4980314cc29a8c00adbf225c2ad56dd912647d2989c4ed26255b6e5b093d5172d5b6638d8a8f152a2a1418893b2adaf411c3e094ad0ae20a72b6ac58b079e01c4a33839c9c83390470883391c65239e27685d90aaa239c39f56d382f20444393915cada31424b67c1470286014c01892d4ad9b00ccb65c5a103555b267a6873d1ea9050627e80f702815b1e36d82a2a36714fca0991b30f1956a616c95a8ad8b011cb61c01b00d95b062c385b507a21a9c2f256bf8b16227cb5ec39d10ce2052b5dc0a3044151360298081001a033a688d44d1a21461e27e9186ad7305f49fd404389f2010a3a1c4f5065e1d0ab5bc5350fea4414916962522715ad63f988ef2d6748b492e962581d25892b58c36d07254fbe27e853d27de454a99cc36f0e6613ec99c56afa9ee1c4ab56c2c704865a4415380152a5d5aae1218218ad53078ca3c56a7811a02bab52ce991d6e075c73e4a1b864a0c9c50d56a39b2a0adc75d544dad4651341188d4ead4708dc1198d309a233b04688944cad43430499051438ece450a7e1c37d2bca3f0ab4fc63104355a7607788dcad3704440bc85eaad33151429592f6ad2f14fc3b3878c9bbf377c7c582b91dad5a5606e80fc8f671ccc3d95641ac822252b49c11102f605d2b48c00f001a090c10e8581054d5a3e00d858708425a361e7839cad17091caad56898a1204547f091290e5647ec8be9099040a52f418250dd86be437488e52ef8e4e4bba847c629211d4ece27693b2a2634b448988b0ead0f14bc46256118a5e1562946cfe70f5923f6074812525191dd629684ed0e2e49dc47e877512061a9cb085591823e0c0a2fec35902c117c62fe85f122b15626296855aa9d3225c88290818a5a596a7f2c70709f6)) (q (ReplayFast.packedGroup 6 0x384a454cd891bc6010411185ad2042072421f83c30c6e22a46fc81f303ee1ba47068e1b09561aa439e8e130bd2236445a8d7b0f9a00740928e06915336246f18041044616b40d682ab2042072421f83c3009222a46bd801d024a01bc3e38a351c1e0b1c7094a3581ae5c12454cd891bc6088c2d68e18887f36246f18637044622a4648843f146a072410081f31c3637e47088d691c2e16b45298e1991b2384a529c041044616b40d696f31c3e1cf4816853d230e35ecb3c812514a60f4470c84371caa0b1c70780d72fd15bce15584af059e35ec70787e1803a049406b970f2e0a1f826b4c43f1b12378c51a82011c3607cc6fc85b51152161c0e486371c2632441e780211c22282464f8e1f19e31cf43aac5e71162219c3aa4a0985a635ec504839e946b10fc4548c911b12378c31b82232042385c2c88021146a386c2d0930529be06a472a8cf1007a0b542108d7b1c3e282482f4a359b12378c1118a35007a06941698e12946b22a46488d891bc6088c8108e17079e00842c8843f0c6e35ec6b48e5519e25a3c5048e891c3e35ec6488e11027e049415e8a3494130b545048e1e9ad3408470b8591007255c40d28e1f073e384c504c2c71c1e1edc708443f915232446c48de30c6e088c3748e0d095600e4709843f2de640840d28e1b1c2e0b4c1e781ef1af6384409f8125141110fe1118d891bc618dc37484ab0072383470997cd1c3e163c4548c91039210fc46c85a10b5a386c70b83cf0d521d5443688b52fc617a23aac021079e0e7a21fc1c9044636246f186370dd212ac01c8e132f9a387c2c788a9192235ec00e8d691c2e40b421f960105560b1c7078e1101ae1b4c09280f10fc21facb8287551bf21bc40fb97dc9ad300740e482231b12378c31b86e9095600e470997cd1c3e163c6b4886f0f9e384409287b71c0e383c1e782c71c36168499b4d69803a088c6c48de30c6e1ba425580391c265f3470f858f073e417c1e786451c3616840d68e1105560b1c09287971c1d22a66c48de30c6e088c01994cf1c36161c45486e91c1a12ac3548e132f9a387cbf581c903ea37e470885b50e7a178c4579047202635a2bf5c22300665f3470f9021034a385c16382d31c1e35ec708802b1ebb1edc82f84132fa122a66c48de30446533c70d8587006618dc7ae8b5703fe16ac2d68e1f1c2e5f8472a8cf1058e0b4c45457e985d640c2bf3c0812fcb004405a57e1ae2602d2bcfc41307394c763c187892639562e2da92b780965e7a8c1c1fb230539b620980ba9c0f01bc0238d69a61235a26c4c22d1c4133f66f4822d1c21327e1118e89274616ac9d0933703920064020803319fa1ba464f930503e64adc70e8d892b1639b4ab78e07011e16d4024806f0f8e411c3da94ad01ae0b9c81c8e3aa56f08bc6bd8e171c3638446fc83cf2d1e0494024886f0f9e01ba67ec1c9044633742558d0319fa31fc98281f30b2234046778cf7079e16d4024812500de1f243e790b190ce22441ce86430bc9395672a8cf89ce71b0c8584e61afc24adcbeb82232fce395464f803303fe3d745ab97cd20420b4c16385851cc208bc70f8e17115335ec7078e11004e1edc4544e619cc239cc6c48e3b1c8e009cbf24c9f993e08bc64857e7a56e5f5c11185a716ae328abf2c7b7015a0e825abc03316ad4ade95b97e19c4208ac6fb571d80361074b4656ef9c2608ac6f55439a91e179a9a1c0ad12314ade95b9343287216ac1118e5905aa4ba29a1c5ab2fae088c38584fb0e06069c98283511caa19bc14492e70ea61cac81c83772e3a38d2974c7872aee19c295bd7d704464ba49a18e552fb613ecb7784b72042010495b874caddf169c01e81a904021d329a1d2e926865f6aac5ce6d079e39829a1d7d7044613ecac5853f044650e49a1866eab175454ac584b0a5d35f5cb778223007a5f849748e550b4e06a41008e3f1ca61cf472b52e991b216842d392e8afc3088c11797e11c3e23642d097e31c355bbebeb82232dde50e2bf1c73d1c214ba673992e91cd9395672a97e1845e384ab77d6ef04025732b77c5a70e7206a48109403096e14fc27c866f2dde1b147318e711cd60f3cbefc41d136d5f7639e8e1aafb702b44e557d9afb233c41128cecafb308c41138de2afaf5f4c6838e31044e3882beac5810ce15f4e11180baafa3088c37480bb09555f3e1638fe6af9b0b549d046e98dd208d41178e0c8dd338741138e2c895733cc681822919e10a5e38d86e9052e12aabe5d021096d48660839218af9314143959332af8f16641cf9329a65222dabe2cdfb1bca073c64957c380ba033aa01c04128055f069658527257541e6395850923f641e43a757bf8e660c1abdec31723154a763b4929caf770d848f3534da69a0552bdcc32123813f7e08183611fbd5ede0cd82e0aa9714d4077954aaf6b03a4bd857b38e1612d2021c0fb00855ec63859678af5f004405b43ff8c0e0ffa848c72721215eb60be9208a603140c29d85610e06514c8a080f723da1d34394925f0b3e10d498057aba022057a3cec7f30fea448444b879d09821562bd4c7290e4a3f32bd3c07902895e963859186913b22b4196889caf4718b420843ff8a0a0ffabd0c4610d295a4e0889692ac9f1684b2755a98b5656a21f3c4e707ce051ab46c58b2d1900162db861d0009425e823881d202615bc84b579f836a) (q (ReplayFast.packedGroup 6 0x37fc1e885e9024a007406b88b10fc603c221fc6a70b0e07242da843f192e328464a873d0bc24b9221fc43f2d8106de00c8007045218dc1118e551c9e389c71f85ad20422d5c99b81c9040207cc64c8e531c0216d402484e31ca20f44b6088af116a411c3e681b705d638d41668d8300df049400e806e89c710dc05d40d58b6a035221fc8af0737411c44f40d58bca523c80940199b1237dc1cd8021003239642c88007045e08a411186d31c56340472280392f9a39bc21f88d905a615ec82881c903e63814ace8e3905620bac271915701fa104c06a83a12dae2192271ce051c8a38e41758e6f056201941cc84e32a1a2e9c1e58e65017610e417b443f844600e4be68e6f1c8a008403283991b0e04fc09282bd0dde38e416395cd087d1bbe2c886ee8da70e6c0108e590b22001c11782290c6e088c2d088d90dea12ac67b8cdd260a049415582d5058e341467a971701ae1b4a37ac2230b42236401085910072537c99b97cd04020aac1638e251afa38bc71181250ddf035c3cb86d38c8a1f9a1cdc0191cb2001c1178229044632441cd8c9318fe53e464e439b8446533c0198e2b1a023914be697691cde0b4c1638d87073638e2089c88f0cf9006672c8399000e08bc1148d89044600641e183cf0792044c3698c2519da32346f78037017602d421c8011010204ec25882d7263a0d42369c03d27461b4c6798c931c5202ec05a84390022020409d84b08da70b4c9d1803d2ed231fc64d85e7817602d421c801501fa0bde27e84b0822700641e783c31cb2001c11782291b120bdc6bb8c891b0233746be81ff00665da4ad7808701064c341638d8b25e6015c08985091afe1cf46bc830503b60bac57f45e1a08e072464385b505d606ca17bcd8905ee37da1cfd2f3290d0bde00c83cf1cb216441cc8007045e08a431b822305ee327c1cf85e119e6324c71290510e7a0af40e481f52fa237ec20985b520be21ac43688d7116a1bd432085e28bc35da463f84b90a7a02ea21fd02b14710e7e717976919410bde00c83cf07863964003822f0452088c16a82f71c5e32841cf8d0485ef00641e783c3000e08bc114822305ee325c7128cf7073f07fc01997e085ef396416382ab005600641e783c30b22001c11782f7073e31fc67a81ff0f6e021c1d081230c8a5c5a1cfc039073632540ff808709fa4c321cdc02b0b22088c3db8e6d07410bde0158591000e08a431b8f5d1c45006672c8007045e08a46c4822300320bdc6f28cf300724144be682ab05a638bc6be839b1c490bde00c8e59000e32441178223073e10fc0d29769034e002c63f857703860bdc677443f85560b4c16a8cdd1a0a0e6c67b439faae21744ae6874d13010e6e39e839e85ef07742f040199cb21644003822f1b12088c0e482f70032008421f8c870b6a179c67680bb2612104c6b29013102a219c1cd45e7887e321c2da81c90b2208bc11181ff2f9a325c3778ca120261cf4a1c443f8392164411782290446379464997cd03ea1d547178dfb1c4a1cf42da943920250bde72c8007045e08a46c482230bce15c42da86d31bca33cc6fd803903ea5f347128c931c5e10fc15582bd05624cdc6be8e230af6037c7de82f701fa1f3e27e81468da7179c2da85711cb2001c1178d890446294c64386d303e637fc67780392f9a382421f82ab057a0ac499b8d791bfa15ec06f8fbd2c9a03f2369cd89000e08a41178e590bce1b4c2da8c87008e024c2b881c90b22088c6768cfd0f9e39b41ce47cf90ca21bc3da87cf01aa01bc09181251aee00dc07e82ab05ae10fc6fa46d391aa37dc2da822303e633bc3698d6691ab16d42b882231bca33cc6b587551bf600e404c805d0dde5f347128e2f087e0af41588d7d1c46037c00b45e7839239642c88007045e08a46c482231412179c6f28cf30eaa00e437797cd1c4a33c471745e7941223540e48e590b22001c1178223192207cc6478cef1ace179c01c8099116202e4433979e992336246fb4a098392282472c8591000e08bc1148d890446404c64888b110ce0e742098d691af607cc05d8cec9af702ec6774d69800e08a47184c918392164411185e71922379467980392f9a389439e8e2e992337dc647c1f31bfe33bc39e80392f9a3822643ca53191e07cc6464a5383f207fc6f04a098b222054858881a91ab07242f08007045e08a46c482230dde1d540ff8ced1aca22a601793088eab088c6f28cf31ad600cc98446ef8446323463f8c870da700e498445e18b6a0f3c01085912d7e227c3219490873f00ac2c8839f20aa5c8c43686410ae222d42f0443f8e7a164401081f1087e0e7432286430dde23542f4443f90d621b446b88b50dde19042f440079c22001c70b8591087e0f0c6c48de30c6e088c3aa88a91c3e384c36981a5034e00f401985a11af632442718e1b057a07c40928a029153088c64f85ab0da606a401c8e548eab384c0e480071c2e164421f83c31b12378c31b82230da622a464f93052ed207cc70f8e1b192237e439e85b50ea922a66c48de3087e18dc11186e9095600e4be691512fa10e7e015839e8da72824169802b1af5001e21f83c31b12378c11185ad008240840d681c9055638444548c91299e2d5c0fa8e1b1c1a37e42c386a90b6a179470988af2f9a0b1c82387c11c3e383c3698006915338446c48de30082088c4548e1f2f9a) (ReplayFast.packedGroup 6 0x474b7e4d938a0a4cca65dccbb1b260ac415a96a29a43348474e8e8f044e344a8fcd2fb240533c6971815e996f14243959129196e33c48be51f18e4e576a3e8c75f0a6a4dfc916877b0046023c05787d12999475e0bd93faa38314048f851798a0245ea89bc32b2bcd448e27a97bd23ae4e3a869c70b1bf13aee27e84b29bf313f46fc4cbb9b2632ec15782b31d7542c610196cca0e717e41c94d258a3e139a690cd21046208ac77b4d219a66089469246819a1e34841168d4a8cff19fc2b78680a0ab01a409447e789ea0ca43f34a11864e0ca45085051849e20ea818c53f09613d7629c85609dcb02b44e74edd8a761582737c7d70fb602bc00080c49ca300f416981a49c9f3e5c2108d5082931b6cb6381492ad9390e12182c72a5d38e61c8839702d256b2719c23b16ad384e30c94808bf30db41b885f902fa05e44be8973130a314c48845f99c664fec2fc836d06e20d5471c8b7117325dd45c987230ebe14d493a8e1312022d843fa884d220a4dfc19f965b0ef602ac109895b0c6e0d0c1334e399c72390c4c04e399c664fec1b683711c9e394471c89849ca30d545b88b9925ba14d4709890116c24414b2d895b06863962727d3fb06e217e41b68b9316e65a1c5ce4e33a7f638cc4c1836d06e20d5472791cb12e63d744c24e4f8e7225f476e87391dca38e639c8e6e9c67260c4c0870328a638cc65a85c09c67514c381853f068a432c3a6875525ae1c94394859f2606510a529c1231c7117e6b5c85f891cb34bc68782251a4117e64be88e5071205e41b6837106aa294c76e852f0bf22de47b48b748bf3314c5d085f91c9d294e0bc8911071205e41b6837106aa38cc5bc8a5316ee5d8c7288e658e2a4332719c4ef06e20d544c28c990296260a472ce65022223941b6837106aa38cc5b88b990ec654b47e58b609c6704441b683711c663f2e07c91a89ed31d8c7b44e3386aa3f2c719502b86223dea719cb7917422da418882951c66451c8d44fcb8ec63d745ba852f1ed34a1c89194149ebb384c4b84e6591ca0db41b883551cb23d741a28e391cca3b765108edd145d39967328e4f16f139967328b751b76392a71ccb711c722e627aec36d06e23d745b88b951ca6289a7aec3551ed20d547728c531eb93da65178a2d24fe28aa7aecb7724fe2dd2772cb791ca62e8276ed687145539967298e6501de2d92737c9732d0e2602732c10709de1c8c729934516c9394e18e8e4a91cb23944be4e4386da0dc41aa8973130a314c709891112e203e4a7948e59cb20db41b883551ca653cc72189111ca20d0c47289729ca339449a78b5c9c87390c1a289829c871d545bb8e431459394e1aa837106da394c7328c99174539961b680e92c36240490189729ca71d7c074922d0fe61fd43fe884b2242225c47d833f0426394c73283431cd22de48c48b689cd357dc26092749ccb2ca472ad203166d394e29780070ef5394672884ef0296393a728ca2f1c26287a529c4fb14a5393e0838b69061e4dda721cb6710822e8a472c52d11ca2cdc3af9119112a225c42587f52ebd2396277814a8bf3041c18e91190bf2239271cca2710822d8271bd45b1b8d38ae7b282eb1ef538a618c8e4a9c4f077c7704e1f8b861d4270dcf691f0a0bac7774e19840e4da41084e17838e402a709c7632a5938463b3963e88b31fcc3fb887b22ce116426694ea9c1f14049024e0d876611f433c93f9252938260e68f369c0f1bfc94e4e058e56361a701c72b25d9380600681ac9bfb549ca1a4dfb9fea05426fcc0f9096d37be01f925e9bc703e4bd84d898ab2130c8814d878a024bb26c2c70b270d35fe37291869af70dccab24d798a7252226b5d385274135a6b4a800d2dc1359e82e96a09acb32bc9c395090b3e00fc92f83e909361832682d36f23f134069bd90d302bd33f61fa84a899eb07f4a5e4cf1822a33be84c830485a31b6c1684cc59c0a079c6f04cb7822a56ca2f6c7290bda1d4a41dc2d51d111fbe41d87ee9953331465b81cb1951337641f8fca8eab14fca29870322821d34865859f007e137439487252d2a160c90a875499b30c3c9e54cb98ed241cc9dc4ca18e0a4d2264fc57f0e6a32761538302993700c49584c998a7e13ec3819178992f0084b464c958e1e5a5a649c36f2aca1a1c8804c9189f61d4a647c7270a0a17c43a94c8d9dca078c76e4c899cfe32e2643c7272e5e4cec3d64c7f8e4e5d1ca434ba791e61d2a529d4530e0614fc65a92828237531c0df800b0235282674494030349235624d8cae90cb0d5c89b47e7820647023f1d0d5271d1f860c093fa8c9b14fc3b3864c8f6f13048d1449d893a32ba3cbc6f92269142e27983b30a151d56312878c8deb166c35a866a8ddf188c35c927c8da7188c35c866c8bcf10dc92f45e18b3e4b1a21fc6a70e7a0f440f885e8800f36240038df6803316d40ed92b6800f00640038e62836f00e4be682d30bcd001e0db8007045236247188041044616b40d682c720420724be688d9045e2d5c10081f3087e1b4c2718c7f19ee34046828cdd19ea178467746d39cca390c71b8e6919b2361470185e185d61cf409280d7206110fe111902103e608042d68b57008206b416382ab0392236421f8d871c72327472287e11c0910fe111902103e616b45ab8041035a0b1c15581c92f9a236411786a7087e321c6478d791bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x3f0e3bf81869ef304547bbd59d06053dd63b691292b3a436a6a2c4fd214121961aa8dc50ece0df41a6876d0a4e1d5c28c82a306b2219490b8d451eea492c55c86ed21da4c1455a80e90a0642827bacfc31c7d351690b876706fa0d346e2876d05460d5443297bf2f221d9c1be834d1b8a1db415188650ede146427e90a1026e2dd419186ed199e3de425787132a8a16742d18f731d663dd47bb83cf03d23514b1757bfa42e1d9c1be834d1b8a1db4151835510ca146427b90a101d24c143768b74a42f1c9c3b3837d069a1db4151876f0a3213ec90b84b10ea24e54bcfd2db2089485e3b3837d069a37143b682a306aa219490b86e514424d8c92e579194424d3c5b852178e0e13ec393835522b25e1c0888d250b8e5cba909c5350eae14643fa910502aa485c3bc4f59807a5b2a6e2cf591b8a1d9c1be834d152a0d649098767152a0d64bc88f71061655945bb57918ece2a541ac837d0eda1dbc3d283752ee22e7c83c92db145a1d4c19080ef09d24e5abb8c3231ef55d8e3a994870a020612bafc2ad1d89484e3d38f949eb31d9c1be834d0ece484c5754dc586fa5d1c6e285531eb2062a7fdc5a71ff53d663b7975f06e6149c08e81772d761ccc3b3837d069a1db428c9771060e0c0c0dd8fe72b3a003caec85831eb25e4496c96d503f25d8abc8c4fd27de58cabb8c7330eda1d9c2a78307060601740e18fe72b3a15dc860800f0356142498c8d9690a7214c450576384c63a3459a4f598b4e168c6cb4dc5aebe5d1c3b3837d069a5d8c1b98527023a05dc3b6876f0ece5aec5cb817b145a0c840778f592b3a37127accf591ec95dae42d8382aec75d7c1b997470ece0df41a68b9702f628b41908f70aebf1d9cbaf830b0eda0a8c1be834d1ead5d7e3b38b76974f13ec39385270a32153c2e38ba6ae8f1d9caf657359096216283cc76d0ede153c08a850923f6323c63f92db0b8641e2a94d52914f55c9e6b38306ae471a7cb1b4f57852a3d5ab8bc78724f9092e12590a2ae0b06a40069032adff075c5a556fd844650a2b79c5c903865bc60088696adaf08246468ad885eb0bd493456bfad7e2022b6ac1f529855b362db81b2ad7f2074a6656a9aca21792b52c7cd105e09da9e3c6bb278d59361e7964cad471ae4b50c6230d255a46023806cac6b51ac2f1560d8e7a2bd2a7ec1f929793cfe2db94a32c6a19f277ac3cb083a253430289b699c3088c1148d2311b23382698cf3f1a6208bc77a4e91ac1a53f41138f0e9a4f583479c4d159a2a08c411a82271d2134566848d15044a349a684c22904663422918d02d2b5212c28f7c2bb2f213eae1958af49ab715dc2bc869088bf05a41c58fe302d20e2c1ba816907160604bb58d5b030e140c22f91a5022a34946e74fa7936e12144dd4d5b82d20e2c65781869ab3356c6ac8fa7083e3eaa7d7c3cb2fbd356e6ad8faf083a35826adc41b0842356a761c89322ce47ba6e7c3752b860de26cbd2311d86365c15d8dcead1b159c0c35687802600540664cc19b5a33040928f12ad0759ac2544fe39fc60dd281ac61d296e40d410a455dad061572472c8e52d0e3a641138e8aad0f08c41158ef2ac175f64b05567781321184be156638d7e4f1ab26c0212d7d58fe01096d491a30adc46847758eb21dd276fc02d1dbd4ec600d93b0825713d409556378a6a238ab17c02d2f8d586e08a97beac0313dcb9a4ec18e663b02af9c5912e4d579e3939770a7670c449d955cb8b265bc2ad9c2312d510e862cc83a0ab5b08a4b945069848e41a2721d5711c851bd631186f48d0b103c3425571858e5a42600c52f180153e612894f8a6e7097c9b940a7814e572a7f2c53d1fc91e562a08794aa9b0a0caa6518f890e463a262c54509891a3e347961ca64b13f4992555d8a7a5802a96d5f3123d3fde07c8ff6aa1b1504b3154f789d658da503d62f140d4e46169803d01f90e8601683a0a6cf4d9c968505da722071c030905ca98f1ca42e2948699231ca42f98c9099e314bc67847ff8a5a1ffaa48c34516d1523e11b822b1df142de01790b6a86b20ecbe54edf8b324f5c45b4e8386ee17e41bd47d58b26065a012c0250faa5d9a012c025083e02ba73ec2cb01ca406a6f0d0bb1ff133b6119823519d932a6be28ca91cfa3782654c1d503a632a21d6c53d075936762518d9d094d39f60ef8dfe9cf73ae4704c2351a1d32366468e092d4a074c0ed8e9e991b39ec64681df03ce3b7a73dce7d1cf607b47414e0983960744704538999a6073c75e49d38a820d4223bc47713a5069e0d381a50af24e22733d5272869397e73384211cbd50e62c9947ea86b05cc0a68218a82b2bcc5778a0318a62be2a01c11d2b554b4e0cd860c9c77396c71d83391c3948e62bd9238913b14240bc92d28f6f0a541b1810d061e5a749cb850d0f6d09be137889c9bf31b946fc53f98a7a59da9bbcff52ab9159e29d85671dba140c0c04ff59fea581a706c4d722e121f643e89031c19221638d8107110914ae25882d90965115e2958456a6df14f4a7b53698eb2597a953c763254d4d2607493458dca4c1299dc3711e8d4c7642d97bca60b14d491687fd11f644e297dc32f1ef54bd62ec8f84a5db3b546b0822b1e494b9697a8648a5c7089c68352b79e2e3d041148f9ca5630b5ca84529da9ce4e8ca84528386e65bfa90fc779220a487a747c373217a) (ReplayFast.packedGroup 6 0x31fa647c4851fe64eea5dcd313029111b623680c125560522236c0c10292114c1aa87a708da1464a4485350eae2d84b808e770d4a1a7cb2f855a88db1db41b7835508a61464a44852726761dbc3b38bb9154a2dcc08691311a022f040748f3319961424af38c8f027e5abc96d80352619114e28c94890a4e4cec229836f0f4e0e241c5846d13261464a4485350eae3e7c7a0869f0d4a1dec47c914b0ab62d82236c76d054650fc2368f65052a2dc2a1fcb73221e2a42236c5351ef63e7c7b28f4105621a7c15786a5287e5b7a229c7670eae11b423992ab2a3e46ecacc8487090a114c4df95f913955666a8f92ab0a4e4cec229875723761db43b3851915a63514887959d21b62dcaa8fd2ab0a325224293933b0eda1d9c229951ea55711b4293933b08a65664af28bc109fa4aac58755e5890e11fc4ca892d1316263c8988507076a53d44c3446d88a611b4accc5192912149c99d876d0ece14645b0951faa3e3512236c5190a6a1db43b3855b112e1fd42368154aa3f14d43b680e92b3a48b486d87fd11f646bca71cacd221e2f6a989c51929122d82955d213112d4a462759554a4a742048f2d3bb0fa146860dd8306a0f300349485063aa8a56627f3c1151ace0c227e1c18b1cb13e3e3fe88fb235d230e46187f722ce224c9554149829225d27bcd59d06091d2e27d80ff0e0e1d2a7bad0eb19953d867ba961c9eaf597c2ab4c7f8eda0dbc08a90db2b3a050a604d53103852fde1878f5685870c3c1614beb8e4e432a455c8ab2e052f863548f3c97ab0dbc3999062979f58743458b8f86de1ccc293811d20c605dcb728fe695933d848be45f1ac3203fc36544538eda5cbc66595e729c503062938b8f01824cecb7440c18ece03040a48b8f17061d9c28c9489172d03063b380c1152903fe2cf859d096103065c78ac91f1e1db43b38519018203fcb9784530e662192229c0ff2e5e1d9c22987f30fea404444b9611098613b40af836317c1114eb97876d0ece14645e740ff8eda1dbc3b385190a9e0d541b78453179e332c28495e717d617c463f858317aa2dcc2e184eb090e03fc6784beb8eae44325e7d37b08db03a46a244538fe640449298b76818314bc2a18b8f15923e3c0a4876d0ece148c3ab8519221a2f3c604835520f22fdc6a280e926f64c4c68087f308e61324808888902c2114c060846d17d530263b381490eae3e3c8868bcf171e1db428c8c0917ee57fc6a24b8fadd22b245c78f8f1ef2587407787672e1a1d9c49f4b8f8292587c7c78f7928464b0c5c74f798ece28b2692c5270a3213ec86587530b7e23ca564cd250ece2b245164d259ef23492755c2b91d553de666585bf2bce4562692cf8f1a4a5ba27bad61b251a436c1ca80df296a04fa692c7a70a4e3d1c3d187a70eda1d9c3ab85191a8a3de449f89e72342269a604cfc31ee92e3e3b38b9695932b243b3951f172d2b2609187a31f1e05243b687670a32153c27b8caf2e8e5594bb185772c3257945648f0d07565e7a564c0ef0f461d9c5c7853322ee1fdc8b38d25181213d41948beb23ca4b0c5644d2588ba349407f95eb13cd579628c84f702465d1c3b3876d2aca5d8cb0c85772bca1e8c33a8f8f0eae153c2289771095e5e444e6979f89ee148c28c8fe9089a45a407e801301b64c82bc8c533098a1fcc8bb57718aee14648cd84b10026036c1d39320aec714643b387a30eda1c4c8ac919b0b8e036c69257479f1e5ba4961876701de2a5499c970d8f6e269ab74c1492c3f1d9c5c155e5aa3e1d9caf28b96abd70ca49fe55e588e632baa8fcf8f284714bca1154e589c21ec27c9c00f01053e46277831506ae513a7c7c76716cd3e3618b84ed289d3afeaf28f7a974f0df40c048659ef235123f4c0d700461fa4b864149829225c23bcc1851cb105263b3837d069a2194ba3877902921c9c3b6876f0a9e2e9c1518fe701c63e541b981852ec63afc28085c30b052e9e3b3837d069a2194ba3877902921c9c5d38f8d1d7e0dcc8314f8d974e1d9c1be834d10ca5d1c3bc81490e4e1db43b7854f09f6160c3a985c3023a06026e6d77d15b12e9e3b3837d069a2194ba3877902922e9c6e64f718e4e1404a928f618b3a1d4a75fc727030a5d8c2ce95249b9b3d947bd8dc5855e37425d3c7270eda1dbc2a784fb21961c1c2c187530b86321c0b394e482931c9c2a7850902922e9c09891ed290e170c2ce9158974f1db43d3907905461c9c3b787670a323ccca43859d2d5e5e7cb744149974e37340a48f93057a3dc20a4c76d0ede153c2848f7105720abc75f8f610b560a8c0a481152182160a5d3c5090e4e1db43b7854f2b3a04dc0988f791ec23dc4692830b05620ab47c98ebf2b524e8c2d592db25de160c7c68b73174e43047c8820f0d36094c7c747799b8a2194a8f87792bd60e0442d87f5118628aaaf5c7792a3e0c84515477990ca37143b3837d069a3dec3ab85352bd61de447c87fb0eda1d9c28c961f1a8957ae15e82b126db48b49b69754aa3f1d9c1be834d2ee1485e376930490cb0df443287672bd52196bc8921706fa062c43283552a3d559627b90a0aa3f559408e852702ee1ccc3b7951eaf230df40c0921790ca1ccc1aa87670eda14647bc8d450eda0d5443287331ef204543b3837d069a1dbc2a785092ada051486085830e0e485c3a8562f8ea2051490bd0b11b2d)) (q (ReplayFast.packedGroup 6 0x117c349857909fe25f435e8a55051e17e406843f98a0a0fe252ac5bf0d7a5a8c22f881f089235645c68b8b08fe39aa40fc45f04aa396227fd27b0ad213fc30446ff9cbe33fa32fc5bf0b42188c35a86f50b061a44349866d08ca150422392570dfe45541638cb88907169c12e88d888a708a4ad6881f04f50b0e38884b48293120c735411990960d02060c45302320b0c4f7865f058625c4229814914aa4ce45138453018214d43b687670a32559407481550ffa23ec8d78a2a94ab0b0c4b8845318fe030232fc2c3023225c422987570cbe27bc88689148cbf0b0c4b884530292030499c8a54858705241619339018225c429a865f26c646ba32fc0c1029225c4161865f023224f232fc7e726722602161c11912e2030429a865f22ee0b0c3768b7501de1edc54942c381de14d43fb87fd107a23ec16191af16e9197e4b880c10a6a2fac37291770ffa57ba08cc971029203042a783712586046432f8bce97ab0ca45ca4bcfa69e2e3e29a91771f1e2e5252ad3b5145504660a492c308a6289c060814908a604644b88a5506e2153c51093b30cbe28aa52ac3710eda149c291851917aa04746bd959d02ee2e3c9da868f08c24ce452e95612482514452a48fd890e23f4af14aa79c620e247a04a43a88a2d724fec339285d219629a95e924b91e8e6cb959d27291df62df859b0dea0a0c306465f8e4e3494b97446da69e290a08cc46d08a61df4515877d0cbe052408c8bcf08da4b0c5ca8cd913491df632f80c10292114c08c92c3179e1d5c8dd8a2701de46ec91687f722ce289c09589a28cbf052408c8bcf08da4b0c1b884530182197c3be80e9245a1fdc3fa9167112e26545878a3702562ea23becb65122615dc3b682a30ede1d9c29385192142135c26c84f90f6221940bb868b2d7651345b0853524462c3c66086e5112e50843fa833902aa3dfc0928cd68cbf052408c83710b5b1db43b7913527cd11b60a4811906e25cbc393876d0a321d2c89a43b78c0655aa08ccc93023106fe26197aa823306fc3b681190546114c06087670a3211b48cc9565195e126c1db80e920f2418c05d922d1ffa1fcc3fb901122ce16b432f877d153204ac553477da5a2261a32fc9f125a228c22d6c5ad18fe242a2d6d22d0fee459c3d1892f052a04ac69e8a8088db06fc08c845301821db43ab846d0b5a03bc3d187570b5a1df43ab85ad05462fda236c65f08da2a64553831d1ef511b64fe8ba908da45ba4fecb6522622d8232fc9f1147228c48988a36837f046422980c10ece1d5c1a88c93037e0edc2d680ef0cbe1e8e3f387b716e9197e32f877d9572552c55a465f8ece3364b6c8acc8b5b16b44fc89fd276627ca2d6d10f148646ec52043b78a321d9c2298149050e1db48cc84f72aca32bc24d83b720f2418c1d495b8837f114c4898c93023205243b38351050e030429a876d0a321df426b84f909ee394c2d6871308da23743d180e904ba197c25c83af001600d489a87b1071238640df8ca912891e8e3b687570a32237490d80e9100212e43fa884d02ae0cfc055821304ca545482291352a625a122d6c2870a6a1e8c2d64e5395322a9c18e8e53071251147bf45ad8cb211b43ab851911ba486c074880109721fd442685ad02ae0cfc64ec0ab2e851e8e2bb876d0ece55142ce956b038232345778a6715ea44c4579477d88a6324c08c81490ece0d4414380c10eda1dbc3ab85190a9e4284074907904420edc2f887a30d165dc43729545245a1df43fb8a99154e459c09543b78a321d9c3b690a108a61dbc29385230a9e467c389913522b2466c25887b1001e036c44085c3076e5a141d74c938eda13ec649477d8a6a11b490d88010fea44140ab877d015618dc1324c93a1d64b9a63fd10f14413026016926a88db0d8c5ae411982925874399876d0ece146489a846d09b22b2485081492c3a1db489a873308da136456481190d16114c3b385190a9e5dc407e80ff2a8a00c46048289042130260a4961d0eda1ccc236811f0d0e0dbc0e1956c9773002c95748658a32153ca9890b30b3a12e2236c46d10ca05241b787330eda1d9c28c84f91eee4282432c14906de1ccc3b68c9d0e6605241b7876d2ada587489a868708a61d9c009800f038630241449341259a067c1a8446d829258743b691350e6614643a54453977225c443284530a4e052499d80c118fe324c9d9846d1525324e63f852726761db47ba951e98ff1d5c88691bb08da2dd25dcc14908a61d9c2a7873306de0454b0e928d19263d84b0d90db0d0e1a2c00980df1812070c14493412bb20d446b3819f027a0842432cbb908a605243b68c7f1eea1464a44852726761db43b38acd1fe6219455a4ff38a325224293933b0ece5b6263fc0c1221e052422985190eda1d9c2368c7f10cb1ccc1b7886498ff052428c948916e10c06180925c88db1db47ba445382920304229846d1fe64aac2848c7f29c61464a44852726762a3aa71c51929124c4e8878b70a55703040a4846d1fe6114c28c94890a4e4cec3b6876709fa31fc6a280e9242e538a7f9c0c1029211b495584530a4e4cec9898ff32a3e4ecc549551fa76a2ae2989c0c1029211b422985350eda4c4aa1fcebd055e3ac2955c4530a6a1db495593139e6614243728c7f1c96497415188f91c7a1fec1578154a5571d5c8dd910f134a0dbc7b04ff389fa) (q (ReplayFast.packedGroup 6 0x16741fe4a0394065cac80d800f09a5280e01e959d0af606aa484c2831285237e0448aea9087045c08e81752806327c827481781824982403c72701821eb23ffc6670a8259aa3f6c7ed03ca07ac74f47ed9e6e078475b47eb8b1e205a170d0fd24050a660bc81112da2492a044c08914c903c629693bb090a4bf204bc35723125cd4ba9408995be1dcc0ad809701e22c74044951b160e14d41b1829911ba282c07c93670dca4b44170880105261bee42697548533546c583871b0a6a0d8c3af810d01d24d9c37286e70dd61bec46f87ed0fe623bc3bd92d11002200c42688432eaa0cfc14982990c320b84505831d095a1b54076937f05e6023c02486ff8b6a222a37dd0111096486cbaa8a0b05260b8627e82e081e32b7c04b852d06c6043468092d101d2200480887f5220a22540ab8b0f0a5a1d7c92e85592b121dec37284e9083e454c58a409795be056c3b9809701e21bec37f875f221a280a37fc6ff1fba2c8237fc363021a340407490d30e165ec43a691d528864b6237dcf330dca4d9a078c0f106c61d7c08686fb25a244346808801282a03a44269755052613ec38582e185be0b841a194348df7282c5908723237903c63af910d219e2b7204bca6714e2025c577834f044614d40788b0721ae3f140748807121244745908727042a2c6caed85190e9613ec38597b1224a457a10ac75f06c63f14400884d067e44143fa91e481e33f7408683631a0203a40788b0d0e4e576c28c8af481e304341b18d0125a22004426975501ae1fd49bf80230ebe0cfc8088895220a14d4b7d914f2b1244e43bd841f01e2163c30c815f8c9222fc3f5409794e2299c39c8afd15f614d43af835923fe1ffc58186ff23ce281437d8b73229e09cc808884b0a92057cbaa833f012e042410a4aef94e22bdc58383631f8a200442697550526441429a90d701d22bba57bc535021a1d7c1b192d11a022004074884d220a0cf41498aee95eb13ecbd94aefa32644e2538ca6715e614b48ff89ed15f1299e88782ab15fa14d48ff8b0313db03048f840898e7202245388af4811327b40444a039fba2be2044c4f70a6e2bbc533951b15e252240448a0293db2c044f68a690fce281429b94892cba2bea4f6d3d506221bb414a85370a6a1c6c478931709ea0d5c4f6948914d52bd657a8af294e329c457b93b5160329cc4228b0095ef299c57b913115dd2bd657e8b1f27aa29b2538ca7115ea2bfc8878b2499832ddc9248b788dbf0a8cb6386df23d932a60868cf0992712148c8475da84e04fa30bc75d0c2e1dea63fc72b23d92fde27d905697d74b6409f8111030d2e2e2808f0c94ab14d48a294ea908f34547508ef9045634d240fcd431d6208ac7844813855a0ac476b47c1870e2572374c38912b912ae37484aa804b08dc01247a98d0208bc11b8e8a8f4f0d5c7c6477d8efa1e9c79782ad1d451e9e15d82b11d2d1df679d8e99056a3ca237fc3592c511b8e2828727247919a696d874c8cbf14d49394573aa1243e49c344ff82f653ca19bc05308c20cda269c2cf27c5119634d94c8804f1644013839c888f1a6c94b43378146033a10ac337108e20743e0829d0ae6085221ec58d03d2065a1fcc57729a50fb604781cf045640d21bbc6f70dc505b600d881282d7128c6ce8433084e134a02dc5bf0d7a016c23097a11ffe1a4c068854f02d605b41f88ff9094614e425340a1800e340c70e822b1be5016ebba83f90d7a117c21e805b0b3e16fc34a8fff01a2153c0b683ed0c12017c223405b8b3e16fc232846709fe19a43be86910c56016c395837680b71bfc02d80a10cbe14f48db477d88ce1ea499386ff0df2475237fc54d088d19a62cf85bf0c125e7432fcc7f1cd513fe2cf85bf09fd111e27d84e6887b1af41fc85bf2d46119423385bf0c461a443d487a72936167c223805b014214a421e853f28b1111e2cf83ed09ce13ec30443f9888e207c35e86690b7e1af437f86910cbe324c40f8a5508ce117c3be8255171617e41fc836f2d0e15ec2ce8f0b28764e544b84b8b8522072410290c71715016e02d90669717088c5c546ff8cbe324c40f8a5508ce1af42df845f0af21bfc3be822307f20a440e48205218e2e2e7358b8b17ed0fe62fc82832b620fe4306477d851e2fac14646ff888e207c35e8669889231fc22f86fe8cbf324c52a84670d7a16fc2d08201052218342fc83f92a7642c48699572888f111ca7c82530cbd111e2df86bd0c461a443d4859b19262954233854d08be111c148860d070e17e41b7850507f254ec8f495730b0644ec1f389710db6520c9ec44478d7a324c40f8a5508ca117c0e482050efa0a3c1118259088e19a45fb8e6a888f431c2238bcf1cd51df66498205218e16fc35e86230d221e9c2cd838705061df4369854121ca1e42305c5a10402182a649c45f1cd6324c2fc881f213a1af422f8c7f19521124a7c95b117d658b44a14ca98d7a207c63f8c9314aa11942df971b05061bd45f584469927207c35e845f05220a3c0e48201040a088c7358c7f08262fda37fc6ff12f131fe4bf848512f12fde6518e631bee0f2c76f4beb813217e4141908a979f2e2c5c3cb8d090e2e1a5c5c48112ed207ebba881e888f15042234669882635643118668903f1af42df845f103e2e2c2cd84ff89fe25f25c5c4491ab225e240fc6bd103e0a3a52ac6bd0b7e) (ReplayFast.packedGroup 6 0x1ba450881370262329c0f887ed19161df46c7959d0dc2474c91c4c8b871a063c74c830d064e1ba41c490991352311ebb289e898732b64752932f1e7a32c484c8cf09423063c74c8a11064a1d545314add817627f4772896e93fb342c69782ad05760ae46968d372132338a468c191068a1ba45b44191871a064475289fd068a2b741a28347071227f40c88b2704e223441b38eb503da074c0f58ec71d0232b402b8c39005e264c04180bb016a027c1f7950c98730e2461c838d068e344c6908dd51d6d23461a2834713fa2c9c1a2892d068a05e44898755132a0cc47224191868e256c4fe8345128a064446890af0f0a1e2c1a38c8b03be08940f08c4723c232fa645c19111a20e3462d87870f1631c6b968b558f163c2a468c1910f0a1e2c1c6834711a22d5447281df18ab3bf41158d3896ab2d5460ccc5b1fb52d560ef823118323f6a468c9fd068a25120c8c9fd071a0d1476b8191128a077c19ccf51043f08dc69c4191871a27f45aa8ed7068a354c56e81e5032231541c68347068a1dcc05d8413239e1da43b5821f1df6234405a8015054e3abc19c8efc91a3003c01b802f00760a9c6618c8b11a2332262ac38d07120d1c62a91cf18e202ec6994c719d6e08dc7a14c55871a0e241a3876b18aa08c46388cd7013a3ff262acf43046e08b4699821f1ded2d564fe838d07120d1c1a287890f063dd45aa8d1718aa25140ef81e51e86331c11b91e11a6538d66e084f709fa060a699ccd71a65345e149834507120d941b38945125a05e448983311a2e1c0c5d54d17823a5d945b24b55868a0d1c7ba87830f1227f41c68b551a2e354e0ef8adc9a2f0e3480d800f002a354ca478d17045a02d44234d53a03a316c6924d17816a347266fcf43045a3bda638c2331c693156638823318a927f63b1838d19be03a44fe8d170f0e42646a98f75055a3abc1098f2e9eeb0e3476b4f2f868221443fd8151046208dc7964d5399be345c3c387830f1227f41c68347286e30fca204d17871a354c752853f1aa6337c4fe8e45071a0d14797878d0ed21dacace8d1705623ab47578235043e343268bce93043e345a6a9ccdf13fa391415d8c7d1aa53d8604e90b89aa7354c29f8f379e6e1e326a9c38d068a1da46a9959d04661df279bc38d068e1e147ed8f0b275d3cbe61f878513fa337c1c683471fb63c2c795cd191d4a089c74a4f0b8f0a0d1ca204ecb8f0a3b2a6a9c3450ed21e14ace8d529df31e347658c19215e311a765c38d068e3f6ca2088e49c8b0e341a38ebd1e7a319c1128e451e2637563c587851fb527f666f838d068e0d1456c89fd1baa3e2c75e8f3d056a07847af8cd301be370a6eac81319e23a9475881eb01be32cc6e1c1371b3300c407e4cf18576077c7aa49fd868e2b6466f838d07120d143c4878321324cbc9e089fd1efe077c76549fda1322b641b38dd51d7a319c7af81e113fa334c80e813700625a542944cdf871a0e241a38ddf1b86337c56c8cf11b320d946ea8ebd1e7a535c0e581e11dce52f46694dd595b23be419381791502484453c4d999efe375415c8eca99bf370c6ef87870f061e241c68389068e337c6cc8f7e99bf370c6ef8787071a337c78593d11b3d3c2e6ef8dc306ce3c2c077890d02f2249a66fccdf286e0ae47228d2e9e170e343c3950a9b33366469094d11e153c6680d8ef3802a3bca77ccad90e06286a6e1c345068e377c3c487831df20e346e18ad91962077c0f58c3f23c232ca6e1c345068e377c3c487830f0e3be41c68f19055a0ae47958cff013a02d4007901b1b853cae10982251a693c661a283471bbe1e243c187871df20e346588d9f1daa30fc157822916aa3a54785ce7d2b1d3be675e96ed18ce406c7df8ef3801e02d276bce451e79046615d82bd1b22366c0a8822902321fca764c2bf1b6208946d24ce9857236dc1188233044a33a46ed90af1b55377e6ef8ec905760af46cf4ec99b960afc75e4e5fa49a0872729ce532746397a75bc231046a3b22755d22f25a13a7e2d088d89be337c479a4e5f9b660abc7954e57871a3a92729cd991ca63a7461c8ec9046a510466b4e53855a3cac1198f669b2b0c946ca4e459f1208cc75e4e199c323b2471ac2251e31386611493dc9c1b16ac99b4dbda14e08626cccd991d5636f26ccc2ad055e36626ffd3a31b4d37c67a282b11e5537ae9978f13044a08a41138ebd1f124e4c6a64d9783ee45ca6c7cc7f0dbd360e15182a10b024f4a6a9d1ef1eb60ad47c34d3d831a3c3c15c82ad19fe42647574d359a6a0ae46d0822d1b6934d6a7f8ef29a4b39f42944cff9b5236841198d8e99e31d8c1b38dd52a320abc7bf4cb19b724cbc15c82bd1d4a40647aa4c85990a08cc11a8c80990b32c41188c8499af354c1198d12998b09b4a1b823304623582592ccaf0a6e13dc2a590430102125cae883eb164a539a070c01301c24c82592d0792d2a4eda586ce75071a3d42581c80706860e4a580c36f2c352be657c8cc51bfd2be657c8e45039a37c257cc1d103b637a257bce0d24112bd60a1810f2a55281617f85c914092bbe399811d060e5f04a45817495d7014c06880cf029a3d1cb884a67a182530a501caeb140645b484c8a669407280c575ce3f1c6a0ab415882af1cae37acad48d8294e315fc8374a679c7e37ac15c8d8294cb12144a64a058382070c399959087fb)))) (q (q (ReplayFast.packedGroup 6 0x40c427e9079148e54bc1948c629917322c92b818d0a7e514c94e8ca51ad62f8c5ef86e509fa14bc5238155065255643fb4c8ba4ae03bc523853f09fa35ac65248d9868a0d1c08c8c8b24ae406446c8ca58a7e12e2645c11907120d1c1a28c8b2af632943c48d6a994b0d1c1a2811924ae12da642c115190a0512645c345068e0e2408c9257274600f464581392061322e83c853f096223fc642c4d7060506de08c8347068a06da62fc2351de12b7656e8da51e220adc77f4add95ba36ac1578f0695bb0af41588da28473314456e823898bb0af46a641b78906495c0db93570176027c4e9844498b33164113822f1b693166671822919cd2b7656e8119071a0e241a3834518e2322c6428c5d18be31647bf8ca7055e383469f4c8b98e20e341c4901911b2329c6568c8b194932b66568f7e994f31c47bf8ca7195b3c6c15e8da6994f322c62c48d991b215ecace4ca5844e08bc6d984831e85322e64582271e6a0af47a24c8b9efe0af47a28d5504524e4c7d14c859efe3c0c15882af1bfe3c6a638c21b043215e47004add868a0d1c1c4811915ba209c640817d12fa2444638898099070ca44c04c8186ce24aa638c52f26fa45da631ce911a4d209e92b8826847308e41b38c6302f224ba631cc51273a05f448a94231345317e9d184831be208a46314c599b66339411493931ba5213e92b929c904f14fc27e8d6b096108e611c882702f22452413c347068a046492b89151d4e268c497852f23ee514c4d242398ec608e41a28c51071a0e240778c5902a108e61c4838d18a20d1c1a28119202a317492b8763067e213c4138239046a317c631878b2b4612e2631cf671efa0ac47d14c5f82320e241a387871efe4e8c6e982af1ecd08e608c818d071a0e241a38f35047237c431b87890f06394a62ec227045e37c43c38f4298b31fcc425942b067d31461a2897095bb2b746cb82ff20321fb256ec72b0e9a1d4c80c84d92ec91fb639591d5060d04661a3834502322c9c56e83470fda314462a8c291e4a08cc74a4c55844a08a476a4c518fda2b743c5878718a2089461f8c7098a30d1c85187870f16313463847ed95ba0d1c66287ed2146313e11282311a55312e62a8ea49833188c35a909a95bb306456e87870f160e3462d8ea51dfa08ac6388d3898332b743c2878b071a0d1c60c4add871a3d441c68add043e395a423c847189608dcbc14c4b9a1608b468e4c1386ca2d7256ecadd071a3a9477e822d16192d5666f8e9c95bb0d1c61448e58cb602ea19dc36716d106461a3895a82330d1c4ad8c13071a04640c8833b15ba23946288e9916aa3b2256ec33b03220e3415d8ea48677064408c87850f0e1e2c1c68f3b1d46316479b8ce8832304643c38c13071a0644112833b1e22312c6748b551a510cee0c88231044a04643c287870f160afc15d8ef915b9064608c87870322377c61f8b548323304c1c68f2a82330d140c88c13071a0d1c08c8d150676317462f8c4f057a3c647494c5fa13230e262ece8b04523ae2627ccff0452366a61cd59d13fb1b843bec53f0f190cee112950104660aec69e8f2282330644609838d0232540469a82bb21323a4a08cc1910526304c1c68389068a3a7474c8ea11d0e08bc19d89fd0efa313c61c87830ed23a4cace8118989f06441498c13071a0d1c1a285410f12455c08c8e9298730d140c883471e321e320c8c19118260e341c48c3d28623abc62f8b55103d0646609819103920e241a38c3d2862317c7588f5f1e120aec7b7878718721e0c60b8d43006e5dea60bc08f2d7e5d9a609c3470a7e256c1c683472146086404e8015068a086c2c082a718160294b4f958e9817302c6098c16988f08cca2d95671c6d30f6b76943f1b3d30e67c482ad1ed930d61198d41055a352a609cc13046631741568c62982731441568c4e981753646058c3d046a30ca605c2ad046e317256ec38d068e1e2c3c38785187208c41128add215e304c7ed4add9b4a0aec6d547ed871a0d1c7958cc5187e37523bec38d18660d1c1a280bb13a605e41c684fd1c6a1e0c3b4877d2b3a12d20c8c6e9068a06443f6899891a31e1cb9647ed83221ba44ac88d10fda064456e8c0b031e05e437483470a7e450427e89e9096a0c9c3c18787186a3ae471a8e08981706443748347166d2b764688191068e256c374818f124a03bc6ca48d1868e1ba40c887ed11a232141a28389071a302c56e80131de64e64641896e95bb04dc7798add12de063c13882351dca3ae432d89e49817036c06f801303be0c9c0e981eb190204dc09c8c0b194a311cadb4c818eaa3202642c1910dd22562641c3450eaa0e343748add1816320429f818f046a3b2c75c4c81864a0c9c53148d1868a370c3f681910dd20d1c46880ab12b225bc772818f04e208d44f2865b190a07ac75c48d1868a370c3f681910dd223444ac8add95ba343c0f08c8295bb077c0f58c8091a306441c686e9068e0d1405d803713a602d407e84fd026e04c44ac8c0b2ef21e0c25883ab242a43042e18c8c8fdb06441c686e9068e234456e87ed12b130e66d882bb1b6d28465088c391b620acc7944c3985720ab46d74a119d3251746c847ed868e0e3461c834513a6063c6198e990fda364415e945d1d4639f480d87830f0e14a400a800f1d42407405a8e87045e27f23f6c38d068e30e40c78e99068a) (ReplayFast.packedGroup 6 0x28dc1858a409417282c5204d4f86e6353a74bd1072bed282e1898a0a9d270fc46b34e4792e20c2c4b94ad5a2b24b82537cfc515aa29fc537819b1c8d3a461ac892e9d0f04442a78e87060d3a2e189830b15e53a1e74392832182413a743c5c90386018ca7a4e81a4a61d7c1a04e5d8ebe0e0c42c885b10961fd4882833f2cb6479272bc089163d29ce0448a729ca7199c8e74e4786ae1bca3e8c0f106ae1f443af833e9c8b0a4c720c3411c6f08bc3e847f1862a1fc49c740cb8192032c00b46f3aeaa5d3c91645898826518214dc29b0b121bca469c18127011bce379839b11a51bfe38d81070a6a0cbc3af918b06ae448c8d1885910b6217407680eb053620fc42587f5220a224c8b382f3067e4dfc92e877b0daa12b4024808f0dd6186437f4db1909a36c271ac5352cb6470c9784e2d868e55fa37dc6fb1201389e00597ae9c4b0a1c40b83432aa13876aa184a49c331fd4b034e158bf20e42382c36d0e09382e28b85230f2138260c18e589c0314d4376921e9bff0db41c74a3386da0e422d6c5ad146504be2ec8679025e4a9a6facf4107163e526f8d69f25c137b610995569bcb14b43af8f56993b18dc64e4dd38a121d440a28cf5060d371696585272179057e2c7833f067a18640af970e97d701f45f54d898fe61fd480888971b1136ee00391649b6f0d1c72c4cb7a3f6180c28485ed196d36d6b0282de9b67225444b884b0fea36c688287e89b5f4964b874dab8a820d1c33388ba9b4f03049704da586e61ccc81d8111119a01e407a92df29e9368e1b78509267a201a6cdc7592f29365e19183849b2b08b47a84d918a121fd4882815521b203a4372962e9b1f225cb084d5386623dea382c3450e0a47546a94d55886e09aa286c31506be13bc1c0850d2e7d354e395920526961c14a87874d07220c1c28297332305143628693109a9f491c4034d3f8c8239d266ec30b06ae513c8c584c30982337442c483382f6140c98388ed0062518a3f4d7550a6a4974916937f0f7e1fa2390c0d710651c763ac973d0a5a13bc88895f7231a225444b88a10e3a1c84890910510c21e7c47183810b1e1854b044b238ebe46c258bc52b1a7d177e2ef8b230c862c5a2efc6450c82177c60142fd84d60984b0c958285f70bec17e8d668a5740b42954875a70a4b12287d1970a1e21d269fd38524624f8ca8a4d3d8a2623e48d74d378a7246da69ad329074134c6a738d29886e32ba693c0392d9507a666a8ec503d23e6a691cd511f3a34861178f168f531ea468b4d1d99a63232507d64111591ea65038321063e283a340c7a91e1e1a041158eb89a2f281c51c8fab1761204e4098f5f1d620aec7b74d0d9a1a3a5c11a8eac9a2b37147b24d139bee38f4b6391471cf20afc6c6481390263af415a8f8a969741845a54d0b809216d49e74cff9e8233266648f1699f7425c4144cd399f6334c6088cff1e7a072c7734cff839a389a67dcebd1d4a07ac0e98cb318223a1267bccd31d7a3a940f58cb299a733dc66981df199933de0f2932a99e7031c678c7db105d15b62b6867c99db3c5cadf8f4099d302748578ce79ffa1e4a672c53f0ed21bf43c84ce39a2230a47464cdf9ed22a4a66cd28b151d33261138d50968b34c45a28cc9044e353a664cf15168b08d41148d22817b005400780bc82c314bc5a28160967b0af46fa4b39ac162b647188e0b1672075c8b98e70967359147184a7796722cf49008a768f6f3bf41198f248dd33a5462a8ea4867703bc3db417386760d14664834502e61ba46588345132104ce09d813299af086410d8011002a15f42c081c3054e0bfa374d49102e60d14542833b068a1ba4664cea7143d1ba619d83451da6287c086895d06aa1f0408c8347068a4b4440087f516c214bc680815701d202ac09f86e92146582c019955a998f14248be811522524264bb24cc3813a005a374c6e9095532fead5830701be4bca658d20112592d5670c8b5486770d1409187550675329e0038cb1194e38b2658c0071c39329e1128df28677048c0b9834506762a145b28103194e36ec8d6925516d1329e27a834502e62a1408c8213000e391c3c5878726be2da48d687c1148638949cb822701d25cb467b433b823238840b98119068e0d1465883870f822a1419d8ca699630d1c8518cad82320d1c1a286e8994f38548518c711852396c6f6823719f51ba663882c1985206de0db8ced1be608c468141b79bca58e467941738bf20b043748345143e0d141a38119036e045cb7c8cad02e605d40a6811d0432329c72e4cad8dd206dc1a39527068a046408b96f9000e39746538cb1225e0474ad59695272200dc84e8cad014132c61a395270232045cb7c8345194e047442195ab213a07e4ab78cad8f0e57345b24ca7854239046099587178d06de37481b6991717e41ca4c51805e22a4b8a48479a2a211a374c5f90dd11fbe10c9527014a05ba374c119022205d40b884e989fa5b3a160c119072908e62fc8298836f0d143aa418d8066533c9d0874c823306dc1a383450232495c0c686e9253a236427484fd0472266414a8c5114b60c3c07793470fde0b02628ccd9124908e61a28347023206dc9e09257253a514c11c899091b314fc92b8d6b206108e629788c5132906de1a3895b18a20d1c1a2811924ae0e34374823911b2322c9d18e9f007a120c0db874d17c6)) (q (ReplayFast.packedGroup 6 0x14bc8958313148e085452f4313a25614bc27d91190812225c21187f517b25ed49bd42758e1609d41958b731f8a43848088313112a2834b08909109d62942195c2750a5e13ec510863f144a5ed486b42758e1613ec277840922322dcc44b87f510ee44149bd855d01d2454c5b742738f3a14bc385832b13f627cc1ab80f11cba27dc13a915104e50cae38584fb09de44643a5876b112e0cac3fa8877220a449c2ae879f86ae2dca3cec9ff1f222aea139c52f0ed627ec4f989f506ae1d7c27594f72ea2453c44b82730fa11dae38584fb09de446444a88972022212c3fa8877220a1d2c2ae8e1914de2dca3a5d119112e1fd42978f911df62ac2379ca5902be2f7227fca272b76040c70f90de88cf47543d9446381922a3a190d37b1a021fd42618d8e82bf0c5487040c982be0c840644383a8a61c0c8ee853b2a4615443958e0f023a40143a5838307ba15ca190d1dd06421d521c1c7031fca1daa190c53b2a464504a29803f0e06119ca2987031fca10d43c68fef219903260af86f3064101660bd81110a6e050433984ff0a02154439591291fc2401407980c907ca359c02c96f506090c864c1815f0a6e14042a8832124f2466424a835b0f3a1cac08e8d671e1e26121adc5370a021c9c867874b018247a437c95c48643118c4c2835b2d6e216c1c1838112fe1e7c91680e912220c846c2897088c714dc2a887272006433c06088070f5605940b38ff908c614a23cec537233245e44d08925122a1e743858ba8934345e429a8bd70eb25d141ad96b72d6a267c4d089011df2131c93a4bd78a6e466429a89a913860c5408384f3237e2664385938725d603a482a895889ff03e427f4ba98a6e14042b98a0b81fe1d3247dd1d11aca1d323ced7452cfe244a379c17b222d119e92f874c82bf119c0af897d098345040748db082bf119c260815f0de61e740918a0b13051e761be818b2bd91bce3ce8ba882bf057c379944912e51bce8f986f282bf32640af479d8f3a33744cb479d86be14bc1be8759029623ecb3f879d09d625149168f1913152ea62868a37a782244a379c15f134e24541ad871c82bf0aac286815f1245130623386f3098228dc0888b9706fa0d341ad853516e21cac5b08d9110b60e045d48be4946f13041ad8b6117ae289a260c6f3146e1bcc8f984c08de7353c37982e71bc6300475a89dc97531b9498282af262d28dea2489a2898329042608a368de70b9c3798a37975228da379c2e709821bca6a7c9dd2cfe264264cc1110f65119e2a884671e06353c08888cd1ba614bca29914101d21c0c27d89a902aa1cac3fa84e719321d4444b89e507be53dc4e14dd3a39633744cc409786ae025cb1597529a9f23342978f03228203a49a68924919b3c0c5cc476b8ed63aba233c46713091ece38580f921a6378c96c94430e99119e4be8dd308ce353c4b94467919a1c9c0888f1b018213ec4b9837321b61ecc74f8e870372119c4c1897f01e225e26e9c727119a044478d8cdd12e123361be818b219e57b2233c4fb0aa2044427385c71e363f9429e8de10d26160c23386f9119a03dc6e94f1b89f61c2c07c8f1b21a53c8ea2187509e37378ca234f1981d22faa787c35b2d6a212cb1d97549cd33abc9924db186b614bc3b1879d02a9282e3ac852f06b636cc3ce8e691b6224020afc52f06be151c3ac90dd221644740a5879d1202448425d815502ae47e44269105229e221c011833f2c6e1054113815e8de70d7c1738a5922c61bcc5054a3794b228dc8b18a409c3f0c545b84be58e56432a5d4c35b1e1e2ea45ebc76317c91306260974b17b913061ad85470a6a1d64ba286f31c3e0e04260911510b2216c07484c711121fd488297b102ae58dc20c8bd68de714d4385837d219a1c5493a89010fea1bca78ac72b09f6424cb934f1189f61cac27397c923d60f02787c72306be0c54ba2964301d203bc8a08bbc97cb03bc19084c1a22a0e0426784c123b11216b0c90408847291c5f28b732232121444b87f510ee4414211463f890a156c44b87f510ee44145168423aa6a1b9431f84230ef51576242863f0aba108e21191db07323f5270fc31506562bf21d3c3a7096d1dae3b591410e0613ec8cd80db242a446c70f4f0ba18a4d248a84f07862a4f12781c4fb241d1fc61ab87f0947f4a4451f4eff81d21b94b3c4efba3c65ec277cc54525ed3bde28d916a959f2b3cba28ab49de30d5c5bc4e8b9d162bf418f8ba89daf02b44e34ed3815a25e2064c1110aa203247f680169d6b268c88e916312020c4c3fa8eb512a11fae20c87ea9d6b0d6c1be92032216240437286f3909a441437948fb8eb23ad2379c8fb0de6066c1a74ecb86424f2a47dc76306b623ec0aa4ec98e565d82763ceb9060936d62a0930291f703a46da47fd8ec623ea3cfc7590fe61ff43cf43a58ca6112422583a5253d3ae627390c12e913ade4d18fdd12713ad6189911291f7546414996668f3f448447d97230f3d1f4642587f5220a1f42758c30b2e993abe2a08e5306961e42603d429058e211a332c31321c1194e33286528c87190c3208c069d5b1d7c0ab82350ef517ee2bb85fb2ad53a8e07a97a6842b3f1440091052cb60852750c48d247d37160c58dc49d3f1ccc1b994f09d3b45c4328919e9d3300bcb8980b694d30c7c1858a68887310ac21c8528821f004c0879320946f) (q (ReplayFast.packedGroup 6 0x436427888ef12664484ae892b3126d04264c1835d05b205ec09185372d6a5adc42d97bd0762232415591870dca025698288650046404429a892f1d22440c2a485fd0982042408580951b5d23261ae96b710b65ef41ebc9871fa224ba1d8c35d2d6e21c427b94f50762232407c94e725be0e647fb806512ee176427883d691930d74b5b885b02f625c47e8892a90ef0d744b9951b1255217e18b8323130d1fee37195208fc70d74b9c8b9c8f3b03fcada42d985b21e7451687b386ba5ad48909521145d1e7616c879786ba5ce44c247778a6e13dc3ce835c85b325fc16c891087c30d747e895d710b61b943fa91e3270d0b664c1835d05b22e9c3bb87972d6e216cbde897306ba0cbcb5b885b070a09b471a8733023a40144a1895b12f2066c9dd88f911ea1fec3a0922d0ba21764074821112ee0f84a73479da4322174bde4777865e176c89b874110b90b664bf891113061e5c16c877712ed1e5e3cb89708cbf5e1c1c042d986ba0cbc20990c50746454407482d90dca0b5c3ce865f1ee63acc42d92f11a691dde1ae832f0a6a17643f1874110ba1fdc47a83850d561dec3d987768e83224c9c596250e811f8e1ae853709ee0cbc26588f50fee5aca3e8c6ed06011f16265887c8f671b94bcb91da8f3b0cbc2ed963d226d1e5e1ae832f0dda03bc32f8a5511c24aa23b5c70f27f614dc27b854b0ece32548a180d3069219b4967862502ca1eba3a5c7e302a91c76657870f192a10d4a84470782f643c2164c2c905964e1a379c7112bf51b8e89096b48d5f03fc304466581f60eb231fd1691a623bcc07e43618a6a0d8487d87590dca4e1c07490d08bef0d64b5b976a8ac74044b5a455d8302438a2a6c70f2a12589c07d853b192a234c99140e189ee14ec2a587670e6653d4ae185290b8e0384286c3c10022053a206c2c30b0501de24c80772f390eee2a68735077501de20690c507461264079807688c7508c5e344238122106497243e3867e32743bd43df818242f202fc733022a0dcc27e94f501f20514743807d00be36921d7c4351f390d760648980862b0d247e691b8812f03bc04b4215993e530a0b1c7270bee1c2c37c835c82bf2dcc4c993c113c90326064815f0a9614040b183150a6e32bc2339199092a08541d7872b022a47ec74983050bda043c80d43af842a1c0c37283e307be085438386f90e06119c1d743e3995e119c28083e313090856975821487c7030497086bb25cd0ebe231835d8e4e0304ae242158a0223ea0b1c15f01920d74211821502c60ebc38186e507bf43ec4c143af87c626120b1c35d0e56057c10a8115200a512429b85010a9603241be93872a1254943a880f701e603fc1ef85c3075e1834b3382a70dc20de4538903b1e2a59842b181631a6d13fe6b488f28373047c0dc830487c71c1c37c83e288470c5427f842318fd0f8e3958115200a152ca2485370a0203043d58caf23f647ac993869307c6359c6f0830489ff1cac18a8115200a152c29b850109fe1b9498280e929ce0514821900d07c2580404185010a963c3478844ff98fe0c52260c535262d108e3818a9486bb057c064821506ba25cc29b97a51c8e43821aec35d26022a521aec35d0a6e5e943b9846286bb14dcbd2855c862b0df43f042158192057c1be85372381057e0af80c9062a0854211835d2281108e8a08f0301d236c454b4215842a2334547842306fa3c0c5f8872b0ff9108e8a09453007e41e447f87030a7e13ec9f68f030e560df4a5c435d81d218fa18ac0c902be085418a835d228203a421183610641108e78189a90a5e450407490d686bb3c0c8a080e91b622aac66e8abc862b3c0c8a080e9062a1bcc9368b70862b2ad45518eb115a108568f98215219e472c18a914101d20d748f392010a5e435c523435d8ee60d541ae836119810c568a080e92396130455e8f07140108568f98a8f239613fa0afc0c902be47cc1be81872bd9057e064815f042a0c5213ac7271b4e09d43714215842a14342ae84228ab31b94824442388465dbc3324423933244ac4cb42158a1a085421185591d6e1bca2acd2ef1d161d2a286c215151e14bc286846388c624ba286d2ef1b4e201c341868706aa156218ac0c902be085418a850d12f919964d4912b134d14364b9852f06fa3f14bb7866521ae40444c9894501d222545f594f71315118e4a0893f2cfe24b218aca87151e337449642758bee1e5a10ac21504ea0c5448a89a7130e040c27797b8862b0d74bb791e7122509d627f8215951e242c4978ecb1259057e064837d030e0854139815f04ea0c5489597bb12450c563cc831484eb057c3cc876b0a1a1e643b5890b29de1c720afc46304ea24940af89a884eb1c2c27d837d04e9118e867894084eb1c9c2fb91d10d5d0856064837d030e0854139c5090e1603e46f190d3027e4bcc791421584e6260c27f821504ea13fa139c0c904e6118a379cbdf2ede2efa2fbc4fb0e0e17da25bd045096d119e38584668a1b2aec28689fe862b3994379879d062a2f7c52087591fbd0c5618a8fdd14b51e769d490e117bd1dae4fc8acf15a11d2e8708b708ab32a14534838110be452c2ac84eb15161b8c37c87070b051abe8ac95da8c7f14bc6c4937a8abb0df44f6451181ee0eb2211cbbd2ede2f72204c6af0f8a2324288916486572a94a1189fa8627508c54f4215a3e6) (ReplayFast.packedGroup 6 0x3a41e08129110a225480883d71f8a225c88287f51096017c5bb97870fd10f5e48883d70252221444b87f50a5e0554074805f00ce0df41e043d782521e9c02f8a86876304a4442889707621fd4297805f1222019c1be91e30783061c8d543b1825222144508861112a40441ae805f07623f141eb43b182522214450886106ba017c1d8865e86b30454431405f80be04a4507835c862b22a404c9357040d0b1605d853d1b810546991826a80bf24440948885112e26140a883df00be48d44c1405f80be13f490992ba82a31e9c4b9412f8ede146427e80f9081904a6033897c8217019c1be8dc48203131c38c86170fd6221a070c49b0acd032623e812e81231d7c69e40678122019c8e5897106ba574c1ae83230122019c8e584f70a6e0df406480e10ac204041ac87490dca12c425a91432d2e0f74079834b04ba53d4150881282030244070876706ba0df403380c90646472c1ac87490dca39a2070c35d01920c8c07083e12bae14cc372915114a903861ae80e101920c8c4e183591fa2437c42e84cf27ed038604880e1241625fa070c35d00ce14dc064815b012213dc09487670ac204043b3815b09ee45ec786884501c10406085810129ea570c22e84a282170d74085809102b60df4aee8fe3283d03860708b72825304a45c8853307c20322094c4f722f62e72085c84516e504063b3810a81c353d407096712b85032649591d700cf24443fd8066812b485418a406786fa024404a8067020224441ae832f238a2502033c09100ce0254064898482031c742a640c98e3a1daa04ac971019214dc1be88d312221fec48880ef06ba13d408080c90122025409492350fe225ca094c35d064614cc07784f502aa46fc09487f30fee1fd4266806510f61d0442d85d11b2e54e435686a322c2275a04ac911012a02445c892350eee267a080c06702a21f8c0808150819324443fd806712220f04212835d065e024429b80c913323844162442580ce2d8c1e0c9110ff60d7421283c1122203bc197809506ba024427b853706fa060433990e308e62e4429989c3099643d21e0c9110f2e0d742128911065e0254033809109ee14dc06487671c2248d406983c10ae65b1c7af829513391096033897e87830d7419192f482a3019c51440959fd20d741e0837d09ee02440a8855d012905461ae83c100ce024429b835d01920254708815113260b1697a898a82a303240488095246a019c29b8e1106ba244427a80ef02023e142ec87f113390406048923500ce025c5b94095922202543fd8998812b25dc1ae85370122244404a80ef0bb24e2c42e87f725e205444ad80ab0cce3a844c2887d12f502563f18067812213dc29b835d22f657542b0847300ce0cbc04a870f29f6256c9a1891b084a246204ac35d0782019e1be80910fc2142c91a84f70a6e158423995d522f646641ae852b14aa14cc2a284f5012a270c4eb8999080603bc8bb91bf02521fcc3fb87f908b213242678101020a019c43d883d112621e477c8bfb0eae1d9430d94130ae61b9416287450b1a17541e7888b011a3fc22a2c095124914ae27b853722f64664387852b22ea457ca7d821b0caa02ec340895a8a170d742858317065e2452285c4f70a6e0244aea917b2332296c3b394130ae61bf438795c50e2a142c488897106ba13d429980ef0e9625ca1c0c3810c261d0a285c9c5131a267c4db89190a8a142a52dc09109ee45ec52a8a5b0e1e53ec05d895b015a353252dc095124a266404b89a894ab02544e74a519936580242fc85f2bc11ea61be87a888cb161c232437386e62bba51ac22d182d283611a8d0893db1cac5644025811a00924d0ce5128691526157854892270774b6048fb86de436a3d3c7a706b909261248f60887b007c21e40278842009a1bbc72506ed0b3e167956291e70084af948cd8b1a56ca288c4fd0a21179e01d85e68d0b124c3424885915a0d721f3c50707cd170638185c08f67028c71c468789ea22122fed12306b917debde835c8a93076451a444799721e3a1b0c5a325d10cb62d98446821314dc27b826b04c602741d44091a7f602444c14095a34e0d72048c687012a2e8c3d9817b02120d7404a86990a6e13dc29a85fd230e03e437288cd065a0d844a08959022a1d7cb5a8359260a21942fb95131d46212c2a480910046565419f8413209917f61ae80950bfa1ecc0bd8095119b425454b48779f7e0ea23d9c7b310ee0d74b9c8a2c9193431416b915090ef1ecc04a8ba28f6702543cb87b28ff75ce41ae47b3812a1eca343c7fb06b912fe9c2826087830c8cafe42d988aa3cfa04ac0951305042e24e846909ee45ec29b854b29ea570c34383c100160044aca96e12be9025608482d9021605ec29b918709ee45ec24e80f92e6e48a4372812305560d74b5a96b7263a0252085c37d0fc242941ae810b12e50b661ae82d902f612fc43b80c10e661eb41aa95f112e112fe1ae82d902f624aa16cc0c106fa1f8485e834d1d7d042eb5b931c821325fc4c1810905b205ec085836186ba12fca8d8361135112fe4a08d9b125d0ec618b83231531042e0848caf08e60b640bd853709ee0454085918701f21b94a73814507320facb008f0d06ba0ec44a08933126e12fc43e410b82120b640bd810a8bfb0c8c5b4410b8a6e042c1d8c3611309042e29a835d125a250419186ed2442)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x213c9fd8d511a320e346a68d39057633141b08d62825313dc8bd891f1fd2248449189170e2e1d6409443839d4e088c9fd9343017604646a841afaa2e06ba1bfc0bb26860d446a8432f855a34b20bdc10100b205ec1bf8423065e088c05d842506963542197c37f11aa017c4d889b309ee019c206853b070604547f4832e8707017c4d9853b02b6217c1c1856682f705ec033442580be02b44d6417ba7f6017c0bd8930881b088c1a5410182022e621c0c22306a101de288807682031034080429bad9e05d2070d3a31d8901664ad829b00b203844c2838116c20ca422c845d02b610949088b6688bb0d1c5b34459a6be2d92212cc1306f63e521c0c05901c20a6c4c28381084a048c3aa8982884b10942018980884b0d1c9af8b9e870303bc475429b80b203840a6812305350cf666988de81c325f402c838101c23a9c4884317897e5612070c15b02020c5c070872b05360d9c3fe429b82b61f82070c10100be262402f80e11366017c4d692890ec60d9c2998901109a0cf49448903112624043fa92550f7e10940aa40e182b6017c07089b313621c5c944876306ce2404481884d11260cf414d8fe91355109615792a8865f0cbc4d54317862e108e98090f702b6060218bc05f062e2e945d8810d17650c5e080805f062d0a961528d14870301641c084232a2e0ca4516442380b20e04206d517145d0e06080837f85e60ca6a8296b480b301641bf8381081a2d8402c837f07021034547805906fe0e04206895b14a648441b683471ef60e44192832905062c7220bc3291e01103620684f72f5a2a12206c1230eaa256c20684f72f5a2a4a206c34708070ca47bd4381821601641bf838102990e0e23984f7092e123421143818702048c3f043818702100c194805f07062e02201c4f70202151c09180ef0eaa14ec02f8dcb20f210941d48d4d136626b43b18533081a106420184171f1226bc7c095d12b811096657847309ee048c3aa853b00be3fa4786917b136626c4211c9ab0f8a26ba206c0ef22ee1fcc3fb888922ce13249fe43e1abf64a7a1c0c10100be21045b5437f80b205c41bf838116c10e160749678870301640b8837f172e0e0402c817106fe0e121ebc0ab1bd90e1652984fb01de4d148be430f864a0c3c57e438180b205c41bf8b8f172d0dfe1bf892b02fa445a1bfd6b9125a5ae454a96b9118624f21aed3c1134d0d5e23e809789e61c8c04b42f380be2e0a0b8c05f12e9025e33c83b30a1d016602c809705e60d5c5478179022213f429f814102e223b4983435780b2025c0a642f380b2289c04bc95b05e6025a197c54b078617643ce8f9a862f4f044cd42f39d4e017c8ee8a8885c7017c5bf409793de019c1a38096853713c48c285d905621cfa02cc05912b50a6627e81151a8a12d439786db060504a627885d91c0101660948059144e0534547817906da210c141839484df0db414c405984de016408588331509042e02f8b5e80b301644198a9502162a4ca3180e9242d042e0bf8cb72e49016602f8a8900be2e0c02c81010216017c5c0410b82f6042c1aa8515118d09be03381afad7227ba094c12902e32dc45cc93c116c1053602f8b7c825304a4a8b8a2f146e2882085c6ed021504a602f8b8516d64f045af410b8a6a43fa080c05f1709025e0be8e5880cf288c02fc35d00ce017c091837d012e061495c4097821604a40a680970202017c1ae832f224e2214450886125e205c4387879f02e2221444b87f52c421e9cb038b6e82e3017c1ae832f224e22144508861070a225c88287f50a5e0d5c7568b76812f053404b87a7165248d41ae809700be0df41a7888511422184197838504da449c1aa812300ce062c1bf414d910a228443088970fea14bc04b805f06ba0cbc1be81af04de4bc4893838506aa09b414d811d05c65e0470382ef029a193c90696071719053604b805f06ba0cbc091806706fa05c40a68157043202ac6314171831605c2177c73523410b8e02f87fb15d90a6e02f87fb1de106be04b805f0ff62cda085c37d012e0d2c1ae92fb00bd0416a118b68812f019c1be835d00be0cbc0918097030a392a04bc09700be048c033837d1b8a1e5c02f410180be048c085409780be1fec04b94230f4e2de45ae810107ae2dda080c05f012e221444b87f50a5e055444c916710e644141ae87a7244604045b993bb16de3c2c29e88fd16d904061ae809700be488c3758885112e4414297875f0ef61fd40aa80eb02ae008c44c9167112613d419788950a86088c34c81012a6606bc09684c9020a185c211888682031b9c88281010ef506be04b87a706ba017c1978885114221841c2852f112e1fd40ab80ab28462d74136875f112a212c882877b0c6e547491186e502aa03a40f797b715bd025e03381af16e21dcc02f835d09ea0cbc38d8097020e17dc1ab838110b2217441f889322ce0bbc1798317053612b20d7c06716e2017c1ae84f5065e048c033837d0e36025c08385fd0bee0d5c07480eb01da216442e8381107e224c8b386e505de0bcc18b84ad052606bc0ee80490ba201941f0840d03360b8c1058255047a062c6fb8d071c425c2c047928e881b017c033835d0dfe2c7a1f0c05f00ce0d7437f8bbc87af1d9c1a4908c8763067c2fd43178e360c5c3a3405f92220ec48e58129110a225c3fa852f00be2444033837d02aa) (ReplayFast.packedGroup 6 0x3e5c16c84370d3a3e621d0c86707410b6621b84651f320b646ba45478db65672232c03b26110f3666a87431f2d0f1684e8d75213e2084406854728710d7e4548d74809f3e747cd8413086e013c1af822321864ada1afc5871e821aa420985fb1dd2075c2da874b1e2e0cb612290c2809f3e5c7ce8f9b1e8231ac6368f9f0eee3ba43cb81d70b6618542c386a9065a11941e683c5117222f445f9047111e223445988312d9a06d433d871f0ec2178c13c835f009e4c7c943477780663e747a0805703ea020c1e187770f2f088c85b92b68eef1284196476b80a6020a1e7c3f5079d1d960e98f7a8eaf3c5c3a5c6190e934dd4b81474782d256c213dc6ab207a09ec3de946a8e333b147ce8f410466165477481cb1a69165602b81fd0e31163e209844126e63e5c0e483cb0b1e3e6c3568c972c7e21b445a85e91ef65ddc09293a31ba1163e01081c903ee3dec774804900da1f1c3e4904710ce0e742b58595295a3e8417382eb20723d921dccdd72c4611942c8858f1dd23e6c7cb8fa10b8a07dc02083e907721c2c9f14745aa4e35d23a1d6e7192e594432a4617886e3e5c2c884131bae22e445e9047103a4094b118c971dd23e6c2e281f729be091478b95ad0c2d1d0684692568e7f096405d471da11e3322344c4af1ba1197e774861b83b63dea2fbc3e9205913c60f88f7a887f07647bd43cf8d7617da05cc4f10171001605d82511d8a08fc78b82230aa6335421f8f990cbe50e4404881d000a5ca46ba40058176088c1288ec5287220444488809103a411c2c9823f1e2e502cb318f971f3e0f3c00284a91dd20f0c84e86551f3517f60f58f7a8a9b1ab45a54197a952000c0cb450f99aa3e5cb7380210b165a449e694a689e3133c2a68f9a817300bcab48f17045a164c30c84cf1f3602e41e183eb1f2e186c45b8f9f1022224432a40b9899e3e6c01795691e2e12a435f8f9f0b6602e44e880831aea015c8388ee8817300bcab48f1703f20a1477480b920e2143a267c6c719f912860f68f7a82273d040178f9d28ea3e5c2c8925b1e2e4adc25083c307ea044c7cd8d750d5256b406a88211dd222cc2f285b12da91286017925b1e2e3d047ce84a9094211442fe8d7509e256b47cd86cb10421a243dd96d5099d13c634c82030e321aec02b84f11f3d1c660178c428e2b106c76f47078aee070a2b3d02d0ace3e5c010946911e511de23b89c882273e747cd85871e821aa401c80990172091478b86190dfe3ba4b3b8f9f0d96529c2d984a5115e114408946ff8b6a179444897028df7501c2544681807212a434c845324b63c5a32fcec50a8e335232ac69b29490f3e34c86c70d7e3e6c7cf83cf294910fe7628cd50caa3e5c2a3847319aa007ca1c880f10221f34448865f0b3e16a47cd8fa1087e3dea32fccd5258e0f0c27c806d008a011c0248d751dd2427488493e48cab3b1466a83cb0836151c76f463f8b4e094c5ab461bacc652d46ba8ee903a2425c40488b68c2f413c6ba461383be3dea2fec03300a6501410180828bf707d4a5945f78b7e080c91545e1844610f2266c08f011a133478b45d58aa612a47cc841f170d15767cc8f9d0da2106c2ae45bb8b4a4b1a2b3c3d107963e6c2aec5e11f2d142e0558f9d04d61084285454d83ce3dea2a3c1e51ef51516148977d121114ae857937319d9143e04c8d748a1740b47cb44f19dd2185479f40518b7601440da44cfadfe3ba2266d47d1ae9132e02280c689935bc493444c7a8e63c5a034c97700d2250a25fc933127a176449d44b584563542256c6290c66125e853822088fb42ec294445d8c664192214cf7b1d8a5df40f294b519a9108e0038e3a880702b44e643e385aa0b4ca8a4159a7be510422441018a6a480c1b289010fea213488283e302b1038690183650df50326281870680b3100c12084170202048c02c8223084641e49508d51015a03844c88999131a568c32d8caf1fd23b144c98435091a262c1189453131e03244ca442388522642201c241082e0404201805881c3088c7ce878f046e0382201c12301de374483c82232542108c3aa840313b5108e6a88223109e108a1d7c223051d09061208101082e016409183af1321116601797e6875f088c657884f1d8a10a483c92a11aa202b411b822b075e26347ce8f172a12126c314927c8853088c4278ec5195e539c1d78d511a6202ea1d7c0ad046e0ebc4c6424180b20404091841701de3744120907904464a846a88ed713be11747f2967b08473b1411b822b1f3a40cc78b4241a0f2088c657884f1d8a4a845a48d51046e08ac7bd8f9d1e2e0aec3628241085218a49fc8fa0882f016420b847d02e6042a20bc42308fa046420b93fb242204045ea8e4a882f0164080842308b2048c23e8755082e0464725447d8702016222ec9dd2532276a22cc4f7070204649044423881a01621c1c22302e60d42168c2d11ba10dfe2bd97d4835f37d472c4101820225f20bdc4fd24ae35ac17b412982f22a3a080c10100b205ec094837f035e0e0a1bfcea70ea906be7f48ea70a76088c27b93fb109e45ec78681191d8a247c0d78d510462248448b80c9123506be27b863e825306bca8b81290846088c1bf44238a0245e47f48b8b2a5a108c49187591fba1904b2c891511ee246c39588cb0cf259243a94423a2f2247a094ca1f0252088c05d93430446)) (q (ReplayFast.packedGroup 6 0x3e8430c948d1aea11842528413073a21ac43788d72e0615c4378401d80921d94267805f0d562c6c32f82811f3e20b43f887cb0e3e0f0c0368071003a37ec88c407f9f3a3d04267876500be3b148259438809f3e747a084cf0eca31bc02f86110786013c66a95a507de0fdc7cc8f970d56106c38a8b0916263b14951807f2c9d013e30883c31f3a3d04267876500be013c3de8f9f02271a7c32f404f80923e74762801f2872203c3e6806c80073d047ce869900061ce40898f9b0da21b2c2da858703ae562c2f18d75115e411c40e83bd08020cdc0278f171c2635421dec89f19a9044e7a08f9d00be1804267876515b2044c66a85fb0d763e641de8d5104ce107c13d94931ae90ef67cc8f411f3a27446ba827b08261572089c6010eca133c34c865f1f3e1aec7cc8281105a20ac40687bb204a228ca1c88f31d8a3e5c816904508261c2cb3c946b059a38aca5640038d323d047ce80031f361b4436585b503ae0ef4200804f1aa208d456c8267066e40f46ba404f809e044a200cf4103ae3e7402f8ec504662b6413183371aea0f1e81f96fe877b1a640018f9b0da23d040eb83bd19aa01242398f9d0b0e31ac636805f0932354400d823512aa254468582810a5e13b41e3882d0aae1eec3e5889508021a1c03544999e823e6c0eb8f9d0b0e16d4368869909a60f0c24c85e5284a224478b92b70fc5134e01c8f411f36075c7ce85870b6a134c6ba93090df6088c12284130ead134e0eb87610d010ccead484d31ba23dec7b28d15024a0bac2a48332877b33547ce85871e82017c762823300ef007c93540039e823e7402f83bd099e000c66a85fb0b7e1aecb8c8f991f2e106c13d8d751f3a3d0426786bb1f3216fcb8c8f970c361e9c0198ad92ae601dc1cb83910f661d1c13340778d763e647ce85bf2e323e5c20d805f00ee2c1230dcad91f3a3b141358715078627422fdcf9d1e82133c56c869900be1b347cf83f52e6235d43b589d1006609aa001c4cf15b21a64024865f1f3e0a044168829101a1f2c40e94391d8a1e9c1e1871f00da35440018245299a3c5a267c223046a08cc6a894df1d890ef63b28f40866b00cc9f1423ba07e227a05ac2230169073e19a823b039e35447ce85fb066a08ec0e78d511f3a3b1411b867a866b0cd411d805f039e35447ce83bd1d8a186c4a4828710610cd611d81cf066a133c6a88f9d0bf717ec56c9021015a254c4a686410ffa47244ab482380925b0a267c23b039e35447ce8ec5046e2b642fd83359f3a073c6a8823b077a3b144aa861b099e017c7bd97770b560cd45ab461b8d3235447748f9d19aa006c30d8f9b0b0e1fec14390212dce342a30dcd510d8e186c7cc80411f2e112477a461b80be168419a81a8877b017c11b8ad9066b0a1c4a4423b839e3ba430d88332efa3e746a8843f19aa00cc39c805f04da3dec41881db044608ec7cd8f1721620ef404782ab1f32107c72c82911bea0bb4a6688211046212419a81232ae6060c6ba815b1cdd186e41981cf1aa23ba47ce843f19aa5df430d85a12b4a1ef43088e331f323e7c1f78f170d3a23047cb4833aefa3ba421f8cd5099e186e30d8f9a899f017ca67828712e90ef61de84ce8fd31fa414643bd80660f3c1fa84a701061dac1de483196ae533c2d5874c8ffb146495f454580be2c220e7c1cf051a09442a247fb80be25220e7c7fb1dd2162c7cf8f9d013a08fc05d9357016a104c762803b005e164c7cb8cd5039e0f347cd86c707423e623fdc7fb1dd209448108f9729f23e6c7ce80bb26ae104c000964d0d92335424c97128ff705c41438f9d1e2e3b141168dcc8ff3018474d47f38ea6141404347f18b42416a3f5c7eb0b92522ca6581c306de1ccc03187ad0a4618ac75447eb8b7e1a543488d5b0c5a4a1482d47e992121fa46448ee28fd31fa40e78e7f1d651fa665581cd199d1f8e30c970287ff4a941ff406980d224423f0ca070f520c94526408580665b5402b80850bd91f56b4f87ae8927274424996f68f8b13dc58b47098b6a178a09ac13d026a139a37cc6f92195125e0538496834b537c0d281a90e121d323dfc22304351ef62d090588f733b0481347a78b7e1684307479f806630da3cbc8ff060901fe02a807f026a0e5a3bbc3e9195d1afe04180870a123fb232fd03f2c450d7e2c9901f287106563c0939480cb18641179070800300042788cd5296a197a000c0011d8a09442c3806519aa52d40ff8ee920423e5c14686990d7e3e641e480d506bd01960008ec504a2104c0328ee90ec23e640ca8f7a8ec3104c21b81d1ac9a3e5a0cac0490b6a244c1e888af116222d482388670f9a52b464b806f05d63e5c6e88f65059a495a032c0650b9207cc0e19021008a3e5cb738c97004251a2000c58b1e2e1864209822d0e863354a5a8ee903a252d477485b50b163c5c11686190b0e41c46ba805327ca11847cc86a70c9222e445e9047101a22cc3ea81950bc6000481584008e87161c209843d101e204443688bf192e19247cb86a7086e3e6238fc3c30f965b0a33dcad90bf72424148445fa8fe202482380491cb2117c7ca82ed0361162e317908288cb16cc66a8413087611047cc8f972dce1a842c596a9192d035e06b8815087e52da06bc8670f72417c06b8fa120323d921d0c599005a073c02483cb2d7a527216cc04b0c2a104ca4e88150742) (q (ReplayFast.packedGroup 6 0x16cc06a8b1b20a609e44168829105622cc452888f114617943ad8fd71bae13acb4c40d589423d02031c00300c6021463780c4810b009c95b8f4100c63c5c02f8f9d0006035404282671e821b2c36685c50b2a3dec66a904f03d610046ba40d59e823e7430c90211f2e164406a948b1aea56b446088251aa222fc736864881ab40847cb8f9d0d96537c4608d50804f000c7ce8f17008a018c0138ae718de3dec0628f9b03e23354a60810d298503162d080b982265352013c619050e408499680d9004e3e5c7cd8cd51aa25a3c2c8822f084221a2031cf9d1e2e000c762822d00c63d041318ad903c2078c66a8cf51f35018e0228f171d8a3e74116800300c601845734063850e2b64030cf7b03ca079c031404580be000c02281c900c207cc0fb92b7165610041338d75017259dc36889b081731b2c1714061808a3e7478b861900be000c762822d165609a413181fb03f20a147cd8cd517da1d0c00240459e2e017c7ce8003008a3d0495b8061010b522c6ba94bf2b59018605c804500be4adc59582671e2e3dec02f8f410006018458481ed03d6018e7cd94bd19a901867cf80391e823e7400186cb0d9a165466a81eb0c2e114ca048d74808b02e400180450b9252d40e181c100c601847bd8cd500be31bc0628b0901aa0212062ccd500be1af411d404581723c5c02f804516fd02160f88f9a808b3dec7cf8f9d00be000c1288d51045e03140428cd5008a08ee1768f9a808b427436394b11aea3e64022823a818b017c7bd8c6f00060bac7cd86c9018a3354176c1f115c10bae7cf805f0b8a427436385a10c1e35d47cc846f08aa2dea128c251051502e67ce8f170c32017c0018ec5045a2cac134826301721724a5a81c319aa10a417640b980be3c5c7ce8ec5045a2cac13182690b26186400182eb0c92104c7bd80b905210bb61af84131c4d02e602f8f9d0006389ca588f9b0d92079c05c8005160d0bae7cf8f9d045a22e445e881d101a427c6ba909d05223e6c3648493087a3352122c6d72a8908ee22a9708836301740b4959e82c305a42af412783ee0fd4019954682271714a5880630ff1043601980570f3e1f0c04140d983e62d5c2bb94c2818b015c3cf8033018a020a06ac5a11d350316a6194c1022a0fcc8604027804e53740088706814747eca6381c680ff07ec84e86bd2956532ca58811f0fd6389c03f873306de1eb406091f32e4101fe6ad86951fd6416a028c1fb2962007600597e48007000c0e48f9d1dd2017c0b8801d1e8201fc06a8d51046a01447cd86a9078e35d43d9823a80a33e747a08d51046a017c0e480511aea028c062820319aa044c34b8f9e818b3e747a08d51046a017c762826b2ece405c4058f9f10561a7c13c4051846a017c6358c6d0392012c0468277105a20a440687bb0f961f64bb3901300a206c40628ec50b7204341018cd51ef6006c9d882eb0f6a049c09280d90fbd035677480d5048a082206ac09d1e823e740e480d50d3e1aac7cf8f990c5e05841968f410bce3e5c02f83f71d890586111821c81ab3d040e483cf1aea091476283ef0f66335203fc01d1e82017c7ce800303923c5c95b861900fe3544047947080ff007495b8f171e82017c7748f9d0006072403f8f9b0b6a161c35484d3078e1d2c66a85891ae901fe00e80d504c602ac7748f41256e05c402f8f9d000607241018cd50722100408983550bf235d47cf91a51f321aac03f816081ab007400180d5062a35d206ac1c9080100760b88f9d00060a0c00e8f9b01aa3c5c176869b28523e7a176c28912fd0b662c390c3017640047cf8413007600bc1e640d59dd216d414182890392035434d86a71f3e3e647bd84a51aa208bc0328d752f42469474f83711f2a0bb459440d58b0e0a0c14481c9166208b41178ec51aa207fc01c8499261203546ba401d82e2000c14182891dd23e740e48201040a3b1466a8f7b003a3c5c16c8d51004a1d1200ec593045a007422f8d7485b33e7486180bb1f3e549c16c8d748477017c11d8cd489a73e747a086a900be4adc11d44a5800202ea24cccd52dce0f442718f988837104c28544019e82017c7ce8f17256e1864a4643f7a09622da03fc20319aa0724302824500923d0402f8f9d256e044c13c8f9f105a20ac35d87bb11463e640da807f0acd0fbe2c9823300be01da1e7c05f03920f3c762820319aa114c78b827f105a1eecb11832d1f3d0f3e02f82330b2609e4416882b101a1eec451947f116e404c66a8f9728d6104ca214025aece203c3e687d7046e007c012804f1f310076116801c82c327640b0893a877b17e44954337a0c2588a199d09720d509ee01c8ef301fa5572122c09d048a4d5a0e7c7ab0c6a467a03fc41328d5013e04696c5015e0f0c20984a8804f09449ab401da12e2024a1c4003839e3ba4001801d1f363d040eb8f9d0d52254a00ec1cf1dd2000c7a08f9d0eca007466a802715ce1aac34f8f99079e3e7a013c01d19aa3e747a084cf00061d9456c8ec504d6009c7cc83f50bce3a647cb84130e31009e26786ab1636009c1e183ef0e2a3e5a013c6ab16222744240827b1ae90076001804f0e723d043b28f9d099e017c03f801d1f32044c7cf87f107860fa47cb83331aa2208ca338026866700747cc805f099e1d940898f9f0fe20fa47cb80210b220f0c56c8d270072091415583331e2e) (ReplayFast.packedGroup 6 0x3dec762801f01b23e7c02894b7086a205440c8f9710161f342cc8199190601aa06cc59b0da616fcb2996a2804b018466a80251f3203647cd83ff254a0f444de89bb1f4e11fc87389b8804b00040128f7b00c20a0c0e48ee919aa03647cd820d0e9a4e8c6e881250416014411fc413086a0742105cf9b19aa00043698413086a58fc7cb40d984da000431b85d10c0e25f44bf89770a5e1aca030cd7503923ba466a805f00023d047fd80611f32065c7cf86230a9a3e6c2df869301b218247f583b50cda11ac111863304ee33ec78b40d980be335477481c91e82065c7cf854d1f3616fc0008623040e094411f825f0b1e03620cbc6a5066d01866ba8ee91e8233540008ffb0392017c1058061032e3e7cb118819208e1f34414827704460bacade83f90876428c11f42eb87860fa4b4880211f2d065e2398623183216fc30486931fd651644c0897d235a2574276897306aa32a41de40619dd23d041058cd50392017c00085f30c0e081c1758f9f2c46411c4148277044601840cb823e80c318a403042eb839200043118251047e0b6621d80d884173ba47a08cd5039200047cd820b00ee354411f816d287a10d4b7342518c52091c030c06120d108fe02f8f1719920cca11dc1f3209e17342be85a704a606a4006948b00ba08ec33586710d8a49bc067423b83e6094ca0c85a7035200f4146865b24c907f631185c90d220dbc83a41eb848e423a051c6232151015ea6185cb00ae52c405187f2829f15dc0a741c588ee27620e1c5c5216a166c30685050c46526c88d81c4832f10ec254414f8afa19c2030c06121ca19a2093c05f17e50436a348c9681b359d49c940d59de6053a062c0e3054102fe0089360815f091cb824085848e166c301970480ff180c300808280ef083c9b940639c3a014428b8523017d018637b844680a319b43138e1c808b193c05d40258b464d52002d6ef19f1000e3318e9c8003000c7ce805f000200148148f41004a07240fb81f51f3633543548045065a354411a8281105a20ac3e587d3292635d4a14801b1e823e7411a96c52d4e0f0c20d40459f3a0014001802503ee3e6c00090291e821aa4365897e804b000c00096f3000a00040018f9d1f3e00948148f410d3e25fa012cf9d20523d047cf869f00be1b2c36684cf024e335413e882d10561eec45183b9082650942fb8e4e800b000400280250c5e3f22012c045004a07247628f9d000a3d04119859300063e7c34f80511f361b2c0309383015616cc30a869f0466164c02f827920a62e4c4168829105614d440688b3111e228ca1c88b70caa19f46eb84eb08e9018600280031d8a3e742c98f41046600947cf869f00a21b2c5984051839203547a040459d8a3e740028f410466000402f8b2b04d6027434b800500be3e747a08f9f0d3e2dfc7ce80051e823e7c34f802503923b14119805f00061b2c0fe8cd520fe50e2012cec51f3a00147a082330002000c0228ad904d600947a096f31f3e1a7c57340259f3a3d042c982332de63e7c34f805f0049011676286131e81009636586cd0bce30247cb40059d8a0004001800500a21724012828305121ee485f40259f3a0004028858b1aa2000c0fc8cd503f63e6c0e48045292600946ba4051800607ec7cd81c900023e747cf869b00c2018c141805080c3000c0fd8f9b1f3a3e7c34d86150392000402f804517da01846a8823728f64f8420983c30ba9018611f82d8808b072402f828505b2009c595400580060004b7980011d8a3e747cf800500c201147cd869b15ce0a1c56c805185b2009a022c00300023e74637909d29fa53546ba8cd5008a044c2bc9083004a3542022c28700a22b64013c2371aa1001602f806115c100067ce8c6f0006009c34c8001000a3d043548f9b03ee0312002c001004e1a647ce8c6f000607cc0028f9f296a33540628f9b09e2250a002c1f30d3231bc34d80c51f35000601386991e2e017c7ce80031d8a08b40008f4104c61aac354869f16563e647cd8f9f000a07241c884011aea42b41b797a0800b184c56c40019d8a009c34c8f9d000600040e481fb03f23e6c66a869b0d4e3e7c7cc8005050612946a880251aea1184b7140059d8a000c00081f919aa3c5c7ce822d03f63e6c30c805f165609a43a1800516f9000678b8f9d1d8a08b4001807700c22b6413480451f3e172403f81c31f3600047134045804e3c5c7ce8045000501867628061000501de013869905210116116869b0d3a3e6c7cc8595078a3352013cf1700be3e740018045004e072403b81f303ea3d0495b8cd5072e0e442008d7502d206c46a8808f003651cc1408f9f10561f4c057841f234a3e6203bc027039201147ce8f1700be000c762822d0b26018c7a08263010a2d4c29780d91f3e01dc1088057072249a4519836f14fe47fc5ac407780be3c5c0e48f9d045a164c03b8f4081b309e44168829101a20740cb408580063e7478b8045004e3b14116806304c63d042c9808501b2084402b8f7b072e0e4493482f514663d940c182ad026e0b6c59340d98392035602f807783fa01dc66a40859e823e742c9822d0392017c36581fd04f23354416880d2501018e141828912d1009e78b805f1f3a000c0138f41256e0214a458d752b5a018c40e8f9b1052128413c4085804e3e7478b8f41256e021430c805f18d63e7c0318f9b0b0e)))) (q (q (ReplayFast.packedGroup 6 0x17e40c140499aea3d0401d8f9b00021adc7cc83d103921a6402f827f105a22cc3e585e92d8a5a4403884f501da054c4be403b8392000435a80491f3d00867a0801b19aa00847cd81ef00b600eca4580508077016c7a08cd500423e6c0f7801b1aea00ec028cf9f0d46254a01dcf41008e07bc02f85c92de63c5c049803b1e82017c00085a726e65a84028845100d5016e00d805b00423e6c7a0800100ee3e7c351897e80ef07f41c8405b9e8233540108f9b03de017c6ba805b1f3e16cc351850f04fe20b441488b3111e01dc7cc83d108aa15b4a5340779e8207bc02f86a304fe20b440680010b4a10d40368629287a19b42f08ec480db3d0402f8f170126526411180bb1991016e7a08cd51aea00847cd801b00b63e64356897e80b7172400086231e82011c7cd81ef00be1a4c348845100b642bc3dc8d5104460234035ccf304ed016e7a0805f00023c5c04980c70fb220a413b8cc905b233b201dcced1d8a412c21e40219e8233542fe801b1e8233540108f9f00763e64352805b00c33d0400d8001072e0e440d88d51200e131a02dcf411f3e3e6435280010b3617146ba845500922c64237860c807700847cf85c5007635d4827805d1e82017c0fb8397072205a40b080cd1e2e33b40459498807700847cf80010b3617147a0805f0092183417587cd105e09dc111805108764dcc3368629007501267a0805f000207dc7628f7b072200ec857907d1aa22d247b28277055a064a01dcf4100be3c5c6769494804317147a0805f18de0004311802103ee0e4460c869303fa0dbc2288d750992071c78b8ced012609dc67884ca8043166c08981c2803733540008ee90036008414486c31f3607744a1402180361a647748cd500be3d040ea8021066e3e7a012c2511aa100867748cd500363d040108f9b0b6a075434c804900be00045a58d7500d601b2010c1d500be000435a86c11f3e065c7cc401b9dd2335400080250042006c7cd81dd00763e7c02d8d7528fa3c5c0308d5104b20942030c1dd000213341f690351d8a088c056902103a1016e0ee8049294602bc40c8f990f9a0f44030403b99aa077401d805b1f32077411f8ae714ca2b9202dc00108c2598c14684a7082610d4111825307863e5c76f8ec4807733540ee80491aea00ec7cc83d100c20e6c3e3403b800201bc6a884cd19aa07740248001113e05b440c83c32dce1f6c21a80c708a2127a00dc021004a335477480490002166c03b947d1e2e016c7cf80d91f3200ec6a884cd00360fb476282530352408401e8f971ba2107406b403b80024dcc12c930901763b1401d841307423e5a06cc00128fa3c5c0378d5107da3b14129828c80b700042cd941b1832016c64340778002166c01080251dd233546ba80771f3e03647cc843f08aa012400094b710321f343ed8061018e0f2c04984cd1f2e3c5ca428d5081b310fc057c00100de35442668049296e20643e687db2d8a031c1e18451094d01de000859b0042009446d80771fd61b4c12987e880ef16fcb51406f88761cfa010c0251dd2335402f80011e8207540108f9f0b6e588c0cb881b1f32224403b8f9b0d46197c03785850b4a5b9ca5340779e820754024805f0002166c036806f8002088cbb9805180de0002010cee9004a008466a8f41000201447cd85b500d60754024805f00db41b40da406b8446405c6768077199101467a081d50092017c000859b00a2236c7cc83c300d65a94030c0012d8601b46a8801f26e63b12010ccd51e82075402f80011aea01847cd859b00423e7cb1181971032411c7cc87cd10520bac13b860d04460fe421d806f99fe02bc5a440619e8233540ea805f00025bfc40c90470f9a20a413b852b044633546a88b492d8a4084b7340218002188c6ba8f4119aa166ca0d88db0b7e00843498feb076a11aca2c87031c1500861e181d500be00041f482eb1f2e1f1c3e487cd0042411c433882f202609dc2b58223073a104c8a440259dd2335400081c9004a0184a3e82831e2e01bc7cd80d91f3e0bb46a884cd206a25fc0cc82f58d423e62176c00104a3119405d419999aa00040b680ad2dce10d44bc40d999aa0094030806f1f36000414181c91dd203647cc8199047f104c1e880490002227cb2688191f2e1f3422096c31aa10366bd091a508c25be4b0996a280df0004a3e8f1705060724774804904023dec76280d91f3e52dc1f688191aa21f3404c80bb2542110421d8dd11f2e3e641e5806e81b3166c36986f50b7e30642a096f90ece5a8c8db96872449018601281c919aa3ba402f80011e823fec0308f99032e3e7c0358f410392012402f800104ee20b4414880d0f7620740da856b0ade51fc76290071e2e5204a388d510116097c9ab406b9e8200041119017259e33b42c78cc880c300947748cd5041e3d040e4804900be00040288f9f2c46206482387cd1052018421d827704461c72030c4a907860fa47cb802100d9014631184612591009666a800100c20a0c01280511f3201ac06c8f9b04170f440cc897d12fe25dc23f8feb12f506667cc8cd500021b4c05d85a51aa23e5c1fd8fae80d73e646ba8f9f08aa25f44bf897b090e11bc4bb4051804a01841418ee919aa00040288f9b00d608fc031c0630cdd01ae66a8ee900c20a0c01280511f36000411f82830da6169c106405183920124000859b0402) (ReplayFast.packedGroup 6 0x34cc1748d491a96343c9d385de80870144020817127f60e241a182c9007602ec29b8caf0946010c057804f0cde0f8c1c692c301b22dcc49d896901ae033206cc04f02e20d0c06b81710686013c4b6803b017601043378d6081af02b44ad404f807605c41a180bb008219bc29b83e327f60e3427b8caf0a96035c2488055004218440278c03169e2ff458a97db0c8617746ae404f8076246401d8171068602ec020866f0a6e0f8c9fd838d139227344b1894d0662013a06bc03b13962464028804102e24fec1c48343059200ec05d8537195e128c02180af0cde0f8c1c689c9139a258c4cf831d009d03361b18d32815f5874930873306060bfc291852711fe50a4b7180a881274354095408584460d3a020c1712a2e02bc0288085018205c49308041032200ec2a58092815f05c404280510a021c9c40380af1b4d024e9fd84f70a6e127443b8a51071a0e242d685770af603fcab29063042241e40e095b92dad0216020805b02e10106049808500820e02049c40d008301041a2809300a101061118051007601041a74093844600ec65793fb09ee14dc1f180bb071a0e2404940c79b9e498a05cc80707124fea057c38924f61aec3a940a3940a587204bd4290fa9024e04987af0faa17c43b78671108d024e35b9429108d022e73184211ce901063b3920b09ee1c3c02040778e1601dc04540518aa6014420b408b8e16024a028c0510e16022c049c501007614dc505915e8117014403bccaf2a120fa43a640678e0631fa028c1710aa6022c02889e700a227a43ac803b139605c42a98059068646c44b540518aa60164028834912b60d1401d80bb084a00ec0334021ab1a0082028c55300b200ec0b8834300a227ac4b78b23139d014601d855300b205c41a180bb01264feca8b817d00a201dc0568329125101460288922812727349fd817d065224d203bc03b1a9a219465786e50e7a54249c38def1abd01be09b973680cf32bcb13870f01f654246b18d4d24be4d72020c0d30ae500ee01d8d7902e100ee4888539007614042b2804107121dfc08c855304823fa48bc85390a0215940be811900ce13cc2b084731e1a0d0c037807723e630ec90d88030e1621cc1c2874d2a1223742e883990a6a0f4c1d989d480ef250449b893f125219e43ac83b30a6a19041ab8409227a24ba037c9e513c624ec29a83672f6a2372033c9c113860ca44994061a3e60902020c03b00823c0c39390cd069901060208553082d010603380410076383c29c85010ac211cc7868fe900be01dc03089af136a4ef44cd84f30cf20ecc3b1836500dd01de8bc82e280df041c39187a112062414268887f280101060338539007614042b084731e1a45e47f4805f05e601844d789b505c61d6404b91f3133500ee03b8911130205c403792c30a723fa42a58caf27f613dc24d838d02320e24049803b01821eb43d792610e621cb435795651772326c020803d048a5a541f085288083084460688a7124e1f9c4a2403b92f64b0c657849b27f60e241a186f312fe14d423984f71fd200ec051921324c201044b940a3995e11cc27b84f51fd223844388977076617641e9923707324ac201dc933097e24a41d994110c8200ea049d3fb0232260a037c171010a01bc0b893fb02fa27a44f38329127901be0b8855300de022e1a2841680df05c403789d726be5ae449b406f82e232bc9fd849b02fa2614028832900de24ea042c11927f501de2468cae80e335ec74796e31d3d01be37192a680db49dc96e8bcc80d719043228ac680c71d8c19f406180be26aa02ad043010e020496680550f39016e1a1895a80a34d7c49f404f8c82566a024c31d16e501062b192d0803f007c6208bd0803f0da400f403b8cea1022012c20703761aba010d5090422081c1f485c5201d007e1b28aac803705c4000ccd50002006c010801f0d721b1414486c3050e3e7c7cc8f9b07a2010456c803b28fa08ec78b8ec50456009201dcf9f1aea115401d40418042000400f86c31f3613c466a403b9296471c4a7401f8076335400f84f11f35007e00f801b18de00042cd80b88077250c00fc0210002007ca3e8f17003607cc76281fb1f360a0c0e4803b1f3e0bb46a8822b12b500ee00f801b00423dec0fd8f9b05063354000862322b641d40518f99235a0f44377866b0e9a5ddc2d283fb137d007e66a801b004207cc762801f03f63e6c14181c900763e7c0208cd51aea011c0008063082610d47cb96e70219010617a897e807735d4010801b03f63e6c0f98ec50b1a0a0c0e48cd50002028c3dc8f170076082c7cc403b803e00040378d51045651e440787d70f9a013a010c01b19aa017c0008f4100421a6401d804103c207bc7628f9b26e6171435a86c11aa23e7c7cc80491aea07ac78b8cc90c3a52fca324049a6e6169c34c805f008e023422a80c70fba1f64441882904fa3324056808509120f0c3074041928600ee0208f9f00760724010869900c1010601d81c900421a647a0801b19aa017c00086b70d6a3e647cd934107a23dec108839703d606c46a88cc9050220b445990250f9617a4b8e80712eee3e5c09286888077072401086991e82006c66a805f000235d401d8f9b00923e7c367850f086a09fc036882d101a1f2c0208ec5003e2334b488d51078616ea020c6290b4a10d40208247072e0e44b4586712396)) (q (ReplayFast.packedGroup 6 0x6c6276875f020e064a0cccc5317e901460218051033202bc5b9419989de57dc097c895112e4484882920321022e72028c05116d60d0c59440518086014427795f7112a448472a4051868613bcafb88952242480c5c2404380be04bc02884670085065e6d996108087010c09741938a5a3a5a0c8c4fb1d7105b6a148df0825f433c09741698e162fda097c12f170105861c48387194d010e867804282b311145e74153ac22225444b9011220a4b448408b72825f1ce402881708127024c91641298ebe4b441b18eab1002084c6dd41138a5a001c04b40a38a5a420423f938c80e303e405140518686010c03880511669043608390ec80a30d0c028810d2eb62a02086c051068604340958928821b01441a1803b021a0d0c3af85352446025c6bf851b0a7a4ceca94410d94fa03e41b8933b02f20444864811702ea043428d96cf0eba2d0c6bf850715b20c6c56d830081ff0d0c599405186862ccc1a180ff02260d0c0284113a262257a086c11506de05e4864875d02f20dca038c983130204340898043025604a43af91b100e224d2095c371267605e4088817522ba0e5429392d705121ebc3458aea8253044c01d8a8e821b010c09480f9021904a60898043007604a47e58111151d044e29a8043017244c44569223112e1b943fa80f909fa454c0ab8d4711f649841658519230d043645688971c32441429a92232cb61b9489689c8820f14f46bf40ff91f60a7c580961d24c2172409740edab8e596206cc371072903363208097acbe2c3a03bc0071ce901561b18f7e809f4b445ba404981560d0c31b8235046e50dc16a8f3d2d920494a678ccc80870d0c0278043166a243c299804900a2150c88c8895112e1fd4882896b24461d7c9bf877b084210644448c2d18e60e2463285ad0e7a167c63b40518076259a024c03b12ce446444b9105277625a2021c043009e2c8c49140439302013c299803b09ea010c59189dd2c0e4ddc3fb87f513aa459c44b868b24a2587424089a7138204ac238868501d20e1c9f3871100ed010e01d84f5009e010c4ee89e31fea5032021c343009e104c33780ad017600ec3228d03071a060c02a8d4b00860122027c34300a2243c1a18051166a14d4027803b12ce258c4b5911924461d7c44b86e50fea44148a8853d26fe48b43bd8961015603a431b84b9091e0e641d5896507aa16b409283891c9501de27c83a680a3013c01d80511232248c48e892100e31d7c29a8b0f2446225444b86e50a7a212c3fa910526fe48b43bd80e9045e12e419f83ab06aa16b2028c04f068601c403b80b913022324028835506de0dc48f38e4b063a24ba028c4ef0a5e014404b89d5138216b423d8557112e1fd40aa80e9014714f4b014097961e488c44b86e50fea14f491680e909720eac2d6407787120d0c2a785ad0cae14f438883ab096212e426b82d302b21ec435d85ae80e300ec60089cb139a271c587875f112a225c42587f5220a4dfc3bd822f046a0cfc1aa80971cc20e3477e40518d16539499f404f8686013c0288b3512d20d0c48783430076259c4b588ad2446225c44c87f510e6459c464853d245a23f44b0405180a2013c038891f00760d0c4f089e313b222b427a853524461d7c44b88990fea441443988c90a7a055c916877b137a02ac31b80072cd640741cc844b1c9611cc09283da80e3013c01d807100ee248a038c0a30a6a01c405cc03b12f9028e01d89dd13ce14bc2779119112e22643fa887322ce0554464853d1382121c2ec95e311fa04941ec88e680e3033488c4051809e0d0c01d838d0306028c4b48343121e23241a18b350076259c4b58961090e0d0c88c889922ce21cc44988970fea13bc29e88c92446379491686e511fa014407484b9167e0eac347807081470e2402780a301b202e44918637007627744f391190a5e225c44d87f51196055407488c90a7a55844e09411090e59b206cc0a313c502e6491803b03060e344ee89e7223214bc44b88990fea055c0aa80ab01d2010c464853d134e270418e918e8147028c05c891f0c6e14d401d89d922321d7cb2f40b9807601dc01d80b90a6a00ec4be8b0f019b5d7444b40a3809e028c48f804f014600ec0c18389071a0334055961513b1035e6a68f3d046a3e22066c04316e62e6c1a1831d012e318a051c03b014601de48e80771241028e02a864100760e343cc8f5104e2028c05cc9db015f53a488c40a39f120e247d2803b0306056c1a1837d05560c741b588c910aa11644068cdb024a377416b82d31f72165c76a40558c820e241c683431ea2358411380971e49013e1a189cd009e015203bd60f210101564e6866f12c634fc4e4404f93920d0c0278b2c80a30c745f086d4809f00ec0c1838d068619bc05d80430c82272c48c957d133d010e1a1961d180e4b0201dc17100a200ec05c8077007501068878bd2807701440b8803b0a96010429d8767068e04643e0819115ee50b4beb404182e2545c02881712586010401d854b195e4fec27b85370712010c06087ad0f5e1384396956520f2013c22d96e10a51013e83c84a32f4614a406e919b1b8612bc1fe8712808701440b893fb07120b240218caf071a1244020853700760f8c2a584f700aa0084051804f068602ec06c8b7301ae0104657817127f60e3429b803b07c600841a1866f05920e246a1895b0c22) (q (ReplayFast.packedGroup 6 0x31ba0ccc2231bd506461558d1282d343a457a415599c228320a5c72923d504be1558a0281db14dcab24095803e0384aaa80e92a6d01b64bf806d1222052c4c280ed0e720254097414b930a03b43828980812b17e408e8e070a5e1c5c903801f12860a0c0cd82ef1f9a4f0c2bc8094825f17e408e89810a5e1c5c9039119112e1fd44a182ef0a5e007c4ad960702aa25e438780e90f2a54fc90a4113803e3852063c01f01d21c2c172406d92fe260c063891100da14bc2fc898512b626047e78717240e250a036c06d0bf21c2c8ea855102261fb2036c70b2232225c88284ef00da314c07093bb070a2e42036d119112e441427780e1277601b2089c70b09de1cac00f80e101d205a40c881f705c9033600f8a32818f25fc48880af130502e600f96b081470294a37401f80be007c1a2897480ff1d9c063405b919e480a00fc983003e02e2024c1110536492a021c05f1795007e0b8805b04460d3c0248043014601fc0bc801f128203344f491311351033603f8389019a044c0cc8049022601fc09b813d071a088c0a5812682270d6402440cd8086028c024807f04462564089813d13420332089c07f07120e340978048819b012403f838d044603e4093801d017613f44648511010648a200fc07f071a0124111801f0a1203342f68113076e14242f68179071a00ec044812983823472089c2d505a61d348ea94cf25b101fe051852d008606d403f8128819f0864050407f81460124111875f003e010c08887ef19160e1c0ba807f02262e8203fc89d21e6033c02980f500fd04a64a08129135106d690e8048836350dc662821f1619033ea43874d05ae4bca051c0cf0145066616381f505fd052e05580bb22a61b94432412f99ee0b4c1638c84824f088c08390a3198a0ce4a1b410d85120e52083cc4b189e3caa067c1d1009101ae067805d00d501260248043130901261118049069d03fe69582371d290126024891101db314c4b9406d870a2dba024c06d071a14b44889119112e44148f988e300922602036c06d014747f4495406d86da088c73389110a5a4464003936880d7503c183401f8172007c4c14063822e05d41548dfc803f01b417180ed00da018c00f8343014601cc3ac852d23fe049c569809721da041c03540a3819a028a076c06d05c601b4031852d23fe24ec03683431662007c1b6811d00c601b41a191f30a5a247c27795f7112e441447180ed071a2784024c4ef2c2a012407040ed82ea549c00340cd871231fc1658ec8814744a416b8c7e80db007c8f9805f00c6007c036817106861d6429691ff00e624f4276809721da041c647864114f501ce0bc921c80db018c039834300da1d642968a2b012e1904509406d80c6007c29684ef2bee225c88288e30c7218f4840889522421fd4aaa875905ce0aac07f86e7252a19dc036407394460d3c031852d09de57dc44b910511c6225489087590076062c5c08717252a481c34f8e31047a09541278e211a0e28d46fb406d909613bc0709253068203ac03940638086279402f806323e6007a031c75f0a5a010c031806d13d213b464780cd03622d42036c063068606d45fc40638ebe14b4031834300da28740668a6280db13bc64795552bee225c44c910510e6459c8408b5b16a20384464853d11fa2d32031cbf9149e13b488c9223191e038444c8be910e6459c464853d11fa2f9a00fc05f003d01460c58e30803f007c028806d01462dcc233852d2406240488288e3109a1fd41b2834318a6018c50c822f26fd028e2338343014603b40578a2081db0d0c50b84ef0e16038464783851681028e9018901220a4204629890e80db010c051806d15ae2dccb0b846714bd01b61a184670ebe01b45008a1d01da291a051c3430086028c5ac810d0472297a086c75f09de46c4aaa80e11dfe3012051c0a302f209ca070d3532bed028e1a18043124a01b629684ef015e44646479555112e2d4437287f5070a0552028c043003e01445b9819908ce292a028c06d014601442338a3c80a314b42779119191e225c0288bc881470aac2969203120244144718365109a018c30c87f505c20384629875f0a86052c8fc815702aa12ec23f808f00465c3c44387e5080d01b60368467149d01b65fa852d09de4464647889717d201463fa8efa803f0144021852d003e0d0c036810d014623145b94127a40229fa051c4ed06861d7c2968c8f2756049c051908111de23e4890914b25124a542aa8ab1156619d42458aae824f480453c410d821a049c9018901120e441440290811f822b4a093d201157104369008a8080db0d0c4f484ed021a01b48988ad680db0d0c276806d021b2d1c0a98abc80db1d7c29680cd22622a0a00fc04300a2007c086806d120e201493f8bcd1f822b0a086cbf917a244c4562405192e60144021852d024e0d0c097810d0386297c0e8c11102f23f2a086c10d2406240448191051126420456c896b09da47d2086c75f13d213b4647810d210223d4b6e8958825f14b409789e5038723144f0412f868614b409792031202441486c90812776243c0838962825f1d7c4f484ed191e0434296812f0aaa2494b4d89c2821b28740868b50824f14b402181c3024e23145fa41c380a2010c0e192031202241c882914b27760744296855709da26ca0e8d665119226b20e1cbf9149e06d62768c8f17d2) (ReplayFast.packedGroup 6 0x498408285111e66332c97793e30d7a0cf2082cfe50a7a369c27d816327da592a044c083011204140c9c9e709fa3c2c0cb84eb137d01060208bb4820b020c0448105032607445309423178907467858b890a5e13ac2aa80e12aaa225444b884b0fea441474082b716c9064e52e9423178104160418089173e3c2c3af8b8903261d7c209852f171213acb0880e1112a225c074884b0fea4414109937f1c8a1dea044d0cf100e0304930872709f6041466590ef20ba3ccc372808913064d9caaa8f0b09d62672044c6e50a223f94031893f06aa018c2978553262e497455b88f9229615540e8976d011206acbbe83870251074654e9741155d0416867880706aa0304930810523ce28b48f38f0b064203a4b3c86e526ce28fa082d0cf100e0d54060926100c614bc03981050ebe3c2c0ea89f513e227cc2aa88532311065eaaa855901c1064e37284eb0325020e0cb89e9032e48040414197832e27ac78589c309d607420eac4ef03a3038477f9554832f4804031892a8323004c7c9418da3da5ea43c7405780ae0e2cb444057822a1cac764830700ae05be84c8c7e80af045402b92d882bf4e7c96e8a8682970dbc58141418306093a09dc01f1ed20d541c94133a3ce28c208dd5a9066a04fa086d3c1125d041603189ff28462aa2080c063152903d61aa836f23ce065c52240cb857635da041c063152501ee031892d2846242a03ac105147501ce031832a80db12043cd406b80fa006a031c03502e1016e2ed87d0806b01b40bc8111006a0dc4bac4049a86638f201ac06d02f2012472580cb006a14bc03184ed00d6016c18889a880b714bc02d406b918a3da41aa8c13072a0c9caa7406380da00d402480cb00e6018c0bc806b178e2f8c14a8e591c7a06441a3901480d701b401a8049019601cc031806b1329018e0bc81110aa2142444e8e2d0dbe07540a5818d0fde314412980632a8239641c38b3880e701b4024817919160a1c0f78e5880d74f045ba40498bf201b403581790222045c8648101009204ec3ae406b826601b401a80cb01ea01d40af806b02f204442a8807300f60e1ca6080830282043419a863f0f1d0436036817915f1020e308810d01063e14777816f039a3bdc19a8ed080f704cc03681790222045c0ba90c900a6046c03d8016823704cc0368179022205d4065803501ea01d408d808380a61844041803315f1050691c941707cd04ce039855300d60a341a38000821b54f4bc24075928a251c9e0895880e701b40bc8c8a80d70404036803501ea032c0bc81112352451c08685eb00d607bc1cb8f7b1eca08140ff81f92ebe04ca035c10100da043403a811102f217ac065803501ea46a42a8813b228e03a4141839506aa4fa40358203026601cc0a093c1276627a20a0c9a513522dcc37687748267261c4c989951316176470d406b84124c6c4098997130e01ac4cc410d820201b40bc803501ea032c0869073022215440bc91a9027607bc0a080310276097412d9045035615dc2bd873702663fb4a6283e51ab211244e7899f278226320a0c179028234741c3804882831544acb410d928a251c4aa93b312ad0406036817902221f3a07ac23900d9032e0e8806c80e70d744f5406b8ebe040202ec729248500d6036817906da00d4039884302f20db4086403580da05e4088836d02ea145408b912f006a500c02e91ab02824b5201ac55300da04440bc80b900d605e4088836d219205d4897801f04e203d401a406b82f244bc088836d219205d408b80cb00d500d6292814325e604fc26a8507060e552402994b503f201ac041828d28ae00d43ff40b986da05d408b80b9072a0e4c64f940303de0a0c82742d389ae1cb4850405b9332016c4c342cb99da33a45a44253a5d6180c144956b0b5606b40c6800b038e540a036c91100da508c4b8424f803e39620a8d02d02a1044e385823f0e9a533c163406d803e154c0368fc2812b19649e1406d80da0254089824f003e260c387878f0d860946bbb8f7a849f17e4036809504a22604129898282b31b94057409580da02542fc828904a10256488806d012a01b400f85530e161d3430082ca812b446444b91050fea225442584ef0a5e1d7c070961524ba1dec07486e504260a4c1a0822f1302256c14384ed003e14bc91180e1012a1b9407480af8526084a036c06d12fd02569bf875f0ef60f5c1a0406d815e01b404a83711f9d0256036891102b20dc44ae852f012a26041278f1d1285093e88c889909de251c4d38ec3191e2674785899e812b0dc44ae8e9f130613bc00f8553012a093c0004159a232226c4658371003e1c9cb97870b0e9e1eb41c886750c561d348ea85050a32148c293826d0ba2236c2df905b02ee1ac4349859f08c20562057c91100da0dc44ae8983015e256a165c0870001025e296809680df13f403740d581360352164c1c90fc1069601c81a482ab08d40aa42c7803e50ea154c01f06a50a7e00f952a853714dc3e2427f803e0e0a13ec01f082d09de3bb902c84e7007cad04271803e37fa12cc01f06c1094e00f8ca084a3007c1c8424f83ea1e7a123d1cb104d08fe39286f88477007c4e9421f803e4232109c01f05bd082e00f82e483fb007c16e41fb803e0b6a0f7c01f06a107ae00f834a83c3007c1a641dd888216ea0eac76906ed070e00f9768838300ec8a141b5803e))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc205cc1cd1965016e86788068097012c484810501b5015e9af89808097002405c804b00ae0dbc0868e250296002408989db13ba0cc402d801f1c7d044e004836f144e043601d839282030c6c5154069810e01a43088cd081b328bc7ee89ee80af4fec02b890901b20024080812c81b3015c48480d90219015e0898056825b09f41c7411b86ca2e62089c009009638a45134103801225f205cc27d1cb1015e00489a28097012c02b8909020a02e4137814b225203a40048b1f14da23ac59040b980ae012c05c801f11be43ccb6980e900122bf458f8b2115e614d468241018bf2043205cc10100af012c05c814b00120164310805722523f84018872b022a142475c8ec70d7e0f9c1668c8c81733964004827d1cb2007c025850923d22c0c665811b070e334a025d3fb0206045405c8103009600241b781332355012e025800919b209f4726404b8096040a02dc05b064e2642025c733009613f4bc6404b8a0e012a081c113007604040898103025a04ec549412d822604b409dc5f92d2504ce07c8240825b040c97f892e8227002408181130bf22a3a089c11302223d1c091c175022213a2089c009151d04360048e5682074fec081410580760e5a081c10300122e52081c103001209b40ad80e12e01040e00495072db62dc2080c909072d02562bc819f012901ee03d89da81eb29644fc8a4127aa295a078cbdb06762b32075c00900b103865b88363151d036e0048ae481870c0447888ef0ba6175c25e84c3097620fc425829705e20d0430f88aa80bb13ec29f870328a6450467287910f1e466c01f8fcd0a3e199c99180db00b902be0318058812f36ac3b3854f068e14fc27e8877117612b418b408d8346003401d84f70a6e199402740898d82042202dc99113b2016c4ed407b93ba264449c93d5134501d601f815080e72f3c4be406d886a3552027c3a905f9012e08a854f0e663ae45804047af261212020c62304cd00264c18009008e018c02093b515090106023806300822a4a023c0470246002402080630096013c58793b52262290c6d9404f809626548878b74809713f48fe804b161e4ed444b921324c22662025d1fd102e27a2023c04700120104031804b009e443c236404f9472585c5d54047a3fa00240208817008e4ed403a404788c6298a004c0410012154c00f80470002260491186e51bf2510c128404d8aa63822020c983009e002486780c125c219d4403926100f601347998ccb0dca1744020925d11ee232c1aa84c100c62adc6498934809b01ec3af90cf01824b8433a880706aa49843938063009a4be4039808913e627c48c4827510a2452c036408980c614bca11911927b62a84262889480e7018c18989f6809b01cc031804d01e20c4a03dd0cf100e0d5427d935924ba55540df88ee80e3426480d81910289013e0389201009e2e8a038c101009f013c900800900e201ec2338999221e26a203dd20100c6154c0a0807b2846585c5d6407b948e443c51d4071a4021d7c27d852f0a8601c49b8917d0dca4974432955511f212ec275914b0a262ffc20a855a80e348044e780f113c9013e0048063009e01c403d892d1282020e031810c80f713ec031937122fa1b94aaa84eb126501b64fb806d13e901c60318553003e1c2c8f992eb00023dec3a68a7302263044aa982871dd2074c553404f80c6013c038807b01062dcc9e08ad68107018c54b80632782057c87e8ab080f7018c548804f00e2508c026872b09f6018c03d84eb191e2a3203dc063128204540318a8b246624d422b893680e3018c496404f80c647cc49a894112760b84497404d80c627dc07889fa80974ed48988a430265008e8f98022808f154c03181408083058c79940238c4213ec7f2870b22a21d3411f91d50b864b4c163400980821ce400484fd09da14bc01192012c22065c44a889720221fd4968853d13d6269c1b7804723c60a62023cb0109fa53d42e680712201008e0318a95001213f402084ed032d00264c18083223222648b38897220a1fd444a884b2022452ca11804f0d32010427684130ebe488cb0a80e1012e1bac373802301d601ec90091310206057471b808d06820a7441b8839106a1f5c00488572d4e030c023804d009619fc31d812d0aea1cec39e85bc80f7010427680e101d2488c372841301120a4c109807a810728b402084ed08261d7c041961122624ed491180e1012e225c37387f5020a4dfa041c04100c613b420993b52446038405789f0809f260c027804109da584444a901125a2225c88287f51096020c209875f26fe065c9da922301c2025c01180f50dce04140ae80eb1c6e0d04149829d106e1f5cb53957b02a50416011875f112e44143fa8895109638dc3908340809f018c49f804109da14f4031810500e622b49da8f0b009e488a082c04109da104c91180e1015f1b9407480af011314bc45688970fea055c882889510961d7c72080968107010427680832402584444c8ba322ce21cc2a984ed0a7a018c3af93b521da3c2c070814114762f0c47e8bb681070104031852f0aa625040c1813b00f5013e070889913e22a74439916711f90106020855300c6020c0448105032501062a980630106022408281d1173e018c78581d50182498402084eb2c222254808804e83ab154c0a041d18aa6018c04180891526041686780c11b4e) (ReplayFast.packedGroup 6 0x1b60018021235a261445688952a0a24aa030c063134501068bf82c680070104001804b02fa24aa02ace830721000e0258003020a060a027c90b006a2472020c97302b6000c01083470082013c1bd939b07223dfc1418a2b06322ba2027c0210ece28ac10f833b16c901060ad800300820dec027831d00a9013e9368a2e8083000c02580210ece4cc40e086e5108a23a410f8a1e8007000c020804b02f2013a001c04b02f2010400180608083008475380410007012c01083470a9e25743b3838b0a7e472c27e8ce501a61e4c04b8651233e160c00190ef02050186297893d125e23144a0404f80423a9c547404b9b6e0082023c98512fa3a9c9af8910808325cc4be898125362612012c2f91d71008e7738cbd03ca3a12010c98300960a0c030803b004613dc29b80250336545c657802122f6038408486c110e9008665791f3033613dc2a5808d008e3fa437992cd00420104ada811f2525010610590c52b1a4b34040811f2b690096025828300c2008c06c853709ee00ec2a583912a2e00949ad8e05192208fc39597c913da1d4c0209079213212bc2c196e10c4a013c023819d03ee1e5a027c72b0a962e2c20582fb089a00dc3cb4041804a018427b80230e561d4c4f6804b2f9208fc6488e05195e0a0c01d839129ce179c2c180cd0076539c395853709ee152c5c583ad0ca6109c17d8267042e18c423e8796804b0184657951700960a0c01d83910046205c06c853709ee152c012917b2332025424a80890ae641e4abb95752dc24eda012c4f70a6e32bc01d854b004a067c0ce804f20f25a5447f80c70a963fa47868040809f067465784f701da4e1c2bf85810e5e1b6416781b9164a013c2a58fe91e1a0bec80540258076011c012806d29cd036601d817d1bfd031e7dd848504ce030e22e82208083326cada8040809f031c248959480830bec10740258a6e13dc02380c319360094108402380c2012c14180410336013c65780dd01f60384023802301b10386657853709ee066c01d828322f6466408486c12a99036607d804b0506541c0be8caf09ee066c01d854b008e3fa4379806d01b2542206ec53709ee066c01d8283053e539c161800f00da497cac994ec81b3066c141954d2b6a520cac6404f89ee00ec0bf80d88083018401d804b05060e5c1c8817d009e0dec025828300760e5c0bf8537192214040be854b01821c9ca9292e11b0e364c3a9945f008213fca734041995e00ec2f3804101b9022601d80ed29ce15ec816808928ed013e030804b050600ec1cb817d07220dec030804b0506030427b8537195e013c16980ed29ce1eac2bd857f0b02037424e917b0d7651da06eccaf09ee1a4c7868491019b40b4023404f8a6e13dc060803b00960a0c1cb817d02fe152c83c8bb902425b84294804f012a11a424e917b0ae655dc208404f995e152c02793192aee071c59282071c2e083c12283f0809f14dc27b803b0a964e1ca8493f301ba14a4319842d084e013a063c53709ee00ec2a580ed270e160436c955f092e013e43b8266808f14dc27b803b008e003402740c38076152c862915120f255dcaba96e1044242ac9e140938be659f2023c5370076152c084804705f901ee07980e680c3018403d804b0506024c07880cd01d5024e049800900c201ec025818302963364075819b018d024e004806100f6012c1378da319b203ac0cd80ef01d2024a03dc04b00c2002403d80c301e2066c06d80c7818e03ba061c04b00f6066c00480e1018603a407740f186e203e203dc07b0012018402580f101f20902078c00906e2090203dc00916e22a3c887897080c30184025819b1f9e0d5407780e900f503be9b6930505261b940fe407b83f601ec10540c381c2066c049c27303f601ee372829309810186075881701d6012c14180c1001201841d8807b0126060c1b893bf0f5e1cb489a4093872a0d541b88b610a6a03d4b4e80f101de024c55a407b825603840864061801201ec030891c80f70024025807b06e207241118113018501ee03d8f4702f20444091407b801201ea061c535159a2a8c5658ab50dda1d7c8d7829506221c6c061410d821a044e9898b60821b14d45668aa3156a1bb4ba041038b92171c09a820e820313ec70140f99f9e201a06cc0f902d1016e486895912aa4d7c493404b8096250a02bc01f0712201a025c04b00ae00ec00f838d0712016c00480eb102e03049f887ad0e6204a41218b61061e3dfc9e48f5e80c3276c4c888c313b9016e02580570712007c02d880701d5016e02b804b0076016c0bc80091239016e00f803b001209f440b807a80af016c025810302fa05fc2a980d90202015c1208d53127a1c2c9ad40578096040c2a980d900b601842a9817f02fa040402b898482032494485892311d6541407488ef04825d5c0ac925c81b3016c025810302fe0dbc7bd877f12220cc44c040698e1643343a687291ac9016e025810302fa05fc08082870716016c06c977f16f24e7c7ca405b82020e2c02d817f00d204346a98b74821b05fcbbf8068820305f40bf810d0a0204041c891e906aa1b94488977f134e24bc92e9365243504360bf891102263dea080c10d130501a65108a2d020228ac51485db00d23e147f49581248a2892089c33106322692086c97312563f744c240d9945a03645104105806a25f206dcb9906ca)) (q (ReplayFast.packedGroup 6 0x42f4035818726f1018634983b500c101ae3b3853f00761e4c67280d3266a45c2034c017008e46b4171406189fa034c2c18ce50dfa07ac7299324808f1d9c8d6923500fe193434181eb0cba46ca00bc017008e002427e81152bbe153c0404047802e13f408a94af2bbd005e00b91cb00de13f408a857f2b3a01c48ce401780d201bc02384fd022a0eec39a806100ea3f9c18485510a3a14840de80d100f60a2c00b806b04aa08f4054406b80de011c03481150e6a01d414582910cba13f41dd806b1fcd01d60348735022a13f418294a1218101a603780470e6a15fc030811509fa472c044838b00ea4c1c034930c8113002475391cb0a7e01bc04484fd022a1cd4030830721821714aa38c0f15c901d61c5959d261901be02387350afe04548e581bb05de0c14037838b2b3a46aa037c115014e472c0dd806f00ea0f02053d1cb03763a7c057406f808e1cd408a81bb060a15fc8e5900500de07fcace92de80df15dc27e81150776029c023828501621cd480285c70a96170c0dd830505de15fc2be91cb0a7e0834037959d054e032400a837904421d9c0e7406f894601bc33940b189fa199c2518edc814f07ac023828f0bde1cd408a81bb060a472c92781c909fa018429f80a7096658cc98580b10a3e447a058c4fd09ce171c29f84fd09660a3c12386c9086e34ec02f902e814f011c14781bb048e17bc1068097826e396203ac7350afe3de2023c0470e6a045427e91cb0a7e01d486085c9037617140448c57012e1d446338c7d187e31e415d960c812f1e1c3658fc680eb011c08a87350afe472c18383052b3a46ac1c494a1008e1cd408a83070afe472c182959d23560e2427e803b09ce171c8b880af0781011e39a857f0afa018408a84fd2396011c1238075060a025caef85c309ce5b5c1df8e5f09fa14fc9d28e8d03ba0bdc259878101e6460204bc11509fa01d41dd854b1862025c56c96d70bde17d462484a718e9025e60d8c69215e30ba03acc6f2181011e03a853f008e147c3c9404780ea13f408a87350b86139c2e386cb00ea15f49e184fd022a577c39a84e7077e43041dd857f239614fc04482ef060a025c023959d022a13f439a84e7077e577c00180610a7e12ccb19842f01660394294876706f232bc031814c808f128c05880b3086e011c259409789fa04548608735060a01d42bf857d2396099c926822080eb13f408a83bb0e6a01848e5853f0cba199c04b808904be06ec03a8305014e577c2e196332ce6128c0a440a7800615442a590990781025e3338061022a13f429f8097049a032c17b80a7244d032e04b86670cba018408a84fd0a7e1e040658fbf2bbe3eecb1940cb849a088c2d88c3f18b63134a558c7b0c3a032c2e28c45039641c461140cb98f6136c2e78c7903c62b8a04bc66704c2025c03ac667022a13f429f919d05ee01d4053d5df0a3e1e4204bc0610a7e1e0463784fd022a0eec05387352bbe139c2949633077e02948da40618a7e0454030406b8a3e507202dc27f00b601ac0038ca71be6396c14480e080d7016c0018c29036e0a2466b405b80060e1c1608160809b000c472403581963602004c009242200d404b804d06aa14bc9008cde809b0024026805b0aa600d403581830726000c00f827f1c9603ac1aa839501b251546fb90790576086473c878700ed03ae001970101d631c406392e31c4103ae001945501ce41e410c406b8012013402d80032396091c27e806b02324c1c07580f1072901ae27e8009006a025c03580ed21d103c60fc805c81db000c12391cb19ca567489f8cb080d7002400182470a7e016c035838b059501ae0048003048e472c08a8553009a00d404b921105de32c40358ce5239614fc3d1801b0e1a4fac037864f0f25025e00491ad1309016e01a8003001246b453a9201166d013601a809700b6013204bc4fd0012472c001853f02f6045402d91ad0aa603b41aa809714ee0b2c077c26d07165c0204bc53f0006154c097838b0596025c56c40ed80b60e4413684fd0012472c001853f02f604548d68553035e025ca4f40dda0423a2404ad6311949016e0048119003e46b400192110a7e282406e805b1c96025456c40eb86aa0e1c0938c2901cf37dcb8082251c4103860c7949e80b7046413f8df7031e016a06ec009023246ac27e80e9260e03741aa83870642000c53a8003003e14fc504827f024e02ec00e8c29298a59548a8932f0f061e1c62a8c4d05890376004811909fa4c1c8d580f3022a007c10a805c81b323640f9844e819b0aec73c406189fa0182063c27b017502360db808d194d02761178efc812f00046378a672ef9025650d8a151675023604e92a0804f3e740138ec480db37dc73a82371a0d01a6bc5830480c303dc83d405d822a32fc17f404f91823e02025c53d05ed011e00780df0f2d0086b63917f0545000e01080032422012c023817d00423a9c0018347009e0dec1c8828300d2017202acc811309013e38181c0808f0084001921100aa012c023817902b6013c03080212df20a0c1c5803502364dac4a840558042011cb7c834700a9011e02581830042000c1a387030319000e4c08021000601b4025817d235a154c023892a80db25f401a806c811313f4822938527c60bda036c06d172a008400191ad17424804549406d800601b4010804b030646b4040d1cb00b1) (q (ReplayFast.packedGroup 6 0x88c8a64193844630a20c7c2232e2d0636111903282f7088c11d417984465f320bac223107505ce1118e7282d3088c1544163844609620b0c22316ad057e111925682bb088c99b415b84465a7a0acc2232ab5055e11195a282ab088c85141538446533a0a8c22329c10536111932e8297088c984414984464e8a0a0c223203904ee1119018826b088c81c413384ba256a097c223035904b612b895a8257096c4ad412584aa256a091c24312b5045e11e895a821f088c14540f584460a32075c22304310376142895a81b7088c33740d184d6256a067c26512b502e6130895a8143088c3354095844607ba046c22303d501b6333895a80d7000cbcc405b815a2532026c00300d616ac63080350002000c01a806b0b5653746a88035000601ac9d185ab18c2016c0368ea712b633547bd8f171ba208bc092828d009a3e72036c00300d616ac0d4800d006a023429d806c811b00d4001806b0b563184000406da066339a02dc035000601ac2d581a9001a53744ad805b206633fa02dc035000601ac2d594dd00b501ae001806b0b4e06a4810803d194901ae01a878e80b7538403a404d8cb64d0a01ac01f0232005401a804d002a028408c801f0006256c036805b184a379c03581b71baa582a035c119184a000c4ad817301760354035823b1aee5c7c3c387832b1e329a036c00312b6360c1508ef32c15016e00a81190006256c0b9806d1c460ad41598e2f1afa1e1c02d406d8006256c0b980150142046411896eb0232000c4ad805b0f0a1e2c035960b182a3f6a035c11900b61e14001895b017603548578c270861016e001808d12b5013600f8817001209f201ac00312b6506459781a70955005600a8095009a000c4ad817300da204a00ac0950232000c4ad8173003e005436d805b228e00d202dc0150db616042bf8095009a0e1c08c8003007600240358cc70436016cb8d95cd13b501ae00a86db0b02025402681190006256c0b9801f006a41e410e80f4802b025402681190006256c0b9801f054e567400a80350f0e033a02dc003021d013600f8003165e04644ad81731de6013401b8035203601aa026c003051a000c00f8b2f0f82028408c895b009a016c026801f00063bcc00e8cc3070e04644ad82a10845028608c80a10006007c068838702462cbc4ad80b902e5034600180a1017608ec08c80eb003e2cbcb7c895b007603442fc812311a2036c5aa40d18232007c1b688428173045c03540a18232000c05c83871cce02e408c801f070e045c001895b012a05cc06880b90232000c4ad80a1012b000c00f902120a2025205cc003003e037408c80b90006256c12581b68173046405c412780c6254206dc06301b5048e779803725424c2407e812181365e2208bc11710860a8207fd2ed2cd208b407f406d8f0e01b2073c35501cd02e600180b8823f000c671895a807f03f401f903082370c341938bcc82270aac02c410f8142256a039c0731bb100d601a810f05722cf2087ce49057e37a201ac0351b15043604481e082133ef44094105940e1ea458540fb81f6319a081c1871c96061c02440fb987e0aec63e40f99d9e0aec7d840cd9c9603346fb402d8b3200b40f383c927ae5c1a07ac38d000602c44ad40b9ac16256a011c0232712076405c40f3ac2619ac3118ad4800b0e1c001800512b5032e25a8ec480f7000c638400780f6000c00f8c7101da000c4ad8007019503c607880f3055e05546d040f398be347a078cc59045208bc1578d2c81cb318c07882af01c9036606c80f31eb60adc7c340f381b20af41578f6a81e33cb46a082271e09032e07680cb1ce903b608c808881cb31646d440d99bb636fc1588dc681a7343479682311a8101ee03d80bd8006256c0b981ee80f7034c03d80cb003e000c0f780bd054e406c4fe40d3819601b203dc0cb0006256c06980bb00f6211a05dc0030175034e06c8003203a039407680f301e2034c10c80a503de1e2429440f189be137418180f081e70924b7640f18196000c4ad9497183903b6001901d0076549ca1495431c3a032476740eb800630a2072c0d30006032c4ad838703de1e243c180e501d603b4614800312b6038668680e11b3d03b6001895b070e40741248c0b1b7903ae001901d186636f2072c0e5049203ac0768237065e34ba076cf2d055a3ce2075c231186903966238a1081c30abc73d40d980065a7a069c003019607bc29f969f0f19032e001866f12b605cc3c393b9003e032c153959d001e556c6ef40cb8006256c33781730f0e1e2c065881281a31e1c40940cb89065452064c1c508f2032423f89c6819311e44e240b38cba256a058ce211bee08ac68340a99bee38f415a8e78814f098c746895a8113000c0f740819e7a3c4c1148f8880ff000c851400587160012036c00312b601fc1c6806c80ff000c0d8895a80f70e340504075968a099c4ad407188763d72037c2691a76256a035d6eb1bed01a665a85c080cf076c3844061975e0c9c5834047802e011c3b391ad0a7e13f4a7a87330a9e42f48b880611ff21a34033810f0a19019e3b3853f0e6645c427e94f5002e46b402380610c461e34372868d0f5a0d5485e806700d601a403791cb00e2017c5be853f09fa0c8407484b32a220f74b46813e80e3017c5608a9b157e2b0c535852f08fe13b4ae7406f8e6613f400b91ad0ece) (ReplayFast.packedGroup 6 0x29a01ec26d046a089c7ce8f25017a002c7dc80bf007a55c403740bf846a3e7400f826d00163ee405e82271e4a04bc2bd96ad1eda0ac47c440bb817a00f4ab881d08173038411882331a960ab406940a79a9a0ac46a140958a960622049c0a52011005e38686fd002e160a043c05f160d020e284809280e301c418f832306162bfa038c11b16160c4457d406f9eda0adc6ee4069810626d2008c0030076004426b806900ae01c47ae843502aa069c0c6406980d2004426b87330e62138427292c3000600fc01d854f00de5f4c00e80d51af2235429c8fe91eba071c0de8fd30856220436e83910b56083407a406f8006004403481730e6600ec03a806f026a4fec1c58d511a423d8a034c06900221ccc396808680d3004426b80950a721594001803b0a9e063c034838b0f4a01d47df80a680d3025400888d50e6200fc01d83910c1601a204ac0032fa600ec04a817300e90256001809500b603d204ac03b00065f4c01f820104a25f6c6a8408780760b1c0b48970802300ec0088579025200fc04380950b5616840344095800600ecb9d40878022168cafd80568023016c043919506aa03bc043853b007e00ec45d80571fd238448b8800302aa46b475387672586153c0088095033e33fa04ac199038900460018011017e49a4107804d035a02e2043c003010e25fc4c1803b2cad021e05081cd0ede1eaa034c251130100fe01d85010e4e0d6c01f808700061c0407a816d00d23dc43bf80f3071601bc6e497d2810f140401f835b0522021c05d92e11ee208fc993408786b6140401f829101764734a92872701a2021c29b8094810f0a440438375030248a48fd81152d0233ba068c5010ad24ccc6ce40bb8e4e1db43b792db0ea50256280835b0e4e153c8e692e102ce0594b374087840a1d4a01fc17106b61c9c28080030e0200fc9ff80f2807f000c280816d25865494393803b0a9e047c03a80a70b560524be980d5013e1d4c2f98539007d020e04a8087017a020c9008086812b05c400480878f3209f2034c2010ea5015e00181a5010e015c1c680bb01a2036c0d780690b4e48540db40698006025403497da81a302ec06880568177069402b838d00fe02ec05640d18d8a32ba056c003000218fc76c4057810e069400180d1007602f408c8ed70806002405680631a8e24d47ee93b31dca015cbed4087834a03b40688087039606941c6863f0d8a32bc00041cb8006001c03f81a50176072c1c58cfe8397021c0e5800301b606bc90a800703ae06de0db81a683af000c06d895d0176355c4be806300a9021e03f81a50176000c04380bb00fe041c00141cb8b4e01fc05d8003020e000c2d3807f034a02ec043c38d010d069603f800301763984683419981aa10c20bfc5a327ea4c3c21881ca812b000cbe98095000600ec5a441738a9614dc0c74027804e064cb9d4095800600ec04a817f02e618a4be98ed3010d05fe00180952fa6016c01d818d2b4e05fa0c6ced9000505fe01d8250812b000c01d8094819700ec29d818c80b74fec02d80cb00762354068c0032fa6055467f40cb8076235400197d300ea032cb7e86ca8197235400197d30076034413b81a680b7016c3638cae80b70a2446a800302fe00ec24e829b00b5021e0658d2a80b7021cbe981e900b635420c7c14102b6429c075417982f233b2085c5a30882042a0c6c15b0f2505e695b939319fd05d62bc81d880d301a4a29416985561e8a0b1c1d70a9905260d28002827705a401841298f7e000a082c6db0b050406114874a81e3075c37f40e5839204a205cccff0171034668880d0814f01d40cf80a6812b5f4c013400d820a345a005c095001605e4006801f034602f40a4878702765aac072400b820218dc005801f034602f40a485ab027603c20a7c06317dd04060bc800d1c86002c00f81a3029202f40a782350201053e0a680bc8203350c1578cea81af34ac1148d608017007c0d180d70292007c0af814f02f200cc0058175020206320a7c787031e4dbc06d410182f61e1c0b18169029e540c08081c6831b007c3c3814902f216ac0af810b001a02f40c68198831f007c3c39577031d079e191831100c62f2a082c2ab05920412059c03b0165058620f816100be0a020b0c82d105622cc4519634826756a419a814480930124725412d8e06078207ed4bb185503e63708770816704dc0c54031800600c405981e080db30f405e40318062043201fd1590a5100c6099812d017a007c01d80030f0e1e140368ddf102603ecace91470afe1cbc8658031022a00fc2739031264a48cc1ee80c901f100fe6ef8139019900c605e87871026377c06f801f007e03f427c80312b7a33dc10887fa82171b6cb5740f981f23e0a05ec0bd003e042a00dc01b02c23d020eec5912109076e3568f9a83b315f420592ac83ab000c0f041d380c62df20e8cd4319d60adc6b141cf9b723cc415b8f5482df05bc8a341cd844641da0e5c22306fd03ce11180f2838b088c9d641c1874a256a001c00312b5053e111814e82db088c0b641bf84460b2a0dec22308b106ee11191de818f088c063401d84460072022c223008906e611194dc81ab088c06a41b784461d020d2c223034906c611192a0835f088c1fc41ad84465de20d4c2232881069e111929c8347088c706419f84464d5a0cec7ff12b5066e1118ef2832f)))) (q (q (ReplayFast.packedGroup 6 0x2f46ef80d3102500563c38088801f001c37480470f6d00160028003004602f40078c3d01660122007c015000a000c01d80250166062c02887891d76005400f800500a25b1c01280030076062c09e86db0166013c2a881112036003c0c895df0f121e0c6928031006a008c05580bd0b520fac0828dd9038218b420786c90191003e00f8015000a014480d800f2d8e1e24001803b004a062c059804f0aa239f400380ab0062008c06780dd00fa01749388175002d017601880bd00760674b41807280a300140ea404f800600ec0c34025802a008c0374015800a000c01180bd1bbe02cc06640058046001c05580ff017a001409d80251bbe08ac0598df6800b02ac0118007020e03fc00a81f9017a007c002838d01121e1c6ef8813228e037c02e8d98806b008c055800700e2041c1028015821e00540444025800e3a5405e8f2705763c4a011c0330156070c01e81d5006a070c0558033007a00c400f8025208a06ac2c280231cea18640018051011e1dcc811864a8047009405581c3006600f400180bd003e02cc011804e80a3017c01d81d3030e022a01ac007003e00cc01293e31e4e070c055803d000602f471080b31b5a0af402740258156070c019803d0062000c00f90b1000e02f40e481f5009e00947908f251dfa3b6c62686a90b0e51b46b880531c4202cc6d682bd055e3c9c78486db1cfa00d40288f1f0da2058419189b0806b000c059803b0316002c09e807d00c200d41674061827a14f42594051803e51d41f58433084e4af4294800b0f064fba012c1c30156013c0fa81c9006600f4018801f2162020c0128f4d1dc23d442da861900c2161c0318748807b007c0ac803c804b1a640fa81c301063b8400f90b11e9a16d40e4803b000600c47a8802500ca1a9c6b98f4b08c2129c03e80508107089c038c00302e101a6410881d0f7620a40d9830b04f1018e30c822f0826107c816947507863eb477680f11e95018600f90b1045e02f40e481f511823d247d48eeb0b0e384c410881d116620a4033832304f1013e003801f1e7a3c4c1138031019e3e248588f850d520184822804e80c33e242c386a90c3207240fa8ee70b6a03c408083c3082640b47a74059817a31746754047800e1ba462a8d94807b001c01e8f51013a34e201fc01f0f0e05fa01ac53f2e6d001e01a8007000601a201ac10d006a1d9c2a7863301461a5a01ac10d0ece570c00387ab0e6200d400581230062045c00180bb01ca1b2c012956b0a8900d6003810d000602f400f803b006a011c3b383df007e016497080d080b3001c01a801f008e0f7c01f8123017a1a5c83c8c3c808f00d400f80ae806b001c0868003003e00ec0c2804720f25b8429f803506f203f40614035821a14fc01a40478076001c00181850246010ea2a80bc807f001c091801f2d8e00fa01ac54f018500960128fb51f661a7c7a6400782aa010c0a0808d01d6064c0ad80a5000e0a2401a4007871a001c0bd9315089646dc1d1816a808702340aa8cad021900fe05e801f1026451c6ef40259f6e3d4434d86a91ea5008e01f8083007e017c00680710046045427e8133187a00942598789021900968d5803b0b5240dc02380af030d008e006803f09fa02f401184b71bbd008e006805f00e2045401f80bd007603a4021881301f6016458580cd026e0094011405980be4d440304043807e4114818810c807f017c7bd803f001a01c408a8971008601647d082bd1ba23d647cd8251161607c404b8cd480b313f40994043807e3dec4b88ec50572036c6e8403f92e200fc2a980630ef23dec02180591f4247b415882bd0e4a3d947de8dd080b3016476293e32b52003c1524059855a0ae41688f64808700fc2a980630ef214247bd8c7f022a04cc76282ad05723d940b78dd0807f31bc7bd805f00b200fc3938baf010e0c341928043149231fc08a850902663ae4bbe40db9d8a31bc7bd805f001a036c02c80710e6604540708fa105762bc45d7977d0a063ae2038c071174a2bc418d8bb081c33dec0068c6f022a1ccc84c8ec71eca140c15680611775036e006805f1cb204dc66a81e526a22c2a05cc5a3014318a405040b5807a3d02041c00b003e1d54086406f817a4264a2a400b801604b4037400b801600d203ccd610d52357a037c00b18fe142400f80bd23da1d348ea872500de3d64084406f817a007c0a290b1054632ea005c509017a020c005874d23aa05141018dde801704b4041800b071a5e3c1cf400b8006020c28480bd003e002c08687870f06046405c9133027e01bc26f8079035a02d2041c10d0e06043406d872501061d3430385ff242a36d499240db821a14243a784af28a5036638381b88097012c83c40d581aa036206bd267117903560e7822915b9034e00f82f72111031632d8056806b00d408640bb81a602ec06280030076061c05e90990091034e05e80bb018a4264001801f0076034602f80af00c6053c960804303ce512a062c10d017600c405e801f1872204a05fc0f7236902ee05e8ddf00db000c05e801f0076167405f806d1cfa5b1c80d80e30176062ca2a40bfa06e30f205dc7890076005c75d84fd028a510c0ba8551078102e60a18115018901a602f806881273efc04980ce814f017c01d81d280df02e4508403d84da331401e80d71aa2007c05e800b1ac602ec097857b2d5a) (ReplayFast.packedGroup 5 0x37dc71895c91cea50e42c988091022207445f95ad1fb2572c6b686a90d3e1aac2098e711cee4f1c735400d811a04aa005c013024a0034007803b030e002c00280bb19ee08440934013811a003e07680032fa60034002801f001e068c0af819f009604fa007c0032fa600340058005017a007c00981b1013e026c27e853d260e051c26f979b102600fc00b400d803e0034001819b210e004c00f800d0006066c84397d3071a046406380bd003e003c6ef8c3d0886042a009c003000e02f400f807727265152006c007003e00ec0c5800d008604ac9c98076801b00ec0c58005017a007c83c908903623eec092812b082657246fb80a91a6a12bc7314005817a007c00a8005001a004c059802321120122011c015002602cc00680bd019a003400a8013017a00ec01190990205008e00a8005002602cc01180990241008e00a801f001602f401d80231cfa0342011c015002602ccbc48053017d004e00980150045004e05e800d187a377c0128031000a0494003801f00563c4c75e8f3d1f12186480d810d00261e0c01481c903c648ec01a8f8480570094018800d017a00ac76a82b91bb900ae00a803303c200346cf8005004a049475280071d2a02f46ef8c3d1cfa00c401787730f121e0c6928093016e104c21c842f1bb23b34015859103ba22e445e881d204a56b41ce8d6f07860f2495a8ed1006b002c0364033801a02f46ef8005004a049400382b91b7236b40ef8619021a1e0c014c593017a003461e8ddf004a00c40028125005e1dcc3c48d25012602dc209842f0c9600a406b4025802a0232011c55129b60252006c005000e007c09581c327260204002812b003e4e4c0e181a3004642c400380bd057a00cc012800d04523c82012c01f000a4e4c0e1812b0346005405e8db9004a0532019c0bd000a04ac00f93930386068c01182bd056200546ee8f6d004b021406f97cf0ef9003605e80050256007c9c981c30346008c15e82b102ba15e42bb8015000e08a43548dad1e12021406f97cf236625fa002c015000a001c05e801f183e30846958d4d004a070c01990b11a7200f46af80311ac201e401a8d1b03ea4f8c6b1874d00b2003409b8d06806b161c30c81ed0b6a01a4b818101299a22fc44884050c8e019c2988090804b00146a680bd003e346415c82ad19d6350c06f8dc31a0d00560028007003e02f400180151a9a009468c82bb05720ab46b18ceb0a8e207a012c0150006070c019803c802b000c00380bd003e00540d181c3272605740af857b033e066cbe9804b054e0352011c0071e4e3ee41148f54802b005400bc0070006003c1c68076802b015c2218441002a)) (q (ReplayFast.packedGroup 4 0xa402b800319fe33b49b980390876052c0008f411aea3e6c7cc81f5003d00a60028003005600a4676402b800a000c8578b490053054c000401f800a0df400f4021800a008402b8541000606fc0268661018a055467f843b12fe0014001800100363e6410181da8043001413680570cc2000c00d800300ae003e0aa80051cb200140388ed9000a01c4004802b036a1504007819b053e01043c081a8801f01c4007802b0cb600247038029004206d40cc4029800a0db4519811d008a0bbc07a40218012381c0078071005601ac2208661036a15042938781041636d401b8021096213640a5818306da05da010c0050e6a04c409c90c119da0e2c183400f800a003c03883af19d9003e00280710cb65cea004c005001e0024038973b0cb60eba004c971000a01c476c802b0052150408980af001231bc0108195033100ae002973b00e100a6014895d001e01c41c580e6801f003c038402980e2003c0029647075e01c2012c0051db1008e0028f94803f058c774401780be016c4ba4015800a3e72009c0051f31003e0028cec801b0014b2b400b800a5cea003cd23000b001407680050076029c0c34005800e001405e801f021a05c4001807701621e1c0ab8e4b1cf20af46c64005800a001c01d800f001a002c046810d024a00c43b98e211946) (q (ReplayFast.packedGroup 3 0x1c4c140119a52069a004c001001205f4011800100220152003c00712fd00160028cfe801b001403a4009800a0e4a003c00d0005000600280090006000495b81930169000600480130036001400180070072052ca7c8015000235d47cd95af03fe161c00e80f501b21a647bd825100323ba200dc005002601ec001826d02a2068400d4013800a002401380028013000c0aa8005002631bc00082ab00ae000c0bc80ad037618fc221800901363efc31280c12af203e49ca40138042007c03f800500ae104c001800118de02b40dd863f088210ec221809b1d8a3e5c00986251ef600b47cd86c3032d007e0018155000a) (ReplayFast.packedGroup 2 0x5c400080070006002c0018193000900060018057001a000446a800f001202e4afd80a0801f015c003800f000500360008057087632ba004c007004a000a003c001000a000c00897d2800b0024bba8001000e000c0aa8004800f000c00680cb002e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33994 : (runProg 6 (evenMask 217) (s33994,get4 s33994 0) p33994).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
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
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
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
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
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
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1947 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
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
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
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
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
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
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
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
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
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
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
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
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h29 h30 h64 h72 h78 h87 h92 h93 h106 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z3993 u8 8) u23 23) u72 72) u87 87)
  have u81 := (R (R (R (R Z3994 u8 8) u23 23) u72 72) u87 87)
  have u33 := (R (R (R (R Z3995 u8 8) u23 23) u72 72) u87 87)
  have u97 := (R (R (R (R Z3996 u8 8) u23 23) u72 72) u87 87)
  have u14 := (R (R (R (R (R Z4754 u8 8) u23 23) u72 72) u78 78) u87 87)
  have u13 := (R u45 (R u29 (R u14 Z628 14) 29) 45)
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s33994 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1028,Z4936,Z1028,Z1028⟩,⟨Z1889,Z5830,Z1889,Z1889⟩,⟨Z2671,(R (R Z7311 u16 16) u30 30),Z2671,Z2671⟩⟩,⟨⟨(R Z189 u72 72),Z3686,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1227 u8 8),Z5219,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨Z2060,Z6716,Z2060,Z2060⟩,⟨(R Z2812 u23 23),Z7403,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u43 Z516 43),Z3882,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R Z1408 u92 92),Z5361,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2274 107),(R Z6927 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2983,(R Z7579 u30 30),Z2983,Z2983⟩⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R (R (R Z4823 u8 8) u23 23) u72 72) u87 87),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R Z5548 u23 23) u87 87),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2515 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3189,(R (R (R Z7753 u64 64) u92 92) u128 128),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R Z4967 u23 23) u87 87),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,⟨Z1962,(R (R Z6099 u64 64) u128 128),Z1962,Z1962⟩,⟨(R u49 Z2700 49),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3764,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1301 u81 81) u93 93),Z5240,(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R Z2097 u72 72),(R Z6777 u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2846,Z7430,Z2846,Z2846⟩⟩,⟨⟨Z559,(R (R Z4748 u8 8) u72 72),Z559,Z559⟩,⟨Z1425,Z5411,Z1425,Z1425⟩,⟨(R u109 Z2321 109),(R Z6961 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u43 Z3016 43),(R (R Z7626 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z924,(R (R Z4842 u8 8) u72 72),Z924,Z924⟩,⟨(R (R Z1756 u33 33) u42 42),(R (R Z5585 u23 23) u87 87),(R (R Z1756 u33 33) u42 42),(R (R Z1756 u33 33) u42 42)⟩,⟨(R u113 Z2552 113),Z7215,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3237,(R (R (R Z7796 u30 30) u64 64) u128 128),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3574,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1125,Z4997,Z1125,Z1125⟩,⟨Z1988,Z6356,Z1988,Z1988⟩,⟨Z2749,(R (R Z7354 u16 16) u92 92),Z2749,Z2749⟩⟩,⟨⟨Z300,Z3818,Z300,Z300⟩,⟨(R Z1328 u30 30),Z5272,(R Z1328 u30 30),(R Z1328 u30 30)⟩,⟨(R u43 Z2213 43),(R (R Z6817 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2878,(R Z7457 u30 30),Z2878,Z2878⟩⟩,⟨⟨Z613,(R (R Z4783 u8 8) u72 72),Z613,Z613⟩,⟨(R (R u29 (R Z1491 u13 13) 29) u30 30),Z5446,(R (R u29 (R Z1491 u13 13) 29) u30 30),(R (R u29 (R Z1491 u13 13) 29) u30 30)⟩,⟨(R u109 Z2363 109),Z6988,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3074 u64 64),(R (R (R Z7659 u30 30) u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R (R Z4874 u8 8) u72 72),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨(R Z1833 u97 97),Z5647,(R Z1833 u97 97),(R Z1833 u97 97)⟩,⟨(R u113 Z2603 113),Z7246,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3619,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1142,Z5054,Z1142,Z1142⟩,⟨Z2032,(R Z6552 u92 92),Z2032,Z2032⟩,⟨Z2777,(R Z7379 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z443 65),Z3859,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1357 u92 92),(R (R Z5330 u23 23) u87 87),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u107 Z2238 107),Z6904,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2937 113),(R (R Z7511 u64 64) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z748 u13 13) u16 16),(R (R Z4804 u8 8) u72 72),(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1582,(R (R Z5516 u23 23) u87 87),Z1582,Z1582⟩,⟨(R Z2482 u128 128),(R (R Z7033 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R u45 Z3117 45),(R Z7697 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1001,(R (R Z4898 u8 8) u72 72),Z1001,Z1001⟩,⟨Z1867,Z5705,Z1867,Z1867⟩,⟨Z2649,(R Z7293 u16 16),Z2649,Z2649⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3488,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z1037 u92 92),Z4943,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u109 Z1918 109),Z5850,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2675,(R Z7318 u16 16),Z2675,Z2675⟩⟩,⟨⟨(R Z193 u72 72),Z3719,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1245,(R (R Z5225 u23 23) u87 87),Z1245,Z1245⟩,⟨(R Z2072 u8 8),(R Z6748 u16 16),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2819,Z7412,Z2819,Z2819⟩⟩,⟨⟨(R u43 Z525 43),Z3886,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1412,Z5378,Z1412,Z1412⟩,⟨(R u107 Z2278 107),Z6933,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z2987,(R (R Z7587 u64 64) u128 128),Z2987,Z2987⟩⟩,⟨⟨(R Z828 u72 72),(R (R Z4828 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1654,(R (R Z5556 u23 23) u87 87),Z1654,Z1654⟩,⟨(R u49 Z2524 49),(R Z7184 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3203,(R (R (R Z7765 u64 64) u92 92) u128 128),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3545,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1099,(R (R Z4975 u23 23) u87 87),Z1099,Z1099⟩,⟨Z1972,(R Z6248 u16 16),Z1972,Z1972⟩,⟨(R u113 Z2714 113),(R Z7337 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z244,Z3773,Z244,Z244⟩,⟨(R (R Z1306 u81 81) u93 93),Z5245,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R Z2101 u72 72),(R Z6783 u92 92),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2853,(R Z7435 u30 30),Z2853,Z2853⟩⟩,⟨⟨(R Z586 u16 16),(R (R Z4769 u8 8) u72 72),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1429,(R (R Z5419 u23 23) u87 87),Z1429,Z1429⟩,⟨(R u109 (R Z2328 u105 105) 109),Z6969,(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨(R u107 Z3033 107),(R Z7633 u92 92),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4848 u8 8) u72 72),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u106 Z1772 106),Z5593,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u113 Z2556 113),Z7223,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3255,(R (R Z7826 u64 64) u128 128),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3583,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,Z5016,Z1129,Z1129⟩,⟨Z1992,(R Z6416 u30 30),Z1992,Z1992⟩,⟨Z2757,(R (R Z7360 u16 16) u92 92),Z2757,Z2757⟩⟩,⟨⟨Z341,Z3827,Z341,Z341⟩,⟨Z1339,Z5296,Z1339,Z1339⟩,⟨(R u43 Z2218 43),Z6822,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2887 u128 128),Z7464,(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R Z617 u92 92),(R (R Z4789 u8 8) u72 72),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1563,Z5477,Z1563,Z1563⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6996 u92 92),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3078 u64 64),(R (R Z7672 u64 64) u128 128),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z989,(R (R Z4879 u8 8) u72 72),Z989,Z989⟩,⟨Z1849,Z5664,Z1849,Z1849⟩,⟨(R u113 Z2614 113),(R Z7255 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3352⟩⟩,⟨⟨⟨Z161,Z3635,Z161,Z161⟩,⟨Z1146,Z5196,Z1146,Z1146⟩,⟨Z2043,(R Z6588 u30 30),Z2043,Z2043⟩,⟨Z2781,(R Z7386 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z459,Z3864,Z459,Z459⟩,⟨Z1361,(R (R Z5337 u23 23) u87 87),Z1361,Z1361⟩,⟨Z2242,Z6915,Z2242,Z2242⟩,⟨Z2950,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2950,Z2950⟩⟩,⟨⟨Z758,(R (R Z4809 u8 8) u72 72),Z758,Z758⟩,⟨Z1591,(R (R Z5520 u23 23) u87 87),Z1591,Z1591⟩,⟨(R Z2486 u128 128),(R Z7055 u16 16),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨(R u109 Z3137 109),(R (R Z7726 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1005,(R (R Z4902 u8 8) u72 72),Z1005,Z1005⟩,⟨Z1875,Z5767,Z1875,Z1875⟩,⟨Z2653,(R (R Z7297 u16 16) u92 92),Z2653,Z2653⟩,Z3418⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3496,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1041 u92 92),Z4951,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R Z1939 u97 97),Z6012,(R Z1939 u97 97),(R Z1939 u97 97)⟩,⟨Z2679,(R (R Z7322 u16 16) u92 92),Z2679,Z2679⟩⟩,⟨⟨(R u1 Z201 1),Z3739,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1252 u72 72) u87 87),(R (R Z5231 u23 23) u87 87),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨Z2080,(R Z6766 u16 16),Z2080,Z2080⟩,⟨(R Z2835 u87 87),Z7419,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R (R Z4737 u8 8) u23 23) u72 72) u87 87),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1417,Z5386,Z1417,Z1417⟩,⟨(R u45 Z2309 45),(R Z6937 u30 30),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u106 Z2992 106),(R Z7595 u92 92),(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z895,(R (R Z4833 u8 8) u72 72),Z895,Z895⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5565 u23 23) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2528 49),Z7190,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3207 u128 128),(R Z7773 u30 30),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3551,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1107,Z4979,Z1107,Z1107⟩,⟨Z1979,Z6296,Z1979,Z1979⟩,⟨(R u113 Z2725 113),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z283,Z3794,Z283,Z283⟩,⟨Z1311,Z5250,Z1311,Z1311⟩,⟨(R u106 (R Z2202 u105 105) 106),Z6789,(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨(R Z2865 u64 64),(R (R Z7443 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z592,(R (R Z4774 u8 8) u72 72),Z592,Z592⟩,⟨Z1433,(R (R Z5427 u23 23) u87 87),Z1433,Z1433⟩,⟨(R u45 Z2337 45),(R Z6973 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u107 Z3042 107),(R (R Z7642 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z957 u17 17) u23 23),(R (R Z4864 u8 8) u72 72),(R (R Z957 u17 17) u23 23),(R (R Z957 u17 17) u23 23)⟩,⟨Z1784,Z5614,Z1784,Z1784⟩,⟨Z2575,(R Z7228 u92 92),Z2575,Z2575⟩,⟨(R Z3262 u128 128),(R (R Z7842 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3595,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1133,Z5025,Z1133,Z1133⟩,⟨Z1996,(R Z6456 u92 92),Z1996,Z1996⟩,⟨Z2769,(R (R Z7364 u16 16) u30 30),Z2769,Z2769⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3833,(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1343,Z5306,Z1343,Z1343⟩,⟨(R u43 Z2225 43),(R Z6843 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2892 u128 128),(R (R Z7482 u64 64) u128 128),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R Z4794 u8 8) u72 72),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z692 u13 13) 14) u16 16) u30 30)⟩,⟨(R (R Z1570 u78 78) u93 93),Z5487,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3102 u92 92),(R (R Z7684 u64 64) u128 128),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z993,(R (R Z4884 u8 8) u72 72),Z993,Z993⟩,⟨Z1856,Z5671,Z1856,Z1856⟩,⟨Z2628,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2628,Z2628⟩,Z3372⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3653,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1214,Z5205,Z1214,Z1214⟩,⟨Z2048,Z6616,Z2048,Z2048⟩,⟨Z2785,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R Z483 u42 42),Z3874,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨Z1384,Z5342,Z1384,Z1384⟩,⟨(R u43 Z2250 43),(R Z6919 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2970 u42 42),Z7567,(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z773,(R (R (R (R Z4813 u8 8) u23 23) u72 72) u87 87),Z773,Z773⟩,⟨Z1608,(R (R Z5527 u23 23) u87 87),Z1608,Z1608⟩,⟨(R u49 Z2496 49),(R (R Z7106 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R Z3153 u93 93),(R (R Z7733 u30 30) u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z1009,Z4924,Z1009,Z1009⟩,⟨Z1880,Z5782,Z1880,Z1880⟩,⟨Z2662,(R Z7302 u16 16),Z2662,Z2662⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨Z35,Z3505,Z35,Z35⟩,⟨(R (R (R Z1089 u81 81) u87 87) u93 93),Z4962,(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,⟨Z1953,(R Z6064 u92 92),Z1953,Z1953⟩,⟨(R u49 Z2688 49),(R Z7326 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3760,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u29 Z1266 29),Z5235,(R u29 Z1266 29),(R u29 Z1266 29)⟩,⟨Z2087,(R (R Z6770 u16 16) u30 30),Z2087,Z2087⟩,⟨Z2840,(R Z7424 u92 92),Z2840,Z2840⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4743 u8 8) u72 72),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1421,Z5399,Z1421,Z1421⟩,⟨(R u109 Z2316 109),(R (R Z6945 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u43 Z3007 43),Z7608,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R Z907 u17 17),(R (R Z4837 u8 8) u72 72),(R Z907 u17 17),(R Z907 u17 17)⟩,⟨Z1731,(R (R Z5580 u23 23) u87 87),Z1731,Z1731⟩,⟨(R u49 Z2532 49),Z7194,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3211,(R (R (R Z7786 u30 30) u64 64) u128 128),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3561,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1117 u30 30),Z4988,(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨Z1984,Z6320,Z1984,Z1984⟩,⟨Z2736,(R Z7348 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R Z296 u72 72),Z3810,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1321,Z5255,Z1321,Z1321⟩,⟨(R u106 (R Z2206 u105 105) 106),(R Z6797 u30 30),(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨Z2870,(R Z7449 u92 92),Z2870,Z2870⟩⟩,⟨⟨Z604,(R (R Z4779 u8 8) u72 72),Z604,Z604⟩,⟨(R u29 Z1477 29),Z5438,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u109 Z2357 109),(R (R Z6981 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3052,(R Z7648 u92 92),Z3052,Z3052⟩⟩,⟨⟨Z970,(R (R Z4869 u8 8) u72 72),Z970,Z970⟩,⟨(R u107 Z1819 107),Z5643,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2590 49),(R (R Z7237 u64 64) u128 128),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3319,(R (R Z7851 u64 64) u128 128),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3614,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1137,Z5049,Z1137,Z1137⟩,⟨Z2018,Z6488,Z2018,Z2018⟩,⟨Z2773,(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R Z429 u13 13),Z3848,(R Z429 u13 13),(R Z429 u13 13)⟩,⟨Z1353,(R (R Z5313 u23 23) u87 87),Z1353,Z1353⟩,⟨(R u107 Z2230 107),(R (R Z6873 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2924 113),Z7490,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R Z4798 u8 8) u72 72),(R (R u14 (R Z696 u13 13) 14) u30 30),(R (R u14 (R Z696 u13 13) 14) u30 30)⟩,⟨(R u29 Z1575 29),Z5505,(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z7021 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u45 Z3108 45),(R Z7689 u92 92),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z997,(R (R Z4894 u8 8) u72 72),Z997,Z997⟩,⟨Z1862,Z5686,Z1862,Z1862⟩,⟨Z2645,(R (R Z7282 u64 64) u128 128),Z2645,Z2645⟩,Z3382⟩⟩,⟨⟨⟨Z181,Z3675,Z181,Z181⟩,⟨(R Z1223 u23 23),Z5210,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2052,(R (R Z6688 u64 64) u128 128),Z2052,Z2052⟩,⟨Z2795,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨(R u106 Z501 106),Z3878,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨Z1401,Z5351,Z1401,Z1401⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z6923 u16 16) u30 30),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R u106 Z2975 106),Z7574,(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨Z809,(R (R (R (R Z4818 u8 8) u23 23) u72 72) u87 87),Z809,Z809⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R Z5531 u23 23) u87 87),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2507 113),(R Z7174 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7739 u30 30) u92 92),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z1021,Z4932,Z1021,Z1021⟩,⟨Z1885,Z5787,Z1885,Z1885⟩,⟨Z2666,(R Z7307 u16 16),Z2666,Z2666⟩,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3463,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1031,Z4939,Z1031,Z1031⟩,⟨(R u45 Z1892 45),Z5832,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2672,(R Z7314 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R Z190 u72 72),Z3696,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1238,Z5221,Z1238,Z1238⟩,⟨Z2061,(R Z6721 u92 92),Z2061,Z2061⟩,⟨Z2815,Z7406,Z2815,Z2815⟩⟩,⟨⟨(R u43 Z519 43),Z3883,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R Z1409 u92 92),Z5362,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2275 107),(R Z6928 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u106 Z2984 106),Z7580,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R (R (R (R Z4824 u8 8) u23 23) u72 72) u87 87),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5549 u23 23) u87 87),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 (R (R Z2521 u81 81) u97 97) 113),(R (R Z7179 u16 16) u30 30),(R u113 (R (R Z2521 u81 81) u97 97) 113),(R u113 (R (R Z2521 u81 81) u97 97) 113)⟩,⟨Z3191,(R (R (R Z7758 u64 64) u92 92) u128 128),Z3191,Z3191⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3524,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z4969 u23 23) u87 87),Z1095,Z1095⟩,⟨Z1964,(R (R Z6168 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u113 Z2708 113),(R Z7332 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3765,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1302 u81 81) u93 93),Z5242,(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R Z2098 u72 72),(R (R (R Z6778 u16 16) u64 64) u128 128),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2847,Z7432,Z2847,Z2847⟩⟩,⟨⟨Z565,(R (R Z4749 u8 8) u72 72),Z565,Z565⟩,⟨Z1426,Z5413,Z1426,Z1426⟩,⟨(R u109 Z2325 109),(R Z6962 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3018 43),Z7628,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z926,(R (R Z4844 u8 8) u72 72),Z926,Z926⟩,⟨(R u106 Z1768 106),(R (R Z5586 u23 23) u87 87),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2553 113),Z7216,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3248,Z7813,Z3248,Z3248⟩⟩⟩,⟨⟨⟨Z87,Z3575,Z87,Z87⟩,⟨Z1126,Z4999,Z1126,Z1126⟩,⟨Z1989,(R Z6364 u92 92),Z1989,Z1989⟩,⟨Z2750,(R (R Z7356 u16 16) u92 92),Z2750,Z2750⟩⟩,⟨⟨Z318,Z3823,Z318,Z318⟩,⟨(R Z1330 u30 30),Z5274,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2214 43),Z6818,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2879,(R Z7459 u30 30),Z2879,Z2879⟩⟩,⟨⟨(R Z614 u92 92),(R (R (R (R Z4785 u8 8) u23 23) u72 72) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1556,Z5449,Z1556,Z1556⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z6991 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3075 u64 64),Z7663,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R (R Z4875 u8 8) u72 72),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1837,Z5649,Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3620,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1143,Z5055,Z1143,Z1143⟩,⟨Z2034,(R Z6556 u92 92),Z2034,Z2034⟩,⟨Z2778,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),Z3860,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1358,(R (R Z5333 u23 23) u87 87),Z1358,Z1358⟩,⟨(R u107 Z2239 107),Z6905,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2942 u105 105),(R (R Z7522 u30 30) u92 92),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z752,(R (R Z4805 u8 8) u72 72),Z752,Z752⟩,⟨(R u29 Z1584 29),(R (R Z5517 u23 23) u87 87),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨Z2483,(R (R Z7036 u64 64) u128 128),Z2483,Z2483⟩,⟨(R u45 (R u29 Z3121 29) 45),(R Z7701 u30 30),(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨Z1002,(R (R Z4899 u8 8) u72 72),Z1002,Z1002⟩,⟨Z1869,Z5706,Z1869,Z1869⟩,⟨Z2650,(R Z7294 u16 16),Z2650,Z2650⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3489,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1038,Z4947,Z1038,Z1038⟩,⟨(R u109 Z1924 109),Z5972,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2676,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2676,Z2676⟩⟩,⟨⟨Z194,Z3722,Z194,Z194⟩,⟨(R (R Z1248 u72 72) u87 87),(R (R Z5226 u23 23) u87 87),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2076,Z6752,Z2076,Z2076⟩,⟨Z2821,(R Z7413 u92 92),Z2821,Z2821⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4734 u8 8) u72 72),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1414,Z5379,Z1414,Z1414⟩,⟨(R u45 Z2298 45),Z6934,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u106 Z2988 106),(R (R Z7588 u30 30) u92 92),(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R (R Z4829 u8 8) u72 72),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1659,(R (R Z5559 u23 23) u87 87),Z1659,Z1659⟩,⟨(R u49 Z2525 49),(R Z7186 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3204,(R (R (R Z7768 u64 64) u92 92) u128 128),Z3204,Z3204⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3546,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1101,(R (R Z4976 u23 23) u87 87),Z1101,Z1101⟩,⟨Z1973,(R Z6264 u16 16),Z1973,Z1973⟩,⟨(R u113 Z2718 113),(R Z7338 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z247,Z3774,Z247,Z247⟩,⟨Z1307,Z5246,Z1307,Z1307⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6784 u30 30),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2856,Z7436,Z2856,Z2856⟩⟩,⟨⟨(R Z588 u16 16),(R (R (R (R Z4770 u8 8) u23 23) u72 72) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1430,(R (R Z5421 u23 23) u87 87),Z1430,Z1430⟩,⟨(R u45 Z2331 45),(R (R Z6970 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3035 107),Z7635,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4859 u8 8) u72 72),(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R u106 Z1774 106),Z5595,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2557 113),Z7225,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨(R Z3258 u128 128),(R (R Z7829 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3589,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1130,Z5017,Z1130,Z1130⟩,⟨Z1993,Z6444,Z1993,Z1993⟩,⟨Z2759,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z344,Z3829,Z344,Z344⟩,⟨Z1340,Z5303,Z1340,Z1340⟩,⟨(R u43 Z2222 43),Z6824,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2888 u128 128),(R (R Z7467 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4790 u8 8) u72 72),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1566 u78 78) u93 93),Z5478,(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6997 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3099 u128 128),(R (R Z7677 u64 64) u128 128),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z990,(R (R Z4880 u8 8) u72 72),Z990,Z990⟩,⟨Z1850,Z5667,Z1850,Z1850⟩,⟨(R u113 Z2616 113),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3353⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3637,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1147,Z5198,Z1147,Z1147⟩,⟨Z2044,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2044,Z2044⟩,⟨Z2782,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R u14 Z460 14),Z3866,(R u14 Z460 14),(R u14 Z460 14)⟩,⟨Z1362,(R (R Z5338 u23 23) u87 87),Z1362,Z1362⟩,⟨(R u43 Z2247 43),(R (R Z6916 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2957,(R (R Z7551 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨Z764,(R (R Z4810 u8 8) u72 72),Z764,Z764⟩,⟨(R Z1597 u23 23),(R (R Z5522 u23 23) u87 87),(R Z1597 u23 23),(R Z1597 u23 23)⟩,⟨(R u49 Z2490 49),(R Z7056 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3139 109),Z7728,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z1006,(R (R Z4903 u8 8) u72 72),Z1006,Z1006⟩,⟨Z1876,Z5772,Z1876,Z1876⟩,⟨Z2654,(R (R Z7298 u16 16) u30 30),Z2654,Z2654⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3498,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1042,(R (R Z4952 u23 23) u87 87),Z1042,Z1042⟩,⟨Z1943,Z6036,Z1943,Z1943⟩,⟨Z2680,(R (R Z7323 u16 16) u30 30),Z2680,Z2680⟩⟩,⟨⟨(R u1 Z206 1),Z3756,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1254,(R (R Z5232 u23 23) u87 87),Z1254,Z1254⟩,⟨Z2081,(R Z6767 u16 16),Z2081,Z2081⟩,⟨(R Z2836 u87 87),Z7421,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4738 u8 8) u72 72),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1418,Z5393,Z1418,Z1418⟩,⟨(R u45 (R Z2312 u13 13) 45),Z6938,(R u45 (R Z2312 u13 13) 45),(R u45 (R Z2312 u13 13) 45)⟩,⟨Z2994,(R (R (R Z7596 u64 64) u92 92) u128 128),Z2994,Z2994⟩⟩,⟨⟨(R Z904 u17 17),(R (R Z4834 u8 8) u72 72),(R Z904 u17 17),(R Z904 u17 17)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5577 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2529 49),Z7191,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨(R Z3208 u128 128),(R Z7774 u30 30),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3553,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1108,Z4981,Z1108,Z1108⟩,⟨Z1980,Z6304,Z1980,Z1980⟩,⟨(R u113 Z2726 113),(R (R Z7343 u16 16) u92 92),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z292,Z3795,Z292,Z292⟩,⟨Z1315,Z5251,Z1315,Z1315⟩,⟨(R u106 (R Z2203 u105 105) 106),(R (R Z6792 u64 64) u128 128),(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R Z2866 u64 64),(R (R Z7444 u30 30) u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z593,(R (R Z4775 u8 8) u72 72),Z593,Z593⟩,⟨Z1434,(R (R Z5428 u23 23) u87 87),Z1434,Z1434⟩,⟨(R u45 (R u14 Z2338 14) 45),Z6974,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨(R u107 Z3044 107),(R (R Z7643 u30 30) u92 92),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R (R Z958 u17 17) u23 23),(R (R Z4865 u8 8) u72 72),(R (R Z958 u17 17) u23 23),(R (R Z958 u17 17) u23 23)⟩,⟨(R u43 Z1789 43),Z5616,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2576 49),Z7230,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3263,(R (R Z7845 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3596,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1134,Z5026,Z1134,Z1134⟩,⟨Z2000,(R Z6460 u30 30),Z2000,Z2000⟩,⟨Z2770,(R (R Z7365 u16 16) u30 30),Z2770,Z2770⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3842,(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨Z1350,Z5307,Z1350,Z1350⟩,⟨(R u107 Z2227 107),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u49 Z2902 49),Z7484,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R Z4795 u8 8) u72 72),(R (R u14 (R Z693 u13 13) 14) u16 16),(R (R u14 (R Z693 u13 13) 14) u16 16)⟩,⟨(R Z1571 u78 78),Z5499,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨Z2435,Z7012,Z2435,Z2435⟩,⟨(R (R Z3103 u92 92) u128 128),(R (R Z7686 u64 64) u128 128),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z994,(R (R Z4885 u8 8) u72 72),Z994,Z994⟩,⟨Z1858,Z5677,Z1858,Z1858⟩,⟨Z2633,Z7268,Z2633,Z2633⟩,Z3373⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3654,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1216,Z5206,Z1216,Z1216⟩,⟨Z2049,(R (R Z6649 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2786,(R Z7393 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u106 Z489 106),Z3875,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨Z1385,Z5347,Z1385,Z1385⟩,⟨(R u43 Z2251 43),(R Z6920 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z2971 u42 42),(R Z7568 u92 92),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z774,(R (R (R (R Z4814 u8 8) u23 23) u72 72) u87 87),Z774,Z774⟩,⟨Z1617,(R (R Z5528 u23 23) u87 87),Z1617,Z1617⟩,⟨(R u49 Z2499 49),(R (R Z7117 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3158,(R (R Z7734 u30 30) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z1016,Z4925,Z1016,Z1016⟩,⟨Z1881,Z5783,Z1881,Z1881⟩,⟨Z2663,(R Z7303 u16 16),Z2663,Z2663⟩,Z3451⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3506,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u93 93),Z4963,(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,⟨Z1955,(R Z6068 u30 30),Z1955,Z1955⟩,⟨(R u49 Z2692 49),(R Z7327 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3761,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u29 Z1267 29),Z5237,(R u29 Z1267 29),(R u29 Z1267 29)⟩,⟨Z2089,(R Z6773 u16 16),Z2089,Z2089⟩,⟨Z2841,(R Z7425 u30 30),Z2841,Z2841⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4744 u8 8) u72 72),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1422,Z5408,Z1422,Z1422⟩,⟨(R u109 Z2317 109),(R (R Z6958 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u43 Z3009 43),Z7610,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z920,(R (R Z4839 u8 8) u72 72),Z920,Z920⟩,⟨(R (R Z1752 u33 33) u42 42),(R (R Z5581 u23 23) u87 87),(R (R Z1752 u33 33) u42 42),(R (R Z1752 u33 33) u42 42)⟩,⟨(R u113 Z2549 113),Z7198,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3232 u64 64),(R (R (R Z7790 u30 30) u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1122,Z4990,Z1122,Z1122⟩,⟨Z1985,Z6332,Z1985,Z1985⟩,⟨Z2743,(R Z7349 u16 16),Z2743,Z2743⟩⟩,⟨⟨(R (R Z297 u72 72) u78 78),Z3811,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,⟨Z1322,Z5256,Z1322,Z1322⟩,⟨(R u43 Z2210 43),Z6801,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2872,(R Z7451 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z606,(R (R Z4780 u8 8) u72 72),Z606,Z606⟩,⟨(R u29 Z1481 29),Z5440,(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u109 Z2358 109),(R Z6982 u92 92),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3056,(R Z7650 u92 92),Z3056,Z3056⟩⟩,⟨⟨Z971,(R (R Z4871 u8 8) u72 72),Z971,Z971⟩,⟨(R u107 Z1827 107),Z5644,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2591 49),(R Z7238 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3322⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3615,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1138,Z5050,Z1138,Z1138⟩,⟨Z2025,(R (R Z6492 u64 64) u128 128),Z2025,Z2025⟩,⟨Z2774,(R Z7373 u16 16),Z2774,Z2774⟩⟩,⟨⟨(R u65 Z434 65),Z3849,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1354 u92 92),Z5324,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u107 Z2235 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u113 Z2928 113),(R (R Z7500 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z724,(R (R (R (R Z4799 u8 8) u23 23) u72 72) u87 87),Z724,Z724⟩,⟨(R u29 Z1576 29),Z5507,(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z7026 u64 64) u128 128),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u45 Z3111 45),(R Z7693 u92 92),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z998,(R (R Z4895 u8 8) u72 72),Z998,Z998⟩,⟨Z1863,Z5699,Z1863,Z1863⟩,⟨Z2646,Z7288,Z2646,Z2646⟩,Z3388⟩⟩,⟨⟨⟨Z182,Z3680,Z182,Z182⟩,⟨(R (R Z1224 u8 8) u23 23),Z5214,(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,⟨Z2054,(R (R Z6708 u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2809 u23 23),Z7399,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u106 Z505 106),Z3879,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1403,Z5353,Z1403,Z1403⟩,⟨(R u107 (R u106 Z2271 106) 107),(R Z6924 u16 16),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨Z2976,Z7576,Z2976,Z2976⟩⟩,⟨⟨Z810,(R (R (R (R Z4819 u8 8) u23 23) u72 72) u87 87),Z810,Z810⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R Z5544 u23 23) u87 87),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2508 113),(R Z7175 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z1022,Z4933,Z1022,Z1022⟩,⟨Z1886,Z5792,Z1886,Z1886⟩,⟨Z2667,(R Z7308 u16 16),Z2667,Z2667⟩,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3465,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1034,Z4940,Z1034,Z1034⟩,⟨(R u45 Z1899 45),Z5834,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2673,(R Z7315 u16 16),Z2673,Z2673⟩⟩,⟨⟨Z191,Z3716,Z191,Z191⟩,⟨Z1240,(R (R Z5222 u23 23) u87 87),Z1240,Z1240⟩,⟨Z2063,Z6727,Z2063,Z2063⟩,⟨Z2816,(R (R Z7410 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨(R u43 Z521 43),Z3884,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R Z1410 u92 92),Z5374,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2276 107),(R Z6930 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2985,Z7584,Z2985,Z2985⟩⟩,⟨⟨(R Z826 u78 78),(R (R (R (R Z4825 u8 8) u23 23) u72 72) u87 87),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5550 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2522,(R Z7182 u16 16),Z2522,Z2522⟩,⟨Z3193,(R (R (R Z7762 u64 64) u92 92) u128 128),Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3525,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1096,(R (R Z4971 u23 23) u87 87),Z1096,Z1096⟩,⟨Z1965,(R Z6236 u16 16),Z1965,Z1965⟩,⟨(R u113 Z2712 113),(R (R Z7333 u16 16) u92 92),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3769,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1304 u81 81),Z5243,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R Z2099 u72 72),Z6779,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2850,(R (R Z7433 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z579,(R (R Z4750 u8 8) u72 72),Z579,Z579⟩,⟨Z1427,Z5415,Z1427,Z1427⟩,⟨(R u109 Z2326 109),Z6963,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u107 Z3028 107),(R (R Z7629 u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z4846 u8 8) u72 72),(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1769,Z5588,Z1769,Z1769⟩,⟨(R u113 Z2554 113),(R Z7217 u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3250,(R (R Z7814 u64 64) u128 128),Z3250,Z3250⟩⟩⟩,⟨⟨⟨Z88,Z3578,Z88,Z88⟩,⟨Z1127,Z5000,Z1127,Z1127⟩,⟨Z1990,(R (R Z6400 u64 64) u128 128),Z1990,Z1990⟩,⟨Z2754,(R (R Z7357 u16 16) u92 92),Z2754,Z2754⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3825,(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1333 u30 30),Z5276,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2216 43),(R Z6819 u92 92),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2882,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z615 u92 92),(R (R Z4786 u8 8) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1558,Z5451,Z1558,Z1558⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6992 u30 30) u92 92),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3076,Z7665,Z3076,Z3076⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4876 u8 8) u72 72),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1840,Z5650,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R (R Z7248 u30 30) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3337⟩⟩,⟨⟨⟨Z141,Z3632,Z141,Z141⟩,⟨Z1144,(R (R Z5194 u23 23) u87 87),Z1144,Z1144⟩,⟨Z2038,(R (R (R Z6565 u64 64) u92 92) u128 128),Z2038,Z2038⟩,⟨Z2779,(R Z7383 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z449 65),Z3861,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1359 u92 92),(R (R Z5335 u23 23) u87 87),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u107 Z2240 107),Z6909,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2946,(R Z7526 u92 92),Z2946,Z2946⟩⟩,⟨⟨Z753,(R (R Z4806 u8 8) u72 72),Z753,Z753⟩,⟨(R u29 Z1585 29),(R (R Z5518 u23 23) u87 87),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R Z2484 u128 128),(R Z7053 u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u45 (R u29 Z3124 29) 45),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z1003,(R (R Z4900 u8 8) u72 72),Z1003,Z1003⟩,⟨Z1870,Z5707,Z1870,Z1870⟩,⟨Z2651,(R Z7295 u16 16),Z2651,Z2651⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3491,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1039 u92 92),Z4948,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u109 Z1925 109),Z5984,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2677,(R Z7320 u16 16),Z2677,Z2677⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1250 u72 72) u87 87),(R (R Z5227 u23 23) u87 87),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨Z2077,(R Z6764 u16 16),Z2077,Z2077⟩,⟨Z2827,(R Z7414 u30 30),Z2827,Z2827⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4735 u8 8) u72 72),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1415,Z5381,Z1415,Z1415⟩,⟨(R u45 Z2300 45),Z6935,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u106 Z2989 106),(R Z7589 u92 92),(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z883,(R (R Z4830 u8 8) u72 72),Z883,Z883⟩,⟨Z1665,(R (R Z5562 u23 23) u87 87),Z1665,Z1665⟩,⟨(R u49 Z2526 49),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3205 u128 128),(R Z7771 u30 30),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3547,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1102,(R (R Z4977 u23 23) u87 87),Z1102,Z1102⟩,⟨Z1975,(R (R (R Z6289 u16 16) u64 64) u128 128),Z1975,Z1975⟩,⟨(R u113 Z2719 113),(R Z7339 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3791,(R u14 Z267 14),(R u14 Z267 14)⟩,⟨Z1309,Z5248,Z1309,Z1309⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6785,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2859,Z7440,Z2859,Z2859⟩⟩,⟨⟨(R Z590 u16 16),(R (R Z4771 u8 8) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1431,(R (R Z5423 u23 23) u87 87),Z1431,Z1431⟩,⟨(R u45 Z2332 45),Z6971,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3037 107),Z7639,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z934 u81 81),(R (R Z4860 u8 8) u72 72),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R u106 Z1775 106),Z5597,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2558 113),(R (R Z7226 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨(R Z3260 u128 128),(R (R Z7836 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3591,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1131,Z5018,Z1131,Z1131⟩,⟨Z1994,(R (R Z6448 u64 64) u128 128),Z1994,Z1994⟩,⟨Z2762,(R (R Z7362 u16 16) u30 30),Z2762,Z2762⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3830,(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1341,Z5304,Z1341,Z1341⟩,⟨(R u43 Z2223 43),(R (R Z6828 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2890 u128 128),(R (R Z7473 u64 64) u128 128),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4791 u8 8) u72 72),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R Z1568 u78 78) u93 93),Z5480,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7681 u64 64) u128 128),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z991,(R (R Z4881 u8 8) u72 72),Z991,Z991⟩,⟨Z1851,Z5669,Z1851,Z1851⟩,⟨(R u113 Z2617 113),(R Z7257 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3357⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3639,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1201,Z5203,Z1201,Z1201⟩,⟨Z2046,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2046,Z2046⟩,⟨Z2783,(R Z7388 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u14 Z470 14),Z3868,(R u14 Z470 14),(R u14 Z470 14)⟩,⟨Z1365,(R (R Z5339 u23 23) u87 87),Z1365,Z1365⟩,⟨(R u43 Z2248 43),(R Z6917 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2959,(R (R Z7556 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨Z767,(R (R Z4811 u8 8) u72 72),Z767,Z767⟩,⟨Z1604,(R (R Z5523 u23 23) u87 87),Z1604,Z1604⟩,⟨(R u49 Z2491 49),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3143 109),(R (R Z7729 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z1007,Z4921,Z1007,Z1007⟩,⟨Z1877,Z5779,Z1877,Z1877⟩,⟨Z2659,(R Z7299 u16 16),Z2659,Z2659⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3500,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1065 u17 17) u23 23),Z4953,(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,⟨Z1947,(R Z6040 u16 16),Z1947,Z1947⟩,⟨(R u49 Z2682 49),(R Z7324 u16 16),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3758,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u29 Z1255 29),(R (R Z5233 u23 23) u87 87),(R u29 Z1255 29),(R u29 Z1255 29)⟩,⟨Z2083,(R Z6768 u16 16),Z2083,Z2083⟩,⟨(R Z2837 u87 87),(R (R Z7422 u64 64) u128 128),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4739 u8 8) u72 72),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1419,Z5394,Z1419,Z1419⟩,⟨(R u109 Z2313 109),Z6942,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z2999,(R Z7601 u30 30),Z2999,Z2999⟩⟩,⟨⟨(R Z905 u17 17),(R (R Z4835 u8 8) u72 72),(R Z905 u17 17),(R Z905 u17 17)⟩,⟨(R (R Z1676 u92 92) u128 128),(R (R Z5578 u23 23) u87 87),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u49 Z2530 49),(R Z7192 u92 92),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3209,(R (R (R Z7775 u30 30) u64 64) u128 128),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1111,Z4982,Z1111,Z1111⟩,⟨Z1981,(R Z6312 u92 92),Z1981,Z1981⟩,⟨Z2731,(R (R Z7344 u16 16) u30 30),Z2731,Z2731⟩⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z3799,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨Z1316,Z5253,Z1316,Z1316⟩,⟨(R u106 (R Z2204 u105 105) 106),Z6794,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨Z2867,(R Z7445 u92 92),Z2867,Z2867⟩⟩,⟨⟨Z596,(R (R Z4776 u8 8) u72 72),Z596,Z596⟩,⟨Z1436,(R (R Z5429 u23 23) u87 87),Z1436,Z1436⟩,⟨(R u45 (R u14 Z2339 14) 45),Z6978,(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨(R u107 Z3045 107),(R Z7644 u92 92),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R Z4867 u8 8) u72 72),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,⟨(R u107 Z1815 107),Z5622,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),Z7234,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3317,(R (R Z7847 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3609,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1135,Z5033,Z1135,Z1135⟩,⟨Z2006,Z6464,Z2006,Z2006⟩,⟨Z2771,(R (R Z7366 u16 16) u30 30),Z2771,Z2771⟩⟩,⟨⟨Z406,Z3843,Z406,Z406⟩,⟨Z1351,Z5308,Z1351,Z1351⟩,⟨(R u107 Z2228 107),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2916,(R (R Z7485 u64 64) u128 128),Z2916,Z2916⟩⟩,⟨⟨(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R Z4796 u8 8) u72 72),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z694 u13 13) 14) u16 16) u30 30)⟩,⟨Z1572,Z5500,Z1572,Z1572⟩,⟨(R Z2456 u64 64),Z7014,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R Z7687 u64 64) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z995,(R (R Z4887 u8 8) u72 72),Z995,Z995⟩,⟨Z1859,Z5678,Z1859,Z1859⟩,⟨Z2636,(R (R Z7271 u64 64) u128 128),Z2636,Z2636⟩,Z3375⟩⟩,⟨⟨⟨Z175,Z3665,Z175,Z175⟩,⟨Z1219,(R (R Z5208 u23 23) u87 87),Z1219,Z1219⟩,⟨Z2050,(R (R Z6672 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2787,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2787,Z2787⟩⟩,⟨⟨Z499,Z3876,Z499,Z499⟩,⟨Z1397,Z5349,Z1397,Z1397⟩,⟨(R u43 Z2252 43),(R Z6921 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R Z2972 u42 42),(R Z7569 u30 30),(R Z2972 u42 42),(R Z2972 u42 42)⟩⟩,⟨⟨Z775,(R (R (R (R Z4816 u8 8) u23 23) u72 72) u87 87),Z775,Z775⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R Z5529 u23 23) u87 87),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u49 (R (R Z2505 u17 17) u33 33) 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 (R (R Z2505 u17 17) u33 33) 49),(R u49 (R (R Z2505 u17 17) u33 33) 49)⟩,⟨(R Z3179 u64 64),(R (R Z7736 u30 30) u92 92),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1018,Z4928,Z1018,Z1018⟩,⟨Z1882,Z5785,Z1882,Z1882⟩,⟨Z2664,(R Z7305 u16 16),Z2664,Z2664⟩,Z3452⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3517,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1091 u81 81) u87 87),Z4965,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨Z1956,Z6072,Z1956,Z1956⟩,⟨(R u49 Z2694 49),(R Z7328 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3762,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1278 u17 17),Z5238,(R Z1278 u17 17),(R Z1278 u17 17)⟩,⟨Z2092,(R Z6774 u16 16),Z2092,Z2092⟩,⟨Z2843,Z7426,Z2843,Z2843⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4746 u8 8) u72 72),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1423,Z5409,Z1423,Z1423⟩,⟨(R u109 Z2319 109),Z6959,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u43 Z3011 43),(R (R Z7611 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z921,(R (R Z4840 u8 8) u72 72),Z921,Z921⟩,⟨(R Z1754 u33 33),(R (R Z5583 u23 23) u87 87),(R Z1754 u33 33),(R Z1754 u33 33)⟩,⟨(R u113 Z2550 113),Z7200,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3234 u64 64),(R (R (R Z7793 u30 30) u64 64) u128 128),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3566,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1123,Z4992,Z1123,Z1123⟩,⟨Z1986,Z6336,Z1986,Z1986⟩,⟨Z2745,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2745,Z2745⟩⟩,⟨⟨(R Z298 u78 78),Z3813,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1323,Z5257,Z1323,Z1323⟩,⟨(R u43 Z2211 43),(R (R Z6805 u64 64) u128 128),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨Z2873,(R (R (R Z7452 u64 64) u92 92) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z609,(R (R Z4781 u8 8) u72 72),Z609,Z609⟩,⟨(R (R u29 (R Z1489 u13 13) 29) u30 30),Z5442,(R (R u29 (R Z1489 u13 13) 29) u30 30),(R (R u29 (R Z1489 u13 13) 29) u30 30)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R Z6983 u30 30),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨Z3067,(R (R (R Z7651 u64 64) u92 92) u128 128),Z3067,Z3067⟩⟩,⟨⟨Z982,(R (R Z4872 u8 8) u72 72),Z982,Z982⟩,⟨(R u107 Z1828 107),Z5645,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2600,Z7240,Z2600,Z2600⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3616,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1139,Z5051,Z1139,Z1139⟩,⟨Z2028,Z6520,Z2028,Z2028⟩,⟨Z2775,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨(R u65 Z437 65),Z3854,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1355 u92 92),(R (R Z5327 u23 23) u87 87),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u107 Z2236 107),(R Z6901 u16 16),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u113 Z2930 113),(R Z7502 u92 92),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R (R Z746 u13 13) u16 16),(R (R Z4800 u8 8) u72 72),(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨Z1578,(R (R Z5509 u23 23) u87 87),Z1578,Z1578⟩,⟨(R (R Z2460 u16 16) u64 64),Z7027,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u45 Z3113 45),(R Z7695 u92 92),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z999,(R (R Z4896 u8 8) u72 72),Z999,Z999⟩,⟨Z1864,Z5700,Z1864,Z1864⟩,⟨Z2647,(R (R Z7289 u64 64) u128 128),Z2647,Z2647⟩,Z3390⟩⟩,⟨⟨⟨Z187,Z3683,Z187,Z187⟩,⟨(R (R Z1225 u8 8) u23 23),Z5217,(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,⟨Z2055,(R (R Z6712 u64 64) u128 128),Z2055,Z2055⟩,⟨(R Z2810 u23 23),(R Z7401 u92 92),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z506 u78 78),Z3880,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1404,Z5358,Z1404,Z1404⟩,⟨(R u107 (R u106 Z2272 106) 107),(R Z6925 u16 16),(R u107 (R u106 Z2272 106) 107),(R u107 (R u106 Z2272 106) 107)⟩,⟨(R u106 Z2978 106),(R (R Z7577 u64 64) u128 128),(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨Z813,(R (R (R (R Z4821 u8 8) u23 23) u72 72) u87 87),Z813,Z813⟩,⟨Z1625,(R (R Z5546 u23 23) u87 87),Z1625,Z1625⟩,⟨(R u113 Z2511 113),(R Z7176 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3183 u30 30),(R Z7744 u92 92),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z1025,Z4934,Z1025,Z1025⟩,⟨Z1887,Z5793,Z1887,Z1887⟩,⟨Z2668,(R Z7309 u16 16),Z2668,Z2668⟩,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3467,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1036 u92 92),Z4942,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z1913 u33 33),Z5835,(R Z1913 u33 33),(R Z1913 u33 33)⟩,⟨Z2674,(R Z7316 u16 16),Z2674,Z2674⟩⟩,⟨⟨(R Z192 u72 72),Z3718,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1242,(R (R Z5223 u23 23) u87 87),Z1242,Z1242⟩,⟨Z2066,(R Z6732 u16 16),Z2066,Z2066⟩,⟨Z2818,Z7411,Z2818,Z2818⟩⟩,⟨⟨(R u43 Z522 43),Z3885,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1411 u92 92),Z5377,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2277 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u106 Z2986 106),Z7586,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R (R Z4826 u8 8) u72 72),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1653,(R (R Z5551 u23 23) u87 87),Z1653,Z1653⟩,⟨(R u49 Z2523 49),(R Z7183 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3202,(R Z7764 u92 92),Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1098,(R (R Z4974 u23 23) u87 87),Z1098,Z1098⟩,⟨Z1970,(R Z6244 u16 16),Z1970,Z1970⟩,⟨(R u113 Z2713 113),(R (R Z7334 u16 16) u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1305 u81 81) u93 93),Z5244,(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R Z2100 u72 72),Z6781,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2852,(R Z7434 u92 92),Z2852,Z2852⟩⟩,⟨⟨Z585,(R (R Z4768 u8 8) u72 72),Z585,Z585⟩,⟨Z1428,(R (R Z5418 u23 23) u87 87),Z1428,Z1428⟩,⟨(R u109 Z2327 109),Z6967,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u107 Z3031 107),(R (R Z7632 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4847 u8 8) u72 72),(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R u106 Z1771 106),Z5589,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u113 Z2555 113),Z7219,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3252,(R (R Z7822 u64 64) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3581,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1128,Z5001,Z1128,Z1128⟩,⟨Z1991,(R Z6412 u92 92),Z1991,Z1991⟩,⟨Z2756,(R (R Z7358 u16 16) u92 92),Z2756,Z2756⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3826,(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,⟨Z1338,Z5288,Z1338,Z1338⟩,⟨(R u43 Z2217 43),Z6821,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2885,Z7463,Z2885,Z2885⟩⟩,⟨⟨(R Z616 u92 92),(R (R Z4787 u8 8) u72 72),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1560,Z5453,Z1560,Z1560⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6993 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3077 u64 64),(R (R Z7666 u64 64) u128 128),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R (R Z4878 u8 8) u72 72),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1847,Z5651,Z1847,Z1847⟩,⟨(R u113 Z2613 113),(R Z7253 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3351⟩⟩,⟨⟨⟨Z156,Z3633,Z156,Z156⟩,⟨Z1145,Z5195,Z1145,Z1145⟩,⟨Z2041,(R (R (R Z6568 u64 64) u92 92) u128 128),Z2041,Z2041⟩,⟨Z2780,(R Z7384 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R Z455 u105 105),Z3863,(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1360,(R (R Z5336 u23 23) u87 87),Z1360,Z1360⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6913,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨Z2947,(R (R (R Z7530 u64 64) u92 92) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z756,(R (R Z4808 u8 8) u72 72),Z756,Z756⟩,⟨(R u29 Z1588 29),(R (R Z5519 u23 23) u87 87),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R Z2485 u128 128),(R Z7054 u16 16),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R u109 Z3134 109),Z7708,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1004,(R (R Z4901 u8 8) u72 72),Z1004,Z1004⟩,⟨Z1873,Z5760,Z1873,Z1873⟩,⟨Z2652,(R Z7296 u16 16),Z2652,Z2652⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1040 u92 92),Z4949,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u109 Z1930 109),(R Z5992 u92 92),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2678,(R Z7321 u16 16),Z2678,Z2678⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1251 u72 72) u87 87),(R (R Z5230 u23 23) u87 87),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨Z2078,(R Z6765 u16 16),Z2078,Z2078⟩,⟨Z2830,Z7415,Z2830,Z2830⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4736 u8 8) u72 72),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1416,Z5382,Z1416,Z1416⟩,⟨(R u45 Z2306 45),(R Z6936 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u106 Z2991 106),(R Z7593 u92 92),(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z894,(R (R Z4831 u8 8) u72 72),Z894,Z894⟩,⟨(R Z1672 u92 92),(R (R Z5564 u23 23) u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2527 49),Z7189,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3206 u128 128),(R Z7772 u30 30),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3550,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1105,(R (R Z4978 u23 23) u87 87),Z1105,Z1105⟩,⟨Z1976,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1976,Z1976⟩,⟨(R u113 Z2720 113),(R Z7341 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z270 u8 8),Z3793,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1310,Z5249,Z1310,Z1310⟩,⟨(R u106 Z2201 106),Z6788,(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R Z2861 u64 64),Z7442,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4772 u8 8) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1432,(R (R Z5426 u23 23) u87 87),Z1432,Z1432⟩,⟨(R u45 (R u14 Z2333 14) 45),(R Z6972 u92 92),(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u107 Z3041 107),Z7641,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z936,(R (R Z4861 u8 8) u72 72),Z936,Z936⟩,⟨(R Z1780 u97 97),Z5612,(R Z1780 u97 97),(R Z1780 u97 97)⟩,⟨Z2574,Z7227,Z2574,Z2574⟩,⟨(R Z3261 u128 128),(R (R Z7839 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3594,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1132,Z5020,Z1132,Z1132⟩,⟨Z1995,Z6452,Z1995,Z1995⟩,⟨Z2768,(R (R Z7363 u16 16) u30 30),Z2768,Z2768⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3831,(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1342,Z5305,Z1342,Z1342⟩,⟨(R u43 Z2224 43),(R (R Z6839 u30 30) u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2891 u128 128),(R (R Z7478 u64 64) u128 128),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4792 u8 8) u72 72),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R (R Z1569 u78 78) u93 93),Z5485,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7005 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R (R Z3101 u92 92) u128 128),Z7683,(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z992,(R (R Z4882 u8 8) u72 72),Z992,Z992⟩,⟨Z1853,Z5670,Z1853,Z1853⟩,⟨Z2626,(R Z7263 u30 30),Z2626,Z2626⟩,Z3359⟩⟩,⟨⟨⟨Z165,Z3641,Z165,Z165⟩,⟨Z1212,Z5204,Z1212,Z1212⟩,⟨Z2047,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2047,Z2047⟩,⟨Z2784,(R Z7390 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u14 Z471 14),Z3873,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1383,Z5340,Z1383,Z1383⟩,⟨(R u43 Z2249 43),(R Z6918 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2968,(R (R Z7560 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z772,(R (R Z4812 u8 8) u72 72),Z772,Z772⟩,⟨Z1605,(R (R Z5524 u23 23) u87 87),Z1605,Z1605⟩,⟨(R u49 Z2495 49),(R (R Z7081 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u109 Z3145 109),(R (R Z7732 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z1008,(R (R Z4923 u23 23) u87 87),Z1008,Z1008⟩,⟨Z1879,Z5780,Z1879,Z1879⟩,⟨Z2661,(R Z7301 u16 16),Z2661,Z2661⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),Z3501,(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1078,Z4954,Z1078,Z1078⟩,⟨Z1950,Z6044,Z1950,Z1950⟩,⟨(R u49 Z2687 49),(R Z7325 u16 16),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3759,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1258,(R (R Z5234 u23 23) u87 87),Z1258,Z1258⟩,⟨Z2086,(R (R Z6769 u16 16) u92 92),Z2086,Z2086⟩,⟨(R Z2838 u87 87),Z7423,(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4742 u8 8) u72 72),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1420,Z5395,Z1420,Z1420⟩,⟨(R u109 Z2315 109),Z6944,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u43 Z3005 43),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R Z906 u17 17),(R (R Z4836 u8 8) u72 72),(R Z906 u17 17),(R Z906 u17 17)⟩,⟨(R (R Z1677 u92 92) u128 128),(R (R Z5579 u23 23) u87 87),(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u49 Z2531 49),(R Z7193 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨(R Z3210 u128 128),(R (R (R Z7781 u30 30) u64 64) u128 128),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3560,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,Z4986,Z1114,Z1114⟩,⟨Z1982,(R Z6316 u30 30),Z1982,Z1982⟩,⟨Z2734,(R Z7347 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),Z3800,(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1317,Z5254,Z1317,Z1317⟩,⟨(R u106 (R Z2205 u105 105) 106),(R Z6796 u92 92),(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨Z2869,(R Z7448 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z602,(R (R Z4777 u8 8) u72 72),Z602,Z602⟩,⟨Z1437,(R (R Z5430 u23 23) u87 87),Z1437,Z1437⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6980,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨Z3047,(R Z7647 u92 92),Z3047,Z3047⟩⟩,⟨⟨(R Z960 u17 17),(R (R Z4868 u8 8) u72 72),(R Z960 u17 17),(R Z960 u17 17)⟩,⟨(R u107 Z1818 107),Z5624,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z7236,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3318,(R (R Z7850 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3613,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1136,Z5048,Z1136,Z1136⟩,⟨Z2017,Z6476,Z2017,Z2017⟩,⟨Z2772,(R (R Z7368 u16 16) u30 30),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z414 1),Z3847,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1352,Z5309,Z1352,Z1352⟩,⟨(R u107 Z2229 107),(R (R Z6862 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2921 113),(R (R Z7488 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R Z4797 u8 8) u72 72),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30),(R (R (R u14 (R Z695 u13 13) 14) u16 16) u30 30)⟩,⟨(R u29 Z1573 29),Z5503,(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R Z2457 u16 16),(R (R Z7015 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3105,(R (R Z7688 u30 30) u92 92),Z3105,Z3105⟩⟩,⟨⟨Z996,(R (R Z4888 u8 8) u72 72),Z996,Z996⟩,⟨Z1861,Z5682,Z1861,Z1861⟩,⟨Z2639,(R (R Z7277 u64 64) u128 128),Z2639,Z2639⟩,Z3378⟩⟩,⟨⟨⟨Z176,Z3672,Z176,Z176⟩,⟨(R (R Z1222 u8 8) u23 23),Z5209,(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,⟨Z2051,(R (R Z6685 u64 64) u128 128),Z2051,Z2051⟩,⟨Z2792,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2792,Z2792⟩⟩,⟨⟨(R u106 Z500 106),Z3877,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨Z1400,Z5350,Z1400,Z1400⟩,⟨(R u107 (R u106 Z2269 106) 107),(R (R Z6922 u16 16) u92 92),(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨Z2973,Z7570,Z2973,Z2973⟩⟩,⟨⟨Z776,(R (R (R (R Z4817 u8 8) u23 23) u72 72) u87 87),Z776,Z776⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R Z5530 u23 23) u87 87),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2506 113),(R Z7173 u16 16),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7737 u30 30) u92 92),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨Z1019,Z4929,Z1019,Z1019⟩,⟨Z1883,Z5786,Z1883,Z1883⟩,⟨Z2665,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2665,Z2665⟩,Z3454⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z3519,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R Z4966 u23 23) u87 87),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨Z1959,(R (R Z6097 u64 64) u128 128),Z1959,Z1959⟩,⟨(R u49 Z2699 49),(R Z7330 u16 16),(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3763,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1284,Z5239,Z1284,Z1284⟩,⟨Z2096,(R Z6775 u16 16),Z2096,Z2096⟩,⟨Z2844,Z7429,Z2844,Z2844⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4747 u8 8) u72 72),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1424,Z5410,Z1424,Z1424⟩,⟨(R u109 Z2320 109),Z6960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u43 Z3015 43),(R (R Z7622 u64 64) u128 128),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z922,(R (R Z4841 u8 8) u72 72),Z922,Z922⟩,⟨(R (R Z1755 u33 33) u42 42),(R (R Z5584 u23 23) u87 87),(R (R Z1755 u33 33) u42 42),(R (R Z1755 u33 33) u42 42)⟩,⟨(R u113 Z2551 113),(R (R Z7201 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨(R Z3235 u64 64),(R (R (R Z7795 u30 30) u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3572,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1124,Z4993,Z1124,Z1124⟩,⟨Z1987,(R (R Z6348 u64 64) u128 128),Z1987,Z1987⟩,⟨Z2748,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2748,Z2748⟩⟩,⟨⟨(R (R Z299 u72 72) u78 78),Z3817,(R (R Z299 u72 72) u78 78),(R (R Z299 u72 72) u78 78)⟩,⟨Z1327,Z5270,Z1327,Z1327⟩,⟨(R u43 Z2212 43),(R Z6808 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2876,(R Z7453 u30 30),Z2876,Z2876⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4782 u8 8) u72 72),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R u29 (R Z1490 u13 13) 29) u30 30),Z5445,(R (R u29 (R Z1490 u13 13) 29) u30 30),(R (R u29 (R Z1490 u13 13) 29) u30 30)⟩,⟨(R u109 (R u106 Z2361 106) 109),Z6984,(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3073 u64 64),(R Z7656 u30 30),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R (R Z4873 u8 8) u72 72),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨(R u107 Z1830 107),Z5646,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),Z7244,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3618,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1140,Z5053,Z1140,Z1140⟩,⟨Z2029,(R (R Z6532 u64 64) u128 128),Z2029,Z2029⟩,⟨Z2776,(R Z7377 u16 16),Z2776,Z2776⟩⟩,⟨⟨(R u65 Z440 65),Z3858,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1356 u92 92),(R (R Z5328 u23 23) u87 87),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u107 Z2237 107),Z6902,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2934 113),Z7507,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R (R Z747 u13 13) u16 16),(R (R Z4801 u8 8) u72 72),(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨Z1579,(R (R Z5511 u23 23) u87 87),Z1579,Z1579⟩,⟨Z2479,(R (R Z7030 u64 64) u128 128),Z2479,Z2479⟩,⟨(R u45 (R u29 Z3115 29) 45),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨Z1000,(R (R Z4897 u8 8) u72 72),Z1000,Z1000⟩,⟨Z1866,Z5701,Z1866,Z1866⟩,⟨Z2648,(R (R Z7292 u64 64) u128 128),Z2648,Z2648⟩,Z3403⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3684,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R (R Z1226 u8 8) u23 23),Z5218,(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2057,(R Z6715 u16 16),Z2057,Z2057⟩,⟨(R Z2811 u23 23),(R Z7402 u30 30),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z512,Z3881,Z512,Z512⟩,⟨(R Z1407 u92 92),Z5360,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u107 Z2273 107),(R Z6926 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2979,(R Z7578 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z822,(R (R (R (R Z4822 u8 8) u23 23) u72 72) u87 87),Z822,Z822⟩,⟨Z1630,(R (R Z5547 u23 23) u87 87),Z1630,Z1630⟩,⟨(R u113 Z2512 113),(R Z7177 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7747 u64 64) u92 92) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z1027,Z4935,Z1027,Z1027⟩,⟨Z1888,Z5795,Z1888,Z1888⟩,⟨Z2669,(R (R Z7310 u16 16) u92 92),Z2669,Z2669⟩,Z3460⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33994 ok33994)
