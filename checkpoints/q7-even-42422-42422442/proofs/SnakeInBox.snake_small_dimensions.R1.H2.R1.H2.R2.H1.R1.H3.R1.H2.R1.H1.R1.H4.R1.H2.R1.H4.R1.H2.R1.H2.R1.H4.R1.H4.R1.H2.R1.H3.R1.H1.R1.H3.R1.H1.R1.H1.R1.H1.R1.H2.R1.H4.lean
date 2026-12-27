import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s40297 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17114816747) (lf 96768432144426) (lf 57349)) (node (lf 99517145063557) (lf 1135014319085289502) (lf 99517145063557) (lf 99517145063557)) (node (lf 1135012671898681516) (lf 9371846796239801221150) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1990885) (lf 1116998268757901376) (lf 1990885) (lf 1990885))) (node (node (lf 4899282953) (lf 3424537) (lf 4899282953) (lf 4899282953)) (node (lf 1400875) (lf 16107462768) (lf 1400875) (lf 1400875)) (node (lf 5302198343) (lf 9150666016837537234984) (lf 5302198343) (lf 5302198343)) (node (lf 136904835915945) (lf 6789032397843495747592) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 13892837519) (lf 3424585) (lf 13892837519) (lf 13892837519)) (node (lf 62126769446953) (lf 1135030259721961539) (lf 62126769446953) (lf 62126769446953)) (node (lf 16174932173) (lf 8264979113515059462196) (lf 16174932173) (lf 16174932173)) (node (lf 8855504637150434525356) (lf 101164599672846) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1261056275651919880) (lf 3228021) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 103916265447573) (lf 9298239956233342550032) (lf 103916265447573) (lf 103916265447573)) (node (lf 991321) (lf 139651802185806) (lf 991321) (lf 991321)) (node (lf 68727329169461) (lf 1098975076840013872) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 1335443) (lf 1139548161054572732) (lf 107763951239216) (lf 1335443)) (node (lf 15503515783) (lf 1135014319756378152) (lf 15503515783) (lf 15503515783)) (node (lf 17114325179) (lf 9371954882630858309662) (lf 17114325179) (lf 17114325179)) (node (lf 7852630117) (lf 9298239987019668127816) (lf 7852630117) (lf 7852630117))) (node (node (lf 1812062219) (lf 3178789) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 927843788759089210) (lf 97318390292621) (lf 97318390292621)) (node (lf 15638012103) (lf 15033794656) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579047833768) (lf 90169080578056) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 9731956873) (lf 3375445) (lf 9731956873) (lf 9731956873)) (node (lf 12953460881) (lf 7526983229984559317008) (lf 12953460881) (lf 12953460881)) (node (lf 16174882961) (lf 9298086853637220974644) (lf 16174882961) (lf 16174882961)) (node (lf 16175194343) (lf 6493992585651732906004) (lf 16175194343) (lf 16175194343))) (node (node (lf 837756402512576650) (lf 3416479) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 4362543157) (lf 9371702681051725103134) (lf 4362543157) (lf 4362543157)) (node (lf 1810587) (lf 7379562422871689527354) (lf 1810587) (lf 1810587)) (node (lf 1135043461982748852) (lf 1044942876427747396) (lf 1135043461982748852) (lf 1135043461982748852)))) (node (node (node (lf 11074084997) (lf 9408965512754617893054) (lf 104465953177656) (lf 11074084997)) (node (lf 31338833158153) (lf 878307492533633076) (lf 31338833158153) (lf 31338833158153)) (node (lf 106115557171377) (lf 123156577386536) (lf 106115557171377) (lf 106115557171377)) (node (lf 7986815079) (lf 1144046255204073556) (lf 7986815079) (lf 7986815079))) (node (node (lf 5167489035) (lf 3211569) (lf 5167489035) (lf 5167489035)) (node (lf 6936768500368374268044) (lf 107215269298240) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 13893214411) (lf 1144024268058640456) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 129751499767816) (lf 16846250155) (lf 16846250155))) (node (node (lf 82814444134824463330082835) (lf 3375457) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11289920812058490978322) (lf 6862999522521609830416) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 102762089264516544363790356) (lf 131953878499386) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1657386792662171696) (lf 8560090972305744085012) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 87421577519247) (lf 94568939913232) (lf 87421577519247) (lf 87421577519247)) (node (lf 136351858458792) (lf 8264952079822667284510) (lf 136351858458792) (lf 136351858458792)) (node (lf 761933) (lf 9371864826031473524794) (lf 761933) (lf 761933)) (node (lf 66528440393785) (lf 6567833613938326896676) (lf 66528440393785) (lf 66528440393785)))) (node (node (node (lf 13355786375) (lf 3178765) (lf 130855037943876) (lf 13355786375)) (node (lf 128104447402121) (lf 12885450816) (lf 128104447402121) (lf 128104447402121)) (node (lf 1613893) (lf 8855301938875533361192) (lf 1613893) (lf 1613893)) (node (lf 62129454243913) (lf 122606285127700) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1171471) (lf 3350935) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 1135019269370642508) (lf 16040419495) (lf 16040419495)) (node (lf 130305886822541) (lf 1144046258291196016) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 93467883945996) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 98966046916740) (lf 3309929) (lf 98966046916740) (lf 98966046916740)) (node (lf 31339638464533) (lf 7527109330774125920272) (lf 31339638464533) (lf 31339638464533)) (node (lf 2023635) (lf 123158724870216) (lf 2023635) (lf 2023635)) (node (lf 7986896947) (lf 129752305074196) (lf 7986896947) (lf 7986896947))) (node (node (lf 303139) (lf 94568940027934) (lf 303139) (lf 303139)) (node (lf 9224218816401005428890) (lf 7379535385880762466334) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1585320401457348696) (lf 7527172407557188288576) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9187586568371679461560) (lf 1098981674178215972) (lf 9187586568371679461560) (lf 9187586568371679461560))))) (node (node (node (node (lf 1106053) (lf 9372081034555501134010) (lf 1098981674580869162) (lf 1106053)) (node (lf 6641602578041397330052) (lf 11275624488) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 69823350956063) (lf 9371864810638310735902) (lf 69823350956063) (lf 69823350956063)) (node (lf 1990887) (lf 9298239982621621616704) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499205) (lf 3375389) (lf 110510650499205) (lf 110510650499205)) (node (lf 10994736881380117200906) (lf 16644333688) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13490512007) (lf 9372080988917983051816) (lf 13490512007) (lf 13490512007)) (node (lf 132506789388457) (lf 846754804398145544) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 26939175854093) (lf 3293515) (lf 26939175854093) (lf 26939175854093)) (node (lf 1369155863667154984) (lf 1135039060579942512) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 13893181585) (lf 864790090139303988) (lf 13893181585) (lf 13893181585)) (node (lf 1957999) (lf 747685509006147604) (lf 1957999) (lf 1957999))) (node (node (lf 1261056277933621256) (lf 3277175) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 134702591025301) (lf 9372080975723843518480) (lf 134702591025301) (lf 134702591025301)) (node (lf 761931) (lf 16912449620) (lf 761931) (lf 761931)) (node (lf 139104933028083) (lf 1062947379332612146) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 872488965) (lf 2089087) (lf 8707691962986127622194) (lf 872488965)) (node (lf 31338833174565) (lf 1409091) (lf 31338833174565) (lf 31338833174565)) (node (lf 1581121) (lf 9372080983420424912926) (lf 1581121) (lf 1581121)) (node (lf 6778560549) (lf 9298167931624653324364) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033517067) (lf 3326245) (lf 5033517067) (lf 5033517067)) (node (lf 130303739125925) (lf 1008913531397734458) (lf 130303739125925) (lf 130303739125925)) (node (lf 13490495625) (lf 17047060606) (lf 13490495625) (lf 13490495625)) (node (lf 7315742795) (lf 91268592222216) (lf 7315742795) (lf 7315742795))) (node (node (lf 97316510998665) (lf 3490133) (lf 97316510998665) (lf 97316510998665)) (node (lf 97318390276241) (lf 7527028265980833103888) (lf 97318390276241) (lf 97318390276241)) (node (lf 1080977173958426768) (lf 1135006070466052148) (lf 1080977173958426768) (lf 1080977173958426768)) (node (lf 16040943823) (lf 9002749779680795328532) (lf 16040943823) (lf 16040943823))) (node (node (lf 156136825372684) (lf 3539325) (lf 156136825372684) (lf 156136825372684)) (node (lf 8120639541) (lf 918828892587393054) (lf 8120639541) (lf 8120639541)) (node (lf 1663131) (lf 9150449853951027707962) (lf 1663131) (lf 1663131)) (node (lf 8121147495) (lf 1062977066146562152) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13221601413) (lf 3227907) (lf 134152767569976) (lf 13221601413)) (node (lf 57728186064937) (lf 98966985932852) (lf 57728186064937) (lf 57728186064937)) (node (lf 7121298999747529801888) (lf 139649252048936) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449927719) (lf 9150666047623862812768) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743115) (lf 3227955) (lf 95117487743115) (lf 95117487743115)) (node (lf 8707709974640019669132) (lf 1144021520621748288) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1679437) (lf 1144026467081896012) (lf 1679437) (lf 1679437)) (node (lf 68727060930667) (lf 78074720927756) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 12013723795) (lf 3490145) (lf 12013723795) (lf 12013723795)) (node (lf 837768498751226002) (lf 105562780467216) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 729111) (lf 109964048269376) (lf 729111) (lf 729111)) (node (lf 16175194349) (lf 8560117993903508357140) (lf 16175194349) (lf 16175194349))) (node (node (lf 8191210140627843104910) (lf 13087408144) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 34638576115755) (lf 102265185058846) (lf 34638576115755) (lf 34638576115755)) (node (lf 16980353229) (lf 1008908577555513402) (lf 16980353229) (lf 16980353229)) (node (lf 13872496543863466164280) (lf 96768029491236) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 11208417415) (lf 3162383) (lf 11208417415) (lf 11208417415)) (node (lf 101716168319113) (lf 13690830915) (lf 101716168319113) (lf 101716168319113)) (node (lf 46734412128261) (lf 9298059825442386935848) (lf 46734412128261) (lf 46734412128261)) (node (lf 66527500738633) (lf 1826976) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 43432789794827) (lf 3473729) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819161231) (lf 123151745450051) (lf 12819161231) (lf 12819161231)) (node (lf 61028197556239) (lf 109963242962996) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104396091621) (lf 104463000387596) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 98966046916740) (lf 3244397) (lf 98966046916740) (lf 98966046916740)) (node (lf 11363716797751741530132) (lf 9150422809263519252496) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 2023575) (lf 139651399532616) (lf 2023575) (lf 2023575)) (node (lf 9224480056519836713138) (lf 801730904363253796) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1351843) (lf 10940039198) (lf 1351843) (lf 1351843)) (node (lf 139101174472891) (lf 9297996769550045495326) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101304993) (lf 7600977398250670227520) (lf 15101304993) (lf 15101304993)) (node (lf 8523849851) (lf 846770199574429734) (lf 8523849851) (lf 8523849851))))) (node (node (node (node (lf 1597573) (lf 1711436586065756268) (lf 9002812845468741419056) (lf 1597573)) (node (lf 8412526040113556504708) (lf 900827139132686376) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1432213954964701214) (lf 9298086841542593069086) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 1925315) (lf 9298077857433082495048) (lf 1925315) (lf 1925315))) (node (node (lf 900799099506311300) (lf 3490077) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 15772000427) (lf 16912769148) (lf 15772000427) (lf 15772000427)) (node (lf 40136939708425) (lf 1116991675178090548) (lf 40136939708425) (lf 40136939708425)) (node (lf 136905372803273) (lf 81372987424776) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1225005488064806924) (lf 3457357) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 11216124835161333628944) (lf 1144050657881211000) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 15101173961) (lf 900818887158333492) (lf 15101173961) (lf 15101173961)) (node (lf 69826572574799) (lf 103364831641620) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 221195) (lf 3449251) (lf 221195) (lf 221195)) (node (lf 6936804533563976614036) (lf 7084306415907579953182) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 1007699) (lf 138553498501216) (lf 1007699) (lf 1007699)) (node (lf 139104933028021) (lf 1062950677867495480) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1409392645) (lf 14093884494345342271550) (lf 1098981675117740082) (lf 1409392645)) (node (lf 26940786663433) (lf 131954482970736) (lf 26940786663433) (lf 26940786663433)) (node (lf 175926223028272) (lf 8264952085320225423400) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638241445) (lf 1117005965339295822) (lf 15638241445) (lf 15638241445))) (node (node (lf 13624254603) (lf 3309863) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511141) (lf 1135014320964337722) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012041) (lf 1008908582655885370) (lf 15638012041) (lf 15638012041)) (node (lf 7181262891) (lf 96766150443016) (lf 7181262891) (lf 7181262891))) (node (node (lf 11879456909) (lf 3490135) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 9371702673355143708688) (lf 132503030833297) (lf 132503030833297)) (node (lf 696403) (lf 9298239976024551850036) (lf 696403) (lf 696403)) (node (lf 9372026984762366017742) (lf 6789167512429386874900) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 10551960965571011592206) (lf 3441023) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 8120639529) (lf 1116987276192055326) (lf 8120639529) (lf 8120639529)) (node (lf 6510321749) (lf 8265042167208377647162) (lf 6510321749) (lf 6510321749)) (node (lf 16712130803) (lf 15973220462) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 7231862348606289805445) (lf 3350935) (lf 12752224318) (lf 7231862348606289805445)) (node (lf 101716168335525) (lf 1135014320561684532) (lf 101716168335525) (lf 101716168335525)) (node (lf 869299194036617376) (lf 8264979106917989695528) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15638257831) (lf 9372081019704308629600) (lf 15638257831) (lf 15638257831))) (node (node (lf 112711552868493) (lf 3178809) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468651) (lf 1080973874818842696) (lf 16040468651) (lf 16040468651)) (node (lf 59928551661581) (lf 123156845822036) (lf 59928551661581) (lf 59928551661581)) (node (lf 68727060930637) (lf 792721504743063564) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 5704425491) (lf 3195235) (lf 5704425491) (lf 5704425491)) (node (lf 1089973376418857106) (lf 9664364560) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 778263) (lf 123158187999296) (lf 778263) (lf 778263)) (node (lf 16175194289) (lf 855787293226024980) (lf 16175194289) (lf 16175194289))) (node (node (lf 123705863954577) (lf 900827137522073616) (lf 123705863954577) (lf 123705863954577)) (node (lf 94905178124557991190806554) (lf 113260301500446) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1040479) (lf 8855446063959214129210) (lf 1040479) (lf 1040479)) (node (lf 13872496542763149099064) (lf 9002812838871671652388) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 1140924423) (lf 3375377) (lf 1140924423) (lf 1140924423)) (node (lf 128105521225897) (lf 1335380) (lf 128105521225897) (lf 128105521225897)) (node (lf 125907840344261) (lf 9298077839840896450600) (lf 125907840344261) (lf 125907840344261)) (node (lf 66527500509225) (lf 1540179) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 87420906365067) (lf 3178821) (lf 87420906365067) (lf 87420906365067)) (node (lf 855780697633505422) (lf 138551552344148) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 12322920488879339913230) (lf 123157382692916) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104396091565) (lf 720657313769357326) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 253975) (lf 3285391) (lf 253975) (lf 253975)) (node (lf 101716973740181) (lf 9298023783451228373008) (lf 101716973740181) (lf 101716973740181)) (node (lf 5973385289) (lf 136353133035596) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415253) (lf 801732003874881574) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1351717) (lf 878304192522305566) (lf 1351717) (lf 1351717)) (node (lf 106115557138605) (lf 7600923336363444011038) (lf 106115557138605) (lf 106115557138605)) (node (lf 876645) (lf 9150503900445091135552) (lf 876645) (lf 876645)) (node (lf 8523833459) (lf 846774597621006374) (lf 8523833459) (lf 8523833459))))) (node (node (node (node (lf 1597575) (lf 139104664527069) (lf 101166881374256) (lf 1597575)) (node (lf 10847144904496058220550) (lf 1008913530189774888) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12953575583) (lf 1134993975838146590) (lf 12953575583) (lf 12953575583)) (node (lf 8929278100447367282850) (lf 1008916274136907848) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 900812294115631236) (lf 3440927) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 15772115115) (lf 17047249022) (lf 15772115115) (lf 15772115115)) (node (lf 12101460469257547055112) (lf 13423181896) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 9150666052579048063176) (lf 6125057697579801018376) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 88520417992845) (lf 3440975) (lf 88520417992845) (lf 88520417992845)) (node (lf 16174686381) (lf 86871082516496) (lf 16174686381) (lf 16174686381)) (node (lf 15101173905) (lf 9150503893848021368884) (lf 15101173905) (lf 15101173905)) (node (lf 13503521126143666995278) (lf 1071944682177413140) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10671579275) (lf 3187075) (lf 10671579275) (lf 10671579275)) (node (lf 9002857884217955877012) (lf 756691604454309918) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1007643) (lf 139654083887216) (lf 1007643) (lf 1007643)) (node (lf 9298276040563618513076) (lf 130854501482606) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4630683653) (lf 1148555360443678942) (lf 134152364916786) (lf 4630683653)) (node (lf 57727112241161) (lf 139651064365182) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691421873) (lf 109962437656616) (lf 106115691421873) (lf 106115691421873)) (node (lf 16443547845) (lf 9298276019115222040654) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3244331) (lf 13624500363) (lf 13624500363)) (node (lf 130304812916909) (lf 918839888039215168) (lf 130304812916909) (lf 130304812916909)) (node (lf 5302231115) (lf 109962706190408) (lf 5302231115) (lf 5302231115)) (node (lf 15906726059) (lf 1044938476770623496) (lf 15906726059) (lf 15906726059))) (node (node (lf 11879587985) (lf 3440987) (lf 11879587985) (lf 11879587985)) (node (lf 8855301943827363070096) (lf 1080958478233501712) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1990867) (lf 112162668904506) (lf 1990867) (lf 1990867)) (node (lf 62129856913457) (lf 846773496901402644) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 88521357615255) (lf 1597475) (lf 88521357615255) (lf 88521357615255)) (node (lf 136901614280873) (lf 7084360459103108497438) (lf 136901614280873) (lf 136901614280873)) (node (lf 6241820749) (lf 9371846811632964010042) (lf 6241820749) (lf 6241820749)) (node (lf 17114783975) (lf 6789149506826970382372) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2617368583) (lf 3211529) (lf 15973449838) (lf 2617368583)) (node (lf 97318121824393) (lf 12482797626) (lf 97318121824393) (lf 97318121824393)) (node (lf 614467) (lf 9371783751342576058408) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 882782498349154316) (lf 15503777959) (lf 15503777959))) (node (node (lf 7527046280383705464964) (lf 3162431) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583345) (lf 112161125466188) (lf 16040583345) (lf 16040583345)) (node (lf 130305886871693) (lf 1080987067414872160) (lf 130305886871693) (lf 130305886871693)) (node (lf 13429788191944845590604) (lf 1071944681640542220) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 696341) (lf 3342691) (lf 696341) (lf 696341)) (node (lf 64325255864371) (lf 138548129792016) (lf 64325255864371) (lf 64325255864371)) (node (lf 103367511432038938879508502) (lf 139650862661696) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 1085498367919587504) (lf 9002893894868871446548) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 123156108132496) (lf 1116999919636250640) (lf 123156108132496) (lf 123156108132496)) (node (lf 7010609527555859234970) (lf 136350046027806) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 2089183) (lf 9150666026733141884986) (lf 2089183) (lf 2089183)) (node (lf 136904835801273) (lf 8707691955289546227748) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 1140924421) (lf 3522833) (lf 1140924421) (lf 1140924421)) (node (lf 8560118009301034123428) (lf 15033720928) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 8412634141899923931268) (lf 9298086847040151207976) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136905372803303) (lf 13154017348) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10671497359) (lf 3293509) (lf 10671497359) (lf 10671497359)) (node (lf 1071961176731336846) (lf 139651063988308) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 131405532684431) (lf 139650057355316) (lf 131405532684431) (lf 131405532684431)) (node (lf 130307497500845) (lf 801728704132038670) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 86871553228934) (lf 3457393) (lf 86871553228934) (lf 86871553228934)) (node (lf 99517816152213) (lf 8855446040869469945872) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120967257) (lf 123159127523406) (lf 8120967257) (lf 8120967257)) (node (lf 68727597867061) (lf 801737501433020464) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 88255274414891845003001860) (lf 107212987596830) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 864795044787683500) (lf 9298023791147809767454) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 942115) (lf 9298086860234290741312) (lf 942115) (lf 942115)) (node (lf 16980599027) (lf 855787294433984550) (lf 16980599027) (lf 16980599027)))))) (node (node (node (node (node (lf 90117) (lf 17114816699) (lf 846777896424374314) (lf 90117)) (node (lf 125906229469349) (lf 1144021518340046878) (lf 125906229469349) (lf 125906229469349)) (node (lf 1564735) (lf 8855355976573503766558) (lf 1564735) (lf 1564735)) (node (lf 1876163) (lf 1135012667535818816) (lf 1876163) (lf 1876163))) (node (node (lf 79791760605864921497911300) (lf 3473689) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1342104577679573002) (lf 16107044931) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 6912860231) (lf 9298239969427482083368) (lf 6912860231) (lf 6912860231)) (node (lf 128108608430249) (lf 8559919828922833928200) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7600770206283894702214) (lf 3457353) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 62125695639569) (lf 1135030264486920288) (lf 62125695639569) (lf 62125695639569)) (node (lf 13893214353) (lf 8855274923874838855732) (lf 13893214353) (lf 13893214353)) (node (lf 9298240007368015970476) (lf 12617629710) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1261056277933637652) (lf 3277173) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 134702859493557) (lf 9372026932528314974224) (lf 134702859493557) (lf 134702859493557)) (node (lf 15101272265) (lf 15033172052) (lf 15101272265) (lf 15101272265)) (node (lf 64328208916533) (lf 11812470832) (lf 64328208916533) (lf 64328208916533)))) (node (node (node (lf 1597587) (lf 1139548160517701820) (lf 127555160834096) (lf 1597587)) (node (lf 1035920284480454790) (lf 107214464712756) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 140200551866527) (lf 9150666011339979096094) (lf 140200551866527) (lf 140200551866527)) (node (lf 7315693637) (lf 9298276015816687157320) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3195173) (lf 2885804043) (lf 2885804043)) (node (lf 130304007577771) (lf 102265520816186) (lf 130304007577771) (lf 130304007577771)) (node (lf 128106595147913) (lf 16107536496) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052578913616040) (lf 6494001586253917896712) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10805715087) (lf 3391829) (lf 10805715087) (lf 10805715087)) (node (lf 16174817457) (lf 7600770206279531741200) (lf 16174817457) (lf 16174817457)) (node (lf 16175079569) (lf 1008905279020630068) (lf 16175079569) (lf 16175079569)) (node (lf 17114734831) (lf 6567779561946705330196) (lf 17114734831) (lf 17114734831))) (node (node (lf 156132396138508) (lf 3441021) (lf 156132396138508) (lf 156132396138508)) (node (lf 66524816023605) (lf 810742501530304542) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056403) (lf 7527136375461634375738) (lf 2056403) (lf 2056403)) (node (lf 2023543) (lf 1062957274937262148) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13221568645) (lf 3162371) (lf 107764488110136) (lf 13221568645)) (node (lf 57728185999397) (lf 900827139937992756) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115557171361) (lf 131952670539816) (lf 106115557171361) (lf 106115557171361)) (node (lf 7047274567) (lf 1135043453861691476) (lf 7047274567) (lf 7047274567))) (node (node (lf 1140957189) (lf 3244337) (lf 1140957189) (lf 1140957189)) (node (lf 8707709976289488486564) (lf 1080971125838446656) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772262603) (lf 927853684967718988) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 130851011411976) (lf 15772246187) (lf 15772246187))) (node (node (lf 10134659219) (lf 3408225) (lf 10134659219) (lf 10134659219)) (node (lf 102816485367955) (lf 8264952072126085890064) (lf 102816485367955) (lf 102816485367955)) (node (lf 102762974726248130400632852) (lf 136351925076026) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1657386792662138928) (lf 9002812830075578630164) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 105014031999119) (lf 107213927612432) (lf 105014031999119) (lf 105014031999119)) (node (lf 136352328261800) (lf 8855247890182446678046) (lf 136352328261800) (lf 136352328261800)) (node (lf 1024093) (lf 927843783457488954) (lf 1024093) (lf 1024093)) (node (lf 66528440295481) (lf 6789194542823244169252) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 10134610055) (lf 3195149) (lf 130857453863016) (lf 10134610055)) (node (lf 101716705222821) (lf 13087801408) (lf 101716705222821) (lf 101716705222821)) (node (lf 46734412161093) (lf 7527172394363048755240) (lf 46734412161093) (lf 46734412161093)) (node (lf 66527500755017) (lf 116010289201200) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 43431850270731) (lf 3375425) (lf 43431850270731) (lf 43431850270731)) (node (lf 12819193999) (lf 1144026468625399884) (lf 12819193999) (lf 12819193999)) (node (lf 130306960629901) (lf 1144050656337707128) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 96766418878476) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10000416900) (lf 3342697) (lf 10000416900) (lf 10000416900)) (node (lf 64325255864357) (lf 7600896307069098344464) (lf 64325255864357) (lf 64325255864357)) (node (lf 1728663) (lf 131954818023496) (lf 1728663) (lf 1728663)) (node (lf 16443662515) (lf 130851816718356) (lf 16443662515) (lf 16443662515))) (node (node (lf 319523) (lf 107213927727134) (lf 319523) (lf 319523)) (node (lf 9224227823600260169882) (lf 837756397747126302) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1585320401457348696) (lf 900825484228100160) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1121531562716496056) (lf 12617809956) (lf 1121531562716496056) (lf 1121531562716496056))))) (node (node (node (node (lf 1138821) (lf 2072701) (lf 12617859114) (lf 1138821)) (node (lf 8412526040113757855906) (lf 11274838056) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 69823216705567) (lf 927828390294700062) (lf 69823216705567) (lf 69823216705567)) (node (lf 1892547) (lf 9298276011418640646208) (lf 1892547) (lf 1892547))) (node (node (lf 110512261111941) (lf 3391773) (lf 110512261111941) (lf 110512261111941)) (node (lf 10994736881380117200906) (lf 16643981379) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 13893165191) (lf 12081004596) (lf 13893165191) (lf 13893165191)) (node (lf 136904835899593) (lf 720657313366704136) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 26939175854089) (lf 3342667) (lf 26939175854089) (lf 26939175854089)) (node (lf 1369155862660448272) (lf 1144046255204073507) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 16175079631) (lf 8855301945472603127860) (lf 16175079631) (lf 16175079631)) (node (lf 69826572574827) (lf 765699907515662356) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1269787) (lf 3375481) (lf 1269787) (lf 1269787)) (node (lf 103915996881045) (lf 6641584558137745408030) (lf 103915996881045) (lf 103915996881045)) (node (lf 1007709) (lf 17046683732) (lf 1007709) (lf 1007709)) (node (lf 136905641320629) (lf 11946688562) (lf 136905641320629) (lf 136905641320629)))) (node (node (node (lf 1409359877) (lf 14093884496544902529118) (lf 9002839868166017318962) (lf 1409359877)) (node (lf 22542605918217) (lf 1597612) (lf 22542605918217) (lf 22542605918217)) (node (lf 35738356228145) (lf 11544100904) (lf 35738356228145) (lf 35738356228145)) (node (lf 15906709733) (lf 9298276018015710412876) (lf 15906709733) (lf 15906709733))) (node (node (lf 9597722763) (lf 3162407) (lf 9597722763) (lf 9597722763)) (node (lf 103915460059277) (lf 1080971125435793466) (lf 103915460059277) (lf 103915460059277)) (node (lf 128106595131529) (lf 900822191598796858) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 6789194527430081380360) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731940489) (lf 3539285) (lf 9731940489) (lf 9731940489)) (node (lf 132503030833321) (lf 756683907872915472) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069697327248) (lf 1144013269855010868) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 17114718439) (lf 90169885884436) (lf 17114718439) (lf 17114718439))) (node (node (lf 1279072873453092876) (lf 3359103) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 4362543145) (lf 94568603877406) (lf 4362543145) (lf 4362543145)) (node (lf 2056347) (lf 9298023806540972556346) (lf 2056347) (lf 2056347)) (node (lf 8523800691) (lf 15570567272) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 11074183301) (lf 3252619) (lf 882809993186279486) (lf 11074183301)) (node (lf 57727649128457) (lf 98961684193332) (lf 57727649128457) (lf 57727649128457)) (node (lf 869299194305118384) (lf 7379535391378320605224) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 16040927463) (lf 9298240000213807661152) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787531) (lf 3309875) (lf 112709673787531) (lf 112709673787531)) (node (lf 8707709976289488437388) (lf 918844288233209928) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 59928551710789) (lf 113261241073742) (lf 59928551710789) (lf 59928551710789)) (node (lf 62129722712141) (lf 720657313635139596) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 7748434236364146507923) (lf 3514795) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1089973376486105250) (lf 109960827043856) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 680007) (lf 112163071557696) (lf 680007) (lf 680007)) (node (lf 132507192107185) (lf 8707691946493453205524) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8191210140627843072142) (lf 837759150552727568) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11585104751532957909018) (lf 105563719991326) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138553499295948) (lf 1080966172667183162) (lf 138553499295948) (lf 138553499295948)) (node (lf 13872496543863466033208) (lf 6789203550022498926628) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 13356032135) (lf 3211535) (lf 13356032135) (lf 13356032135)) (node (lf 128105521160357) (lf 13691805772) (lf 128105521160357) (lf 128105521160357)) (node (lf 97926681079912863791333380) (lf 918826688598081576) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 66528037642313) (lf 882802289558454320) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 43432789794823) (lf 3506497) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583335) (lf 123158389325908) (lf 16040583335) (lf 16040583335)) (node (lf 12322920488879339946054) (lf 112162266251316) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 132507057823949) (lf 127552744914956) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12080816260) (lf 3309933) (lf 12080816260) (lf 12080816260)) (node (lf 11363716797751741415444) (lf 9297996761853464100880) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9076798002143725928598) (lf 13690896460) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2007157) (lf 103365100175396) (lf 2007157) (lf 2007157))) (node (node (lf 1368227) (lf 10603749406) (lf 1368227) (lf 1368227)) (node (lf 103916399665325) (lf 9371783745845017919518) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101272225) (lf 918839882737614912) (lf 15101272225) (lf 15101272225)) (node (lf 8389615731) (lf 6789194543922755797030) (lf 8389615731) (lf 8389615731))))) (node (node (node (node (lf 1138823) (lf 1711436586065756252) (lf 97868346441776) (lf 1138823)) (node (lf 1324080283297005574) (lf 918841537642201128) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12953575611) (lf 1008893184392724510) (lf 12953575611) (lf 12953575611)) (node (lf 1925283) (lf 9371864833728054919240) (lf 1925283) (lf 1925283))) (node (node (lf 7379454313395251101828) (lf 3522845) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 102815948431499) (lf 16913031292) (lf 102815948431499) (lf 102815948431499)) (node (lf 57729259986953) (lf 1144013272942362676) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803241) (lf 792721504474628104) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1225005488064806920) (lf 3490125) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 11879686313) (lf 1144052856904466556) (lf 11879686313) (lf 11879686313)) (node (lf 16174915785) (lf 9150485879449511854132) (lf 16174915785) (lf 16174915785)) (node (lf 69826438324303) (lf 882793497827508244) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 483355) (lf 3473785) (lf 483355) (lf 483355)) (node (lf 9002857885867424759972) (lf 7379454321087469649950) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 679963) (lf 139653010145376) (lf 679963) (lf 679963)) (node (lf 136905641205941) (lf 12349341752) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 2483134469) (lf 115457101795695841518534718) (lf 12617924658) (lf 2483134469)) (node (lf 57727649128487) (lf 136352529481848) (lf 57727649128487) (lf 57727649128487)) (node (lf 1441187619047669808) (lf 9371756729744811786280) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443613413) (lf 1135020364117213262) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3326247) (lf 11476787339) (lf 11476787339)) (node (lf 97318390243469) (lf 1144021520219095098) (lf 97318390243469) (lf 97318390243469)) (node (lf 128107668906121) (lf 1080966176693944378) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040960235) (lf 8560117987306438590472) (lf 16040960235) (lf 16040960235))) (node (node (lf 97317584773257) (lf 3539287) (lf 97317584773257) (lf 97317584773257)) (node (lf 106114751733905) (lf 11543904272) (lf 106114751733905) (lf 106114751733905)) (node (lf 942163) (lf 9372062981116543303732) (lf 942163) (lf 942163)) (node (lf 1974385) (lf 93468420816916) (lf 1974385) (lf 1974385))) (node (node (lf 10551960982613777399830) (lf 3473791) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11511308769138242388008) (lf 1144008873956327454) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 6510321741) (lf 8855337977568157040698) (lf 6510321741) (lf 6510321741)) (node (lf 17114800375) (lf 16375873652) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 1006706695) (lf 3514795) (lf 13154877508) (lf 1006706695)) (node (lf 92919941079177) (lf 1144021519816441908) (lf 92919941079177) (lf 92919941079177)) (node (lf 869298094524989600) (lf 8855274917277769089064) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16040911047) (lf 630578720192692232) (lf 16040911047) (lf 16040911047))) (node (node (lf 112711552835717) (lf 3359035) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819243175) (lf 1117002671837872200) (lf 12819243175) (lf 12819243175)) (node (lf 12249124504285601153092) (lf 131952938975316) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 110016824881924623630630988) (lf 801728703997820940) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 46732801122323) (lf 3228003) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 123154966773776) (lf 1482805) (lf 1482805)) (node (lf 974919) (lf 131954281152576) (lf 974919) (lf 974919)) (node (lf 16175177961) (lf 1098981673104474132) (lf 16175177961) (lf 16175177961))) (node (node (lf 123708011454623) (lf 918841536031588368) (lf 123708011454623) (lf 123708011454623)) (node (lf 103916399583387) (lf 10603888670) (lf 103916399583387) (lf 103916399583387)) (node (lf 778271) (lf 9150593969139103825978) (lf 778271) (lf 778271)) (node (lf 136905775554793) (lf 97867541135396) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 40133315338247) (lf 3408145) (lf 40133315338247) (lf 40133315338247)) (node (lf 128104984289417) (lf 688195) (lf 128104984289417) (lf 128104984289417)) (node (lf 112713432342661) (lf 9371864816135868874792) (lf 112713432342661) (lf 112713432342661)) (node (lf 108807751488355205487820840) (lf 1728700) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731956875) (lf 3195205) (lf 9731956875) (lf 9731956875)) (node (lf 1071961176731369638) (lf 139646433132579) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644899552838074382) (lf 131953475846196) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057627309) (lf 81373390077966) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 188423) (lf 3342703) (lf 188423) (lf 188423)) (node (lf 134702591025331) (lf 900799095949033488) (lf 134702591025331) (lf 134702591025331)) (node (lf 8120901717) (lf 138552156323916) (lf 8120901717) (lf 8120901717)) (node (lf 64329148440629) (lf 828753601639153702) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 10773132748219717271556) (lf 900827138461597726) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 139101174472885) (lf 864777995511398430) (lf 139101174472885) (lf 139101174472885)) (node (lf 876647) (lf 9298077853035035983936) (lf 876647) (lf 876647)) (node (lf 8523833451) (lf 9002812839971183280166) (lf 8523833451) (lf 8523833451))))) (node (node (node (node (lf 1204363) (lf 139104664527037) (lf 855787295105073200) (lf 1204363)) (node (lf 1324114368157466630) (lf 1080956277062393896) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 17114341567) (lf 1144001175227105310) (lf 17114341567) (lf 17114341567)) (node (lf 7315726437) (lf 1117002666804412488) (lf 7315726437) (lf 7315726437))) (node (node (lf 1006739467) (lf 3473695) (lf 1006739467) (lf 1006739467)) (node (lf 8633913990596238000266) (lf 864793393975787578) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12101532535098123534344) (lf 13691617356) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 9150666052579048063144) (lf 6493992579054663139336) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 97316511015053) (lf 3457359) (lf 97316511015053) (lf 97316511015053)) (node (lf 12953460905) (lf 6862900443329807499280) (lf 12953460905) (lf 12953460905)) (node (lf 16174915729) (lf 9298077846437966217268) (lf 16174915729) (lf 16174915729)) (node (lf 140203907735787) (lf 1098966279941685268) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 12550660251) (lf 3219847) (lf 12550660251) (lf 12550660251)) (node (lf 9002857885867424645268) (lf 8855193846986918133790) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 104576584825608356753915930) (lf 138555109113976) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 1135043461982863540) (lf 134153036365940) (lf 1135043461982863540) (lf 1135043461982863540)))) (node (node (node (lf 4630814725) (lf 1148555360443547838) (lf 855787295641944120) (lf 4630814725)) (node (lf 31339370061861) (lf 12080930868) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691421857) (lf 112161460944936) (lf 106115691421857) (lf 106115691421857)) (node (lf 16443547813) (lf 1080987063388209236) (lf 16443547813) (lf 16443547813))) (node (node (lf 7453250302387237781643) (lf 3309867) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304007577741) (lf 918841539252813888) (lf 130304007577741) (lf 130304007577741)) (node (lf 7181295691) (lf 1008916279237279816) (lf 7181295691) (lf 7181295691)) (node (lf 16846282987) (lf 12617580552) (lf 16846282987) (lf 16846282987))) (node (node (lf 6493974569610265067656) (lf 3490139) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1466419) (lf 1116987275252531216) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 113262180548666) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 96766955749396) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 88521357615247) (lf 136352529055779) (lf 88521357615247) (lf 88521357615247)) (node (lf 136902151184553) (lf 7379508364282998194206) (lf 136902151184553) (lf 136902151184553)) (node (lf 8389369941) (lf 8855355991966666555450) (lf 8389369941) (lf 8389369941)) (node (lf 1144050661371822310) (lf 8560036937906308562980) (lf 1144050661371822310) (lf 1144050661371822310)))) (node (node (node (lf 9597689991) (lf 3227913) (lf 16376103028) (lf 9597689991)) (node (lf 128104984289447) (lf 13087752250) (lf 128104984289447) (lf 128104984289447)) (node (lf 1614019) (lf 7527136365566029725736) (lf 1614019) (lf 1614019)) (node (lf 9076870068535266164902) (lf 1062926485121818636) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891648401546) (lf 3211583) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040468623) (lf 112163272949836) (lf 16040468623) (lf 16040468623)) (node (lf 15906480325) (lf 1117015864433901664) (lf 15906480325) (lf 15906480325)) (node (lf 13429788193594314358860) (lf 10738565132) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 5704687637) (lf 3178857) (lf 5704687637) (lf 5704687637)) (node (lf 29140480991253) (lf 139647641436176) (lf 29140480991253) (lf 29140480991253)) (node (lf 1827033) (lf 112163608428616) (lf 1827033) (lf 1827033)) (node (lf 1990771) (lf 107762072190996) (lf 1990771) (lf 1990771))) (node (node (lf 123158188531870) (lf 1135014318145765392) (lf 123158188531870) (lf 123158188531870)) (node (lf 9224227824150620029098) (lf 138549069316126) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1826975) (lf 9298239979323086733370) (lf 1826975) (lf 1826975)) (node (lf 1121531563521933528) (lf 9002839860469435924516) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 2751602697) (lf 3391763) (lf 2751602697) (lf 2751602697)) (node (lf 8560081976655523119240) (lf 15033172035) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1026930679425286276) (lf 1080956277062533160) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132506789404873) (lf 15570108499) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 13892722831) (lf 3342661) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176328683662) (lf 1080987068958376032) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8781650092016033906830) (lf 7379535397975390371892) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104127393965) (lf 828750301896310798) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 3825393673) (lf 3482023) (lf 3825393673) (lf 3825393673)) (node (lf 134702322573477) (lf 9150593946049359642640) (lf 134702322573477) (lf 134702322573477)) (node (lf 794713) (lf 131955220676686) (lf 794713) (lf 794713)) (node (lf 66528306045013) (lf 828759099197292592) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 10773348927598900822020) (lf 1008913529518686238) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1135012671898730676) (lf 900806792530427934) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 106994141370981130044981282) (lf 9371873836529263165504) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16980599019) (lf 882808892198256678) (lf 16980599019) (lf 16980599019)))))) (node (node (node (node (node (lf 90119) (lf 16846315707) (lf 101166478721066) (lf 90119)) (node (lf 99517413499013) (lf 878300894658461736) (lf 99517413499013) (lf 99517413499013)) (node (lf 35738356244511) (lf 9150503881753393463326) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876131) (lf 1144019866924777536) (lf 1876131) (lf 1876131))) (node (node (lf 92918464454791) (lf 3490073) (lf 92918464454791) (lf 92918464454791)) (node (lf 1342130966965346338) (lf 16107724912) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 5302181895) (lf 9372026945722454507560) (lf 5302181895) (lf 5302181895)) (node (lf 136905372803301) (lf 76974940848136) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1187857) (lf 3539273) (lf 1187857) (lf 1187857)) (node (lf 62126769446929) (lf 1144037463741677664) (lf 62126769446929) (lf 62126769446929)) (node (lf 15101190345) (lf 9150422829054728552500) (lf 15101190345) (lf 15101190345)) (node (lf 9298226494919463764140) (lf 134149948997646) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10330573028832359645192) (lf 3342709) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 101716973625493) (lf 9298275985030361579536) (lf 101716973625493) (lf 101716973625493)) (node (lf 16711950553) (lf 16107044948) (lf 16711950553) (lf 16711950553)) (node (lf 112434676557187077582389300) (lf 103366039699506) (lf 112434676557187077582389300) (lf 112434676557187077582389300)))) (node (node (node (lf 7158066364012550996100) (lf 9335178535360133824700) (lf 134152230699056) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1409059) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 9372026940224896368670) (lf 17114325151) (lf 17114325151)) (node (lf 7315693605) (lf 9372081006510169096264) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3227941) (lf 5033287691) (lf 5033287691)) (node (lf 103915460059301) (lf 107214866645050) (lf 103915460059301) (lf 103915460059301)) (node (lf 14564270277) (lf 16644407416) (lf 14564270277) (lf 14564270277)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227))) (node (node (lf 11879456911) (lf 3424597) (lf 11879456911) (lf 11879456911)) (node (lf 16174686353) (lf 92368640737296) (lf 16174686353) (lf 16174686353)) (node (lf 1080987069697327304) (lf 1080962874132299828) (lf 1080987069697327304) (lf 1080987069697327304)) (node (lf 16175194319) (lf 6789140490831622602772) (lf 16175194319) (lf 16175194319))) (node (node (lf 1279072873453092876) (lf 3473789) (lf 1279072873453092876) (lf 1279072873453092876)) (node (lf 3825639465) (lf 11544018974) (lf 3825639465) (lf 3825639465)) (node (lf 1728667) (lf 7600923351756606799930) (lf 1728667) (lf 1728667)) (node (lf 8121147507) (lf 1071964474192019524) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 127555697705016) (lf 10000375941)) (node (lf 57727112224777) (lf 918841538447507508) (lf 57727112224777) (lf 57727112224777)) (node (lf 106115557105825) (lf 136350717116456) (lf 106115557105825) (lf 106115557105825)) (node (lf 7047274535) (lf 1144050653250650196) (lf 7047274535) (lf 7047274535))) (node (node (lf 5167521805) (lf 3309873) (lf 5167521805) (lf 5167521805)) (node (lf 8707655931444491223180) (lf 1135012670153392192) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13758980235) (lf 1080976072298594380) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 720654015100207116) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403094675) (lf 3440993) (lf 10403094675) (lf 10403094675)) (node (lf 133603213615283) (lf 9150395787665754980368) (lf 133603213615283) (lf 133603213615283)) (node (lf 729159) (lf 138550948364346) (lf 729159) (lf 729159)) (node (lf 1657386792527921200) (lf 97866467393556) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 8191075032088930599054) (lf 878300893047848976) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1116998273120764072) (lf 9150395795362336374814) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 15101305037) (lf 9298086856935755857978) (lf 15101305037) (lf 15101305037)) (node (lf 66528306077753) (lf 846773497975144484) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 11208351879) (lf 3244301) (lf 134155988795496) (lf 11208351879)) (node (lf 97318121808009) (lf 13423370312) (lf 97318121808009) (lf 97318121808009)) (node (lf 46734143692805) (lf 900812290088566824) (lf 46734143692805) (lf 46734143692805)) (node (lf 66528037642341) (lf 127554087092307) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43431850270727) (lf 3408193) (lf 43431850270727) (lf 43431850270727)) (node (lf 16040583339) (lf 113262784577614) (lf 16040583339) (lf 16040583339)) (node (lf 8707854107422429315212) (lf 102266661453876) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104127639725) (lf 101164465455116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 12080816274) (lf 3178861) (lf 12080816274) (lf 12080816274)) (node (lf 64325255864341) (lf 8264979093723850162192) (lf 64325255864341) (lf 64325255864341)) (node (lf 2023623) (lf 136352864600136) (lf 2023623) (lf 2023623)) (node (lf 16577880243) (lf 134150351650836) (lf 16577880243) (lf 16577880243))) (node (node (lf 352291) (lf 810737553727979550) (lf 352291) (lf 352291)) (node (lf 106115557187765) (lf 8855274911780210950174) (lf 106115557187765) (lf 106115557187765)) (node (lf 193520556818524) (lf 9150485886046581620800) (lf 193520556818524) (lf 193520556818524)) (node (lf 1121530463204868280) (lf 127554355527716) (lf 1121530463204868280) (lf 1121530463204868280))))) (node (node (node (node (lf 1204357) (lf 68727732084845) (lf 6789203556619568693296) (lf 1204357)) (node (lf 8412490009117514285188) (lf 13087604776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1432179870104240158) (lf 8855364983772758523934) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1892515) (lf 9372081002112122585152) (lf 1892515) (lf 1892515))) (node (node (lf 110512261177481) (lf 3440925) (lf 110512261177481) (lf 110512261177481)) (node (lf 12550774955) (lf 16644595832) (lf 12550774955) (lf 12550774955)) (node (lf 8486430125394151096454) (lf 98967589912628) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 6051198663690790535176) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 26939175837705) (lf 3375437) (lf 26939175837705) (lf 26939175837705)) (node (lf 1369155863667154960) (lf 1144046259834699888) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 15101190289) (lf 9150449850652492824628) (lf 15101190289) (lf 15101190289)) (node (lf 69826572574823) (lf 792721505279934484) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253979) (lf 3408249) (lf 253979) (lf 253979)) (node (lf 134702859460757) (lf 92369580261406) (lf 134702859460757) (lf 134702859460757)) (node (lf 761883) (lf 131956428636256) (lf 761883) (lf 761883)) (node (lf 139104664576181) (lf 103366442352696) (lf 139104664576181) (lf 139104664576181)))) (node (node (node (lf 2483101701) (lf 14093884496544902398014) (lf 101167015591986) (lf 2483101701)) (node (lf 57727112241189) (lf 112163273670732) (lf 57727112241189) (lf 57727112241189)) (node (lf 1441187619047669808) (lf 98967321215016) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16443580645) (lf 9372081008709192351820) (lf 16443580645) (lf 16443580645))) (node (node (lf 10403029131) (lf 3211559) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884139) (lf 1116994970222805027) (lf 130304812884139) (lf 130304812884139)) (node (lf 15638143177) (lf 918836590108311610) (lf 15638143177) (lf 15638143177)) (node (lf 8255299691) (lf 846773496096096264) (lf 8255299691) (lf 8255299691))) (node (node (lf 97317584773261) (lf 3359063) (lf 97317584773261) (lf 97317584773261)) (node (lf 106114751766673) (lf 8264898028930557345808) (lf 106114751766673) (lf 106114751766673)) (node (lf 1080987069697294480) (lf 8855446060660679245876) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16040911055) (lf 6567788569145960087572) (lf 16040911055) (lf 16040911055))) (node (node (lf 156136825323532) (lf 3383707) (lf 156136825323532) (lf 156136825323532)) (node (lf 66524816023593) (lf 1008900885134966814) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956932425629850) (lf 9371810782835944980538) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8523800679) (lf 1071986464424575084) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 13221666949) (lf 3293443) (lf 1044939579771912254) (lf 13221666949)) (node (lf 57728185999369) (lf 107214463991860) (lf 57728185999369) (lf 57728185999369)) (node (lf 869299194305118368) (lf 7527109343968265453608) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16577798375) (lf 9298276029010826690656) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552835723) (lf 3326259) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879669927) (lf 109964249694280) (lf 11879669927) (lf 11879669927)) (node (lf 42336231399437) (lf 1117005968829251662) (lf 42336231399437) (lf 42336231399437)) (node (lf 68726792478797) (lf 7231790286609372577804) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 1220629) (lf 3539297) (lf 1220629) (lf 1220629)) (node (lf 1089970077883973778) (lf 112159850332176) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 974931) (lf 113262583201856) (lf 974931) (lf 974931)) (node (lf 16175194345) (lf 9002839851673342902292) (lf 16175194345) (lf 16175194345))) (node (node (lf 8191210140077751713934) (lf 864780748316999696) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11585104751532957843482) (lf 109961766567966) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 794719) (lf 1116994970223018042) (lf 794719) (lf 794719)) (node (lf 113643491687329514818043960) (lf 846774597486788644) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 7305658333200028598407) (lf 3244303) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 128104447385737) (lf 13826023502) (lf 128104447385737) (lf 128104447385737)) (node (lf 97926681115941660810297348) (lf 8855355982071061905448) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 66528037642281) (lf 14161412144) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961376916589078724614) (lf 3522881) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 131954482479188) (lf 16040386703) (lf 16040386703)) (node (lf 12322848423038629232654) (lf 113261777895476) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 132507057823917) (lf 129751768203276) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 1237015) (lf 3342701) (lf 1237015) (lf 1237015)) (node (lf 103916265447603) (lf 9371783738148436525072) (lf 103916265447603) (lf 103916265447603)) (node (lf 1777753) (lf 123158993305676) (lf 1777753) (lf 1777753)) (node (lf 68727597867123) (lf 1098968479770247204) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1400995) (lf 13087522846) (lf 1400995) (lf 1400995)) (node (lf 139100906021045) (lf 7379562407478526738462) (lf 139100906021045) (lf 139100906021045)) (node (lf 1013431976714764448) (lf 8265060184905422045248) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 8389615723) (lf 8560081975002093977638) (lf 8389615723) (lf 8389615723))))) (node (node (node (node (lf 1204359) (lf 1711436586065690716) (lf 846777896827027504) (lf 1204359)) (node (lf 1324114368224616482) (lf 107213658685480) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 106115691405471) (lf 1080950779504394270) (lf 106115691405471) (lf 106115691405471)) (node (lf 1990851) (lf 927851480038883400) (lf 1990851) (lf 1990851))) (node (node (lf 900812293645844612) (lf 3359007) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 129205167038635) (lf 17046683683) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259970569) (lf 12483657786) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789159081) (lf 1044923083607834632) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1225005488064790536) (lf 3359055) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 12953460909) (lf 774706006990241808) (lf 12953460909) (lf 12953460909)) (node (lf 13758963857) (lf 9371846808334429126708) (lf 13758963857) (lf 13758963857)) (node (lf 69826438291535) (lf 1044923084413141012) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3959676955) (lf 3506553) (lf 3959676955) (lf 3959676955)) (node (lf 9002857885867424759956) (lf 7527028273677414498334) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1007691) (lf 136355548954736) (lf 1007691) (lf 1007691)) (node (lf 139104664461493) (lf 104466222415934) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 4630618117) (lf 140204578889967) (lf 107764085456946) (lf 4630618117)) (node (lf 31338833174537) (lf 138551552737404) (lf 31338833174537) (lf 31338833174537)) (node (lf 175926222979120) (lf 102265856147496) (lf 175926222979120) (lf 175926222979120)) (node (lf 15906676933) (lf 1144027563506171982) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3162411) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577765) (lf 900825489529700416) (lf 130304007577765) (lf 130304007577765)) (node (lf 8560262138234951729288) (lf 1116994973712973882) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 101164197019656) (lf 16846266603) (lf 16846266603))) (node (node (lf 10805715081) (lf 3359067) (lf 10805715081) (lf 10805715081)) (node (lf 132504104607913) (lf 837764098355052560) (lf 132504104607913) (lf 132504104607913)) (node (lf 679955) (lf 105565599039546) (lf 679955) (lf 679955)) (node (lf 62129856946281) (lf 6567833605142233874452) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10551960982613777399822) (lf 3506559) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115288703145) (lf 98966650126366) (lf 106115288703145) (lf 106115288703145)) (node (lf 8389402717) (lf 9150485882748046737466) (lf 8389402717) (lf 8389402717)) (node (lf 16712130791) (lf 6494001601647080685604) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 2617319431) (lf 3547567) (lf 15570796648) (lf 2617319431)) (node (lf 128104447402149) (lf 12482723875) (lf 128104447402149) (lf 128104447402149)) (node (lf 1597507) (lf 9150422822457658785832) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 14161084424) (lf 16040911015) (lf 16040911015))) (node (node (lf 774698310208405636) (lf 3391803) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879637135) (lf 1135017070347386952) (lf 11879637135) (lf 11879637135)) (node (lf 12249052438445024641036) (lf 136350985551956) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 13429788193594314408036) (lf 103364831576076) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 172037) (lf 3260771) (lf 172037) (lf 172037)) (node (lf 31339638579237) (lf 131951059927056) (lf 31339638579237) (lf 31339638579237)) (node (lf 581655) (lf 136352327729216) (lf 581655) (lf 581655)) (node (lf 132507057856689) (lf 12617678868) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 123708011454609) (lf 107212048072720) (lf 123708011454609) (lf 123708011454609)) (node (lf 138001394393259) (lf 123155906297886) (lf 138001394393259) (lf 138001394393259)) (node (lf 1843423) (lf 9298167921729048674362) (lf 1843423) (lf 1843423)) (node (lf 136905775456441) (lf 846777896021721124) (lf 136905775456441) (lf 136905775456441)))) (node (node (node (lf 2751537159) (lf 3440913) (lf 2751537159) (lf 2751537159)) (node (lf 128105521160329) (lf 1597524) (lf 128105521160329) (lf 128105521160329)) (node (lf 1026932878649893058) (lf 927833887852838952) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 108807456308923179341512744) (lf 1540191) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365063) (lf 3227973) (lf 87420906365063) (lf 87420906365063)) (node (lf 1071953479747289230) (lf 139648916504660) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 16040714383) (lf 136351522422836) (lf 16040714383) (lf 16040714383)) (node (lf 139104127590605) (lf 738678309348737038) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 10671546515) (lf 3375473) (lf 10671546515) (lf 10671546515)) (node (lf 103915996995749) (lf 9298059812248247402512) (lf 103915996995749) (lf 103915996995749)) (node (lf 729173) (lf 139651667968076) (lf 729173) (lf 729173)) (node (lf 68727597867109) (lf 11141382182) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10773348927599102173218) (lf 918841536971112478) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 139101174472877) (lf 8855301933377975222302) (lf 139101174472877) (lf 139101174472877)) (node (lf 942183) (lf 927847081992372288) (lf 942183) (lf 942183)) (node (lf 8523833403) (lf 8560118003799113007142) (lf 8523833403) (lf 8523833403))))) (node (node (node (node (lf 1335435) (lf 1139548161054703836) (lf 1044938479454978096) (lf 1335435)) (node (lf 11342766215) (lf 1080971124227833896) (lf 11342766215) (lf 11342766215)) (node (lf 140200686117023) (lf 9150593953745941037086) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258181) (lf 1135017065582329928) (lf 7047258181) (lf 7047258181))) (node (node (lf 2885787659) (lf 3490079) (lf 2885787659) (lf 2885787659)) (node (lf 97318390292645) (lf 900827140340645946) (lf 97318390292645) (lf 97318390292645)) (node (lf 12101532535098123517960) (lf 13825835086) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 8855486620552901755048) (lf 846766899026231304) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9731956877) (lf 3490127) (lf 9731956877) (lf 9731956877)) (node (lf 11879653521) (lf 7084261372214724771856) (lf 11879653521) (lf 11879653521)) (node (lf 16175079625) (lf 927840484922605620) (lf 16175079625) (lf 16175079625)) (node (lf 16175194347) (lf 10738630676) (lf 16175194347) (lf 16175194347))) (node (node (lf 12550627475) (lf 3375485) (lf 12550627475) (lf 12550627475)) (node (lf 1515577) (lf 9150341752166807830558) (lf 1515577) (lf 1515577)) (node (lf 1810635) (lf 139654620758136) (lf 1810635) (lf 1810635)) (node (lf 1117027414004498612) (lf 1540256) (lf 1117027414004498612) (lf 1117027414004498612)))) (node (node (node (lf 9463472261) (lf 1148555359906676926) (lf 1098981675520393272) (lf 9463472261)) (node (lf 26940786647049) (lf 12080144436) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691389105) (lf 113260972589096) (lf 106115691389105) (lf 106115691389105)) (node (lf 15369543845) (lf 1117015860944044116) (lf 15369543845) (lf 15369543845))) (node (node (lf 1155085) (lf 3326251) (lf 1155085) (lf 1155085)) (node (lf 103915460010125) (lf 927847087293972544) (lf 103915460010125) (lf 103915460010125)) (node (lf 5302214667) (lf 1080973873275338824) (lf 5302214667) (lf 5302214667)) (node (lf 16040943819) (lf 107761266884616) (lf 16040943819) (lf 16040943819))) (node (node (lf 1204243) (lf 3539291) (lf 1204243) (lf 1204243)) (node (lf 11289668610479358230546) (lf 1144008873016803344) (lf 11289668610479358230546) (lf 11289668610479358230546)) (node (lf 64327135043605) (lf 12482936890) (lf 64327135043605) (lf 64327135043605)) (node (lf 1657386792662171752) (lf 6789203541226405904404) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 88521357582479) (lf 878288798419763216) (lf 88521357582479) (lf 88521357582479)) (node (lf 105565532881064) (lf 7527082316872943042590) (lf 105565532881064) (lf 105565532881064)) (node (lf 761941) (lf 9150503897146556252218) (lf 761941) (lf 761941)) (node (lf 2039929) (lf 91270471270436) (lf 2039929) (lf 2039929)))) (node (node (node (lf 10134560903) (lf 3293449) (lf 127556503011396) (lf 10134560903)) (node (lf 101716168335497) (lf 12885426211) (lf 101716168335497) (lf 101716168335497)) (node (lf 1630403) (lf 864783493069537320) (lf 1630403) (lf 1630403)) (node (lf 1908841) (lf 9395920908) (lf 1908841) (lf 1908841))) (node (node (lf 918828891447050372) (lf 3244351) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819194023) (lf 1080976073842098252) (lf 12819194023) (lf 12819194023)) (node (lf 13758931085) (lf 1144037462198173792) (lf 13758931085) (lf 13758931085)) (node (lf 139104396091627) (lf 90169349013516) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5704425477) (lf 3211625) (lf 5704425477) (lf 5704425477)) (node (lf 64324987412517) (lf 7084387473004291375120) (lf 64324987412517) (lf 64324987412517)) (node (lf 2023641) (lf 113263120072776) (lf 2023641) (lf 2023641)) (node (lf 8255348851) (lf 9003056024455457079316) (lf 8255348851) (lf 8255348851))) (node (node (lf 1008911880453079184) (lf 1144021517400522768) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 9224227824150620029082) (lf 139648580960286) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843297) (lf 9298276008120105762874) (lf 1843297) (lf 1843297)) (node (lf 1121531563521933496) (lf 101166076067876) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 4899086345) (lf 3375385) (lf 4899086345) (lf 4899086345)) (node (lf 8560118009301034123400) (lf 15033983072) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1026932878448541828) (lf 8855446054063609479208) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 132506789404841) (lf 720652915320127496) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 10671480971) (lf 3375433) (lf 10671480971) (lf 10671480971)) (node (lf 1450033) (lf 1117015865977405536) (lf 1450033) (lf 1450033)) (node (lf 13893214409) (lf 7527109350565335220276) (lf 13893214409) (lf 13893214409)) (node (lf 9298240007368016167116) (lf 1071944681774759950) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3825377289) (lf 3506545) (lf 3825377289) (lf 3825377289)) (node (lf 134702322573461) (lf 9298167898639304491024) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901705) (lf 136353267253326) (lf 8120901705) (lf 8120901705)) (node (lf 66528305913909) (lf 103365905481776) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 99517413531813) (lf 1080971123556745246) (lf 99517413531813) (lf 99517413531813)) (node (lf 1135012671898730668) (lf 8855337962174994251806) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 1892581) (lf 1008911876090396736) (lf 1892581) (lf 1892581)) (node (lf 16980598971) (lf 12617826342) (lf 16980598971) (lf 16980598971)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 16846250171) (lf 1044938479052324906) (lf 77978150488493595035746308)) (node (lf 125906229502117) (lf 11274616867) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823350956091) (lf 9298077834343338311710) (lf 69823350956091) (lf 69823350956091)) (node (lf 1925351) (lf 8855446067257749012544) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454789) (lf 3522841) (lf 92918464454789) (lf 92918464454789)) (node (lf 1342130965958639626) (lf 16643981347) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893181639) (lf 9298275998224501112872) (lf 13893181639) (lf 13893181639)) (node (lf 132506789388489) (lf 720654014831771656) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9346855575561) (lf 3244363) (lf 9346855575561) (lf 9346855575561)) (node (lf 1369129474381381648) (lf 1117024662070427760) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 16174932169) (lf 9371783757939645825076) (lf 16174932169) (lf 16174932169)) (node (lf 9298240007367613317292) (lf 738678309751390228) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 1261056277933637640) (lf 3252619) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 134702591025317) (lf 9372062961325334003728) (lf 134702591025317) (lf 134702591025317)) (node (lf 16711885001) (lf 16643981396) (lf 16711885001) (lf 16711885001)) (node (lf 112434528969722038816768052) (lf 1044932980823097394) (lf 112434528969722038816768052) (lf 112434528969722038816768052)))) (node (node (node (lf 1089541) (lf 1139544861982818492) (lf 846777896961245234) (lf 1089541)) (node (lf 26940786663461) (lf 1409187) (lf 26940786663461) (lf 26940786663461)) (node (lf 1144019871287689374) (lf 9298275992726942973982) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7852564549) (lf 1135019264605585484) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885902347) (lf 3309861) (lf 2885902347) (lf 2885902347)) (node (lf 95119232770189) (lf 1008908582051905594) (lf 95119232770189) (lf 95119232770189)) (node (lf 15638012101) (lf 16912842876) (lf 15638012101) (lf 15638012101)) (node (lf 7449976939) (lf 8560036922513145774088) (lf 7449976939) (lf 7449976939))) (node (node (lf 88520417976457) (lf 3473749) (lf 88520417976457) (lf 88520417976457)) (node (lf 106114751766697) (lf 7084306408210998558736) (lf 106114751766697) (lf 106114751766697)) (node (lf 1008919579920498832) (lf 1116991671688134708) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 17114718443) (lf 846766899831537684) (lf 17114718443) (lf 17114718443))) (node (node (lf 156136825372692) (lf 3506557) (lf 156136825372692) (lf 156136825372692)) (node (lf 66524279119913) (lf 837764099294576670) (lf 66524279119913) (lf 66524279119913)) (node (lf 2056395) (lf 864793388674187322) (lf 2056395) (lf 2056395)) (node (lf 8523817079) (lf 13154648132) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 11074117765) (lf 3195139) (lf 130854232637496) (lf 11074117765)) (node (lf 31339370061833) (lf 98961684070435) (lf 31339370061833) (lf 31339370061833)) (node (lf 106115288670369) (lf 138549740404776) (lf 106115288670369) (lf 106115288670369)) (node (lf 7986864231) (lf 1144052852273938516) (lf 7986864231) (lf 7986864231))) (node (node (lf 9887797105876965343236) (lf 3162419) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707709976289488486540) (lf 1135014321366990912) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8634004080183119200394) (lf 1117004869317623884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1941613) (lf 846754804666581004) (lf 1941613) (lf 1941613))) (node (node (lf 12013707411) (lf 3473761) (lf 12013707411) (lf 12013707411)) (node (lf 133602810945683) (lf 102264245534736) (lf 133602810945683) (lf 133602810945683)) (node (lf 974937) (lf 139650460008506) (lf 974937) (lf 974937)) (node (lf 132507192107241) (lf 846777894947979284) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 8191210140627843104918) (lf 10939924496) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1531963) (lf 9297969747952281223198) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 9371873833230728282170) (lf 16980386013) (lf 16980386013)) (node (lf 13872496543863466164312) (lf 8560081973902582349860) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 13355835527) (lf 3293453) (lf 134156257230956) (lf 13355835527)) (node (lf 128104984289445) (lf 13690830883) (lf 128104984289445) (lf 128104984289445)) (node (lf 55531042086981) (lf 9150485872852442087464) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454227529) (lf 1310803) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 43432789811215) (lf 3440961) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419471) (lf 123151745450019) (lf 16040419471) (lf 16040419471)) (node (lf 1695823) (lf 105565196386356) (lf 1695823) (lf 1695823)) (node (lf 130307900154029) (lf 12617613324) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 98966046916740) (lf 3195245) (lf 98966046916740) (lf 98966046916740)) (node (lf 64324987297813) (lf 8855274904083629555728) (lf 64324987297813) (lf 64324987297813)) (node (lf 1630359) (lf 138551887888456) (lf 1630359) (lf 1630359)) (node (lf 16846315699) (lf 792723705108496420) (lf 16846315699) (lf 16846315699))) (node (node (lf 417827) (lf 10603487262) (lf 417827) (lf 417827)) (node (lf 106115557187757) (lf 9150422816960100646942) (lf 106115557187757) (lf 106115557187757)) (node (lf 193520556818520) (lf 9298059838636526469184) (lf 193520556818520) (lf 193520556818520)) (node (lf 2056315) (lf 134151425392676) (lf 2056315) (lf 2056315))))) (node (node (node (node (lf 1335429) (lf 14020088513050675347548) (lf 846774598292095024) (lf 1335429)) (node (lf 8412526037914533249156) (lf 878307491728326696) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1432213955031851066) (lf 9150512888952648220702) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 1990891) (lf 8855355999663247949896) (lf 1990891) (lf 1990891))) (node (node (lf 756683911430455428) (lf 3473693) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 11611234443) (lf 16912449571) (lf 11611234443) (lf 11611234443)) (node (lf 1646665) (lf 1080962878159061044) (lf 1646665) (lf 1646665)) (node (lf 128108474212521) (lf 8781316786604770230280) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 1224988445433233416) (lf 3391821) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 11216124835161333628944) (lf 1135043458626453624) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 16174932113) (lf 9298023803242437673012) (lf 16174932113) (lf 16174932113)) (node (lf 62129856897103) (lf 828750302298963988) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 221203) (lf 3424633) (lf 221203) (lf 221203)) (node (lf 134702322458773) (lf 6862945487022662680606) (lf 134702322458773) (lf 134702322458773)) (node (lf 680011) (lf 136354475212896) (lf 680011) (lf 680011)) (node (lf 139104933028069) (lf 1044936279357980728) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4630585349) (lf 14093884496544365527102) (lf 1044938479589195826) (lf 4630585349)) (node (lf 31339370061863) (lf 13087637588) (lf 31339370061863) (lf 31339370061863)) (node (lf 175926223028280) (lf 810740297540993064) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638241477) (lf 1080977167783460942) (lf 15638241477) (lf 15638241477))) (node (node (lf 11476770955) (lf 3227943) (lf 11476770955) (lf 11476770955)) (node (lf 130303739125901) (lf 1135009371618508858) (lf 130303739125901) (lf 130303739125901)) (node (lf 14564270217) (lf 102266124795962) (lf 14564270217) (lf 14564270217)) (node (lf 7449960491) (lf 8560081958509419560968) (lf 7449960491) (lf 7449960491))) (node (node (lf 10805715085) (lf 3424599) (lf 10805715085) (lf 10805715085)) (node (lf 132504104607917) (lf 8855193839290336739344) (lf 132504104607917) (lf 132504104607917)) (node (lf 1080987069563076752) (lf 9150593965840568942644) (lf 1080987069563076752) (lf 1080987069563076752)) (node (lf 17114718415) (lf 91269397528596) (lf 17114718415) (lf 17114718415))) (node (node (lf 1302559) (lf 3408255) (lf 1302559) (lf 1302559)) (node (lf 8120705081) (lf 1080958479173025822) (lf 8120705081) (lf 8120705081)) (node (lf 1810525) (lf 900822185693216826) (lf 1810525) (lf 1810525)) (node (lf 13798732086666477846630) (lf 15839002732) (lf 13798732086666477846630) (lf 13798732086666477846630)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 1098982775300456510) (lf 13221798021)) (node (lf 97318121824421) (lf 1116999922052169780) (lf 97318121824421) (lf 97318121824421)) (node (lf 869299194305052832) (lf 837761895305265192) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15638257863) (lf 9372063005305799114848) (lf 15638257863) (lf 15638257863))) (node (node (lf 95117487743109) (lf 3522869) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879669903) (lf 1008916280780783688) (lf 11879669903) (lf 11879669903)) (node (lf 59928551710733) (lf 1144027566593523790) (lf 59928551710733) (lf 59928551710733)) (node (lf 62129722662989) (lf 81373255860236) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 172051) (lf 3162467) (lf 172051) (lf 172051)) (node (lf 8929061900174174208146) (lf 113259361976336) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 679959) (lf 12885590080) (lf 679959) (lf 679959)) (node (lf 132507192074417) (lf 101165002326036) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 106113677910161) (lf 878307490117713936) (lf 106113677910161) (lf 106113677910161)) (node (lf 11585104749883086422042) (lf 112160789856286) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778319) (lf 1135009369000935482) (lf 778319) (lf 778319)) (node (lf 13872496543862660726840) (lf 8707664933691781955620) (lf 13872496543862660726840) (lf 13872496543862660726840)))) (node (node (node (lf 1122313) (lf 3293455) (lf 1122313) (lf 1122313)) (node (lf 101716705222793) (lf 688163) (lf 101716705222793) (lf 101716705222793)) (node (lf 97926681115943859833552900) (lf 9150503887250951602216) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 62129453998121) (lf 14161477688) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961593089371192508422) (lf 3547567) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 136352529055828) (lf 16040583311) (lf 16040583311)) (node (lf 12322920488879339945998) (lf 12080283700) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 139104396091597) (lf 130851279847436) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 188435) (lf 3162479) (lf 188435) (lf 188435)) (node (lf 101716973740197) (lf 8855301925681393827856) (lf 101716973740197) (lf 101716973740197)) (node (lf 6510288981) (lf 131955086458956) (lf 6510288981) (lf 6510288981)) (node (lf 66528306159701) (lf 11007164452) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1466531) (lf 837756396002107422) (lf 1466531) (lf 1466531)) (node (lf 139100906021037) (lf 7527136360068471586846) (lf 139100906021037) (lf 139100906021037)) (node (lf 843877) (lf 8855355995265201438784) (lf 843877) (lf 843877)) (node (lf 8389615675) (lf 96768163708966) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 1335431) (lf 1711436585663037532) (lf 8560118009296671146032) (lf 1335431)) (node (lf 10847144904496058220550) (lf 1008898686447255592) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 140200686117051) (lf 1116979577060229150) (lf 140200686117051) (lf 140200686117051)) (node (lf 1597603) (lf 9150512912042392404040) (lf 1597603) (lf 1597603))) (node (node (lf 900812294115631238) (lf 3408159) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12550758539) (lf 17046683715) (lf 12550758539) (lf 12550758539)) (node (lf 12101532535098123534404) (lf 12886310976) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 136904835670185) (lf 10738532360) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 79724190736521) (lf 3408207) (lf 79724190736521) (lf 79724190736521)) (node (lf 11879686289) (lf 6641539514444890226704) (lf 11879686289) (lf 11879686289)) (node (lf 16175079629) (lf 918833285667848244) (lf 16175079629) (lf 16175079629)) (node (lf 13503584177088541573222) (lf 1062937482922655764) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671579283) (lf 3539321) (lf 10671579283) (lf 10671579283)) (node (lf 9002839869819446395028) (lf 7600815249972386922526) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 614427) (lf 138554572243056) (lf 614427) (lf 614427)) (node (lf 1135043461982863588) (lf 127555966599272) (lf 1135043461982863588) (lf 1135043461982863588)))) (node (node (node (lf 2483200005) (lf 140204578824383) (lf 127555295051826) (lf 2483200005)) (node (lf 57728185999399) (lf 139649520787582) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691421881) (lf 105564391079976) (lf 106115691421881) (lf 106115691421881)) (node (lf 15906676901) (lf 9298167932724164952142) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3195179) (lf 11476885643) (lf 11476885643)) (node (lf 103915728511117) (lf 900827140743299136) (lf 103915728511117) (lf 103915728511117)) (node (lf 1663051) (lf 1144016571477246010) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 855787292420718600) (lf 15906726091) (lf 15906726091))) (node (node (lf 11879456905) (lf 3391835) (lf 11879456905) (lf 11879456905)) (node (lf 132504104607889) (lf 918828891647868944) (lf 132504104607889) (lf 132504104607889)) (node (lf 1728707) (lf 109963645616186) (lf 1728707) (lf 1728707)) (node (lf 62129856946225) (lf 6789194534027151147028) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10551960982613777367054) (lf 3539327) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 136902151184565) (lf 6862999530218191224862) (lf 136902151184565) (lf 136902151184565)) (node (lf 794717) (lf 9298059835337991585850) (lf 794717) (lf 794717)) (node (lf 17114783987) (lf 6567788577942053109796) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 1543626759) (lf 3178761) (lf 15839232108) (lf 1543626759)) (node (lf 101716705222823) (lf 12483584058) (lf 101716705222823) (lf 101716705222823)) (node (lf 565315) (lf 9297996775047603634216) (lf 565315) (lf 565315)) (node (lf 16577781927) (lf 87970326142988) (lf 16577781927) (lf 16577781927))) (node (node (lf 918813498284261508) (lf 3506491) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468647) (lf 1144024269602144328) (lf 16040468647) (lf 16040468647)) (node (lf 12249124504285601153036) (lf 139649520484436) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 13429734148749317144652) (lf 1062937482385784844) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 434197) (lf 3309923) (lf 434197) (lf 434197)) (node (lf 31339638579221) (lf 136349106503696) (lf 31339638579221) (lf 31339638579221)) (node (lf 974871) (lf 138551351017536) (lf 974871) (lf 974871)) (node (lf 16175145137) (lf 104463537258516) (lf 16175145137) (lf 16175145137))) (node (node (lf 105563922088080) (lf 1080971122617221136) (lf 105563922088080) (lf 105563922088080)) (node (lf 138001260109995) (lf 131951999451166) (lf 138001260109995) (lf 138001260109995)) (node (lf 1827023) (lf 9371954898024021098554) (lf 1827023) (lf 1827023)) (node (lf 136905641238713) (lf 8560118002699601379364) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 4899020807) (lf 3457297) (lf 4899020807) (lf 4899020807)) (node (lf 6789194545579406164104) (lf 15033172003) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 918844288368394372) (lf 9150512894450206359592) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108807751456828358694338600) (lf 1827004) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 9731956871) (lf 3260741) (lf 9731956871) (lf 9731956871)) (node (lf 1071961176731369614) (lf 139646433132611) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 131405532717199) (lf 138550545711156) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104127590573) (lf 792721504877281294) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10671546503) (lf 3408241) (lf 10671546503) (lf 10671546503)) (node (lf 103915996995733) (lf 9371864802941729341456) (lf 103915996995733) (lf 103915996995733)) (node (lf 6510288969) (lf 13825114190) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867093) (lf 11409817642) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10773348921001831055364) (lf 89620801552414) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 139100905971885) (lf 9150449838557864919070) (lf 139100905971885) (lf 139100905971885)) (node (lf 843843) (lf 9150512907644345892928) (lf 843843) (lf 843843)) (node (lf 17114833147) (lf 101166210285606) (lf 17114833147) (lf 17114833147))))) (node (node (node (node (lf 1597579) (lf 1139548161054703804) (lf 12617908272) (lf 1597579)) (node (lf 15503532199) (lf 1116999921246863400) (lf 15503532199) (lf 15503532199)) (node (lf 12819325087) (lf 9298167906335885885470) (lf 12819325087) (lf 12819325087)) (node (lf 7047258149) (lf 1144024264971288648) (lf 7047258149) (lf 7047258149))) (node (node (lf 5033271307) (lf 3522847) (lf 5033271307) (lf 5033271307)) (node (lf 103915728511147) (lf 918841538850160698) (lf 103915728511147) (lf 103915728511147)) (node (lf 13490512069) (lf 1409108) (lf 13490512069) (lf 13490512069)) (node (lf 9150634525732254580904) (lf 8560027915313891016712) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 88520417992841) (lf 3539279) (lf 88520417992841) (lf 88520417992841)) (node (lf 16174686377) (lf 7379409277394614468624) (lf 16174686377) (lf 16174686377)) (node (lf 15101141137) (lf 9150512901047276126260) (lf 15101141137) (lf 15101141137)) (node (lf 140203907735783) (lf 6125057704176870785044) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12550627467) (lf 3391869) (lf 12550627467) (lf 12550627467)) (node (lf 35737953542185) (lf 9297915704756752678942) (lf 35737953542185) (lf 35737953542185)) (node (lf 2056413) (lf 139654889193596) (lf 2056413) (lf 2056413)) (node (lf 1135041812513980596) (lf 12751994942) (lf 1135041812513980596) (lf 1135041812513980596)))) (node (node (node (lf 10000343173) (lf 1148553160883421374) (lf 12617973816) (lf 10000343173)) (node (lf 57727649128485) (lf 13087703092) (lf 57727649128485) (lf 57727649128485)) (node (lf 106115691389089) (lf 11274977320) (lf 106115691389089) (lf 106115691389089)) (node (lf 7449944167) (lf 1144037459110920276) (lf 7449944167) (lf 7449944167))) (node (node (lf 1140957195) (lf 3178801) (lf 1140957195) (lf 1140957195)) (node (lf 130303739076749) (lf 105564055699520) (lf 130303739076749) (lf 130303739076749)) (node (lf 99740291179273090748661770) (lf 1117002670294368328) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 127552476479496) (lf 16040943787) (lf 16040943787))) (node (node (lf 3422724115) (lf 3318163) (lf 3422724115) (lf 3422724115)) (node (lf 11289920815357093109794) (lf 98965710602256) (lf 11289920815357093109794) (lf 11289920815357093109794)) (node (lf 102762974726248130400632900) (lf 123157785346106) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992432) (lf 846774596413046804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 105014166282391) (lf 878294295977984016) (lf 105014166282391) (lf 105014166282391)) (node (lf 136352328261812) (lf 810734799982854174) (lf 136352328261812) (lf 136352328261812)) (node (lf 8389369933) (lf 9298077849736501100602) (lf 8389369933) (lf 8389369933)) (node (lf 66528440393833) (lf 846770199440212004) (lf 66528440393833) (lf 66528440393833)))) (node (node (node (lf 11208302727) (lf 3326217) (lf 129755526299716) (lf 11208302727)) (node (lf 128105521160359) (lf 12886237248) (lf 128105521160359) (lf 128105521160359)) (node (lf 1663171) (lf 8265006128515753967656) (lf 1663171) (lf 1663171)) (node (lf 66528037642343) (lf 14161117196) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828891648401540) (lf 3309887) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11476983951) (lf 1117004870861127756) (lf 11476983951) (lf 11476983951)) (node (lf 15906480269) (lf 1117024660526923888) (lf 15906480269) (lf 15906480269)) (node (lf 132507057873101) (lf 91268860657676) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5704687637) (lf 3228009) (lf 5704687637) (lf 5704687637)) (node (lf 64324987412501) (lf 7379535378184181071888) (lf 64324987412501) (lf 64324987412501)) (node (lf 1777815) (lf 13422461000) (lf 1777815) (lf 1777815)) (node (lf 7852679219) (lf 127553281785876) (lf 7852679219) (lf 7852679219))) (node (node (lf 123158188531856) (lf 878294296917508126) (lf 123158188531856) (lf 123158188531856)) (node (lf 9224227824150619963546) (lf 7084387480700872769566) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1585320401457348696) (lf 9372062984415078187066) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1121531563521802424) (lf 1044938478649671716) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 40134926016521) (lf 3408153) (lf 40134926016521) (lf 40134926016521)) (node (lf 8560118009301034107016) (lf 16107044899) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1630279) (lf 9150593959243499175976) (lf 1630279) (lf 1630279)) (node (lf 136904835915977) (lf 6493884492663606050824) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10671480967) (lf 3408201) (lf 10671480967) (lf 10671480967)) (node (lf 35737416572945) (lf 1135030259721961507) (lf 35737416572945) (lf 35737416572945)) (node (lf 15101190349) (lf 837768492375031860) (lf 15101190349) (lf 15101190349)) (node (lf 9298240007368016167084) (lf 10738581518) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 1261038683465875464) (lf 3178869) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 103916265447589) (lf 9371954874934276915216) (lf 103916265447589) (lf 103916265447589)) (node (lf 729161) (lf 138552290541646) (lf 729161) (lf 729161)) (node (lf 68727329300565) (lf 1062946279820984368) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 125905692598437) (lf 1134996726899245086) (lf 125905692598437) (lf 125905692598437)) (node (lf 1135011022429913260) (lf 9150485867354883948574) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1925349) (lf 1080969471202066496) (lf 1925349) (lf 1925349)) (node (lf 17114816755) (lf 846773498377797674) (lf 17114816755) (lf 17114816755)))))))
set_option maxRecDepth 524288 in
private def p40297 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20828ebc5b70af602c40c191d5928a474e4c88880a0cf1b4483351d18f6a1ec430c51cf9342267c40a51cd8b8e472e3fe8820a24f449c0d95123a24626aa4c0c987130146c620391b0a393176c20f9078a36317442db91b0a38f176420e81c70b5620ea8e2c57b0b9a06548d281b2a38720043ff8618a38314e43ff8768a37f17342f045e58b6a17344a085e4a37b02f40d451bb835202f409d51b9929625228dbc5c9236b1acc3a39108a367051c1a451b18af646142f151af8326069a8d6c1832357069c8d4d12f10fd469e0c68171223e06ca8d2d08b0305468e0b89166a343176421280998e4620fa04bc097001202628cfc5d9084a20ea8cec5c7104144de3429136a33722544d688e308612146325862b10a1466606d80c51dcd465e2a485e2a32b1c9c3958618a3271e2c3c98618a3231c8c41c51898f6617643c4878f0fee46228c7c159227f14c489f518d8c5a1e7a8c5c7ef1025462641c871b0e3e18628c3c5d1230d45262e89148a30f178c4a089ad229322544d59148a2a717448a9514b8b86452a8a7c5750a62453a8c2c42f230725244a588eaa2a345444915181928245fe4d689aaa2fb041c0d2517b8ffa45e62e486ef104545de0cd85db20f20f740ba834ca2eb057c8aa5173928241da8a5c409229545c641689ab135a45be471842ea2a716d48909153133e151c4d089430bc545b62ea9140a2d726844cf5169a146150a8b3c5d3080a06540d95165934624942a151639252252c4d38812a2c3031403e8e7ca2bf12748aec92322b7268447f5159a12a41da492c991124945562de853122a9455e1fe879107f145562b78543214641da8a9c5d10fd24484416899f22a326844d7514f8a86060c8a6c923134221fa8a5c5d10fd244844cf89a1112e26bc8a4c1b30aae20b28a3c4211075451640187b30bb2105c41d51439246268444b51418b0a44b289fc543227b24944c8888d034d44ee3258838a273204c2f19095a12a267a89bc7b30bb219e430c88010e3620e289ac0e7022544ce3c4878f0c3122764a5889ca263425c0d3512f9342222a896c5c70bd944ae3e591299292252c4ca5127885e449644a9123935a238a890c7e91025447e0d3911d912a446e4d6888883ef00ec0fb48ab875e16040c34659810622ac4cc88568caf196432b856aa23343dc3b180230c3101ae0f5865900d5445e1488618a22b2654889c94b110944461468400a21f0e041e2510d8c561a6a885c62d0d3544263158700a20f07b405782ab0535441635c80af055e0a6a881c30721a7434c45140df8c66208206dc0db0016037a880c7550c56194412d869aa1ff1abc87ec0a3050d43ee2c386970fc143e686088a0a1ef07bc1b98763069923e649f88f8a1eb1c1c45044d989b2138c2d646d98d561b6236ac7350da912262448024a1e7115c29e846ca1e310145da506d9146434c184498583de41b2428c7470d3901ae03582228fcb21444c247dd8fba15743f2495f930e257a877c19f033a0092876c41307b1218e4cd8862a1d7172441050e9917222bc10b48439086001a10ac1e30c920852873c109060d4396455899921c722fc1834847908e001a870c6370dfd13864c3896888fb116c270847c9193115c313853d08dd231e4cc88c6910f061c42ac855110d209e464898711711b56353863f0daa17ec4b28999129d207e40f859f104d019e033856aa1bf116c23e50dd80d615aa86dc64b0d39436647b898392e2260a86bc6d50612434c4b3484583ce23c442288c70681212e04e82871172212c4648340a1ab07a402382bd0411434635581e521a122d645a899911e1434e4cd88c0a1a3027426886d712ca211445a828692db21444b64707933222aa144c09d09a21c1c144495992ca1b5a457c84b115d194e2fd885112b113e622e806709f2194c24650cf8d6a1adc2d650cd8612432e4558999117d432645688b7933622da19ec13f067921868608860a18f116c027863d08f1431622d804f0c7a11ea861c1e3042943064cc88b490cf24fc43350bf930e23d285ec763069d42ee0f4804f0c7a083285cc969114b261c45250b78c4a00dc0fd50b58d8602e414d49539096254c2fd47078dae22d44cc89648e071c0c2ff8706842f079402c8216a16721c4858c9ad1129308e3b1837b0f391af602a86bc97fb09f413b86310d312eee3b1862d0f2d1a8e3518b9317fe19b45fe490392f6240a5cecbbb178a19ac5e146a38d462e743358b9a8d4719bc3388c228d431a8c2fe86a0a15f08cc1138e9ea15b17542c285eca15702bc15080d4a1531aec39850a7900e201430c50a58332009235ec64504311aee35e86bb0b59428e4a190a19342248a84fc5bd0a8242760d2909b924a264444650998b6e06942f09097911642564d08942923b12e426a485390a624722a8c5570aa220b2849c7fd051a0fbc1ef5091900620f2847cea31d5608dc757508d830e422e44a89ad10f9422641683db913a252c4da43d583260f2a1e9c3d50b5902de1e980b705350f661ed85ab07b1421e0ba8197039942160ff868f04f1420e3168698a1030e8c217507f8dc641f637a8618a0f71b9437b8618a0f3066c0e350778b9a15bc2d885e2a0eb35541d08cf4a0e71734838c57b0bcd41be2d985df8b9a02c62bd85de815b02b405885aca0db051c1a6506b83c207da834c04501ad) (ReplayFast.packedGroup 6 0x174c6628c8f0b82055c8d3525782ae443e94384349923324464b9263236e171c2ea818d035e1ff492b92cf24fe1574887914719c5443e64891b724c606bc2e38c97031a495c3fe92cf24fe160c350855d18564a442ea914719c24b2c66b866d0ed605648228f5f221e208293fc5d5185617b40eb8139026a147c350927f197e337c040866f1d5d49fe3508c2b252249fc65e86710786405a967cc2b0602328a92bcc2b2522102492b830102e2486292bc89519bd32466158c9724c646dc2e385d5035e1474964855d0ada324494887fd24ae0fb4410876b255e4b2e9138cd6a4af4a443fe92cb24ae100c41d8ce319ae05c40ab92cd8b7a1df48a752cba55e324a92bc18d24ad32466158c9725223242964c5d50bda148c0eb4c91a36e171c9318c970ffa30ac64883ed10421dac44a922719a9324661592c9112a3242964c409112a174c66a81570b7a469a90cc5d324314b1e2ab87cea58b44bc47252c38d66482a93fc66d204521d693f81131202264443a52c188c6417295bc5bd24a94ace48a8870a473170491c51b7a36e328292ed1fb19a146de2bd9263192e4afc0c6925d18564acc95b87fd1952499c20191b70b0e495e2e98c9901020eac0b89257030d46de3fe87b30bb220e43ef87db077a0fb494a91b7103d4afe20492b0a57b07a41c952bb8fc6193c2b552b98f661f7a95bc79119154ace95987fd19524ad62109266a56716dc0c685d30812465c1cf52a982be069a94dc39325360e5289fc15f227d49769548ca0912b10243d383ad0ba605c42c0925d11292136003893f10994abe3fe92aea5534aa465252b18b6e06348edc5d323b50e7e1cf842ea55705c40c152a9992e498c2e991f91292252c4ca87fd18564aa495585d9075a15e465183010cda496c3e784030f4620ea955c3ad194632a4180840924b54aa69318c97185606bc95481dd0ba647e44a4894b132a15e43fe92ab19524abe210928aa4fb100c93e52ad8e8e207a955c3ad0f4e1f3c338852119314aa661583ad1f264a5c1e252a780f6061a952cb3d018a3322951cb33018a326a950c531029a150a94fc9431342222c0d4529d88064a2a94dc04b04194a660a680bd03494a5e1f68f9ca51f44bc439528d9206220a935c98f132249aa931d263251a2e9293bc5c124ed49ee3e7871124f6264a494c94b125121e64778878a51b30ac64b83ab251924564d68914a51b171c94692950baa45040e88c9718560ef49478b32a52b1ff41f6879110414a3664b8c2b251a4a461d68ca4a51b325c20f928d03a24a42947d293251e0ce2948cb3307864a4c9488338a52730ac17f9018a52330ac947c51d012e01ec75a528d8b8e175483c855f0bd9062618082ff167105fe0c4854902fd4a2e2ec927ca51316642c581a6a50f060c942d1d311cd4a0e298857302be1df42de8542a5030314088527f8ce215f403f91838902126a840c5cd23f2460c840527d8e4620f293dc74324f325ec4bc5277818a06b293ac55f0ad21f7a939c5c90dde2072938c7b50cf21f6a932c56b0fb61a442465263a4c649945d2526f8cda1f3a936d1f90602497a92dc5cd24b549ae4738434a4d31e544125265884617643fe92650ad220ea933c5d90f6620ea931cca9192e2e9420f8ca118560eac2e8926324cb066c2ed907923ba0732931c16d23ae056464f52618aea47ea904d20920e1423e7f6824d211d497e4a4894b11d610d292ec9ad11c6262c43e84330f9e092c0c3525ba41247e292cc7ef0f4e492a92bd08b036549560ac81a6a24f174c8935253820e06a2915d22b133d44962028171085e44948b35251a2d62392927c5c302ae479c926d1a90305492e20590898ba24222918c581246149262c085c30a6205643bb8543248f485c3e551718ba245c2922c76b1041487e2988159243d490e31d8618a4831de489c523f80fa48f6335849aa477064c8f35239818a069291bc323089548d63b5881ea46713042d6512b8af241dc3be912aa3ef17342da87e923ed225644a89ab0366166441649238b76248a918c183222a1f2a917c17d022548b60af85bd0efa44fa7ccc7111f3148ae4d0898ca45322444a589a692471fa43d385310ae61ddc49152278b7a05640b8914ea44b1de440951e9a3d21f1a844d089036548062ec9200a447167c2d083dca44314c490fc7770a8548762e185810eee463a90dc7a7080e45c290cc1b3224a10ca7d4c66b0da23ea2891d1230861248e2a18923125226844a5898d135e269c3e3882b0e6a203a90bd0a11319485619b8452a27317342bc85b5227123564d088d4a42714c4231853ea42326343e5520f8e4e482a8b4c5310b6241dc3be9168a41b45fc4c5492d935a24b42ac520b8f6e1ee430c5209a30610ca476c8ef11d9481e4d9891b92f6246a902c1590eee453a901c597035148063fb883aa3ff01f40c351fd860a10d28fdc15903053b5e0628ed6a3f315e42db85e2a3ef20b48c085e2a3eb176c2119078a3e715f48f8c66b0f9d47be328869ca3db01f424d51eb8ff220828f4c5530935472e1f491caa3cf055c0d351e58aaa06028f1c07d03014526318820aa23706343f4840b034e446c8a451e1a23626aa8efc5db23bd17862bb85e0a3bf105483c51dd81f2077a8cbc8e311d626b44a588951292465c0d951db816205c44a681b3113f23bc44f51d98b56)) (q (ReplayFast.packedGroup 6 0x20433892e8995f170c89f4cab8fde44e2647d1ab02fd267e0b8925892f316041d880810ce222560c391150f9d22161e18f928e7f1e9c3f485c30ef21cfa440c7a70fd2170c2b987770e7f1f2c4c6855b9342267c409442d931a1f1a1cfcc2b191e325c4428caf073e16142c38cba873f156c1cf87f7195e499c3d985d910720b643848403110a325c6478c2b075632f4180842d11d225ec4bc88810b8e1cfc8ab8791077a4052445c51903ad1cfe3ed881d0cba1b1c39f48819856325c657839f07561fdc9338403191e156c4428cbd0602220421688e51342222c7418cd091030eac6588895085a239c4c88881195532f666c925d196532be442839f0ab6325c6478c2b252232bc6628cbd060232fc21a88e71322263c8a44cbf99b6160c65f4cbd99b2160c65e4cc5992e30ac9488c8f0ab60e7c4428caf0326331418084352362239c4c8898f0bb2452466d8bb11cfe44b28d8c171080a449a8a4cc2b06024a443fb85d90cda16043e787a3107620e416c83c3203139fe4428cdb0ab6074419c8e7ea0e3174c0b881b29cff221466d8c2b192e4a440e88e7f16753a0e2de8159235d33166158c8f192e156c1cf8885195e4a442ec8cd9225a331419c8b391cff0f0c9494cafa52232d4659866d0602160421a88e71322263c44087cf0aae47ec6574885873e156c64b8c8f110a30aa65eccd31cfe32f2442c7f7110a499c20185cd075641c490483ab0fee499c2018301084a2ebc0b88e83238941c62e68cb306024822442c88522924a442e69070a29316dc2e68cdf23f2250c4d0888b235e3a0e0ac8cd2910b32d41d6888499c307a48a449ab8f221f7a442c5cd196a49b4659439f8ab6325c6478c2b1d060e7c2c28587110a32ea1cfcc2b192e0eac64b8c2b191e156c670839f195217443fa840723624974180842d22e2238c47385570a8e26b44c889ab110220bc38891fb030e020465c85051995497696b8cc5167201ec4a48cd2998b074428f8baf198a32f28d8ccd9060210b48b888e70aae151c4c8888124b933861cf8cb319620c041d5843511ce26444408895195705fc03d8081166a147c655439fa3620eac2e6839f19c241c61809070a36317346598301075641c692f90709d074a4474191b119c63384180866d0b0210d44738991131e22043e7855723f6335a8d8d2910fea101c90d8cdf060210b48b888e70aae151c4c8888123f63352741d291196a32cc180858124d63a0a8c8c7fb0ff21862741ccb3196e19b43d387ce9203264448045418a6205648d7909b0a81337695687dc997732ec6588cd1175b02041d58948910b0eac5d6455b8ab64b2c64b8c8f1856337428e8ca107562212740c6e925c5337664b8c8f18560eac5d68cdd1d02325c61584071d06325c61583ab0a46145c59982ff00f610b4474897b10ee4a8c08a4e83875632ec040894919a1337664b8c2b191e0eac8d88bad975a3a041cfc407073d2eb62e68cab075602048388945132222040bf889582b232ba442cc95110a0e7c6544885880e32a21cfc7f5073e151c8b8455b992e323c61588950ab6157444287f7232122162b688850b064a44741927d175a337293ec5cd0b6e0e7c6718cd723f205648b3c94d235e224e47788929d074a446588caf02b241dc4a28991110205fc03d85211669221644292911d02486c65fccbf1cfe3352740ccc119ae39fe04089498b7a05640bf91a9235d2216948856d196a32dc65587a7010219c43e78caf132a05644a5888502fd225664b8c8f1856225497392e50a3a4a444a48cdd19622eb690d8cda92933254948894919c615ec1cf49498b6e17348fc921b1286268444591af02b2335a44acc2b192e4a446478e7f112a25247408cbb19622eb4662c57f010205c40c3908b22cd25263fb927d198a32fa44ac949112a4b54740c5c72591225665a8cb7112a2e9a73fd2df1856323c64b894925224b4496a85230a2e025c06d8e7f1676331c03d80c507863a0273fc0db2436330459e92a5010219c417f8e830eae39fa96ad2dd19754b466158949236332ac65880810a46145c04b8b3501b64b446564949a5224b544a491b119c525262e6857923f20e7c4a489451982252c4c880810ce2265444092e9a58e061a96ad2d519554b9e28e8ca0a5cb49f465252e38dba186293ec5cd0fee176493e529d8fee4a72970c7f70bc54b7e3fb884aa43717443fa921aa5bb336c66e86710afa0eb43d387f5080e4b6e3e7898b25b326b42e889ab10594b5e2ea912ca4fb0eb48fc8949129623ac93e842e998b17342bb85e30f4632941d691f90ce24b4a425c5d90e4633122f1c5d923210e7e0c985b70b9a1fd420385e31282250c4a489ad1342252c46989ab111623ac1e583cd105a20bc8d781a9073e079c09f87610d5e212a96ac5770b9a32d465b83ad23f219c43d392d3a2521f3a968c0c51d094b3e1ce87dea5971fdc95ac5d90f664642943c6ef103d49fe2db92638fea064c2059187a30e46de2a48547211121d603f8874a35b15e43fa840b230d450605e84d6998b109441e4c918a621502647cc2b0ffa498c0d7818d236e17542e38c97192245042c2929503ae4b2428f851902720eac6478cc502e249fc20192671926332466081570b8215fc8d6527f82e2063490c4cc58ffa0c0495a8ce0991f30ac1d58409191e0c041de9018991f) (q (ReplayFast.packedGroup 6 0x491c2a153618e1220aa9afc40b20e14d760248478a6b7456c407535989d6481c415535782e2039c0c09355a3a6267a9a9c569038d4d4624080e726a2267a8ebd1d70a854d46480849aa3cb240424c449d893a126c29e91e4a69f16ec0ad87810a854d362aa8186a697169c27253498d8e1d629a3c0bd09c94d1626b8911111d467e3fb919ea687016c048532d8f4e4cb2935d26b01214d06212933f900620ea99ec91b11354cee0ad914ea67346442d652a18ed64a8299ac54303021dac2aa93350fb94cde3f4882aa66b197424d53338752060c998c5570f954cbe34b87dca65b1c44415532b8b8244bc48781a50b2e1352994d14d02fd4c9e941877d248d4c962ca882aa64716644165321852e0f7a98fc9af22d647e239fc58107521cfa98ec6a70c3619d436b894f12b94c6e3f493198f4e20aa98bc19b03994c5601f8090a627006c0b053118c121e5a8aed15d0a7d267e44c8919133d25de48789770e814c3e2aa84988d771e9c41644f78d7613dc263530da3222082985c7a723ed4c2624084eca60f24d44ae51e98cd647a2982c73909354bfe97f8920a13b170c0ac909d19754c0e0b8818d03614c062db91bf031a250497fd0b10361447688e81b0a5fb46048df52fb88c632442698911124d4be664890a1128646fa65ec5b908c632f4648485389d61cf4429897ca47b120491e52f782ea009297ac7a725e71fa441652f1a512204a977c42524f94bb638484f0a5d7161c34b9119a23212d2974c9a310251e8632e87e08f371e84300879aa42315d43bb85bb0a86453c850855724214b9e83590d306214b962cb84eca14746fc8518542a5c705d40a552dda2ba126296ac6c7103d4b463fb883ca15f17040ac926108c642ba967c84d126d15663e08558a59718bc23c526d8e6a13aa92bd1d3125e16049639260a3f3170c8c551e78b02056465d91d7a29a06028eac6d10e7946b64628306a34f1afc14d5197a252179a8c7c7f7107144fe25c84eaa23744bc4b151198aca1f8287ec4d30b2a205285bc9ad018d42be8a68c9091a3210c468509f8b2e069a84cc71109d51ebe31784748bf71ebc2fd49ad9092219242cc083108e21624d0d1d520e50186030856a921b1b4426984eb122a24324cfc5cf24d9266e1d092568513188c14449998b7a44fa4c8c5c32235263e2e691d69313174c8d349878b7a463a4bdc5cd232d25ce298909e92e3173484c496f832a267a4b3c1952359258e2e191e692af07bc88c41f78c5207da4aac5cd23f125460f190fc929708c4857433d83ce0cf235ec2390d7923be0f090b6836b174c0da421383c6084a2f3c5cd0bcd0d060f38340867f079c19f421b83c6086a143c1e5050d0a0e0f28282850b0794142428b83ca0a2a235c45708d511b622b846c88df115c23741f583c207d20fdc1e103f513b62e784ec8a8714c42a1453f8a6214fa416c5d1105906c62e981b0836f174c0db482f8ba220ba415c5d1105520ce2e8883289e7173c27944f18b9e13c2275c5cf09d513be2e784ee83f307840fc41f383c207ca467c8ef119d24c64a58930920f252c483489192962242424c9871091216e4c3885a926b266c49a48479336211a479c99b11e5228e4cd88a2929f266c4b3491192f6244243bc97b10ed24264c88908925f26444c7490b9342242a0a0c9a10281243e4d0890e91c326b449748d3935a234a427c8e1109d24fe4708972927b23844b148fb91c223ea25fc93f097d21be49f886e90bb24fc42e47af92e21eba49cc9991271210e4cc8842927726644b748d993322362434c99910d11ebe4c487ae8bf725542fd4939929e17ea49bc9570bf524d64a885fa8b3724f42cd49339272166a498c93b0b3524be49a859a921724dc2cd455992661562484c92f0ab1241e4988558897f242425f487b920e12fa427c90b097d050643d8140800f213c00348499092001a956c7a724971fd40ca924aa527191410cc1e3043117862e685e08367174c0d948318ba220c289dc5d922754a463fb928aa36707bc8d9512d8bb244b2464c039119143fe0f290fe984718ec61150bd83de42f2848c5d9212108460f48210841f07a4107447588b611d223dc45b08f51da629c8768816f07b405b414b8a76052a105c1e9041508360f4820c841307a4104422383d6088a2f6c5d50bd9131e22f84c688ef116c23b447988b611e2246c45d09190a6e0f6829a89f7175c27d48418bb2210241cc5d9107120f62ec883c869f07bc1a7435183de0d421a6c1ef06990d260f78348869707bc1a541cb8bb6072a0e2c5db038941e62ed9078838f176c0e341c98bb6072241dc5d9107520fe2ec883ea4fb1fdc93351c18f6e4702882c1ed220942d60f690b4a10f176c84341cd8bb6073204cc5d908060262936c1b10b2e13b2935c01502cd49762bd80b18b9a061c8ea80b0a4b31a443ed521f807a023a904c135012d47ee304869aa2771ee489d51c58dba482a66cc78119b123d62e1914689c3138447a51b18b8646ba657c781195d45964d389139296244a66cc5310b8633628adc929134d455e240891d0932456c48751498ed64b3a8a3c18d034d4456318869ca02b1ecc65f4e7f8fd2170c4094cd99026057c8b24cc58fbe1f8c3c59136997f17644019146997b457424b40f5a42e1f32078c0f101ea009265dc5810b86487a658c5810762) (ReplayFast.packedGroup 6 0x105441687f519294f060628970a25705641ce93e10aae4f0465290772256251464591d3076a4f5c0bf53e182b2263a99ad42527c2073c0ac85bd16664cd4a20876b214551063ee869119314f86a1294410ed64f845d2544182b21f7432e86930d2219e43428c2b144e28ac64c9191010249cc8af8c9aa84b05642de839d077630aca1293c100f6504ea09817ea84b16f49309413a3a625148df53cb9386328a8c4c07b191d2ece9df89c319463284a1692df195127865d989e113c646229dfc9c3192e4efc9e553f58eee1f2a9dfcca3277e329a99ac07d266a17829dfd42519a232843f481590b7a41dca0b8cd9128625149df90a11202474c2a1876b27ea1f7432e86930d2230ac5998c9900f612729fac3b719154f2e9e58c96a7c306344c353cba84a3284653815920ee250c89791b1192a451465453658eee204a4e1c9c3193d4bfe8fc916b112d270e64b89c3282545f60b8818d0aea05642de91d70a86248449590b1112645f40d852a58972427647088889387270c84e51438ed64b5288ec57125f5270e0e981d50e66270c59ecba50aea05642e385bd02e22ccc59e8c9900fa475c0c0876b23a6472c44c93e09387074c4e18ba4999f171c97f49c383aa270c5998ccf0fee32a2667c1710aea05642e385bd167a326403e91d70ed61df44108cc987e6322a59ec171031a510428281a5167a3272660c3f31041270e4e089c319492cf6073911c938705c40c6857502b216f40ea89c3199e4a9466481a512e6118c4448cc1216214149e581b0938749f49b284030ed606cc8a185429383171c0ea89c113862cec59e92ff8b0a4fd284ec1d303aa51145998ba5194e05c40c6909d1976479c08392fea88b074c0ea8ca526db2e942ba81590b7a06340b88b33288a069444691d3124a060c0c0854300f601f43b58c2b19320e749b65445966651069518511193213fc03e94411939510e181901e999f144466084ff00fa333ca20c48126ad504ea098c9ea87f055c1d4898ea87b031405f943b88d623ec003537d808e035204fc45722fe16f429881930fea0694470882b006a027c266937c90f7254c43d537d8e221c2c9be5439928644bc0ac85bd07d246bc64a54378f221f72a18c62b103d4d9693e843f08761f7440f862b103e1fdc3d98821107217249b25413992e504c668942f039e32842de907712864284a18943582b2150aa18c76b20ee250c487912f0b7a0564a1881a6a867197417e8744a863165c0c98c9507d2472c40f85c90d8e4a8c26b8c9aa85f3284a16d4171749504ea099425193d50ae08084faa85322f414354278ca601c400354259942329c83b8943214232ec6525413a826327aa0fc4f50a5950763f48cd8a827504c6688ca1192e4efc6538159192e507c8a2941ca83f16f40ac9073128644bca0f81a6a84724e4478541f8b7a056483989432142150c3b8934f225e46c4648862708ae25048bf8c970b3228945998c8b19520edca0f855723ee20ac386870b126a508646d840ca83f16f40ac9073128642842a1876b128a474c4c7818100f601f4615936d1931438635c90e0a827504c64f513182b216f4898541d9942329c64a941ba362506684b9072a82f0564a0ac5bd20e6250c8979146a82705642de818d194244c68989072a8234cf4278540f87ca4fe2a05d40b103d46263fb91890f6649f441c843f08763372a06c3450c314cd64a18945214224048e99334a54f0ec4953540b8eaa1f72a04c45f0b59501e3bb9138a80b0ed413e5403866a112aa00c723107d4ffe20b93fd8e4642429fdc94d10f2044a9fcc32327ef104c22553f58fee1ecc93e8839087e10ec95c87e310461e3c3c4864b27b54fce34687dca7e31e048c553ef88361cbc41f53ed8c96470a9f5c56903994fa641d883f25721f8c40087ff0c9618b430c53e7808e08429f2c7a70f954f8e341868f0c314f869af8c94a7bf087413b53dd8c661e729edc6b30c314f6620d883aa7af01ec61553d591f211aa9e9c07b27a20ec44ca9113030d4f461d8866d0fa14f3e35f8618a6e3039c9b884eea79b039c08753cb81ce333a9e4c0e703614db6037817d26da4baa9e3c31b08954d7e0ca935ea78b0834328800904454f0e11e9018a78305c459993bf839e2e92668c5750af633429dec777194d4eee47d88a8a773408429e8f3aa76f1a4c3ee53b5831a06ca9d9c48d0ad54ec60af8f54a75f039c9845217a42e1f1a483c90713294eb648489b0a7572224858891526eb4dd40d853a9a5021cdc26b47998c121e629d3c63908e94e9684b91bea74746e48df53a1815603529cfc80310814e7683f939ba32220729ccc94325e344bc8b592f0a72f165426b51c58dd247129cac4b911c14e4e4218964a72318e423d538f890244fa9c6c5b10ade118c97c538b839a4e2607e80ff00494d2e9a58824a70f1ff41f6882492b324e44ac46a98d5223829c2c7b30fc533163d98cc4a7071fdc9c0c7b310714dfe363881ca6fb213c003537b8d1a18629bcc63d21bd2eee1c88bbb07354dde48d8946a6eb155427653738e2213c4277855526e3165c0d8536f890e14aa9b6c46119214dae8bf89150fd21c44415855309e14da6201870910814d9e395872722654d96359870091a3234443f5363a25e0692995c56509f52346062932a876723441d9515f88c616e48af8c90a48f)))) (q (q (ReplayFast.packedGroup 6 0x53362bc866d25a74b4c8df50378b6e40aea0c923a9f9715eca664f438f3a3d0c3a790369e871e7434d90369e7b3cf47a18fd106ca3c8a7a1c36306c23d0a79ed02b1e7a0d9c7e55037a05a40e43e29036aa530084011920aaa4f18dc10541ad801e004490541a3834616340d655258c9a1eeaa91c579237d54862778589237d547e41e883f0f72470aa8ec41d01e1546e2d991beaa330124a8bc0ab01ad545605780d6aa27149ca88c4f50eb1543e9838674aa1b07ac0f4827aa3e31c2484851978af2465c8f84285a1820a12a34d4691285542e331802aaa1316d48df55079136246c44c85d301ce1204484858f09d94d8e9b18896aa0b225c06285c126c5060e2c08182aa0716542755501839616a42b384faa9ff24bc8f954fd888617b2a7dd07b104553e68d491b08ecb0d2c3b38765107553de2cf85a107bd53d600480d6a9e719ac83154f1810a03dc09d40f1a9ba03c2a77c62b04f503c607890a5a9ba072c0e48177214953b6905883ea8c703cc07b8024a8b3011ca3144d5a8b20ed426a83bb19e953ae8e193d790764846907883c89ab13549189459076a33da26ac4d5073a1b360ac921089ab0ed4a2c8cee805716d42bd85cd24ba060c015849300ee1254496858f0a6a135426986cd27ae24daa52c675127a22a2a42c1cf294948c69189459076a521467854e983360722a73c55f0ace12d2a42c3b528b233bca2c9485076a0e74a71876b02b2539c5da9073128a474c0bf8f1d088e110c0e78f3b103e2cfc08691431d9e137c67554e782e24f82a72c7f30e2620aaa71c15922a9538621f8f9c9ed73e14788835b1ed5537e2219032a9bb065c0ba81c6a9b71e048aa50a38b62428a971c19725c5536620a81c8a9af0a34163507d8d6641f2a6ac5c929a71bec41151438ade16f406291bf12e2250c2cb890f2142135c8a18542a9a31bec272543d818650f2a67c6750106258642e8960a8b35164a428443293d53360ab85b72499532e0cb85aca49b493491d54c989ea14aaa63c03d01ad52ce25c84eea92f057c78e5459a90a4b32a27c58126654b360ab8f54a407480c26b5231a90a0eec1da839d292e110c21f81d3289e52cc91892cd29725162766c0c508c63b32a2ccbd317ba16040ab877d0b7a5162966c79b02ae2f4c3be8f52a463513c91894b9259953163978e32a59b06342c0817102ae493c9668d88a4630634a27858102e2055c927818310fa21fc85890a1250636246c5945b0b8e4d7c69e91cb0ed648c2993c573264d530e3788822a98315cc916547f82b651faa5fc28d07b152f62d3883ca9771c4441854b3876a525c0e994b5296633baa5cc5c727b952de0ce834ca96b05c45da54b382b216f41ce83b50776525c221944f0b02074c0c1887d10fe42c48978bb5076a5214a4b844703aa06340d881a5167e042479d544f99ea074c0ab944f0b8e5134a5987fd1b0e16f4930887f225e48ec6a154b3a89a20843b58d870b7a453a9eed2010fee1edc41093dd1045513e0ab944ea9631d9c1a652f782ee4bda97dc07d02fd426625c8481213149b625c926d25f552bea4f8d26a95b03e40e454ab818a3b2aa54cd9b0f0233d2a53c413089d529620c80f903954d4e9a985ed294315742af91c6920f241c3e75497a942525a9a9c5a10b3e10749a994a3883a20eaa50d485293f055c78e549d8e461d62a4bd497290a526a07ac57301ea150aa4dc1591e3952663358faaa92f0ed4677544987ce5122a4ac18d20e1524e49787cea9231bc440f548d8da25232a47c0c50b8206a2a46c7ef1029522e08081c8a913118c7d354878c1e1c02a42c3b502c9520e49889a6a90312e46bd547f8b76453aa3ec41b089d4d5e2409356a2c7458c2a1547b8abe17b2a3cc6f1059551de0a18178a8eb18ec10854738de20b0a8d2c171234a41c2026c04d21bd4d5e03e9356a8e316e42a144a1895a12842b5464f8c9e19342b5546f8b62150aa36c5750b0215ec71e546b8c761e72a34c90f09ad50c63169430a8cf07940fb512ba25646faa31c63728c5519632e827aa8c70afc10854618f4e2d6aa27cd87289e366aa2fc463192151768ad9120a8b71e9c6c554598f4e491aa2bc7cb225246faa2ac7a71b25514e2c0892f23a61f3c2ab8182a8a3039c743544f8b761e048a7944d82e22f62a25c0a3050551262099447851a0f7aa22c28d0581510619382caa873160c2f6542d99ea1ddc67b5425916e23029ebc0c110994f2e0c985c303513a1e7628e87021a3bda9dfc57912e1451e2db91469383270464f539b812e3a129b6c157131d492e3ca881e998325b436b4bb3832606a24e0cc971766074c0ea89c3194627049b64b3d8f4e28de0b8924a93c3474c93049c183a6075459e85c703a607544e08ba5166645f43b58ca50efa32a464587f7198127062e381d30f7a16144f089c122fa1dac93893bf0fba4ae43428753146e28e49cd53bf887e110c93e881f104228dc51c86e923214ef665d87e90eee458a9b6d36d174a4efc9de8ca4a77f45f4599512ba5b22502668c89111ad2ece9df8cd1176644ac9e55335876205ae03d817e82cb05ac006816486d3150c49588cf06d144ae65081590b7a325c99a942d039e44aca128557194a4f5c83b924728721dac40f86ef01b64a8c7725425a7c24f5e65287a7076241dc615894128720cd48bf844b0806) (q (ReplayFast.packedGroup 6 0x46e42758545237d270e2db9185237d255e021862f095611e20d6c6b90c6e0aa438040dd854e011c06e41198fee20f4391920124fa54ac0d6881f02323a6c3fb88230ed617243d189571a06112c18a8a2a92af54ac40cc4d5278d06b64ab85c902323a6c30886030fee20f46e589c312ae046474d80230022058c40c85c70b4206b4a9592010f721edc3d187f7107a49f437889d508960e74918901b151a277c849835093bf16bc011801102c62a144ef8aeb143205643368f4093bf116ca669039206a413c7a249d58046180c223832705460ad4a7b839b06a23d0c79e8a4e9387255c08c8e9b004600440b188190b921844301952b24021edc3fb883d24fa113422792310e960f0438082a3056a53dc1a8839892af270c3fb952b1042176408c8e9b08be48042b085ad08b600443088023003e180c00c81ad0f721edc2b2855d107a49f44ab8351144e4f7494887011ff23ffc111901b0342058c1c889df065a111c4ea49df889e073c04784b50a5d255e94881191d362a14a95927d27ba176408c8e9b08be48042b087f70b5a066c4e188210ed60044308860300321ee439987011ff23ffc1119547151a255c225832d011e277c3368a151fae3eec11a8e9e942b285411482411d4d2856759822b1fe9255e308860312ae52fa4efc9bf142a45f44ef49c38df6270a4eacf711f7e3e1a4e1c7f72a5645e44e14875942a27e44ea8acd15ca039c43a49c382323a6c90087f72a56208430886030f7210a45188ea312ae270c2264ea3835a54ac8194a27a5ae074c0d04119944e07b40f4800f003a54ac08c900f023254ac90087b924fa0c9c19795471d4504660f6952b03d207ac196844f058204641784fb7801e007406a4ea3aa5606b475181ed03d2003c00e8ff105fa3edc615900f85860b0437d80d69f6f07a40f581ef047e08cc7db4ff1aa5606b40f781e9201e3fc47e6500faa5607bc0d68c2b062a403a7f8cea303d607bc1168ff09d4707bc8174e9baa5649f4907904d1d361e54aa24e9baa56483c90087b70f72207c83d90028c7318d431c881e9d333a6c11f823304963a6274dce9b048a08b47514e9baa5a3a6a911c63b070e1e72908c00d01ad483e3fb952b209a4844190920ea423172437a88229ee33da47b8822d1f0d483e82692910fee54ac41e921125221fdc93e952b2972483c41e52118f2a20842e3920f8e5e14aa8e2c39b20fb051c1a8504da4021fdc908504b845a07d2804c00b0036058a7f4c009002a058a5b4c57928ad06b63fb952b16d206b419d9201107a41347f48823103e488c3ca90090e4e401c52b8a5b24153fa65b4952b24021ee43fb883d24fa3fa480d903b876a4f1a7f4c7f7107a1acc826952b16d206b419d92010f721edc81d83b52a86112c7f482d107b21c048038a5714b641f281dd2010fee20f4826833b2a5649f481d82d107b241548038c3514ae296c6a191c50cda350281dd52b035a400a80dc747221940260f686bf2aa20a6a801c429195b27042274b35966a03146564fe984061e541c94acf95fa19ac5674fbf8cba0064008845b143a287c04784b50cd62842504c637041906b65b4952b24021ee43db87a30fee49f40d6882310421bec378876b1ffe28240f682a320f6112c681c39d141a2a1453a8a8d14d619b42dc80f582b203d2504d2010f6e1ee4a9587f7035a208c5b48fff200649f4378910d10423fe480d8fe91046340c7df822d1412283483d4d0386760f646819008a0370ceca9583d924021edc3dc87f7035a208c82883c92013295c52d907aa00707ac111801920f53ffe1da832708953fe615a8387089506b65b4833b2a5648043fb883d2a9606b4103920f16d206b40fe952b0676488c90087b924fa00641118fff070e112c197829d14b6551c68190031ff2402481d500387923fa48019009846e28327ffcb69035a07f490087b90032088c10385c9040a437ca95833b244649f440f82b505521bc4886844b070a296c681900920360f247ff8fe90466283280dcff920363d448258233209f14f450a5009a09e0f2480441ad96d20ceca9587f7107a4804aaa86b310321bdc0d695292a915556a958b6924021fdc41e881f0f2a555439381acaaab54ac2e48315089e0b0c16580af025e035aaa9ca0d150a53345465551803e482aaa5c5c9003a003c0f481ed2a96206416182c9065a035aaa5c1e90042003caa4c16307312da63fb883d0e462da2aa1d52b066a48c42254b69aa562da491893c696d32da4826d52b20a12da65b4952b2a96401e1e4900a9a0741341e49006996721e44a64b69aa560cecaa192230b92171c5b495512a9254ac93e8d032aa632ca5b4d52b0676550c91185c90b8e49f46c78d05196a2da4aa9c32d2a89554693e92010f7254acaa39054aa9754ac93e95512a892da66de8b692a963732aa8c7f705a220f2aa7c0c5022955362db94cc9b971c8c3804dbb8c76082a681cd031ba2372c5b38dbb2a97057c8a148cf8efa233aaa4c66d1869551ea18869aaa8b55042255543aa5649f49ee554189aa0f02a9fc3c9200954aea95953d87ea54ee21489c0aa73064c4cc5537a45a2d42467d28302be0dae49588cf06d554d61ae8f64aa670f247bb55319f260d547b7552fa16a1afc05b85acaa570fa41fa952b192954b611c8fb4aa570fd4900855d25ae0fcc65090371915) (ReplayFast.packedGroup 6 0x1de499956638c6e0842b30c0af01b1597e14983deacbb1b1c163565b8c76083ab2cc171255a3942b2bc3a9076230c2b2ac6330f2d594e3b5833b0729122e24584faaca31fdc411564f851a0bdab26c28d05e5592e20b9090ac93359c03e8b58ac8f34dc03e8b46ac8b152c2765643865e112ab20c7770ef233bab1fc205059558f63708618ac77106ca005639882e1132b1bc323089d58d61da8448a60f1fb49835633873a48da999c579237e251449791d3266558c65408a8500494dbe9b784b4ac5f157499f404d8c6a0132b16d01b129558ae27d84870a5d58a618a844aac4f07a41c8408b8116080413b562584060e6a3e4d22b0f9157e62028d46aab7556cafc8beaa4a349442184189831230aab11c4b901ce06c499e84ecac434654420561f860230aa8b7c40922de5866858917f2c314e5e40a858b8b164e5a8b7c3af22dd48663d3840908664864471859925b158763bc961b8da22042b0cc4090d9f1aec2cc90708d971b3c3658934ac2f16041d787ce912b160444a5615a456203ab09c4b9090257fab08c67d0d12470ab07c7a71ab1343e68787790eee3422687cd0f0efa380ab06c45d0a6e15aab05c0c9019e00921b5c36b28e158262ff86070d3d57e620295f8ac0f016c01e8092a4f714c42dc890aa2bb1e9c93d47d1a2ba125a3e4c7c90a8e1f42b02c39b07221d8c1a8560393d227b401249ff93fe280401254e9883e53a2b00d2d70aba467aa3dc1c903961684a3d55ff8f4e1fd43889358abfb1edc1a648538da219ac25c848110a557ee2dc945eabf3101c5ee54f1863a53c2a52c23f29493f3e1198fcea8ff1e04a3f548d8b7e5232953c581254d4f462c093d0a2bf15c48af4cbd8ae232f2ad6c6b92b593cb61da8f2c844307ac11055f7807e023a7ffc3f11ffd57d611e902ea097187c82541418a6a050225fc459097d213e22c884ea29706348a555f387e6576a80dc64b2035037605780dcabe3161495c534f8aea4d3a0fbc1e103ed248e2e88922a5f315bc2d892f8a6a7074c9a955ef8fea101c35d55ed868a47021bac33b079e0a041638375058948162e19204999f333c8b655eb8e22540c417541582be5052ae2c7e90812461a46bc3cb11ae235444e89af2b8957a62f0894724f21d1227bc48109d502d62d680b509ed243625c85bf1219579e1cd83910ec61e5aaf2ccaf0b323362af1c19b0bb61ff42e485acabc3066c0e255df89724c22aeec41b0231576e3c8881e946328c451a55d9abb229343bb8a50abb31df43bc8af0a2c71e048b14a31945a1b4451855d78eee4192aeac32d2ba70fc422955d18b0a17142f655cf88361142ae6d15b1021572e40485ac9e533cf47a683551e515726132820cab8f0384037813aab6716ac4114e998b662da2567cacf15f5252e74c95b312963eec11e8ea6ab8b0654ae1c40b105a57062ab81b2ab7f0fd4adec32d08a556ee3fe85acab7316cc25c946920ed56de22d845f0b921bbc27255b58de20fdc40f55b39d323abc7e3822b1fd94a7e2d8929f20ed56c6133958cab5f064c4c355ad85461c02796c1fd064e09fa791cf351e46089c79655ab9576118c56055a995c62b5c2318af8ab4f0ebc0c155a583fa0e4aad1ce9b0dfa1ad441c526d890217042bf846302b2324465e8921122a49b2ad0c5bb26b6150aacfc0c5175156761f5828d040e0b029bdc68126f5261e2ba8986ab37161440bc7b327d12046408858b102d476e2c5859923b55666209910488fb012431a847ca7bf02149ef55978e421c7430c559580de0452ac9c26704195646175827c9f8301647e046bd83c61af2ac7c1ed053618440124a09808e2822ac6c6312b17011c1065557aaae22e2aaed55d1cd1562642d88b8ab0f065483855858c6209b4020820caad70984ab5555d88525572ac1c6070e01560632a8222aaff12e43f489deaafb12c404942218c160884012557b8ca2088aabcc05f00b60bd2abbc193243955d65f9846317d955ce5e58d59081634d2ab8c8a511dd55be86090fea1a3188c868556d904e0d02ab5c6512ad3017c11155678d560a1aab2c901230522560b88894aac71a9c36b49ab876e26aa869d0d321cd55862648524aabf43d4a94555d8baa176c0ed555b8812101c5e455598612230caabc8af2185555602a9338aaa3028c143554b80aa0862aa4c4df2991551e0858306aa8b228438390c2aa871abc14354a58c3e1ce431f94a503e954b639c863f0ce954ae08280d6aa53016499c54b980b2084aa56c05904310a1614288a0a8af22849eec70704254f1e32585d70bb21acc3a38730a673192410c52318d5e4132907c6e70c31446602c9292a1f306342db81a4a1731f8c3ef86792325413e49e88b2a09b028c7eccfd9060d40e601981f2a06b43e4143502f805a41aa814d0b90dad3fc604e8ff0a01f00cc8354ff98952431a7f8c6af06163f66a1282869f9f01643228fc18616432c10c4fbf8bde17cc36b48fb8106217e47d885e9ee302741434f4388323d0a56ccadb15b200927a1c1cf2959070e0e181bd08a13d0601e81172a2d3a8e1b083571f813a7e74f836106ae3f3a74fcfd906b640a274dc6b30df9372e2e493389a07161c88c4ae58a86426c91c4a278c5618cc3ed4a198aee542250ac5770bcd1b5630d86d493bf1c444ea882b0a8e154c8df937709d527564d989b51236))) (q (ReplayFast.packedGroup 6 0x2104070806f0e1246ec3a1529d875e5ce494e8523224a5d646a0529da53a0ebcb9c87bd1f260efc89292971a7d4a7694e8171075e4f846c2529dae720ebc4aa894d11da4a7421753ad87de52fa344c0d10275124e0b8857d0ba61e9c20496192d92262c43e85930b32124c3e7463d84fa09dc344821088f718f423d449391561aec24993aca197432c1095767927e22cabb2cf751f9e3bfabb1c33128f15d862408a152927250448a913ea58f25044a290b1125e4b1c0d953a3a92610ba475d3a311d5524e893949311cd4b6e3d392daad930ebc0b8857d0ba61e9cb0c84092112262c43e90710b221f3c45596c9113122161d78884aebf0c5cbaec28d05e1511618b9444aeb72394ba8d12f251157e620495f892f725ec21756b5875e05c4b5a9751031a449abacc4212df55d46b9c851f080610246b496fba25a157490056b5ae725becb5a9751075e1ef4babc3bf1f1a0fbc6505755840a0b02ba8d6fb02e20ebcba88d932c3221f49308d82aea708c4aaa5751875e5becb5a973907da3e34650970d06e23c440ac8d82ad6b5becb5a574f8b7a49840ac91aaae9719b41808742adf75d2c1d796faae9b07bc0f683d8ae975d2c94b9738ae970ebc89283af02e24f8469e51bb85fa46ea442c7bd11095d262cf883aae8f1bcc19882caae8b120424c57439206460aba0c2f700cb0194111573f829a451a946c185251a460ab9ec04502c55ce619e97391aad5cee48f889f03615ce60c6921d067a353ab9bc31702755cd60fe83290595178e2cf85e2ae6707f414683eb058548a69148814ae63582c160572f82760ca464b5419a8324f2ab96d20b0ad5454697a915124415cae2dd9162a11b05c484681b0ae531ddc6555727810e04eab92c66b1ac14fd62b993f4ae1f10c496281a8adbb031423189729f2b448caf7433d867a3e54b6e8829085206bc2048f9f084e5c3c65357238c7e194a7cad027067a5b74b9183ad188e367c6a28f95194e0fac1898f7c9f2b10ac2108f94ae470cf46cf9723067a5c94b6e4f95994e0fac7ca5725994e0facb868f8d06e23c440ac8d88ae470cf46a2497f927225fab90c33d1b21235e0ca88d6ae3f1084b6fc3eb2dbd5c763bb971b831a261ab8cc5bf1ad55c5e4768430ae2b0c14218571381b64a8c76d57118da2328ab87c3eb1f395c36210939787d652fa8cdd19b03650cf61d7833c91eb1b442e180c50352223c449891113524e5a19ed6dd06a610a43de8581224a23d40aa8f9d1f260db41c1837f1f163ecc7b7833d0eea231c45081f9044a0f0a47ad2ab235223d2b85c57908121e9c0b8961923b65c264a096ff21115c1e2bc9508a44316ec91057058b76462a631cc631c1e19c46364c638cda19ac6315703875e4692928c7ef24a2204ab80c3af0f9547968f28944adff16348df56fd8fce44e2b7dc7bd2d815be6476892aa663152499856f7935247e2413c341104e0a1ab7ac3af2555524e2ab9492ade310a4b7856f3880a3512b78c3fb1f3943f62df90fcaddf48a40d456ed8e4a1d62b75cf831d2e08f47b753ab81ce12e49d581a8add3134424b56e78b82031418281a9258a10d2b72c893123d5b8e1808434933315cc3be8998a68b03149a2948eadc346acad356ddadba33bcb7087bd0f361de47d956e19b125b76b6d87770f7a1e6c7d956db8f7a5b6cb6e56df851a53dab6eccf70ae626660c68998adb71df4a1656d9875a5332690c77d1a415b5e2028ce4ad0719acb41453f88c614fab6ac87912555b4e625866d1b6514fe2b985b90a7d5b461d68c40acc30a9cb3047958f2a1e3430c51418746486a361c2c305821b1c8a044c78d86131a9d7c4b9275d4ff621093fcad9f07f41e156cd840e0b0ab65c10305e1122622e8488ad93124c48456c78752339ab62c7fd07be424c14c8700a8bf16e4335945f197a42842a9898d23e55b0e2409358ad830efc7c95323875e16043d3840926455afe1898c96ac47174cb11454b8a96242ab11c4b901ce588c0d8854b2d7b242c44b4dad8fd21fbc6d656bb8c561a62b5cc4b924f55ade2048d92ad6b409c69f46598d7a015432c54f1880a34fa882c0f7043a0c74a78910505e95ace3ca878d23291b3e858917f0d9d5ac625c891511c2152c89f56af808e596a3ccc5fd0f31409e1d791249fab3f54813835b1e8d5ab632b8222acef17f4b3b55cb8c2a184422f95caad57180c3058698ad531814306869aa48f15cc92356a784ca562ab52c2dd04f15a8e26a832708a55a868bf8830a6f3013c9bc447788ee11d486380430c5e09fab4fc07d1d2d5a7604b8e968c7318e423a569b870a5a66025820ea6471f2c4c590b122fe4c8c838489580f62252b4bc4b10d410f460f281e707a15a560fe839aa38b47141c956938cda3e3ab48c5ff0c022022b47c147069d521e3009486ad1b1ae414d568b83d207b416056899a7e102c6c9568783fa0b02b17c4172c5e17b2b42c3b1187d5a0e3368c64a41b48348f9568186760f3aa20c1fd28814b2e25392caacff051c1b8834ca44315cc910567d8636114ab3dc4d506361122b3cc62b0d3259de30386fca8fb0cb4a3e567580fa357ab39c32f08a559c607384ecacdf2d6c2058b46acdb016c047566b8f4e3122ac5c63b0566562ab34c2b30735599e0b893c8a08f406482387392089599618a84489c3315cc2be8e18a667) (q (ReplayFast.packedGroup 6 0x187435e846b11e622b2be0d28302be5efe49597bd9126068a9f5c0b527d515262a4855509355eee2bf855502f6126a861c22f21851b06360829aa5b31fa4204818d233610c42ab92d8af7324548bf932487b710243f4882f07b641c2bdbc5bb2f495c062c09700af6b1ae435a83deaf670e1cb2d57b1847e403abd7c09b018d5eb602f825301293f5e7e18fd704663ee29d9cf2506be3f6a32bc657276546763fb919caf3710a41d79074af330c64acb8758abb7055c4c452b387de5e02940c31507ce11224bec3f72bb516264ba897d122a46e42ef85e70b12151427550498b9e16cc9ca4fe7a5664a027b2cf6520920d847f356ff8852124a992c4f109de154c9925521a0e625344768943225e25048bf88d30b6e15ec3fa8407032620bc1e689c3086206a41d58ff089e75d5c4a097992f3506de0db81b50aaa155c2cb859909e6481c41952e5a5ca54844a096fea75312e407385c1018a06340d8973b112e226c487887727511e663eb862d0f321a7abd5c49508d5497e182925f0bbd5ea60ac91a4af4f036c76b57a582b22622bd1c195080a06d2bc9c4092f2550a6345867f238546de0ca87f5236e179a427c84f28515e4e8bf90b12f255bfe0db81b50a925bfababc91521625d5aa90c89b2a42246c2a284f0af37177c2f385892f354dc607390b1122a4b94201883f0e124dc22c6d2e512821632afcd541077d556eafc955aa2f70fa48bd528b88364a2aa37c56f28dd38662bc8e18abf715c4afd5607822e581a04fc5d1013d49969389264893b15fc24e4ae58b7a2b929e9c58127a557162da95c4a15f15d485751d78aea475a8bbd74d22ed0a260f28288af431eccb1d532ba65620fa9b0c55310650dee1bd87630f3d11fe23f855326c213eabcfc5b52ed15e761919708ab8706548bf90b10fea570abc8c4090e225702b38c42124f94cf62048d8a8b1b039cbc885e70b1a16242a281b5267a59c2bcdc5492e755e662c685deae77039cb9d84eeaf2f5dd41ee5717ae2e2532bcac6f309c95e4e0da81b70b321542bc8c5df25ca2502bc7c7092f1b10849cf455b8ab62392bc5c6930fc54b6696c88e2ab8342c48bf882f10621664ae057898c761e7abc3c7b50fc5458e2da856f22c55e163fe94d298cb4dec13f4b2b965601f463257838cfe1f8abc0c28d062e0b1abbfc7a30fbd5df6402880726f6429c3da87e0aef7117c22d84e4aef31fa440a57778ed64482bbac53b0a720d32af5c97f0f090a5e41885532bd502ee14b80ba891713042455773a6f60ca413f53df863a4f7a2d8c5b50b62390ab12c3b52c494b9648a90b101ce06dc0da855525c95dc62bd9508ae130edc22551dba3b605c42bc87a70d9e5c22821d043092a411286fc63703fa1c02343c04921bd19ee343867b0c3111c627284710a59502629b94089a4334847195595817a5652b50d6a112815dbe452900eaedb180c30a879cac4f07bcb13576b8df62092bb4d095102945a62bc8cf322d23612b20d6411b121df467b575b860a328a919c32329ad175e2eb9232a6eb039c48a90b10b3216549ba540389aa500a9b9c0e726e55d5e0739370ae730ec4a6651e980fa47a29b8d3710aaa13c2b97c95311b95ad63b68652ad2b12e40739374aa43226c858891b128254828f2d1e50bc158661fb82c6a42f485c2a155c790ca031a9b4c64f0d354c863fa92daa2f3197439e4dfba1de4c8401245598fee45e2249c4930a3215626f6c0bd0345124e24993691aa137ae89792548b2305647874161801e00840b045598926352c2498ded0a46147c2ac8d490b0205c42e98d531bd61e9c2c8850d1a9937ae702926d0a1a37ea2acc58102e25ce428f818d0926174c3fb912d2df6399c2ae84030a1a20e48388709112e226444d889f2142474c48d95c71bc237ac6f485bd02b2498424085590a85571e2c08d49271e37d40ac95faa7470fdcb4a529d829a069287cc3f7192d37b694e858102e2063424990f926d237b46fe815908c657ec4b98921125602f48588855192e06c40c083292b8d4da624993a2a1f34a742498d5102e2063424990731282250c858912f036203846a4808d26d243e405e972ea74741cc4a1912f228e4da60ac8d4ea58f133493d529d89261ef41e1929d1f25164684c87110972120448c93590b222422934c7a326d1437e86f92690c6a437a94ec3b1186d46ee7b782271ee939068b8975b085d2216174813a89270ebcb9c929d2376063444296b50afa4b1c249866b2745124e9638523031a15f424991a502b23902963c5232c321ef4247866b2eae06342be81712ed2266c0ab82fd2556514c44188551132223448189970362068c96391f2aed3102467c57578812101420185232bf20fb418e97571f2e097c6549733051a5aec32582f2aeaf3e341f683f7196d58662048d98a53b0ebc8dd96b5253a4ac42498d92a53b1024b5b817127c2362a8ddd6b5091e5ce43de87f7253a1ccc33591bb0b8e3eaca78d13b21075aec841881ca3770ebcb5a929d0cd606342be93a32d6a5ce43fb929d237619ac442848f0f7a53c418e975708061ef41f69769273e1ee4b0c576987da1ef439596198e6632847cb96bb2e6546ee8cb87a323754b1e07080bd0aa604ec037849aa37719ac0c6857d0b6e25548cb8941128625144a392c70aae154c858912f120249e420181b10936) (ReplayFast.packedGroup 6 0x15a40c087e111061974ba144c38b0a15d40ac85db15022a14a40839d07561f7c3ee8c430ac21ec432e86970d1a4dec6b1807d22be35bc27f84c31af6460c47f912f1d0635040cd977d0b5952062c2815929023664c348d6300fa25249948d411ade13fc6bd95e1244161a60ac85110a0a35bc6bd80c5097242746a081a330bb22348e992612bc305b4c34509d8ba216f429881931d061fd484e54818f664d043ed8d41129201f403d8d630d2e310a8b4c6831b0a1a3c6a985bd0ed62d543bb83af0efa365c67991cd1a82064c4a4921b00fa36646b187f70a2220746b786c70a0a52049a2468f8ed6074c34790ad1b2a1ddc3be8d9719e64b5c1f9855f104216ac0e2468f83a61dac2d085c7038a365c3c0877719e636541db92748d071dac5aa8d8d0b9a16dc2bd91bf1282250c4a2917f225e474c6c2853102b24be423098731a821a3c20a8683262e16740b6926103020e74037807d00f6358c62192eb1b2a1ddc3e08d97125a597c2e48d991ade14ac91c859908fd1a3e5aa8d8d30e635040ac85b70af646fc4a291d3128642846a981df2bc205b42b492612b4e0e741d58d9530ba310a341cd8530e635040cd815925f211842db857b237e25148e9876b15022a1420a931702da49840c0839d00de01f403d8d6318864baca738d950d061a3c3bb9169214e365c1f2882507ba5ed41a293e2b0e705642db98718af6459c8df55c5831a5712c37c547237d61b6651986ba0f625f2c34c41f262d619e08982ff18855c16c2d8d40996732cc2ef49318fde14c43bb8931134e5c129d5c18d018a4eaac32d6951111618e397883cac730f94b1c5367a6ce4e0ac30c6c50f29617e0868434a43305c41d79218b0bb06042a1807d0ed643ec6b1585b81f253a2c2cd2eb1885615e190844eb0ab18bc3ed58538f3e1f6ac28c5bd1c025e929a5c5c90df64d2aa68c5c929a1613e8ef8d40aa331374a8c438f8c760e3aba4c7b32e9242b2bd5c61d2f5561360cd880308460f7abefc6490d5e5f7a2f9c7072182085c2f98950b09709c434e58498432413c3395847831a039c8464fe789723f9c27648318f4e20c2c22c6f12fe9610e31586fcb083109408088410b4e16ac27d8567039960fe1608c96b07b4e2417194dcb0770eac0ac8081265160e613f827d040208746fd58378f2260d61dc93b6a30b46148395833820e0602a19c3f32be61f7422986c7286547361f691ccb06310146a150358d56606404e90349a1f60a4687582f83de07b41f1582d8312325ac15d8291789343e6878bc6b04f5764c135829b052309c3c08c16b0531de43be8c189d273b440838e929c0310146a04d0f8eee2efa686cd0f1c1638043c08d0cb04f2bbc5278781161d45c60f581ed05e9449e204818d0fd245c42ab9126b04b031476448958cda0ec444a52218902173c2bf853102b216f48eb81810ed621f4441892d12061e8c8c1865d0fb512fe0d29239017e12fa8adc77723f2456c9105823a07e3f8c1148ffcb04306640e2581fa0b61f1482a581d84ce3382b2fc4170231492e01290ef2cbd1ba6374924aa55316f4954581b8b921bec9c3554b84be55ea87ac02d2a9643d483558198c4a403aa6cc1d329b1480e2be890123a6460c3e191fe9227170c0629779134e22444899202b02f24548bf913f302b154c4154cd38da2334ac09c57b23ed60461f28413207558de20c9636b01f16141db85c707e657cc3c897f10c99425684a951ab01b0c541ba580b82ae506ac04c5c32bb5601e18a8452b00b1fbc1ea57fd83365ff2c01c6f112f94c2e2bc930a91d723ac218497f874225fc3c358018ed639fabffc3b903fa4dec13c52c3a33a171c3fe88230c6648049619090affb107c84957fb83fa0a0416257b9af722502326c8210fba1f7c3269190aff31e9c1d79170a36f46dcae18940afef0ebc90d57f58ffa0fbc411524d82ae0e8492657f385b60732375c6eb0c3147962bb848123c95fc63c9862b0fb95fbea8d9049128147760e391dd03995fb618488c3115e54a2bf5c413053543a6874895096e71ecc41f4b2b9656020403d8b72aaa31aacaa850d98a7a43cc86c8786afd3157c0344f6d86b60d7c7b6555f8c0e1a72818c6ab051501ae328806980d6088c034856a9fc3104c9cb4fcd86ce23ba0fcd55f03f13cfe009800b01253c9e79f8f271fc20d7c7e64f3fa0623cfc1ae8f52a0630d9c1ad9030afcf1cdcab157e58966025a256c7d9095a1a82bf1c75f06815f8605190ff01de21bc45d48b3916622f4befc219000a0a1abeecf9d1f3e5f6e21c8f82afb316ac0e657d7881226228ffc57f23fd5a76082807d2d39522e20c948aafab107408c4197832e07128e7c6d10b861fa484c91cf122d4ca699495faad2b2454858818d2d2954ce7cf95331f153d167a2836106b640b27a2cf4f06aa3d12be9c22b047a3fba638cfe31eaa0d6c81949859d761254829437d86fa2612636c5870b0a14ba635cc7118da31bc635892318e54a062099280afa3147c53e57cf8e225ee2714c5c10b8638a2969c57925a55f3689789430bbd555eb3b910d096951a625c86d128d2177a659ccb3022117d62fa83408507555c1415129a12e46c23e3c5790cd6178489487c6af970104be4c631041d5f1e20c8450ad331d8c1a553a58b7e03149d293ca871f0e3cb4c57c580a600a40838082af87))))) (q (q (q (ReplayFast.packedGroup 6 0x44bc4a089150aaa05bc0b9913f09da028435646e39b2e1fdc2db8a81150a172440e86f50dc6482c0d391470326619c5eb5711898612e4913c5151add427e2db9073128644bc84f9226ac7305b40b8948517ad489e8398943225e250448a84810b6e15ec4928c9108ca51bc31384f7261250ec05098750d59028604d80a112e11ab629885b70b9a130c0828a8314fe212443692270d5a4b3c3ae96388d5b16dc2e686ad2c7323840c680eca44f15ec2e6864701da05c44844d97898604145418a7f1b2e170c6c281590aea489c6c695091282250c4a28915225e42848b591d32512451c0d381a3192220542cb818f032200d42688d6f0a0614546bd8d63261250ec424886d01d950ee029817303014ba63bb90a2a44f36140ac8d9709865c446ca8777197624ac8508855131a4ba46a981d52e223654a1d8d971b0a32ec49588930eee05649a98bd71332489c8d88cf3073a58e46a0543b9b2e361465d892513461ddca1d5711b0fa17146b785a10b3e36140ac85311b2e170c26198831b3217443f498511aa6147c6b1850d2bf635ec49084b911c244740c9971128923502c28cd971b0a61f42cf85c51ade6144c418d9902b2170c26197d717ae14346bd84b9213a5c12c41c15909864e0428f87091ac61434afd8d7b30ff248448a938eb0a336140ac8d970b86130c0ea81d11aa62f5cbdb98512fae621ac3ecd851b2e130cc3f8d953102354cc4181d117ae61f4bdb9851310f366420198858f664cfac41d87f215a3652c40c1d5215961fe6c281591b2e170c26187771976456c49590a1124a350442a898d13464ba46a981d52c5e44846cc587d8b865a54beb587b82e206342049088a2cb459440a5879865a073c22453338b86055c99952b9876e4ae2c3bc1fd288961a69bd83bcaf2f172494a87fd2bc60fa420a9796b0cf4d046a054718b7a50d2974c3af2662569a942c9250b324ba28ebc43516ab4a140bf44c396aa475c6b780c509865a546c285752f7e51c2c2fc5c725295a560ac8d84a3af36145aa985f0a22358c03e857f0b8a5a546a984c30b7a0564a1a91d7124e24ac49285551206215444989a3093605fc741865d073a0ebc1d08d411b2a33cc2c292950fc6365c3d9943aad2b5a546a081930986261c6c254bd8e5e4caea5e932a95cb05642ba8ae4ad2b2d54261986717ae45f46c253cd818a5a5443893ccb0cf617c2618b5503a6477c2af816d0d1e365c2e18d8502b215d42a191d7125601f44498d630a2249dc6b7585f898636342db857b20e6250c85094351b09617605f884311e211bac27c1df1f3959961f89664abc30634a47543b9cfe3662997c03d0122494e00980d689872d542618bd702e20634997943b1b1a16dc8398941128642c48979253036150ee5aa932f00fa358c2618bd7287614446b7543b831a03146c2897111121414b4a8d7aa65f130c5eb8b551b0a06340b881590aea060443e887f23a642c48978945279248e48398d7b1ade13fc6c649718b7a05640d248838f6643ea261cd8509861dac5aa89711b1a4cbca1d8d53110633cc3c083a11946365c4a485c71a821ff41f7882091072d542618d8512e23634997943b1aa603843b595e11b2e1ddc6ca8ca3309e35041f58882b09f15d40ac85bd235e2524444888d111e0e748bf91d310ee57c40c081131b32155c21592f2910703846c2815916aa220c6c28159073a0eac3ee8c430d2e3d5475d97439fd24c52441c17f207e220c1dc887730cd5786af091cd1a8157862e38a81150a2524651839d075e0eac1fb8d95188616143ee868d0c9950ee070876b03a650ec6b195e11b2e171c347916d0abe36543be8cf307e620842d58419038d57860ac876b0f021ddc6798d95076e42b43ee85c50cba457c6b7543b83a605643b585830a221a3c6b78d97018a1e043bb810f19e6365443983b7225e49d48d8984ea65f25c46c68d850ed62d5403e807b1ac6310c2c1943b1aa613543478d970eee4cbc6ca543b96aa01c403e89711b1a36142ba81590b7a1dac5418a7f2876578443f912f2142068c648862730ed50ee5aa807d1ac601c403c89711b1a36142ba81590b7a130c0708a8314fe15540b7817b2e86247c4958c910c4e14146bd84ed097212f4a1d574396aa23b4449985f0345578603e8d630aea05642de95a724c236541ce974308c23244288892b1ade224c93b49719b0a15d40ac85bd098603840d78b55150629fc2ee907725f261cc4a18945129a189c6a0912f23a621e4af08d6f12e202f406180bf194661740ef986900fa01c4c3bd43d30eb063c0d35869830205b48e4585da0ee25148e98d4102b24be423085750b7a1dac5418a7f08520f9c9a58d970f021ddc6798d95076e45146cc87e92e8606042ab816f02e644ac42488dd08195d0e037807d00f661646b14971821e25c403c807d00e2063c0c8943aabc32d546c29077128644bc8b4c15924ed1a3e0e992d68d071704062891c89871a0c3b58b551b0a14c42de81590d1e354c26185c70b8a365c6b78777018a36540d18889111a223c49289112bf6358c2828d7b0b9e12e426b880d11c2064c8b48d40a9031ecc9a051698b8a35bc0ac80c50346223449295fb1ac614146bd85852901130e3418d850d1e354c3b58b5522d2130c6ca5481b0ba0e741d58c430aea056420f93170ad243ec6b1807d02da) (ReplayFast.packedGroup 6 0x3d3a906d1cd3136327a219cca32eb6453421987a30f4e100c9008ca8a09745b4652988d091e412c59985230a1a328c64e866b315a32a4388985b192a101c906504ba2da412a8a6c3af1205412e652988d091e62ac1d7807d2d3a0d4c7c98e97044a09a412e82751ede3dd47d5904b0c8a5512841c099035e329c2e3914d287262348b68ca52106322c1f9971316665a7403e84d51d2e114c13983351f5619ac2425713b10e1a3a841cca506a60ea4afc8f928133420ca9d908303ae026428f85190a1a5c4c64c4099994e2e9464b85c7090a1474964818d193215742b68585193e32940ac83af2d92469404c8ca8a5c3171c97092c8a107627c84158ada2da171ca788faab13f148cc46850d0a321214b89cc9d193e49b464d5083994e420cc46848f22da5c4c2428b33194a19ac03e989f2d3a3eac74b83f3076a09cc22957138a2e5c4a841d16d192e420cc549297315757e4bcd8f92b153109caad8f9ea10762348b690831f5662a4651866b194962a689692e18aba4b82a78c7f729e1540e0ab91d69adf120438895032631240e03e866b23e6264c4ca8903222635bac53c3af0f4e3902b88c07d2e2162961149016abd751c448e86272bd5628e3b59470b14305648f1589fa64a622ac4ec7f5224548363d383af241a20c2c4dc76b0b7a0564923514782ae451ac4cc281079d6166c2c906ea12f03148379097034545ce6819172af171614bc54297a2fe245438882969fcf039c18293a90aaa3f9ac4bc6d10fd25de4c4ac711302e2672affc7110a964c62a41d4832919152eaff854b135d624e2038f94836f1c4467980e7036d62463688912a1eb191430f90f4a247448c41746cd875e1b32c47c4092d41543e3bd876f2a1d623664c988d0a3e2cca491c1591245623628881052e25622e0b28f1cb11316847a158878abe5212c41c17127514b762de857f25ba2472a08c4810e22039ca0893c88b27541c484859327915c461d09710b0cb0634c329238a3c715fc8f1535581ce12040b8935523fd61fe0b890aeb0fb031476250838fee44ec2e392d7287215748c7874d210561d62bf935180fa4d42c36c1eb03d209e286ec3af2d41195e86e86568fa315c423184810fa15b560ac807d2bf65b54aa7586788365d22c2cd097291d1d8e209845086fb1d8c1be58518f6a19e43f151a9a3520602ac9c3232f8d521e83e835107360034ac950eb8ff243aca43540b8f22502ac24c337039e1142935c03f24d5502ea058452afeb3a0cbdcd1a924c15eae01797aaaf53006401181792c195e963d9858728521f8aba2cff5047e3faa9f6c7b316e64fb441d515788c6455a0b3c03f02cd5c460ad9328ae0b055ca5556a1831a15d4bd4569587d2529ab1cc3870781528e0e581c90ad216aca5154a78646529aae4c01f00460684a0455c1831a32baad3c08102b2457aa72c0e1297936eea938dbb103d4c960ab9324a29b074c5d24185a29a0612a37c07b032a4232a13c5bd2f494eee2e093aaa64b0564646524f831a05c492751a5831a4692965d12f1d051bfe31587470dfd4b0e359874b0e01489e26e92caa15316b43fb90a8a09f191433a904f042d47be49d8718a33700f409493a0a1e700e4879510980ba023a84fc64500b2612276ac25b23dd138627086d28eab1d548844e0181b63b526ccc6453091365602095c89b1b1ec41a64d85891e0242219c07d075e19ac2198d7b91ce24048e98d6f8a9247fa6b1c3a126d9350618982c09a071024ae04cf3913e26dc44d891b01ce1c449924c918c5211b49dd81f680f301e4a134c43b0fe57ea5ebc5bd02b210144c44a8380fa043a540d2f70ad517e624084f08283115c313846b11e223dc4c187850bf21d7c0a0884294ff5ee483b49a1831a466c218855711c623948bf912f251220b2493c5c90df65fd248ec15919211216b4a8d97098612146c685c71342354c0ea98810a3e4b5c28c8d951ac615b46c2850d1ade16f46bd95fb08c612e42408921124e32f448a8903122219c42769745123a310c070806f017a0ccc09d49a19b2e12146c684c31342366428f8d6314fe2f5c0e896fb0a32108c6c28d6f1a8257ec84d8e8294ff12146c68d97134236645408a8514fe100c70092c324fa0fb46ca8cf31332361253fc18d090a36346cb84c31342366428f8d630afe4694b81839d0742365467987912be126862428d8d098626845eb85191ade1704beb49a19b2e12146c684c303a245b46ca83af24365c123e0c16d08064772242c4851b091b8e0e7985a890b2684242894520e512162618925090a1b8c6bd46f581c24c02371c6e31ac657ec2818d6e8dc7142426146adad4241ca242c4c30d5a354cb1c86e31b32427c6b1892528de16dc2bd8c910c4e11843b585310b9a130c0828a8314fe49840c0806f005e1bd46ca876f0f82548c1d889091282120c242917f0106215ca7289388deb0e746cb8a81150a161c68192eb0fbe19fc62187b1074a61b467946ada13e358c2db857b124a3244230946f0ed61ab493081812b4e0e741d5806f30b23652356d073128644bc2db857b124a3244356803503451ab6492946f0b6e15ec6488d632e22189c26186ad244d1b8e84f8d63124a51bc3b585b70af632448398943225e5c4431386e31ade11a435693e1073a1bd46a983af075636544418c428deb57746cb46ad9286)) (q (ReplayFast.packedGroup 6 0x24cc44989252bf637ac37e81590b7215d448e8193035613447b04deb8a3a46c456a41a18372050453181a113f22b6c0e995d0834329b40a081b914c6226c008802302c617541e3845f0a6e007c305801914d6171428b8511215a02440e981a1137a57244fe89f302b237ac3fb807d2152280c3888e8e913714645354141837229b40a0889b2b962b04b4e89cf0a3e148c55b926d15855a7656085b902e212e40ca89c52e761f9c3fa870927022b22ae5d16d0b8e06540d785d5078e0754ae487e70fee3d6c5a885c113893d6e25c81950b9e16e493d89c5112e4d7c4ee489b913600440118163003e06bc1e381a1032a175422d85372daa62ecae5969d0b5e14744e289d116a2118c0ac8f5aadab06bcc56569d8992180c30886fd003e008c0d783c70342065429b98bb2b9616bc4e289db13ae2d4436881591ec1226e0d785230a3e62b4c5d889b2c472be4586926d15ad226e25c81950b9e4d7c44b889b24f6246c5769099159927160b89622828306bc0dc83c714da05044e28deb8b8a16142ea85370046007c0d095cb15b31eccbd449c5938a06540088023003e006457081712792225c56c85c31bd527160088023003e00644e298a102c6526c56c49c5938a14644e749c58b8a06540d785850baa0f1c29b8023003e42b40ea85110342276c4e88b512b965a74b8d96d5138905060d785850baa06e41e38a6d0b9e45b42e381413142146428889cf13a22d440b8857f090214c4ae487f70b7a27749af840b1132576c48489c50f4626aac50cabb03aa274a0a0c5c7101606540d785d50f7a0f1c53685cf0022008c00f801931422b640b885310aea4f24ae4889711321f9c2de917d02b244bc85091d32476242c48e9357030212f40178140b143065428b851102e24f2444c91d3317e62ccc508aecb17f171c2ea819502e24f2444c91d301ce06bc1e395c90fce1fdc9b08af931422b5a9b0c89f136e226c48d871108164d8427858bd8fde170c9e591b1102a00c404e80c710c2559a72bc1050b9e132425c85c1291e031406b88891cae2382c5dc7f50fde2c4ac5cc4072ab962de0088023003e0064b0145e5a0921792c5ac4e9150562ce28b851115a1626e2e38585259106e6c4d81b914d955763fa8711105d06e60dc81af080a468c44f89b717ae4ac457c8aeb0fea17542c298b32f5106e60dc955d14e9209e4a0917f11a6064c20383cb079a20bc416809d0d5e1eac413555d8f7a115454c87f50b9e3a0c44485bd0a62064c47084bb225e2394446892522fe234c2ba8407105e0f44416842f0e2a1eac404c3a12bd506e653a80110046058c3f785bb0a6218541e38611101620242e781931d060564444912f22fe23844a184b920e65574c3887ef3166176c40583c70a6e29ac54c85c5080e20bcae585170e1206e2c59c7a31532101c41641b9ac1a06e42428a9931631c4478c555d93ea27ecaae85c52b9162be0ac81db1e3962b63d985d90b0a5ea2c4dca75313605642de9870b13f1ecc8d0589b8f6658340b68a750326261cbfa98878ed60e74af856e387565b8ac38d87114f961d60c691ab25555f2e3fe9440aeb715d466c54418bb6066ca0452e98af24ba27edc3f128813ca679e8f2906ae0d6c7ed560d8baa1614b06574384da5f2ab74c41d08995b563b592b89e5f073c797569d8ae232baaf0d12f2bc154160c69505276958f62bb9182ac6b3e0c1198f74ab671684ad9543389025ba2a05c5810752493a9ccc17130e94c7e376963c927f24fc45e486790ce21bc063800101d94bd62c287da921b1204231890ca5b716dca668557131d4af6408929ba0a61344773526ba0e6055c9cc437b8c760dea171c2e30895488613497b2a42b1aac7b8414180e205028acc5b522b24fc2906c3f10729477e1db879128653b861f98ee0a34f2224a4741858ae20614afd5181870a41a41605157821239f24b9c1930afe118c062815912e543d697a8777263d420e3fa86bb2302548a825c3b728153fbe3888fb09e5f0fcc1db87912be656fc90a84532fe21f7487583331dd7521c774d2bd25353b861db84529dbf10640ccc1cf0bb603e4c2d8f43290a0c8465185a50332157c2b480690c0e195414d82f69947073c07c985b1e860c8417882f90332469a514d1b920e5289619081ed03d603e420c82f088cb08ec7f74433866658d2141c1d12c0109be0e8985a84c71a3c2af91de84af19ac96d42138132329c8418c972096074412b8ca504c609bc10992ef195109be5998c9900fa15fc64f81590b7a09bcbad85170a16326c9519157193909be79d97431d61084e5998c9900fa16141cf822505fa09bc27f8c9d0902145c64f8ca325ba11943888283086602fc109443385ae096476142139666326403e8a29144a327c0ac922102de05cc42388ad04263cbcba18ea88507120403e811510e221cc48a912f09d6165c4b88c9e84df0bf45998c9b2daa327a131c257194a325c825839f044a0744599851d0d2e14442828ca32eb64a8c06d8c9d1dc63bac9778ca90e223bbc16d82d105b20b5c7648ee11dd23b7c07184070c8a0a0a12bcc9720960e7c11281d116660ebc2198c990a3a5d6c28892a301b63b8c772826304ae09bc1388edd1dbe3a1487a8eea8867325c82583af0f7a0744599848f00fa10cc96f8ca90f4e5fdc64a920d19160efc0ab8eb524d6) (q (ReplayFast.packedGroup 6 0x65490e93ab13b528763f38aef0fee065450e8b0395c2487456d4a1d832a173c25c8aeb24f6225c50e4aef959e3d6c575cb51159a01f49e64acf967a2b8a43ac1af00e60044011851d02c62b3c17e8337066a526c43a4acf959e004401181630a3a145c0d78a6d08b6007c00c852302060244a2889d313a22d442318ad382b23c4a567c0110a2e007c29180d6949f1bc43ac4a1dab962722508ca110cd619c450e4a1195a219b45084a3395f21ddc5894a1f95da1ddc58449bb8eee2b523dfc0bd0f7d01ce2d880731376286428e8a7c937716c44dd8a1992aa250c8978e8314e926ee03997d10b62298c53a89c912631214422c3af1d064b148fe47bf88b6117c5498a6b29a228aa330c5c32362224c4d4918a87171c448914073908a01cc29280730b620504b558a6d0c22182c3308acd15da19ac1c5873112622be21c5ca63108a0e2c03985b10b9219845758aed1376176c566866b078e116c22f88290fee14b4a04818b12aa16dc4a18947225e49e40d487bf268d26ee57583c713f210148db8af90bb214d23dfc611003e1b1c37d95e90e7a0a6c17e87090f7e28e2330c38b108a1982498c71120c5198653e81930b924a7c05e977b0df628aa2d8c14115190e2e422814100e65aac22a893107162bf44dd8ad30b622c3c5778a190fde45644a18a4f225e45ac8c588150efe1dc43648a33159e19bc330873b143e24e40fe88a103ea0c4c7e44acf88b6417429e91b0871718543018845028201cc3cb96ab07162b3c58195d715d50e2e30a8603108a29b40a08a6300e624c43cb96ab078e116c5838ad515e219ac83b905d20ca251429e852d304e24047af963d20aa01bc22d83810716410c1d68a2104fe0ca41fe4b07908a38642da91bf128645ac8c58adf8eee29d2498cb0715f62c24b948aec908b05040398a6314da24c456f8485151a5aac008802302c621143358ad50d9a2b32422c3af108a2bc474192571119211681383af0c2a180c3cb845b0d9a2b344fc90650eea1db43bc9827108a07445a8914d00fa47f42ab920311cd21162e181931f2e3e3c78a8fa11cca0db40aa814f14263e1c422846e95bf121454696ab10162b7c8ce83af14ca19ac822821307ee57e256fd76d075e2994335904507064152509c7ef0b9e12e4a414931828201cc5318931160e5fdc586493182822a3453189312fee409c501493194c601cc308860b0e620504b558a6d12620504b55801100322b5c3358fab03a22774048807d1d7d27660ac8f5e92631c4449881d11f6124c638894f3080e27441828f9481c7039c4ee407394c60504536807301c6299238ac0e71e09038e29180e28a6b1fdcae4433188c61502071c1930b9e004400f80190a2e035c071833115be276425c85c10e2a0314a478b0f11121fbc470809100fa394a198c0e30022007c28b80d70a6a1c541984533832614ca198c5c10972064c2e78931018a523c444888f0662244457884630d0524c65a8893113b51c562ea83c72da914d628b8a6a81c7004400f851701ae064c72e80e30a6a2b8c3fa84072bde450490d8f95135e29141d682fd11aa284c51697fb079914d628b89c90326523c444888f22fe2444af795a90d0514ce1d7807d191d038e008801f01ae064c24085cf08b6115400c89bb15be276458884b90b820314a4787f51112245447096b109da14cc29a8e5b1cb21c54389809101c6188c03c8e529cbb145c0c986c71cba2b7c4ec84b90b824d1272ec51714d612e43638011003e145c06b85cf1cba202c37882129cbb17040c998bb1cba277458980c5291e0cc44444e5d8b82064caf789af225e45aca47881513b5270e405821286631fbc72e88e080e72994531814114da29f42bb80730326479454c85772a3616cc4a08943225e064ca478a8d035225148e9890122d6243c240845b08aa27244dc8a2b0662270c201929115261fbc655876d0eea179440a854f0a9a134473584970856542a4e1c577075e270a8f2d51b128245fc3fa8407105a1534bf7407394d629b40a08a7d245615dc39985cf08aa064c2db85e7128644bc8b591af035200c405e95b728de02fcc3889bb161e1fbc40988150c422bbc298853d02a2242c8f284bb00e64e4c36b5871ab6e2a4cb948a74a8df27644ed972916a148ae28d8a6a8f7f109407c82f68cd31ddc9fa922b23f1198e2c083b128dd00ae50c8943128a474c48789410fde19a43318581032632acbf787c50f7e1db42a7802ab09302f49e5573b82b23bca216c81322d610b2b6ac7f70b8e4b7cae4569d8df657caae7c07d15a94d8607387f526c1572e0ca966682830504a51c15914e94ece0e780f9294505060a08e5730e142a620e98489e7b2bb42908acc9e530564a0d435d9e523cf41ac835d27653a3e20d96289caf16dc2de8aea93ff0c84ae741b985b220ea0d0c0e730f905062c281b914da004400f814114c606844ff89f926a6074c3478193317642b42d08e571bd73d0c5a849ff94da05040dc8a63034212e42ea83c70b9e14c42dc89ff03a607544de819302b248e444485e911c21f9cae449ff834216e42988a6d028212e42c285cf0022008c00f801925ae37ac4ff819302b21fbc2cd893311262494a4795fb137a147c4f94deb94da06e453181a10022008c0b1858525ae4d4cc5d85b90a6212e426485cf0c22180c0c981590b36) (ReplayFast.packedGroup 6 0xcdc51685772ec228062f3841316d228045224a2d866e14845658a038b66280a4fac9f515962b5c55b85b3145a177a4fad7611cb2290c55d49f38a4227ca4f8c52100e629b438489e313e227ce4fa976113e527c629089f1159615dc38485dd00e639645218abb064a104c5b48e57148a28048df4a43942a28b6681894093e31c242908a6d0b665d844f883371407104c5b48a430bbe28064a1912f228d27c638485210e6627c450089151282546c83b85771e79280638485210e664e3c79e872322e62b5a4f8cab715824e3c9bb907693c72a7cbb08a9c8d0705a4546807314da007c00c89c90d06040c58189e3145a293c3848a0109e627c2500c70914da280c3d9933f08064b944fa8a0129664ddcbb84a038e1229b427989f51402280c3f489d48b1b10242c64e5b8f665e3272cca9f202a2b8a527d8b70b1a100c515831905ee0a3452d4a2d81ce62da4eac5b309722754c0b882b128261ba4f1cb03139217740398a6d08b6117429385870d2212d40378a2d01ce27c44fc89f50022007c06b80c520ee56e44a686c710f2553c17e89e307de535a516ca2d13ea27e42d9856f237e03144a68879021d28b672c9077279a25044a6975710f21c2408982fd149e28b272cd3cd15b5394e2ee81d89c3351246534b6987ca5c22588c1df29d11a0e5208683161f5ff45154683951a05a454986831607177429546839606298c536807313921a0ca408a6b153216d42ef84b9129a21e44a0891508b6117430580190fd2605c5158709051a0c6420f82f705e6038411195df09da1a4c53285550aa6161cc0984b500de044c529c42b24b91a0e2da8a9f14a6250c897890f22d60314341948f03461664409853d15492c0e0398a5b14da2724008801f01ae10542da85df128644bc48790a116064d3c8b48a45145a0f9c583c32f2e112c0e21485b515b6031425c84d71db627043638aef87ce48ca1a6c34d07b92b661dd822293fb16ccabf4169951a27f40b489c88ec70c8c3b14acf87ca5e724feca8d13fa05a4008802302c600640488a6514ea01f40ac8e9093fb144c242857b14da2a342ee8a4113fa2b3c72b91bf128642844a0917f02d2077c8a2842908be14dcaf181af00e62a6414b8a930e2215ec22a87e9266e277c3d687ab137229d420684bb28e21dfcb974acf93fa29042bd85dd1cae46fc4a291d32946161c22d845d239205b40c0806f00f612d434b8a0c93fb05a42ee8a6d0022008c00f80190206395c0ec8163159e161c2898aef13f205644fe8e6115b12bbe0738efe959f15ec8df89412162004401181630bba076400c8091159e05c40c693c8959f27cc4fc807d02b23a2a529d077154929060398a5a82d301cc0b48a5a93fb280c53686110c161cc4c5889fc8a6b19bc8c14169a02a29b4308860b0a6a2a6428d87310022008c2428a930e22172494a8a7502d2290451f45358a6a177472b901514da1844305851b0e622a64ae2848514c60c8420985df12824dac0708a4d85ee0a3451545358a6a62da520c15f1ec528be06883eb30ed14d6c2d845f0a6e578c0cd85dd039e14d44018423288247740b68a41145e263c51583a12e3e28fa517c15902ae28bcb8f8a4c94832b1c560857b2bca2904b6f8c968a6b146c53686110c161cc454c80110046058c53a848502b214d251cc0d10df64aca519d11b128516c60cd94d887c7200ca2084230336185401196df051a0d341f1407380e616c250cc4191ffd01ce50c8072944729d450ec5b724a926f61d892da90eb176451141418fea4cb2039ca7d10ea121453a95770022008c0b1887500e629b40a08159137a147c56a926d0a322b824deca6d003e00644ed897326a6280408180e71de525ce53686110c161cc458985358e223d8a0a0c1930022008c0b1887500e605041e38a6d0c22182c29a873112e626f42c185110d1e2b3c4fa49bdad5605647af8f630cd61c4456b4973878e14d42de84b912e626f4b1145358b8e17549a98534937b171c2ea83c70b06147c34795c915de1f9c3fb8f5a92e7173c3fa95fe90eb21d40398a6d0af226f450e851b12e604642018a332b0e42c44a0951b14d525ce54c851b14d61fd40c985792fde399c0e78972943b41cc28d8a1d15c25ca456d4a1d9282064c50e90490fce4a2cc5d4a1d8b6e250c897923b08b615e450e8a51194e0fc47384a1da2d644bc2db81930fde4f2cbf7881509a239e24dec9c900e629b44de85b70af246fc4a190a1225e2504858845b08be40acae58a1d14722a4c65d93a5279628bc56d80bd2f2928e65198a3914a62be4c5195b4943b16dc2bc91bf128644bc0c98a1d0b9228cc5718af9018a25c2519c0110046007c00c97d52c0528762cf85b70af246fc4a190a1143a4a2c5194aef8a6a280a511d7d50a6926f62db8579237e250c85089bd152632ec53a4a1d8af251c46558af0937b16dc81587a70af21fd4895840300e605044de8a232eda0fd4a4849bd8f4e0fcc4de876b2b6a28aa4dec5b72c662da24b9c0110046007c00c927f2c0521d653e85230a3a004400c80910a2e007c06b887500e6287457781d3137a27cc4b989f895df004400c80910046058c5778b5122c22b32577c45b02b23c4c7658463018a274250ec9f51596274c0e9969e90eb01cc2ea83c714da06bc0ca887503aa147428b8a1d2b9216bc2e38b0315d6)))) (q (q (ReplayFast.packedGroup 6 0x3e6454c4455836a184430584550e622a145368fef153111560da9759148106d64058a4100e605a45368455036a29f4542891f13923f9c109892714d5247e54287bd0022008c28f96ab14ca058c33589d914e906d60da8a6288ab121422a81b50bba01cc0d7816903ba29045368a9914c6108484887090af2179c4a392791286243cba5891f141a16dc5158421197e184401193ad21260a341f789272bfa56cc53590df12e712e4361491f863a283222ac1b500e605a42bc8a6d150a179c4a0979114c506d65208073035e05a40da85dd08aa076419085b70f4e0fa43de91db0806112c1ce84d52aa51156520965f153106d6308860b1482597c39883e90ffa01cc22a81b5160a171c0ea882113ba1dac8be8af888ab2bec2e381d51042275c3b5917d15d906d65208a6d0e220fa482c407380e6296c22a81b48ec7276c5788ae115aa573c240846325b911563b18169316e066c22a891f26a626d4008802302c62c24578815912e526d66cb8a99124629d248fc91f14c51d8e2918169316e1d8c48f85170f7a14744da9593294e0f94afc49b580220064048801f01ae2aec4e79161156d247e0b498b70336115448f49338ad24d023b1c19b08aa1d8c48fca93113b1b3453a476383a6298a0dac1b514f90d3648c89b11add06d6c5b81b51482066c7a1834c8d072b6c3bb8ae0869b1a0c5208415033605a430a80230ec657643fe83e906991d8e5208683139241cc4a1890f0b6e1dac0b48763113729d43bb8a928ec70f9422f85372bc629ac53684b9018a4b5426b468394ea05a42bc855182b2428a0dad8b7148206d4a2087e72f962a4c53a940702d106d60da8169161e15443b1868315e11d8e4aa894322d6428494187631136107cb6f8a3491371ddc73f4763abb239fc52846838fd22b7c89c455195922be43668b1287c726ec56641b587c628aa0d0c423033632fc2b491dc82d305a4c5b81b514820684341855115911a0e0d08a41151a451454c41a18d06226c2f486831136004400f85c5123e035c00c816902060684546889d0b42167c520860b0a5224cc209876306460eec11182f8926729b4008860b0c0600643a6875108261d8ca248b69077608441118091129651444df491f83421a0c44e889b0b8a171c2d0859f1052290453686110c16075429187311f62180c30886fd08b61c445768add15a251242318a311f450686341851f0d06226c2e386030c22171428e86fd1052182c398816914da004400f80190206035c2f4891f0e222b740d089d6923f116c77e8fad1f4a3b6407384d113a522760da868311362b0429885af031a29b42e785c7158e1fa42e28abb097224cc492927b135e245c44e8ac30a3a2adcad5857112392276388913f0aa64cda44dc89b036a298a44dca8d0d0605a4536801f00326204081889b16a206340b8889d0a2e14445769411159922760738011003e035cc128ada91371a0c546889b3102272244dc0110d062a340118163003205a400f9881020629b4073973a898715d42de8897113242848e99435310e498222ac5d508be14dc2e395ba836b2a34341858502d201cc53680110046007c00c8a5b036a58c42a88a9908121754bd481710f4652ec4da889d276906d60da93fd153106d628b8a6b0a3a299429189c90812039c9d7891f113e06340da416982d229f422a889b13920044011816308b6007c2618a750a2e14740ac80d714d63b34532489b951a01cc53686110c161ccc44d873115321c44008802302c6528c7b1489ba902296a3f5c6d508691c1621297488d0705a453e445582d22a340398a6d08aa1c143f5868322da148cc2d8aab156216fcc4b46838fd601cc0b486828fd705a43f547058e0a1fae0e88a7c8e0b226c341d85b155111560b48a8d08aa1a0c582858915c51a0e0b48a8d00e61ecc65f86828dab2784473468395522a7c2c4c5c503a242b222ac16900e629b422a85511552148c555851f154a49b454e4551a02a2a3222ac16900e62c141378ab282d32a3422a81691482520454c416980e6296c0b4868308aa29ac53686d5083e03e42c485510d591b5620185b301f2177c4a1912f0b1227542cc8a228b131c243888485064a29322a8c5b30a8e154ca4991be88ab05a4535807314b62a340b4868308aa12142a887b314da62dc8a296712f1a1c2454986d10b66116c22e85df2ec216244a089450e821cf448a91d30cba44fc2aa85450daa2adc2c384b500de02340c38249141d1b5636885890e7a12e42d985df1286243c269861d28d200d44a08915227e120c2a2916b225e1d04bb085cf060219dc4ae88f308da063493d8caf251220443f590d88aa31214308860b0e622a6453687110bba29b422d845d0b123ec48308135025e1494777858709a245e425a44558022008c00f80192c0629b40398a8d02d21a0c4f889e30e0a296c72d8a63153205a4341852114ca10245368455090215dc50a8941128625148bf9793121e24042748a6b137216cc4f985570aa24bcc3f88a7508c6134c36a849693e728544a090b127691c1619b85210e0a2b2c5018a9c8e0b296c2bb89f32a3625044a18945122a44bc48095df01c20cdc308860308262da417c82f7051a27d41f487050eb21974349963d01022884502818d12c527d6209860b00322b6422549f38aee0cdc50049e38a42278c72d89f313ea) (q (ReplayFast.packedGroup 6 0x64c2db90731282250c858912f234646bc0d4923b17a6053c03b8d8b00da2d4401580e51b1101b6839894d11da12246c383af086a16dc4a1912f2476064c0d491af029e01dc6c5806d291e0c146bb8d6b0a021212244d073128242c48d18bd30b6e250c897923b032606a48d7814f00ee362c21287b324fa3624015806d1aee0d0639798408057327c2da8b5101f229c453a83170056353c20c81cf290a421c0b681772c1604ec037925d20560e74b328cee80572d440158d8b080e1fbc0c990732a4225044a1805791a644bc8b583cd291a62f2015c0f9084a0d042d581c9301633bc02b8485005615da072c0e51a9e1094948805709090d0664f842520e6250c8b580e51a9e16dc3f788150d8e462c3b5912f247633bc0c981a9017a250446980f914e229d418b83752382015c242872310820bdc2b487b90522072c30c820700560b2a072c42501ca4ecc5a840e5afaa36243f781930b6e10945388a7501ca5dc44a08943193e234c897916b035246c48fc8815017a1dac363834108f7055c6774341862a0fc41ba82c705964704148820724165882072d7d51b121fbc0c985b70bb229c453a859f0b46169c400857b20e6602c4a18cef274a44bc8b58c9f1ad606a440a831507e202f436382c7059613941478205040e11ec252849f25ee5cb2052c4250e5e0404995406d8bba04142148a7114de29cc53a85b70326177c64f8943129a44bc47691af035200c405f806d01c2039c072810917a610d421281df2056053c1d590a519de213461f8205114e0c4c81c8f6680db16dc0c985df128644bc0d4894121625e8c5e990730b6e250c89791af129a21e40368485014a497c182922e814b015c5a8406da0e616dc4a1912f247646bc0a780771b1600c44a688ed22d6250448a857b032629bc53992df313e36246c387ef23f20ebc3ba876d086a01b45a8851b1ad612e4b2297ee80db41cc4a291d3125e250448a85b70b9e02fc08688ab0a9e15542ab817311c213c4b0b800709765c8a02bc5b70bbe064c4a1912f035246bc4a2892f22d62504858902b2346053c5e980571aee14242818d5f1ad652346c480771b16109403640778fea209a036c72f24fa61046c387a3075e47ca02bc5b70bbe250c89791af029e40ac0c981a9006205342ef89412162468c5e9917f3172362c21284e701f233bc05e894d11da250c8b5890f0bba1ccc5388a75193e0c5c02b8d6b0a4a52346c483f700da04d404480f080af327c18b85df128242c48d18bd322fe62e46c5842501f233bc2bd80bd122a234c4a2810514de29cc26485150d06357c09d80a5005601dc984809b018e2194424805700a63ab45298eb680ef13a425e8e89018e01dc4d640a58902173427b84f10b2a163c05284bb10ce031c45d88cb10ca0a1c42483cf00ae0d043b0890880db109484384e70e6629c453a8d6b0a4a523425c8d8924fa1fdc6c383af086a0c0461f81fd0d860b2c148828f0d8e1bdc269920b08c2210402882e125ee0094244806c8aef146c291850f0a42360c2bb8d768bcb4ac45e945778326357c2bb8d6b0b6646fc4a1912f035217946c486f10c72415c26890528bcb1fbc73885e48057073c6a781d11b0641cc4a1912f0b6e46bc0a7819303520d4c4a2890122d62504469857b14de29cc64f83f71b121fbc41388151b161c54242851b313e143c2908d6b1b0e35dc6af802b28651c568fc86210fde064c0828a6f14e652343648d6b317a145428183cf1abe35dc3af97e30902232c46688f90fca194c46487870cbe125a341c13530b634f45388a7500de140c6bb85151abe120428c8d830aee41cc4a0894522fe240424d866f187e021c0788403084a55746c5416997a62ed42b78cd882bb222495440998b7a030c0ae81a480e70264549807314c622740b445518e12593a039c073013205a444d858114ea154453e445b8b6e49aa1f1c1fd177506d60a7884881c7104cc2b40738c2a026430181690f7a1e5c04c8a9314da05a40398a410132038c53a8019035e007c28e851f0206180c3bb81b52c96144474d871513ae419c4e941b582d201cc07181af0f7a160c2ea86150c161eecbd440e382d201cc04c8a6d0022008c0b180e307c62b340ac917d1e3607544e840e381c606d422d85170d05116e2c080110046058c3de8a1f2d5619ac22d8adb02e214649a88b5088b71ddc0ac93571e2a07544ed41b58022008c0b184290f7a06d43b185172d56116c58481590cd63d723b1c0110046058c0ac917d31423c6a22dc01108b6008c0b187bd2d5605c40ac91e71eb212547ae41b58f7a2b6c28b8aed2d5619ac83240e381c629d4008845b0046058c23181591eb1038e26480110046058c22d80e30eee118c3b181d515a5038e26487bd0c22180c5788aeb03aa148c37e8a1f2d563ea204cca4101c602645318a2b07d21ff437895b3289102660718a41101601cc0d781b5013216362e39844836b06d453e816900e65c2c54c44558a421a7a0daca41255e038e2428a4101c6597c5318a4101c6597c22a8073036a05a42498a6d139214ac264830501ce202c53e85b70f7e32ca071c455036a01cc0d7816914da184400f860b00321cc448f84290926040c2c68eff1fde038a2c6cafb161a16344eb491f890a18443058731036a29b448f8fef1591247e5368a41036a1844305873107d2) (ReplayFast.packedGroup 6 0x1fdc4f88bda940b055c20295db234a17042bf8e1086bf3e14788835f1f35280e31b94ee940307fc16082c30df2035a4f8c42513e127d62888dbe93e3200c3ff87f708520fec40085ab13ea2a445498a01077e0ef49bd8a0313e23642501c7f703261d8c3b589871b1128061d0903e93e310a42ee89f123b927d640187f71a8927ce40187f72de127c60b683a11f95278e0c98a1293c31cdc3f249dd883e4e2a4edc1652761276626a960493af04247e049d5846644624e9c3eb192d27460fd88a12182559a4dfc04104d2023a4ddc083137321748d649b58c3e08b43228674935b1324a63491f891e025a29bc64b0a6d206e24a881a8a6f14e429b862b27b52476029810b010523be32495292ece1c62466c2070591232e2b89212913b17142e38e9a91371abcaaa90c9050d21d60a3816290cf5e7c2f3447588ea4e9cc2a45798b6a15e497e931a8a7f1ddc29f47518ea25322421c5692fd1209e0e7951c903700bcbe147e58b865de23e8d65f10e91efe2dc87d08f7715fc9ab479d807632423cbc57512391b6631286d889431724250434f8c520d3a3c3c2a921c1098e0e982628ec71ecc97a46ff8d661bfa3b0c11d2a311c562ba94708d8309d4bf246838c4e43ca31cc0412f5918462db8e28867b202c19e45f98a1a01ca2fbc041244117d615995b0898f0afc50440b98172131a2d2c50100e5163e2be91e88aef15fc946454f88ae50f2278c5812e0513a62b9921689c315cca2f44bb8b9e5ac2250c3e92f0911ce2dc911c85131aac144446f81a25d1a21cc5bb27e10e162bd92aa86ff171ca61434f807611ba105c82b240e17e20f9cf931f06091c0f9956b1d2d07ce7c18f93045e3dd20e0c5c10382165c2ca9229291d07062e080c509ae4d144888599134a205209fc03d2741035602583850411010e312906a80634ee48124027806242d40f9822501aa110421b834f08e61b0414d85ff0c0e183c35c86bf05f2010c013803d129604fc1db869b0382582209fc1f301aa11040188225008610dc2398027007a252c1a78ca301b607b414d85ff0c0e183c00884bb07fe4e743eb84a080870dfc10540278062035421b834f05361ae46518473027e07cc7ba8027088208947b7822b044e3dfc3128ee31e763ac4021809711de408424788a709a24f520e0c51d03810356be380d5006242d421c82d119460c8c167947b038758ac29540d581aa168420c81c9038e0b3c0e144bd8c4e4362252c4a5097a423c12482471d4d12f62528ea51fd6092c7fa44a5894a12f411882331d6512f62528eab0472405a252c22f046e08d47574243848612947eb822f046e3f1a121c4bd2e8a08ec1218fec897b3ee47da82491f751296113822d3149035601880d5083211ce0f694dd069e563c00c80ff2149035606a81f3044a00c485a800b05361ae427290bb008611ca06ac03103e602bc20c8ca301aa00f4023847388e63dcc75a822b1fb911ce239822904823aa2239cfbd046a3a8210dc5db0b5a158c0e3413f806207cc11283530416086c23984bb094a0d7485a81ed07fe206c7a297c708720b441a7829b1946564c167861103964294a3d856709f604fc01e81571e4a3c7c11a8e8c897717241ff44a586a600c42398437069e0a6c30881ed0c1e181c2ff84a1006210dc1a7829b0c2207b422086bf05f260f408086b90c1e181c2ff8ca30d8211cc0f9822506a6082c85a90ad038204fc01e894b07fe1f5c9ce44a18f3a4e741ff447380620d4c10d81f3044a082c23983a51e8a055c792447380620d4c10d81f3044a082c2208473094a3db425044a59e4612941b38fd2894b40447f982271fa11286a9a8f2a88e700c421b834f0536110435f82f902021ae430786070bfe328c360835303e6089485a879d0f3e45b40e0852a869f07b4005801f0166429210dc21b0536106430794dd069d086e00d83488417082c10485ff00160a6a0f9c41903e60b3c239821a893f189481744898c461384237447389aa114210dc03118550706945810101f203fc22887590bb6086c2b181c10b5a11cc34f83c10a260fcc2e54473876e1f5c34883ff24e6149a10dc0730bb6071c2d2821b0fb21f543eb926484371a7c3dd84a083e7106401885db039216842d285ab2a5e0be418d8c2a827f14b423984e48063122417384bd1eea07cc0f1829f07e20f9c15282ab035e1064a6e83491dba00c477a8f671ed2026c02c8109027e03b443688af109217dc10d42ad80b2432c87341f39eea12f41f3848905ce0a7c1f882ad054a0aac01b841929ba0d2424f8ed11da63b14113835b00b2515c0f9449fa9ba0d24214849f094a0d6c1138f8909d23be224fd4dd069200dc0f18429093e135461682271efe3bdc7bc88ef0136016409f88a1147a210a24fc4bb0452127c4508707118e52e477b8ef9218604fc2fa44bb9ef63e4425d8efa89d3434cc0c44bd89120a7c15682a505563c241738f0d08523b2c78b8f071de212ee312822721a6403a24fc03703e6606474f4489853e0fc415683e7054a0aac7ba841929ba12242528f6f0852089c25d8ecb093e3c6225dc35b083253741a48f8a894b3c347b3835b06ce0d847bc8f8121ee3dea244cf831f6210a47b7822709123b2c24fcf1730321cdc83644898c92089c01b954503e503965fc8bf30eee2fda03bc60123f501b618997328057))) (q (ReplayFast.packedGroup 6 0x361c21c898694871e6cafc982902ae3d341d48bd89463055c1d291888aef15dca7647c98f9247e2511cfdd06ae3f4a50fd095291906fe0df8a1f19cd28869a78d4e943f055c3fb880313970fec50245eb80164c4a2f0ca310bd6178424245ebaf4217aa32dc7812e3517ae2f581b1143e28822f5ca210362200c3f392412f42350a2f0ca211462196c0d89809100606c42f587b30cb6167c2f09881139606bcc5684032b360eec201959b073a06340d885c302ae05c4647947f16a2200c03d8c4e939706344e5896311124dc49f78aa08bc3196c40185e1154e505455145e18bd61ecc2f093ef00e5178651185e114830594a4f45e18cb606c4a0a85eb031a17842218a3382ca4b322f0c5c310065e946d78a330bc1288e0d8865b031a200c4b1888d124a4d3c6e4465b8cb6288c4018d3e944728c440193531791196e0df865b144528c60df8a228cb717ac3d988031462107432d91c7294205b452b8a5b27d20e749b6465b8362200c22d8781154606c42f581cf08b61dac20e8b730bba1ccc2d5816502ae3d5432d844309ea49d40e64a31900606c43f3815722c62f8a2f5c1bf0bd6288e4018d348bd717ac510c80319c917ae0d885eb143f170c3f38a1f0ef2204c4d389a3222624bc0ab944e943f200c6e9935317ce06344b1888d124a4d3c6e645eb900617ac6a149f5aed246fa32dc0731eaa3c74221865a93e71c244294835a082110c82845eb8ef25bf20adc3a902b61df47a645778dda1d620d8ca230fee20d46c889f50aee17ac4f9815703622dcc21d8a0582ca3d520d8c1d502ae1fdc6cd85810752106c50f818d02e24aac43e90b1036203849958d7f27922d624fac5770bd627cc3fb859f215a17b40b2879b2bf215742b6883f080629140ab91a530523d322f5c1bf0bd64d4c4f98a21148520dea6f902c906b06fc2f5c7f71aad15de41a89f3037e1fdc4018157144617ac6d58dd526a62fa49f7963b0aee37744cc8dce8aef1fdc4018dc526a62fa45578ab1106e167cc40959b07762dac1ce986513ea15da2f5ca23148627cc0ab8837037e1fdc40181650bd6147c50281d503a22b145638e031482379c5fc959b02e214641ce90af1be528162cf85eb02ca27cc0ab8837037e1fdc40190ad140a29022f5c16513e6055c0df87f71006167c2f590ad0bda2904a508a308bd7200c3fb89f3106e05940c98157037e17ac5628ac71c062dc4520959b0b7a261c1ce876b191e1d8c03e94291bcd17ae2f58193106a1fdc9a98a311b124d4c3fb85d92552261c446876b1202474c3b197a915221974a148d672c921272518c7f7149a28c42ba8b50949b064c0ab87090fee1f9c5268a4f0a2214145288e33183261947134a518b7a15d491692a91c7238ac25d8888949f064c70e94c11c4529360c9857f149a30649168c26949b064c0ab81710f76478c43f912f25525312522c3a91b3529063cd8a4094871fdc6c84a4187f634347a94a31832654dc5c24a2393e628863fb8803141f40dc6a24a0583aa6204afc844d08a20cb41ff49f38fee33da32dd7a50a59195e17e9348837f195c40181bf19ca33c48398193128644bc50e8cee8caf200c3fb842907f6195c1d787bd1441195e32b859f215a200c3ff834b037e1fdc21483fb0cb640cc4f981d1084a2dcc8288b3f060a407c67283c905a2402a4f9c59f215a200c0df87f708520fec40081d70a3204e480f89f320b2283c87896d7176d27ce39987370e72415cc2190548cb716142cf865b313e121232dc4292592121232bc1bf19e90d7e0ed8f9c837f1fdc401842907f60d7c828842913e606fc278c42503ad06fe0df87f7100610a41fd84f106be27cc5028a31077a0e7421788e522d6109441b90590f661ffc400859f0bb2076c2c2960d0a3e195c18e92c9026a04bc28c812322e2407c9bd876304f641543b590c7130a1ce495e8e0e8caf168c2c2851f0a1a195a0dfc7f7100610a41fd89f3140a28c41de8a230f661ffc40085d90abe159c5208837037e075cbd48123063a04d48b8937b0fb6196c10e825128ee31c232dc27b0cb6490a520c7f7100610a41fd835f20a128c640187ff06961fdc401842907f605945184a358f661614af8862d0fc528c6819903f145b0d5c7aa4a058fee200c21483fb144210a45029074942b46c46689804940b1fdc401842907f60e8c51044398ef21e046c3435f86be1fdc401842907f60efcbcd903e86bf13c42018a2d140a0d7c51885c32476224c4d484390b861ecc21487e717a629d453881d107422854a008b510ed6156c2424a318b8648ec44989a9087228c21afc1650fee200c21483fb0ffe0d2c7b5978906bd28c60158d828ab7156c8fe4a2d900613c43f3975b1a7928861df903e942b1ffc400959b30d21d8a502c3a1140a13c2504d195107d28164018405035e10a42cf924f281615ec2bf98311a7e34dc85689f18a3e075a278c7f7100628b440189f1085227cc0ed81d70a32147c278839d0fee28245028a212bb515de6ed8c571b6e37140ab8171010219bc2bb44f190061fdc21483fb09e20e847c644f18fee10a44f884f10f661ffc0ed8a15231a57c2516d6f31411288e3ff8803069513c64f887f709e22f6c3fb88032de513c63fb8d9b13e2287c0c684f0944317046df4a1f8fee2f6a278c15709e128563f1858503b5283e41b90509413) (q (ReplayFast.packedGroup 6 0x8fc7c14885866e221426a8966910b36ec374820d00820cdc6568429138222142274cad866e16e42148c2b138258d47d54b7184aa1196328806485e71c941794229995a2dc4ab582292032089c7fb422984521192656cfdd1f92091c1178ea12ad63ef25ddcb711fba3f241238ea096e32dc475a823b1d612dc612093c28dbb03bc43788c48b731d4c40f8521066e54ec22987d70b7209acb1c45b9903e114ca1884d50cf230ac3288bba804f148c013446fad122f52013c02708de3282059c3b7286d009e2378337004e1b742dc83f307d254f4883968d0026002c0599663027614843a9809509aa5a9422845b98b7211bc19b8967aa76114a2dcc0270dba148423783370852135465697eb2b3210fc009800b0166025409d4027804e06342db857b08de16e41f991bf128644bc99281a69197451c67745b9804e11bc19b92b10806400a013c5b9103e0fcc0b2953d004e526c5e94027aa7a0fa4237802705ba2dc4ac945b98b6e15ec19b876b0b7217fc30386bf0eb214848df894321421c5433c8bd30f7f073cac9467989aa1f5c34f45b988de16e43df95b30cf11efe05b86799e862f4a2dcc76b29c511be146846e8a1f16e4465446f866e19e428783f50de256cc7a1846e8a1f0fd4287446f8cf20fd419b95dd08de100c22795f907ea1bc440f8337070e04bca3c446f8cf20fd419b846f0a1f1bc440f81ed0fae1e243c7896688df19e426a83f50de2207c3b5833707821ba43c6838708de328c3ac85210a1e197429187be994707b439249678e4a1d6233cc3f5066e114c0ea81cf0a36148428781ed07ea1bc440f829108960b943ac80730cf21974aee84030ed61efe6518cb312ce1efc6c18d871b1616dc8414967979e4ac46b647bf8b721efc4b34cb39ac24ac45e6496797a235e46c089671af9328e69d8d371a7a1efc69c4c918a1e01ca392c72500e6565a644c00f0042058cb134c85831a05c4bdc897098af173cb5c4c4f98563e0c7ba8bbb046633847d54bbba3763e0a5c5d0d50412010409d4b7189aa0662589d38921492c3e0cc80f92e4d2c360b2949a9613255469f4a238a2e12121adcf4514463caa1aacb0906aa3cdc1ad900c86ab0d841aa8f3496133f0c7518f2087930f2480046798cf244ca582cf6506c72c141b183651e552c167a783671fb92c0e9db8ce091af010410443578fea102c7ab88d706ae20d257dc4d504fd2bc62fe931095db1cac3dc978c95d759945694ae3829a594a570d3fb20e52b7e00d921095bb16ac2d094d295b70f64a5883de95b331cc64286d119112b5e3fe8ad58b925daa107c04b2d1e18041074ad38f66014441d4ad189aa025a3b4c3450ed125663108958959b2e34620818d226230fa565c3f11d1d2b263d9805127b111c63688470875b25544a392790b6e0eb418096d92e9649a492d4ac783a245b2354c7ed0d522052560d07702be250c89792769577170cb704ab78346069c0bf80290322063c03d8075216d2ace2e180c50da211c4a474ab1b0622f62557c5b71557459c83b4aa99b1e41dc6c34aa7adfe304a552c16510ea0e4a551c3ab146525ee2b093ea832b0654202897a9543161c3d992588e5b0404396962a953f0eec9bd87dc953b170c9784a9982be4aa4532d09b2bf5292e2218f82893315fc48091d3269a1262523c7352ac52916311803508d528ee39a931c946730dc1d78c449453187c122906a941317f4ac14801813a08ac44d465980521962133c63104ce1a722f0c07329d61cc2185c10b2aa2509418544f38b6e5f340d144718b2e16648b284d68873064c47a41bf9b1e502c5ea41b1abf21142028c16100a206c42f081570326170c0d3888d124a4d3cc058d8282c301440b081bf26a610e454e8a32887305940df935300a206c421c85e080a305840df841b036217840c985c30b3e20043d993ef00a24d4cc408a65073a0eec6778471162e2e2c0ac918888e3064c59f8ced296a130c9e4405182c206fc40087b327de01cc20d8b730e56470c38480510bc206c40c984711a5a44c4692447182ca064c2e185ab0b4e1f9c2cf84f31e8628a43b58a0902b2348c2bd9073143e219c4a18d170d8e44bcc2484709453064c4c391f91a4628a44d344f38326170c27981a71412224c3b596f689e7064c2e1815902aa053c5258a471a3a348c5df84f30af641cc50f81712602250c07580e9225e2124ae381a894133d5478e81a70886111489787dd1e9e3cec4a186310d1a41cc795823b186120060d885e1037e28240ac8cee8c0b1ffc400860494132824a0d8a9894131fdc9a98a451a4e2f14a16971a8c0b482c5044161947606c42f0980b037e05840f4860503de1ffc3fb859f0f3e0d7479395f9088642b453c4a9d8b3e42b421d844314c92a6669795771a452a167c1843b203d29b60c985c32dde47e2535c64521d129962c285d90f665ea4acd4a53812e2cac75d4a518cda1f22526d051200e40ca028ca51037e29349a9841d0ffe1fdc40185ab06461c8c8d08f43069615a40b295f90296112c1ff80510aef07ac0f682f280a3200439185ab014a01cc52991a10ad21ffca76938b0aee19ecb08862f0a4e025c069805094a707a42bb863129d929360df97a10bc206c40b28a4c94a35e840df4a4f80764b9a526c43919ea29160c9921d19dd290ea8393c888731fdc52181932816) (ReplayFast.packedGroup 6 0x25044a188d3225e2c140c98d871b1232ac8d893cb0ed6053405e855b193d2c161ce8d8b20e62514497894322d625048bf8dcd0b6e361c5398a6f1b12516c655931b102a1f3c3b686a71609376e03a83230852365c1db8dab08a2236c4e045a597a649fc6c5414b8bba169401386ef064610a46cb83f3250e56cc3c68dab089e48dc0ec922306e60e240a589c09b57100c20c85e48b4b36ac6cb414b8b4a51e4a3980d3019a07b497b814b2715373e1d8903e9b9b1fd43f78e468ab70cbc37983f10ab536fe19795d29a070a04681402b8056353a6ddd0371a5536ae37795f29b2f40dc67744c5860a5c5c2ef422980a24e02079c2290485032e06584c5033e03cc05d46eb86320404039841f07d6365cba693888dbf1b7c3754d9787d61bcc069963e9af75ff464f4d2faffa325a56bc3ef15ad34a66c595c51b11103646f840c9a2f13ec0394d03a25e45ac0d48815017a597267fcaed00da5c3437c86e7281932c632e8f2c9847186437c96cc960f034cbaa4b058c7e2562250c4030942069a4eed2a70aae5ce246dc3f1160d211e3738291058d0e166948e4302ae0ea47a741b582aa06d210dc3e90df62b5c9d68315051a308c16140759ad6086c1c280751a7a17746b58d8920e6250c8b5884711b6156464f48db9b12362c3f286c7193e0fac7ce81df01a25e02423cd4f0bba076c5e992bf067a362c80a8d868f8f15a42af83b90d261f8203acd3d1b1201d40cd87c71b1620964019449193d1f1e03a8a750f8e209464f47c780ea066c7a18b51035e104c2148c3f00f61f1c6c389dd090a0c0c5708c9f01c20c54146931705ee0bc40bb95808f8f30fc414857b2a1225148e9892f128245fc5378a7326364c2ca2d92a72d0a32c420693310f9e357c27e88db0eda1dd431f8d770e2624d203ac4130af654244a291d3125e0f9421485dd17a64ac45828d8b081e45149ff88db1b0e121403a84d5063611240ec87c7193d01d60b8857b260229bc5398c3f2d0a32c496d81871abe05540a7807509fa211c0748d76960b2f4c0b8857b26020384a84894122fe17743f4841314e229d41f28c9f1fc20c54146834505ee0bc438486552632361c1db844903b22c0e068959d241e5e024eec41516d20cbc64f482586360f9420a974d03363f8414681fd06860b0406980cd25ee27723e3c28d01a25a1a2acc3eb051a6132219c1cf08650e160b28cef1a7a0e140ab8c9f07ce3d52277cf1d1eaa110c1f387dd16062c1210dcd6b043613bc2e49073128a24bc69e83ed0f8e362c2ac8485252a361c64f86fb30361dac9e8806d187d1f1e1f687fd1a9e41cc4a2892f0b921f1c6c387a7248a5c023e3c3ed0f222b5c64f44ef84360e16839894523a6250c89785b70bba353c67783a102ae4db48c28385034e05b42018bd30943062c8ee421b9a7a35acb2f84a11b161ff46b585c922f6086c21497fd1381086e20a819b0392086c25b84c101c241cc4a08915090a35dc38884ee89431284b2f8d8b0bba172494a946d22f60fcc2db907319c2250c53a848517a629c46c381d9225e05c495893010f4e100c07085d7064213543e3973f0b921ff4412839507360d0c1a282011bf641fc042821d3072192c17c47c78ed61f1c28a8d5e99c316dc2428bd31b0e4ac43d384032cf6175eb4294cd187d128669e85c90ffa45ecb2f83e91b16232c0cd841507ba5dd4af185d7096e12848398941122a12146778d871aee50fc388855509d512861f484150ffa10a42e484a123961e244e09176919741cc4a1912f11962f4a66ccdcf1b9a4ccc67f49338ed61b1c1f8980d072923a640a814d017a1dac332c6c70ab70dd41ca4079875e47f447391d3125e23948b5912f0b861fbc2ad876d235e4f2c40a8155029e02fc36486650eea585c2ab87a900f222aa332c6650cbe4b3c03c81731155199e49991f48847200c2114499a3fa23a443b88e723a60c1403e8c4f23fe05fc08a84990cce05bc0b9815530b93346a7f834c8847066c2ed8423268225ec8484cc9a63e01b265fc429034132b632e876292ff1fa4bfc85b50af6454ca8491f71282250c4a687ab0f5a45fc8b588ed105e5de421786210d4e25fa627c07d1af610d25c5c6d1038128b6205955c8a6b15fc04085348a97050425c854a92cf07b40f790ec910b011cbe4463d9d763f8c12290548c7344cc40f43678af6504a108c5a107c1009e19b821107ea009c37882c7025e0d9a2dcca2d20650d9e19b821107ea009ca3986f1103e0b1c06795bf09aa5eca108c0270b720fcc1f4953d0422332431c8f6f1f165a648d98fb306ce3c7231cd53d2a620ceca9e83e9086e54cc64a42118b7254f41f9833704223384a938b8b0eb20bb4627421189aa16e41088041009654f478e8e9702fa3e4a108c5b907e61484442953d066e041410896630c621d6431e8639024254f439989672eca3eaa4b3d53d2fb6114231ec13b05da18f2442c5b907e654f419b804721aa4f9ca2c86310eb204ac26a845105d618f22dcc337110a16e402389670dd208341da812f08a5259eb319475103d16e62dc888512ce32b2659c0550c8a533a656c337185632b46599023048a04ac7584cb3847e08f40958ebe995b0cdc7f28fc9049604ac75049678b72135419b8cad08a5221619b88850b72259a656c13504fd259e21489c108a613546158f6f1f56)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfcc3ee86c70cba16949c1870919ba1cf42424337a06e15ec6b593a5143e1f2c5a883371a491f2e0c989788b6716742d3882088ef34f46c18d970b6602446b58d8308ee51b44ec85a51b120fcc8378c9f128a56d4497876b02960e746c3945b0f9527662d984771b120fcc01397d50d0f07647ce45b39b0611dca368091144636246c384851ad641cc64f83f30b4a25148e9892f032616cca2d868716a24f040a6945b193e1064839894122fe362c3fa932d0bae35dc0fe8101210e2762343c32d039e0fcc20c9665290a28947a180f9086653741ce816d02ee16842d581870f9e01bc32e813b0d0e582ca738a1094473624bea8119080617923fdccb10e8911de6c1880b28da02446b587fb144633649d28b51066f0cdc3f781930b9a35ac2df980b20e6250c897916b2796205426884cf121639c47338e790a4204d4221847726f22eec6174a23812235ac51181931a79288e69e89798fde17342df842920e625044a1912f22d64f2c40a84cf11c239c4733892787e227023fdc0911ad634f450f8484870b1064a3d414b883248da048c09102961fec1c28263124e2eaa1c2c7fb070a25e4ae88d8692f302443fd83850a2e14440a585c52c5e2f4c2d880e109fe36246c5945b0fd2357c242820b1aed02463fd814b0122202c493821281231fec1c295d11b0e1fec1c2814b01221714b17945b02e214446af8979187e13542099665193d0e163fd851707091a260ab91e28adb025c75d4489a59a2efa1c2c385029610a449389c0870b12143fd81d317a60e143fd814b031a07545a881710912144427f8d8b1abe50446bb448982e207545a89145082e200c41d85110f46386c27f857f148638c21c2c7fb070a074c0488bd2870b1fec0a581d503a6144427f981117a616043de8b512d0a482459586a11d7e5a0cc238e2e8297052c69e437b9112570c5e94357872a4a641634161876e564a0a5c14b14461fea0a5c42902961fec2e2816106f61614ae894fd087627041f881650b8a62045a895d103a613fc288838517a60d5c244438580e6387c71a8d2b0d12055c3dd437b8ff6052c0b0837b0a2217142f685190ada13fc5a8838519aa0fc40b294ae870b28d41f88165293e34ac68883851a3928d665c8ccb19ae0e16335807d2aca0d321bdc4292a7a10ec4e0844303a60fc40b2837b15ba28d41c24add9c8a0d5c693437b86f62efa51ac96f281634aa0b0c7fb0b8a052c399851102c2161427f95d1310253f4039843b088a005a0b0c7fb0a2217149a9814b146a17b428c855d09fe2d4456e83f102c24f6256eccb919aa2eac665866b273128d63fd9353029610a4a9e89c107e22f4c6c380919b12502c67740178b0a566c3d98a35002e18340f5800f03d21f8c34e809104ed27d60d1928f0229052e7ce814b2a751a264fb959b1835082e388820a86cb0edc569414b8d121fec288814b09aa0d9428c8ad116563a5a1b2c73309aa1a840ea8ad116563afcb418d868297052c1b247fb89921e960038d828d130d9434495d102960edc21f8ad28d131324003814b076e05949668d2286cb362c34484c9000e360c3d2851106ca135439986a11b0e5a0c7cb43658d121b7c264800706ca1a246c187a50ff523a620c84488ff71064b3247a583a61b7e5e98171255a361a344c4c9000e1a24ae88d828d131324003868916a207546c146899b1613240038d8309fe074c5e9840b036e35da329c6c71fb50d96264800719de360c28c84c9000e360c32985c502ca0f1c28883650df6207c41196990ff251ac63846538b8a17540b283c70b0a144427f988106ca01cc37d8add103e208cb4c878f0b46169c3fd8c7103d243146e591d109ca5abc26a86810fc50dee60d8c190e7e305a1b2c36509aa294a1b2d03f1eaa16e41b2836120b60dec7f1455ba07e3d542dc8365217a416a244c40b292a4d8427f8d1c833316d43f789f48297106c2148e8f1382113203ac0512515001e003802b00e903c66dd927f177d001e6b58075029641cc4a1894111a60664aee85b70912001c5a88d97090a03c426a831b1b12327c1f8855a81e341cc4a291d30b6e361c61f85d70aae4a9a003cd6b00ea052c2449073128a474c4a1916b225e2504469857b0332106caee81930b6e04142818d9701e212146c380071b121fbc8d88813317a05343b583cf0676483464f455ba2d644bc3f7855a800f0e7426a8bd320e625148e9894322d62504858857b0b6e4c0c9558a7314de36246bb85d701d203ac0aa814f0fde204c40a87a90f4a001c3ba86c90ca512260cc841b15a60edc5658c9e833312240cc447f8f4e5ce20ccd073128a474c4a1912f0af6064c2db8d971b5616940788b511b1641cc4a28901128245fc2bd87f5090a361c9968d77098213f4080847f247e357a078c321290a073c07c80f102da0e7426a8187033201bc344455ba362204c57181931a060f3a244cd971b16122418a8c9e89130edc839894322d644bc4a088d3032616dc3fa8c9f2d3a0fc46c491b1279623a440940f18642073c5129665035202f458780f10a0601ca0a5c0751ad61ccc191814b0e464a2c20d883f0b3e169c3ff87b90a0201cc8398943225e15dc30286df0a36144ca4e862f2c2218c42728b2b012e3a8405e8ec31d7a3b049e586a7007612220a5c5dd1bb651b403a8d6b029637343998d9720e6) (ReplayFast.packedGroup 6 0x2d440628323082654ec1f3828d28064fe41ec8b2b012e3a1413180b70d8e0f041b782c284c702aca7a8102816f03c4071851d012235ac5a880c506460dec20985d5016e0f9c146940305ee0bc459580972b023a1405cc00924a502de191841301b6397c7648ee31dda042c3a48e8505ee482414c80b9280602dc1e940e3812215b4071837b01e2074c13186df07ce074c20a90790ace157ca6e85b104c6066ca459449051a4a0418a859f07b22b6c26a90ad06de14a416082c30ec23d04aab46df96a235ac38180db0426334c76b456d86f61b8c071c37b0dbe0fa4078841310321ff42e38823104218cc04896c51ad6038c5a88721182a31ec03d93cd1c5e14142b6472186f60fa407884131032062c0488d6b16a203143fe85c710461b1c410876b2cbe17043e585050e42306c6058b9909721c44181897709ad1f2e1f484131032294a390c171275231d403d830327a6553c718887330be44bc68e81572471038e1f481d501c51b7e6c4848509122d440488b8b1ad5122624480f10a93147c6af448981e20dec2bf81d508260c84227845107ca0f9c1ce82131756493c6464437812e39f21bdc37b091210da0bdc54902f647ca244c0f10b8e074ca1c80911ad65c4c5a880c51db6036c99783f51d2e5a8c595443786f615e469e843701e2122436f850b18151b7e2448437004e2d440488d6b01e2577436f95c3234d1b7e2858e34891310dc0138b51012235ac9dd8bd2886f03c40488d6b0e422d4421b858522da54f436f87cb0fa227dc4fc980f02ca12223e8c0911ad6170451b95c30f4622244d5923b19dd1b7e2e387d10dbe27dc66747cb81e245b4a9e8af915ea603c0b292cd1a551b7e0b885850b8e02446b581190fa21ecc2018ccf135654140ab8a48886f1b7c21b47218b8e0754c40851f0a1a10dc3908e31167a302a390c7f50ba2170425c872126be399cb5e4721982a305cb098bfa8aa353c4a4c4437abba362a1bdc0f101220dec0e985510a3a10dc70e85230e4110de078837b03a6154428e8091086e148c3e580f103a6142c29187e90ba21474048819316a235ac2e08721291e385473392a48f971c846d7443781e210dc1bd47219ad62d44062807d1db64cbc74b455181e20dec04887cb1b1235ac40781d3311242b221bd3531b150dee2a887211b1203c42918b51012235ac06284371a7a0dec9e5443781e2148c5a880911ad610dc28588ca886f02446b580f10a462d440628a6d0ed6362c07885230b0a2a84af892b909aa2b4c21b8a528e431c846c44963876e2b2a390c0911ad61c84407cb51101e34f2412c7b3144e568a390c0f103aa154404885d70e42059423d8f1c8e430edcaea4551812235ac07887cb0e422d442a887cb01e2142c0488d6b0e422d442bc882511972f8c9dd8dc2904b17043f78d77138a2f4a390c0f103aa1c847ce83f1193d1f2e0488d6b0f962d4469e8d89101f10e424247cb81e202440ea87211b12175c1f88f9c8e431e6c6c396411f65175e6b5870319a63eba2bcc18d03262f8a2a8cc190a164eec7194477874a05aa207c3b72be65c24bf895ac81e303c42078d7b01e2103c23b802709df0764b4a44779b0611dc0ec9073129a21e4078840f07d2597c209855102ca13bc2274551890a41cc4a3927923be33846c544ef812235ac5a880c505fa0c5418d811501b601ecb828c2e88ef360c078840f012235ac465965f0642104c1f497090642259c2e08a751b0e516c2a884d5193e3f841468343066d103e6c480f1081e066c6f5809101e2172c20785d7084615e40b28d6b0b82031423b8d231c7e055c39f81a31c7a224c27789a92eed175e2bc80f1081e066c0488d6b1e862d442eb847788ee33ba2ebcb8b1c7515e66c480f1081e10542bc8acf0af203c48a280911b06103c0cd8f430bae0a3418a872128911cb6146806d03fa1bf431982c107361ca602288748e43169c3f38d6b03363d0c5a880c520e6250c8b5890f0af610541f2974d0b8229d46c584850da227f426b880f1aee165c3b581010e5a58ac9e0931705e2429c0a681772c4a56022ebcb51012235ac214870319a62704bd345798122360c20780f11ad641cc4a1890f082a0f940cd85c10af20c8c64f8fe128920d0c1a285a3051a5d3453a84bb02024e246bb820512e515e66b585c103362094c088d8728b615462eb848489770a342ed931705ee0bc42af85690e423324034447782ae425a207cd8320e6250c897840f17a606346c4896319dd103e2078d8301e2362423b841306462da46c58bd320e625048bf857b02e24c046c380e1193e154498d4477812235ac6c180f11b1211dc5e987e907ca259c2099073128645ac897857b0b8206340b8930101c229d464f84851fc20a3418a86d113fa0d1417b82f1101e35dc38486550ed61ca42bc86191b0e081cace83b7017a4a741cd44779b16103e0788d8927fe03c40488d831ad6105c8a2882920e6251c93c89410af617041e384291b0e2f4c24292b1031a05c498086d1081e038446c8c9f117e0a3418a82f70e121cbc8ea87411aee19b4183937509750cde0fe93df2e6103c669e8d8308ee02446b580f1066e365c2bd8193076e1e44af983f31e5e2d449e0814d0736327c15a85a58832112a19bc091066e3622078c091066e40dc6c485a52bba03c22d2d073128e49e41db87912be6)) (q (ReplayFast.packedGroup 6 0x16f4839894321421e5c3138159225e3a0c52a8a5922d6250448a81050ee24a2450e81a3102a165c0c880350da21b2469c80c710ca140c28a89531a7634dc38784f682d312140b492ef1b2105a63d985bd0a620d040b48d3f13c635e20b4c5752bca05643d985bd0a62109407c834100e629e469f8cf11ada35e474181930a821fbc33085cf1112223444988e108c21dac4698901135212dc40a8ca10d8e034418b84e506ea14542cf85a12382358442081c9232a14d43938135040e31041dc9772809b01340b4927d0806100428c9427179d1006200842903b6056478e816517aa41cc4a1912f1d062f3c5e485c92529100693e82038806509a0b4c04d02d105561f5815482d3080c0b48519179d05a610181590aea179c2009073128644bc944816917b5179e0ac85bd17aa41cc4a1912f22d63a0c5e48bdb2512068c40a80bd174a1b1c1f597808803307caf28bc0840705c45eb94170406130ca4a8403310a146469c42038852076c2008bd702e206340ac85750f6616f469f8d9114f229f4bdb971b034e100c3b5888d273e1c9caf691d3232a49840c0839d075601bc620831d04063192200c165284e05c40c68159085216f40d38f11111a10048e9831724c210ac78640a18b8e4e0c3fb87912be21d8c40e83b910a10136050967124fa100c0829427009a147c2868467890a2f449368bcc809b056421481db1e3a05943c88fb306a63c749c1927d1016132417582e505de3dd47bb8eff01460164076886d10d6260445b95511f5e01347d384670f0a1d6c3af907d1f15028680a80a08af319dc32086431259028605085790b62224c4d48bdb1792523424245b19d062f222bcc18d0b7a15d40ac8bd7034e261c446876b23a6249495595fb073a0eacaf88c51110636c2050c1050f6616c42b785e7128a474c4a190a1225e250448a8579282e5e3c2de879708c605642b794b3227e50ec2aa85bd0f2e0564930846903020eac041885710d2028407645798ade179c4a1912f2f1a1cbca0b8c0d0af230422d8c56f0bce250c8978e830ade179c4a1912f282e2f945f4857982b21b4494488668a93142425dc5bd1a6e118c3cb437b901607062c68212821f361c03c837b03824ff419e868327fa109442591a10b5615a428e8523039a145c5a880e11ad617040628d3d1766223c43b9675021d07066c381c10976362c19e837b00f214742a483af012215e40b283bf08f63d3a2bcd1cd0ed64c8c5e94549afee2f8c2bc96c91b5d12ee19e81c1075e15246c441c18382361a1e9c4c91e8107061bd81c1101615b41e941c186f60f4c03c8d8904de2d446c5819b083e1cfc5388a7519de327c146831907d64e5c1ef8343068a168c25d86eb271235ac10282c30d8e07021e9c3d306790dee6c3833d06f6199c6c180790b6225544a2892f28b6585c32e894d11da250c8b5894122fe35ec6c583af1b124c6c3f284350e12195a333c37b012206842b3437b81220dec6a7865f97a64cf49588d8286f7361c1bd865f00f216c49578bd3012203ac6c4437b8cbe2d440488dfd17e6001c1bd906e8cbf197c6c345d788424244b5991cc80f301e4242455193e250e203ccd8700f2199c40585510ada15442c0833d075e199c03c8bd302e2175ca2d8d8b267a486436794951316227cb0b89b70e7220c22ebcbd30ba6171c04897590842424499f81d70e5e1e8c28f8d771abe53c4240866b1cf6241a2a8c33d075e199c03c86df0aa22d4469e85d723fa35ac473851123a6357c1d789030aae47fa2a8c5c70a3e07441e985511abd1b7e19e8683875e34f48928bd28ccf12146c3833d0f4a17041d78d830cce497c5a8466780f216c46bd865f8122076c048849317a5175e0c996e68adb5ff4109454b90fa21fc8bf912f25124cb2074c7f50ba2152a03ccd87090a362419e807901d22d441d791fd11ca44bc5598d6b14e629bc24c85111abd03a61d780e90a9207447ce85193156175c1f583d28a93362c8938bd287a734f4bfb8d8a81d314346bb854901d235ac1e9842123e2214a074c3d304de2f4ca058cef031a29d45378a7114e6140c6bb80e9187e33fc64f43d39a7a409c5e981d10a1a109407c8d770a32072c0e48d6b0ad2147c2d5884113e6357a03cc5c3067a0ebc048856d07a62d4407581df24be304c33380791b910f4e19e83d30adb170c1d7858128b6360c00390731d32465c96986d112861dd43b6865f10ce44bc487916b0fd21fb494490fd15e62bdc2b643d381220cf42d881a107a6076c0038f9d315613241f585d68b6302442b3456d926e23e434145679a7a00ac6c1433d8122353a0aac3171605053e1a68901091103ae0d781d7067903a60b88abb02aa053c2e985c3075e0c04336843511c6239447390b122d624bc98193d12c2e03a407587750eda15343d486a9259d12262c0807d247901e65738ae900f110de29a8081110e24121e9c0911bfa38f40ed8aa686f757844a140f183fa3f6c071d515058502de20d9862812303c407180b703a6148c048426396564e6a05bc489016e02460488d6b16a20314071832306f6104c078851d294e11441f384d501b62cac21b40b7816e03c428580e2816f0dec05b859f0b425124a9d40b781c603c41bd84890646104c28e80b716d20594a9d83e728062cac04b847b1d2102de07880e30a3a02446b5837b0912) (q (ReplayFast.packedGroup 6 0x13120facf9d06a608940fe8f6f03ea228446381591e3a0ddc7c5833f1d06101c02b8809a25e2394b8a46a99b2661cc6a3418983ce00d40c486a917b6505c6c846a9831221943c086a911060e32354c42903be3e74439886c8bcf21cc5ee43758ed621920c4c42903be3e741ba83eb0bce0ee40c483391f05179e21488650ed649d4435437582ca525c43341e78bce0dd444381e70d52064c74184070fea42744c38889111a44bc22c88d322fe249447283cd07960f44358c6b10ebe15d42de882d085e1eb440446a98bce0dd44438d4503cf174408285bd0a6205642ba85430ee2241c0c98e83080e427402b85411112224c50a845922fe26a40f384cba5e61f9435487ad09962562483c4850b7a143469d8519312e34e2443c0351b3e179c1ba8485006a16f4298850d0a3235d46a389e31b010dd62f3888706ea24166c89077128644bc7418d4486eb0dd424248d98c5e1a7202bc7e900ad0dd63f4810506ea34fc02bce83080e2224449805722fe26a44f0882e910f00d42f384851b3e0dd46c945fb8bf63092429c1eb03d209da3e8d13d2bf517ee6048ba10fa230022a1d45d0a85179e01a85e70bf6367c0ac85bd04de5f5c5ed45fb8bf6191e2ba95e48bf7179c2fc864710fa09bc5da848504de17ec5c68301174a0fac18b901e8bf709bc2ba815913d21fa418e83b9174a0fac03681fd0bf61b1ca2280452b421dac55246478bce09bc01a8bdd092212122fdc28d07d607f419b8343072112460c685d3006a16f429881590aea5c6ca138171034e1dac3b8877f152e2a54444888d111e224c8e9892524f226a495581810f2e1aa41ce842b075601bc2308c4925d635a42488495125a1d0c32385fa8bcf00d42f34535862e0a340cd80f9083e21ac84382f107be0bdc0bb85350caa429a2f3c85306a6221ca0a85e71b261e048a548878852221c0268bdb119721ac0b68d62910f36443c08864910733e467895c50bcd214e439885290fb1024a134873a82e5adca13485390a610a40ed8f9d0852076c0ac988b10db0fac5d2485390a6219e214886b0abe05b42b48cf110ca45249f04853890a214c432c5bd10ca261c4d3859910cd214e3b5842901f2107c435817710a521ae0cd841f23b9219e40994e31b212196494871490a715a40b6855f0fb649d4aa5839d07721fac17e975d2c3d20c61f79490903350545ec480f8f022a723f6d4a919ea45d46c747d18cde457a3d4c3f704251c3e37c920e8e0b1e34af645d7ad666182269d7412c9913062408cbc88030c1424242aba0a210ac81f4035806a0aacbcd816508520efc0ac8f4e8793202c3cd94a91e990aae155840127fa0f22200c0351562509c5ec43c9855600d43828bd9031a174c5468a89150e2a2c242944d02b215d421485bd0a62175c6cd81a72e36222444688930ee21dfc85891d3124a26a498192ab03021e5c354943b07562a8c01783c91ae2118c6b285051afa039c20080830e1e24e442b43c9806a2a245468cff19490aae38282ab0f5205642ba80350e46109436480f90a2e14746a18b571ae235940c996dc85570aac3d480351a863a0c89788e505fa10a421a8aa306263292155c42502b21c1401a82ab1b365bec0e8848516ae0c142698ca485571ea40ac85750e0a00d421485bd0a6212146a181931d0615043f78661111244bc44984610ed623944d4948d102a35c465286c70a3217145ab830523fa5c541ce8aa303fa1ca43e584c109ca0aac1e49012898312dc26088e10b9e35f23e5c3771e751ca679c82cb0e520e4a3d4c0350ab23292382c0350e0a1e966c7941717b11dd67c1842b1f3d1cfe83d806c8e4310a4c168f7c8e0b00d465f86cf9a861b3c74146eb884a1b94a6e807316251b962128341020215a40e546e3a31e1b9490546df884a0be2367d12f12862aa2364c83f107a15a4bec4667884a0bda2f1c03d1e7e035a01ac0350bc6199a341cb8d179a60ec5e745e38b0a1ecc214989f0bc64b2233bc1650852076c0ac8f0f07422ed2333c0350cce1ecc10194008ccf199c01a402183de003c01081e902c60e5a333d89f27fa15e45ea46578e5e01cc8ca4643a3864e02320d37b06265ffc3f0821f2325015e3f781930862238c02b88e48bcf3644a0a8cf6871b2f540e4cbb517b601360af94da806b013401a84290392075c0ac8f1d02ca0e347ce41c9a9021ecc2128341107e01cc3958727090a072418287b3107e1c242f38e830326223c4c392790ed632b43a145e78f6620ec5698a572b36464c1ce87630cba50a46278d3683932b4c5a38e83225e23944e3959b073a0ee421a8301164900d60268035202a15e401a9015039116c6bdb8d908af341cca0b8943225e16c20e4cd3f17ae2f520b4d7bb23c500d63d99341035e10a40ef8829084a4bbc1a0883b107e53742d587ff03920d44173842903be54cc01a81590b7a35142428d3f20e6250c897916b251220543688d38806b1324296848f1a8a12140ac85bd1a7e538c97c84f30efe00d423588f1168e236420884c4809b01340b4854583a21c121c6c38d070257c20b4c169009914d618b960b2b39134e79d901f07ee0592200c90d09721b442e785311112223c4498915122249e44d484eb09a61d0439e961b102a1514241861d060215e43b8930682d352040b49073128644bc741848506ea4bbc6a24375a9c6) (ReplayFast.packedGroup 6 0x15bc4cd8c8a898b15d44cd8cf0853300d402b81e705321ac42de955b098a00d402b81e705320ef4358c3050d6241dc4a1912f0ade16f44758403143a062c849942e8d63179c2de81592fae2f5214cc0570f22079c082842903be0a6423381c707790cfe16e8276838f41dc4a688ed128a474c4a1912f0ade041421481df060a16f4475925f02b23a0c50e96e308060e740c5833f0f96071a1dec80b0779119e01a86a8853304143fe83ed29d247240cd97fd083e0f7c080855f0ad20b3c03982990e4110c60af91ae83cf015c21881e7006a45b42e384290d62075c2a885190a1a556ca138467179d1ac62c28ac7168e064c7418987111244bc3b5917f11ca2d6c20387f5085e20b41ce977e893b202c24e454998422f5c6eb449d8af20ef2218c1e70862015a22cc3f72b4910c62188b5330e62d1a218c03502b2202c2de86a9077a41dc4a1912f21423a0c94481a70b2e277c69d85030a9234e21dec0350d5234fc53d8a77072f064c741909d080e1fd44c38889111a44bc469917f124a23941e686b10795079e02b803503ce617c0b2880b04260fbc180c1591ea90b16405856c83cf079c16283010b7a0564beb85750b7a2f5483b88eb1286100c8978a1d0316424c5d24301885221ac2b4816d0abe107cbfe819b0aea266c1cf8a2b0532322a162c2c5060216f40ac97d716310c06bfe8b32858b0c04162842903b616f40ac97d7072e0d4c0b28ba507de3c421cbc2fd171a2e944f689e9176a0fbc14681fd0f220ee47888393028e0cda162c42903365ff420f886b2c3e157c0b68569145632849f082990742322a14cc7fd305e0fb43c8876907720f7c3f0829926f5079e2f397fd1951015e02b848483130bfc433405783ce0ef402b80350b7a14c45ac83051a8a064c6cf85d1080e1fd4c4e970f08621c2c38880c5017e238c46988e1109e0f3202bc3bd0312079c1cb8057058a0f46c4883050fd217442de85310326101cc4e92512e1e10c4385870d0e221dc43bf80bf11c6234c47083d108b221ea162d8910fd234e452d8a5702b21044215975b186a1dac6728c95077207f41628585135e12743d193370e2213fc69d449d90fe23fc3b590fb0fc234dcb23849c8f9705b42b4818121f6591a162c31302b21614897916b03461f9405e86c7058a0a443ef87dd0d1a474202bc397077a079c02b8b46872f203c1de818903ce00d41cb47298f0233e21cbc429072e0fec0ac87cb0e5219843c0841118651f2e0ac8165060a351c79c83130cc21e0464947298e5231621cbc39718921ca60ac8410872f0c142de83b91a8e1fbc21c815908563a0c6ba876b111a224c654890123a626a40fe8313102a1b1c39487cb072e3fa428893151ad209fc03e849d8cba1272407c1e7006a2d6a3f5c40902be26823d0d2a107211d1618996868e5b02f4248c3eb03fa0a346a0442b8b7a203a1dec48503ce0ef401a81891b3e2d640ac83050b0a16f4beb8a9115262f6c20f819b04261044623831308560fac9cb83b900da0ff4bda872c8857059479d43fda72e01b41fe83450f6a1c3a208c3ab00f62d548fe43fda72e0d141dc83fc877b12140c481e708220ef421540cd819a034c97b938a877b0c1496c98910fd216f40ac85752eb6150c3b5886709220a341de8bcf176a2e341f587ea877b1244182815910ce1fa4bad98910336107c1de8ceb18760fac9cb806d2f6a1d12248c30525b212445d2474587d60ee4189872c877b1fa4bad8159060a10a43a281651e760c4c1de8c2d07563d3a3a2c28d083e16f40ac85750a861dac1f593972e9a0ddc1a185a7100e1fac3a283711ea91d162de81590aea150c3b583050e8a5cf4b348f388e8b16f40ac85750a861dac182858510da1b1c37c9779134a26a493c88ed23fa0eac50691d10f421d12436c5c50592139428890c48fd70ee40fe831307362c1c55244918fd25d6cc488c8b19360c1424887eb075630aa3f5c86d0b7a05642ba85430ed61fa41dc87eb034e165c2c284ff0a221f7c64e8c990f465b0a3f5c889111a45fc8e987eb105521b638884ff19391fae3d1855721f6478c64c4491883e1fac320816d0e224c5c0808c9c88571fa42de81592fae5d6c58c8b3f083e2ccc1f5828d272e0d0c4368b4d09220bf42158b0702c63d42436c6d1312e5de45a789a712521414afd8b4a892316f40ac97d716322ccc3f4975b167e0fac1bb85750a861dac4e389c90b0a1244320839d07562c9403686f92ef9190621a87eb11c6155c8bf933689231c4427f8b4e88570bf42158301164a2ccc1dc81fd07d60a349cb8f4705820d0cb9e44118312079c01a85bd16b60c1424884110862239489790a122d62acc3208cf9195235d41f581590f2e171494481a308c2205405e86c709ca169c1bb480f930e4a1438a44118822124601a849117b910460d78305078e00d42de8a97152a10440ac857511ba237c452818f101e219e1d5807b23ad063e42a8893034e068c0c8818f018621340b980710301203e2ba95e519f20c142de892b0f2e312465481f707d607f41898fc48c83057c40743fd87d601b4bda864086ef066c20f944683eb0b3c8054189831224140f3803503121aa4242842903be3e741fe96f106a616f443287710efe07d419f83011f060ac415c829f056e3dbc7d78f771db6027401989d0867f30d45928c41080e)))) (q (q (ReplayFast.packedGroup 6 0x4a5cc45436b85120e740b5803506d6623c1c6c057071a145c2ba828902d6147434183b917b650745da438d851205ac5ea849d07720e321b5c57502b20e742de987517b90a2602b816b006a0dac1cb84bb0852626c1cf92bf05110e7e214989b073e152225dcbdd0852626c0ed8b0d306e0a247c990770756250c9658b8e886310a4c544397872e21f41cb836b006a0ef65eb8d46872f0dac0b58bdb006a2f7402b873308ce15e43b584310a3a145c9db868286d7015c0b5842906d6626c0ed929702ca10a4c57436b80ae05ac01a839706d60ef424ed077128a474c4a1916b214244bc2de92bf17b6279c4f58b8d2ef205643cb83ab0346134455b43bd806a015c0b5839706d60ef428b851d0d061024bdb96a10756311a1b5c4bb17ba0dac28b851d189235d4c1d8d68872f00d402b816b099616f41cb85dd20ee250c262916b257e2f6cbbc86c700da50ba1cbc03500ae132c24e803500ae0e5c265d3b70ed610ac6cf44c58bba4afc33b44bb8bba179a24ec0570d260c7c0b58429077a16149db978b25921ec43cf863b0c6617a413c875905d61dd47c9439780ae1a4c0b5831f30da0ef42c285170a3a4edc28598510ed61e4c3c580730e4a1d64291931f2e360e5c5e743bd877a16c45ea43bd88122f521b5d6b718425edc7284331818a0ac20c7c72508be50ac0394189883e0fac18c83772e9a1f9c9c488150d8e0ef20b5c057031e05ac291837b006a015c0c481590a1614741b58331018a5efc0ac84bb2bf6427425c8d5c866315d42de8b4b06622d1a1b5c1590a3a145c2de8b4d06d634e46ad8ceb03260fe603e83a1191d0dae28e8517306e34e46ad8bad187506260ac851d0a2e0dac6ba416b80ae063c291816b00ae147401a805707f2119c3b581590a2e10a40c489ca88cf1c5449589251126268c7418e7f1a890fe628b84670a3a367c394815908ce1dacc1a836b07f23702233c9870326351a158ca65034505ae0ac8057031e148c28b803502d61dac38a892b124a224c4d182b11cfe2d6493b8d72856335d493b8b5a82d7015c0c785230a2e00d428e82b100ae145c291851d031215d40ac816b276e0e74233849d19d250746b3449d8aea4ca4b24807d0fd25cac59f446799d650746b9418980ae60d40b5c1590312119c06281a3111a474c49295fb18720eac0b54467969660ec592439782b24a8c0d1888d124a57ec64c4189987606245a642b1856235d45ad8d692e2233e2158d835012e056465483eb05620dae5ad80c50346223449295fb1ad10ac66398e1316ee020417f83191d59063e02b8035031e0ac42de8159072e455483b876b128644bc85091af0f2e11841b58d39097649dc2908b4686d71724377836b24e50fe66398bad1c250e7e2ba81590b7a0e7c6a381930a8235d423193c108ce35a21cfc39f1a8e40dc67c439f8f2260d46a38c49175a144c6b443979b260a262ba842905120e7c377839719e234fc1fc92352a710e7e6788d6d1a7e064c84e8a99097235842838d78872f1bc42ba81590b7a17246788d3f249a46bc3fa8407213a15042ab8889111e12dc230917f10ee140427285130a3620cc6bc80bd1ac262d45a9436b8b4e37b427242b1806a015c0c7839f03361ff40ac849d06d645543b59273106210a40ac81651e3a077c29082b1271a3262158c429056233aa1b5c18f00ae12742ba8159072e35b467883a1098a1dac38a836b125607c444981a3017a03146508b5307de5d8a262c83119410e5e3fe85bd085249cc3b58cf107420e5a24ec28900ad0e7e6c9828902b20e7c9c68cf91ad22b04233c52116b50e7e14487fd0b7a10a467c8d75074249cc3b58397a67605b4435428988521e44c019835073d063e01a805705121aa41cb890529c616f483b894321421e5c3138457225e3a0c0ac916b128224544a6856f0fca28740d184d10b2e1ccc52a8d390a362d1c2808513031e34ec69b896b09ee1c4c36b4397806a015c14486a908ce37545808aff072d119e399843188561dc42ba85d10b7a14c469f8a7b14ee064c2038e83213a15041bac889112645fc4d484ca8513015c01a837508620a240cd8d91085233dc158c2b107421f049b6428988621fa40b283c70e6616f421481590aea5d6c6789509128644bc850916b03461e5c3f284d10512119c0ef8f1122223c2a233c51b19d510c66cf85752bca33e21bac057085221ac1ba842903be3e74432876b24ea0e04a4d4375883e10a443585db01f20c9464883750ad2158c2af87c724e21f6c421868505e20be40f69597214e1da21dec28d07d6081416142b9883e4e5c1f581ef0a690ac61d081591c8210bc2ab86d48533057c55541e781a24d2a0e3c5bd17ca10c45e14057890a079c0828057006a10a40e3916d03ae0a641628165060a056479d842908223d541fc82b705620ae414f8ecf1e563d8481a8f3285330564c2f87910b7a104414c83bd235e101c40443bdb0be1e442c2880b14b6295c61a83b90fbe1ed43d8986b04250a6620883051a8e31248d783b9111a44bc3ee890123a6239432e8697086a05a46b441c7838e0a640f38057006a1274082842903be05940ac85bd077a505c92f8f1107420fbc5d143bd860a179c5ea87eb19e1071e0f383bd0532015ca71876b098a071c23343bd80ae079c14c83bd098b041421481df060a4724bfe816d098a) (q (ReplayFast.packedGroup 6 0x41521bac42501410ade1a192e2852b201c14a86c4806b01c401a8d86831f180c30a818e816b470c42040a18c0a4f5a038c03500e202d415b80a0858b46441bf42b788521614964859f256a0b14c4d82b717a60dd43b5914b1b110dd66c4933d224e0dd4c1a83ab187d0ade21485852592167c95a8d8a853305b40c040a1806a01c405a829917a6161421485c70aa20b14405838b01424cf4213821306ea0fdc82840a181420adc1ba438bb0be405499e837588f6262214cc0b5006a0a641ba933d031a36242428d8b20e24b641ed88970e6e45ac3f24375856e063480a83750ed6362469e92ff20e10dd680a95f1073a449469e42c58b5e17042f6888b1ad50ae63d98585144e227215bc403080a621469e429980e200d45e940b580e202d401a865f24fa100c2f28d8283df0fdc22c8ad503de46420cac5b7032a121492f8b4684c70a3426942298e4608a20dec3d9296e0f7a0c4c1711ac502d603880350852159c80a8d831a522f4a038c035057201c40c480b48377202c144821283130b140dd8b510a2e35ac2e0851d031234f40c98cef1abe055c1fc418996a2145c6b580c50a3a600cc1b818883770b149778d8b16a234f42428193080e0c14b8a989d11ca1c448978d77291e13fc6b5418981b6098a05ac0351b1200d415c80710532142c0c4842916a2627c15b83fb0a2e35ac0628ee701b60c6480f8e731b165bc42c285db00e6244c363851d0bd24cbc75d8b2b02161a4ca868f030eb206ec0de84f90e3a02d42b5969123a10ade28b8d6b018a362c2e18d3d0326101c536970f0ed60bfcc1a8c3e853300d415c807116a20a6427f82b6853300d415c8b5100e2062414c87e91a7a12146bb8407060a0e2a14cc073006a0ae45a880710532144415bcd6b0b860ada14cc5c3006a0ae45a88299056f0d642424299806a0ae45a880711b1629bc5388a73090a357c212959b073a12620c4c3cb031236245a885171ad6031414c816519de055c1d081a31d9e3d54446888f01b60adc28e91d310ee3cec6af817f02162a0a14cc5171ad62d444898c9f0d8e0fac036851d14a506265a883cb031235ac6c49891090906266c48b510532121427e818902ca0c14677815708223cec61f8313193d062603985c303361614538841f193e06241fe89a9187e23b4b7142998b0a13fc2428b510532357c03e847b060a475c1d08cee853301cc264819b14de29c45398d5f0932107c1d58c3f07fa327a0c4c3eb0336107c1bb828d272e1f9c2d38343102a0334363886c80e301c401a8d7b053200d415c842903be360c2db800720de250c8b58a751b1229bc539897f07920dd464f840329d253740c443d1a382195a1e5d4811b150f265a884851b12360c2e1800706b3031423888f4857300d41ac82b90b122b1c291850d1ad617042428d89312e35da15cc0350852159c15c83758852360c4658cee857310a453a82b9193d0d6614c80350a8a362a14cc299006a362a158ca0f19ed0a66a40807085131bec4be409983d607b41784071806a10a42b340578b7a1f4201ac28910fa0264158805706b20a2401a83cb05322ab40388dd90a3a36d4b8885171b790ac61ba8099885e015c6cd8057013205640b2842920ea0efc1e4409986a60ac41448409031a0d642de815922fa05c4a4a97b72a0a225c44c912f2142474c04c879723c6189c23588f713061e143ae87ab30f50ac61a982b107a20f2e40585750512015c2de8d4315162a1c1e543d185620dd21e5c1930fea101c741898711122234469917f124a0f341e5882d105e1abc3af87ad2bd50dd62ba805706b20a242e885bd0a62350c2188a8b150e119c0c984071d06150484e83d10ee20dd2218c0571b350ac6158842f80ae12745ec42b1885e10c41ac803500ae35c40ac80c5056214746b24431885e145c01a442f80ae0d64144842f1b361214c488d70885f00d428884ff06b20a2402b84291b3635f46b2848502b201f43888305082227d43208ca50e5a28ca1eac71118850e361f580f686d701cca31435986b221f4144435986d60d64291803486b30d641b5c05716ad0d661ac80350a1a0a2402b84851a8635f42038e8323c255721acc03500ae09bc5ec4071874215d40af85bd060a47f4a81899b11ca01f4038816f225e42840d187150f2e1e0c2a741518b9e4e5201ac03502a2015c21882991a8505461b5803500ae0e3421881511a090a663fa840702be16f48d7888911a60f5489788e522fe20b4217854706b254e201ac057071a10c401a85bd1c9e34cc14c8dde88630e341b5843100ae206467a44318862127602b97fd194910c61c680570fd90ef62d091d8873f1e841c94151a0ee250c897894122fe234c2de81930fea101c5d983cd079646bc416882f013a1abc14381510f5655b21cbc18d03262f9a1c6c28900ae16f41b5856f20ee25044a1912f071a0e7c1cb8bd916ae0634204979303520424475439f80ae1b3a1cbc38d06d60a2483b894322d6015c2de8429151a107c58880e1020235f453f8ca50e225ff49cb84851b360d0c0c4438d871a015c3d2438d80ae1b3c02b8a8d08520ae4652436b80ae363a144c03500ae367207bc0f728c6582c102944482d71ed43d8931e80af00d402b816b05120dac1cb839d0852623c1c6989b03b610c21cbc3bd17b90dae0ac805702d60dac214989b03b6) (ReplayFast.packedGroup 6 0x52ac786831301b509be0e38283038200d40c8873300e201e41378b2102b20ebc270426f875e1e9c48141c7850607042888bcd0506070407587fd006a06443d3803304de0fb40e381910e6601c403c80eb06b62b52137d14d162d06461378283038201c408788292ab60642137c3550909070613784f90382147c1bd8d36838301c408781c106f60e8a1e5c7a7266a19b442a89972c2d0e8e27c8b4709f20c14265426f8746143401a8071021e0ebc27c826f038219ac92b834d1a7507060e0848484df09bc1d1c1c100e2043c01a8159075e13e41d1837b16ce19ac270925716c20d3427f8b62874700d41d781c10f4e240c24243818cd617921bdc1c72ffa03aa0e0c37b038203ac038810f10160a7c3b58588838303ac28e80351052202c01983af038216c21bdc37b00e2043c2de80eb101600d41c081930fea57bc2038563135e0bf489788d517660f3405e828104261bc4b0c438186f603ac2918071021e00d428b8159075e0a7c3b595b5239a036c59a8ee71d9e0e04772437b89f203ac2918071021e00d401985170746118c1bd8b4102b20ebc2a543a381d6202c01981c119f90d6e3b5829e850700d4200819301d60d6c1e5851f050601c41d18079101600cc0ac83af1d06261c446876b28a646743d48b9c880300d41d182830796121407585c706b6147c03894f100f200cc0ac83af053e1dac8ce84011ebe41141c0816488032e7433591cd17c10f2e5ee8283874603ac1ad83cb0506147c0388079006a05641d78e83085e25246b4888d092a514a1e5c35b03a203acb008d4704de0d6a1d1c52306b5015e0ac805686b70d6c1d180eb006a01c4214810f080214cc1e58159075e3a0c21797f512922c64242888d08c2155c037919f125e514c2ae856523e6197425a8b4a87971fdc1e54533968e1006038810f006a10044988071021e00cc67280eb10160a7c3b587a92339132e52a81f0880303ac3fb84290797212c97043a396b603ac405821306b60e8c6a3840100e2043c1e58409908a00d21e5cb0b03e10e8e038810f0b7a00cc01a851d0746345468381590a650e8e0758071021e1474ada85170ed635d41d195af16d90e8e01a8159075e2b9438a8193125621541e5429f8b7a0a7c01a435b81d6202c214835b2eb215b40eb435b81d6202c10980eb2ffa2f721aac0eb0b1a071a17fc1d70b21071e4e180eb81d60bfc2048071038e043a17fc35517b60d5417f826f06b603aa17fc35501d60bfc1adc4f91a890bfe17f841f074601c4087835515222d64549835b05fa0c142428213051a0fac036939706ee1bb41a28423a14e0bce10f82f285ff0d54038810f16b22a3c0f882ff188d0e8e1aa803319ed0e862b987770a85064601a8159314d03ae0c885bd01d60d760c6835c838f437401a40eb86aa2f6c07581c706d3074421280f928f503de18b80f686bb05648d580350ae60564b7a40eb86aa2d641ae819101d60e8c1d083692de6509a1d1c0eb06b606421d0cd9f01d70d740828035085203aa1b4c30527fa12121aec191038e0d541ae810506b60c146a28035090a0ebc4a4851d2c910d765ed803327fa0d6c1828d310ab2084a14fc159075e0a7a1adca8f03e10d562838190853f453c2ab924683e300d41d781590b7a15cc88784350aae05bc0b988e511ce491c89790a123a6495c3bd81a309ee05fc24a854e838f06442838d9e832301c4087403380e200cc265810e806700d41d18071032200cc39980790ae616f40af877d119e0da40f8833b06a605941a995f906b5064601a83a300e20a7a019c355032200d4038810f250624ac449877d0ae600cc1d18353085254e41ae8beb25c2071a1aec10f02be0d4c0b295f907423c3a1aac191101600d4038810f0ae616f40af877d07460da419d88cf03e20d4c0b284290bd2084a0c8c03500e2043c0af877d07460d4c0b28429032100ce01a83a300e200cc399807923fa5be49414033806a0e8c0388033053f1e9c993810e806700cc01a83a306a601c42148165021e15cc2de815f0efa4a0ca6097c12a7224942cc80c5134635d49128213032234e42e3858d0846300a0c8c79b077e3d32019c4c9006a0e8c1a980710852059408785730b7a057c3be9283119e5304be083692a722494019859903220cec4d1922504260d7437d83bf03e23d1c7a586250db625944b490c1114a40c40218f3105fe0a7c1aa45e986a60fbc1df8fd486bb07c41a981650f360efc1ae45e58e221d0c4ba891522fe35ba2a5c07d11a205fa0c1c7a709721c442a581830aaa44fc9ac9751122d16c667d85451a291626ada8212897b192438c4039807212f2208c411305515e630d8a46888311045254567824a1d42217c5bd085d158ec4980348a93158c4214545a43600d21bcd25b0069063e22e818e841f0de41074541805a28a229ac4d1148904fe08b813e8a0f1b3401a44f9afee00d227bc5bd0f2d134e30f97b08997266401a44c5a10200d225fc049244d12ee4aa803480e31ef4038449d90a660e21a5d487069512661c0918088f7165c25f4471ae9a37ea233c85318c911660cd9796886343ac40f442f8aea1502208c7bd1a1d101631f8a3a87fb3a1c749810b22ad0fe601a87bd08520efc1d78f8c87b7567c70043cba5f636e207bd39707d60a341a180f705ed0f261d78034874307445a3438b8e76))) (q (ReplayFast.packedGroup 6 0x64401980351aa200cc1d483bd07de055c0ac8d0887df06340d780331aae171c8b6989b0aa2075c28684851a9214646a68d4b0b824264b7281a6877b00cc67386471a9d0ea60198ce700660ea46a743afa07e5384828415d831a570c0ae43a9831a00cca608d54874b00cc6aa4381806635221b1cb871712456c5b641c799e61c449e493730aae246c4d9933683230e040c881c706c633c20c4c1891ff90d8e1c08191038e0af465041c79016084c1b181c717690d8e4058213057b0fd4060419187460e040c881b4852f19bc74a41918066325c0c88157052e0fbc5024297857a0efc563839d02ae00cc01a8a5d14c234d45a481931a9e16f49548c8f1112223c03e89111a9214742888505090a352c14b8d4c857b055c5028033006a0af4563850d0a46147c2428d551a9a3524b0783a919a10af61f7815700660a7c0c98b49075e0e941d48c371aaa0c4c0b28d4f130e1dac1b187dd057a5d0c1de43af82ca3d3a1d6d2391a950e061c083af075a33c2204c15901210eb61c083af1b220e041d783ac880f1064c3c43ad875a364a200c30309090fe62238f9c87b70e9462043cba61e478a1e2c3051b1d0ebe1d783c517690c06048816506010f260ac8330878b0ebc1e28bda852f245406285c100661c4425c8297302e44fc26b87f50fe2120c3659420878b0ebc1d68bdc877b3cec748810d1d9d0ebe0e98b0d01210eb63f4975b01210e061c083a38066339a1c0c0331aae00d43f4975b06f300cc6a7435d8066473c6a5435b86b2352a1aac0331a950c163bc8157153a263443f944e841719ac2be87a704160d3424083811202042c24d429f806634d2141c0331aa506760ce90f684df10640e9844e838f0fd40e98f9c836b00cc6a841a18832522c0809500832b00cc6ab419180662f2a075d7431d7503064ed809080e3342c3c08dfe806b3564019c03300e203aa019c03301822e92019c0c100e200cc0ca84bb128644bc0c88c94806700d41d7803300e210a4435816d036a0656060826e8313089c7f140c1818201c40c484bb128644bc0c8ce83021d06260608035204e13e41d7803300e206246c98bd50fee4b7c242819107ee043c0ac829f1d065fd4204876b1112223489785550aae2d4c56a8915125e514c4728d6d23e610d46b087390a1244fc6bc41918066030401a819300e233c4a60810e83130304019803500e23644abb810e818300d41d78033085206440d081c70506062467283c90182076c5e48493032903060c881c703421fdc141818919ca0f24242803507ee0c1456a8d39075a296452a84bb1286428489785b70b020ebc01980710852109408793e102b213dc9c6816d02de05cc1b3846923ba062c4b893c101822162182c0710ed6538c087418983120f2c5e44283806a16040198429051a0fbc21097fd212653dcba681db0b520fe438283550c06117403989ed0cae13ec0b886f4838f06840c880350b0200cc03884291a7e108495797fd038e424c24281db092605c40ce8b5306b60c144cd835c838f1fdc019828d07de1084bfe94f707be5d344fd85a9038e1c141aa41a1832200d40198071050606846a28507021d068601980710852068408794170a0e2f6a141c4291a7e06841414191806a16041d7803300e210a40c883c50b6e12ec4a08943128a45fc850892f0746351c52a8a590f4e5c2c9f2961717921dac1e58ce507ee0ef408793e102b213dc0b68367092a0de48ee43cb8976250c89785b7006a0ebc019842926da13140ab816d09410e8e25d8945125e250c850894122fe16dc01a8581075e00cc03883ef2ffa043c9f0941702b20a7c2f3925709ee155c4f389eb07460d9c24a909306f3100c1bc86ad0d76092c39c863f0fe6543a1e2c0350066364c69f97fd22de2f520c8c035075e0f2c2db84bb1282250c4a2894d22fe45ac49788ed032235146a38435078a1e9cb0b4191879600cc214828d03220fac1af8035075e00cc038842910d605b40dad3e1021d064625d894523a601c40198429006a0ebc1df8191200a077c0ed81e501f221ac780816d0146512ca1f898f115622e451e805303690f2e0198d910a0e360a1e4c0712b6a1dac14f810e850710a40ed8282878b197417e977926361b1c39d87090eb212121aacaed0ffa0a3483d835487470ef43b593e517b90dee1de909286bb00cc678435b87da1084ba692af0e0a2bb453e8485194241ec39f970d2e3e4e1cb688c41221643dcb4943558bae4e1a17fc53d00f10a0eb908bd484df00cc65041f1827e02ac9be8276838f00cc21481db07f10706a32873c832310a41d796c083070bac13c403380e200cc075c10f0b7a0d72056c5bd0b8235aa019c035075e0a0c0e080330a8a2f22019c0eb0506070401985c7085215445e6403381d6202c1098035075e00cc01a81910e6601c403c8283038205642708bce806703ac51c81910e6601c403c8283038200cc05683050ac627bc0f840ad89f22c6a019c28303820644399807100f200d40e3826f00662c7c5908159075e14140c18b22806703ac0e3803307da0a0c0e0842903ae0f241ed8191060a071c01980eb0ffa0a0c0e0842903ae1ccc0388079006a171c2ea828d02b20f2c5c68491062640647868e63015a1262019c283038210a40eb81910e6601c403c8033006a059458b83af177a0bfc0ac8305078a) (q (ReplayFast.packedGroup 6 0x415c2fa80472b1642ec82a820d20a6186c40d80d50bfa3aec2bc8153046e40fa01dcffd1fc630acc11822d087a415401d82fa8253207cac58c2b1fc63ff473b8e73304608ac1168ebb20aa04a4a1887d70d824da2159c5891ffa0c9415990bb20a617d482a80db26fa132440d8ebb0a263cfa2c4c561065e30ac1fc98228ac30c640198c9688bf18c486d420f8c2a117c32b820e8a8b1aac45943d784a609441eb44dd83da1afc31c44af88365c2456944a18e5e01cc0f682e527d911762ed8a8088af4bdc0e643d7ab22112a033c3d70ece0d42031c10300c6019a1a7c5610b4620e2041c02901050b66085810d1d8d018e031810284cb4334ba942178ca21f642a241fb80be00f409584ae8087010c74e824b1fbd010e11f823d1d7100060fd896512d21c1c45281f700863fec0009338841f117468b42098c4a40a424f41fb8c4a5f9a094c03d025244220f2cfe30456128206ac61b09920b4480581e50d5607ec7f180470566083c112958b041242ec82d905308ae0b5c7fe864501a9083e0fd8fe305a2402c35584c9069e3aec16b8ffd0c8a0acc13290bb20a65a9c82d82d71ffa0b44805919b05b23c0c0518217115a22dc479828b11920f1c526820f1ea90d3e16b8ffd04e7132426e881b20a507ee16b8ffd045a0b5c7fe864505a2402c35590e90b1107862648541114e23e4bd58646827b123c85f8535094e414a01dc64b0e9e415c26485f51fc60b4480586ab03f608941158ebb05b63c0c02c80a312a222e401d81e120a500ee01d813c83f717d47f182d12016192c3a782db1e0617cc450849f03ee3aec829827303c312ac46c4167aad63aea0a9c1290672466c21e82fa827b42fc45281e108ae18a41a7884903f604f40a9835302ce3d522bcd05308ae415c82c905520b61324ab48ffd0cbe01648cd8f0281ab08dc81f80d506de15e47aa465f83c61cd431f86a726723664456894f126a1db436941f980b2189435384c9267222b40fc864789ba414a0fcc8f30c92078422b803b069e24d40fc87730eb60d4c8c6905a8af340cc464875f28450aae016862509920b5412d8f0321fe22e445e88a5217e25b424f81fb0db209041a9880b207e1374829834f08d61e04247879920b504fe09f8f02824304247e7408fa0ae4154264808f0c36407c39d84c902423ff411986450c7a402c153821504d230aa10ac2a705ca0aaa090c05f04a65602047d05720aa407c82c808f1ffa08cc2bc821512c9023e095804100be094c047405b80b604822c6c4b10b191906805863d8d56330445940059fc600ec82b901f0c4a15247fe8227008622844548707218225b4bf390590c7a402cab3800528ad18f617394b91e05152602f82610a9118d617585e08c4340fc0be8f54809f5f9c2bc86230c424154829905b009e129c9c842aba03e0aac2258c968c4f1374829862309925f9c4b289690e0e430485f97532f563ff482a82552b1a0a9c805955116e23c0a10ac7070429181609882bb01b517a625390c68b1b1d342c645e582463e722b3c2e10eb1152e06d82b31fc60a8480585dd1d7601dc24f88a12182179406d82b31fc6127c45090c10e0e0a84805856720b25f7c2a545e785da3c0a2d4c61f0c8a26d44ad895d0e0e228c10c800120d5000eaa1800320d513ee75d9053130a00bc30e891d12c254b209bc757096204da25ec225007a39cc73b812b2cc2402c25e905504663ff402f84afa212024c25796ac897b1aac09584b10a9214bc293960700be1ccc3a684e71e063ff482c9551127e12f206cd01f007a415c0958ff920a6188cb30900b09f6123c25880d920aa3c0c39d9551209e22e48608ffd12be22fc02f952d061226fc82c82eb055513ee09590570a5e149c27385a91e065bb4399826d0a921d3402f84fa8a9300f4095957c81b3415c82a861b203e1cec02380ab023a0364153900b0d5615247fe82ed20b21d64a96863f0a56256c27391ee8a93191433a893d1165121e08e95130a5d0b4e023852f0e660c2cb30900a80ef3f8c75d8e731cee089431e822b04821d5c7fe903f0a5614bc16a8651095a1524243856b0faa01dca9282d705a64caa2f2d5511e05175e16b90588b630b9c82c41218242024a2d4c04100b6544413680928b2304d47ce458d8c9609b488a458985b63c0a09bc1370a5d07d604e809b03e915b6ab58ffc8acb18d49ae413382663e722b1c12f1f39157609c8f9c8aa32474ac4944a8a6702f482b82cb09a214ca0fac1f51e0512a626884a920a5153e15a863c8a970b547fe45458faa01a229ec2e71e0514ce86390528a0f1af475d44fba0b23ff435388ee89f3109439186c889d700f4b3644cb862a113a262c59f259103ae1198227046241540758fe2897707dc7f144b580a65f82250c2d71ff9126e2df977889332fbc3688bf8892b00cc2e085c31be511a6aba8bee87df12e438883ee879701f42bf890123a60f2a1f7c5d11216245c4d7981509d50ea60198b1d018a2fba096c12d1f390c061188fbc832300cc61b415d82ba322c0c88ca081830fa406041918066325c1de821282bb05740c883a907de11a418083f519ed11a6234848387ce0c02234c409132233920aec191075205741f74435967a34fa217d11f260505761de809102ba0af418083e71a890fbe67c83a902ae0ef46cf83f514090ef632380908753) (ReplayFast.packedGroup 6 0x24c11b863d1d760f4c781405d81b204cc1618ffd203e0004019905700720894136826b1d76112c038805d1e060bbc82c413381b2407c0198ffd20ae00e4112813320aa1cec0498237027e3aea099c0d900023ff401c84bf20a604cc781811d09aa07c2099d00b044a01c42f98ebb114209b425d40d980020c6c01c40019ffa415c01c82250002415432280d9203e1cec01995588243048478180331d7609942d84093a0ae407c39d80330125035601996be800300cc82b8039044a04cc34b80d9203e000439b905901aa3b9c64b82cb058e09b41738ebb1e060b6401483071182218cbd784c90a65035682b80d9203e000439b9059007204cc34b868d0d021a4c112813704da3aec06a80711e060474a0f40d580b6037435f850309421cc2038d01f0066415c80586ab0259000606c901f007204cc340869300663ff41128ac301aa000464b82cb058e07f41368d0b1d76099482c84dd1c1201c422d4133806600e411280d9203e04cc7738c97059609b475d810d027a230c183413d8066036480f8ffd20ae04cc7738039044a325c165826d1d76017482c864b04d604f43a68bfc8267036480f80331ffa415c01c822500021ccc39b90590c9612fc8298623026e09b41358ebb17fa0154017848f026600bc08589b9123904de25f9053203e00cc01c82251fc607dc45188c1060e3e7408281de80033ff4000826d1d76015480f8033044a432c1844001a0ae3ff480f80591e0600cc1128fe3192e0b0c0758ebb1e8213241739059097e0002075c03300ba16c202cc033044a01640758fe304da3aec08590cb061d03ae01986250612230c46088a5115e253c81781f7295a3aec8298fbf0992255a06cc0332d7e00e2041c26905c501862f990e280b702bc153937c80771fdca6a40398076415c7fe901f00c200e482a873b0466020c07580411856036477382c702423c0c173805b20b2123c254840481b3407c82a823300c2020c06c80eba03e08cc82b873b00663f8c61582cb0b520c2424788c32c0e22bc4ea8f028107407c11990570e7600cc3228ebb010630ac02e905901d63b9c163810d1f9e14f2075c2331856015482b873b1436186c32281e3008e0a9c0fc900b103e416c35588b319065ad46cc4083a0ae407c39d81b8807300ec7fe8061203e415c0418ebb0072121439b858d20b100e60418ebb203e018401c8c2b059612c409584bf0bc6414c26480048107018480f803920ae00cc075805d20b2117c24784a720a604dc773810d0106217c29a4137806600e402e905908be129c829802f0c46123c02a8c2b054e402c355812d02673c0c27a811d0a56132423593dd11e104b6085904c81d7415c80f8039185600cc7f182c3093e2284451870711825d4c82c82e72a8e3c0a04ad05900bb1cdc1324039844e08c411780eb1fc63aec81f83530c6217dcb4d836f20b63d54819875f012a1ef402e848f095600e482940959eaa416c35084ab05fe414a030d01f20ae1ccc09687bd00c241543ac86450c3608cc84f86731e06256c38390c10a0e09cc17380d9201648547734061a03e00cc348805d02a61a4409b805d9cee39cc1138231045e3f8c75d903f00821f643ea809500ba0182096c733203e04cc82a87590c8a08cc096827301b23b9c61582c705ce275c78140d9811e0362139d01f046600cc61582c305ce3c0c11bd0cd13a904b680f813320aa08cc82b861b0c8a1ccc75d81b9046e0414290851b218e414c4c2812c846f1ccc09990550c8a407c11981b91d76015401982371dce043418888c3115e4a4a11bd01f20aa08cc82b861b0c8a1ccc11b848f0a2619d406e893d0a8a402a11bc047203e415411990570c36191411b8f032742121c15384c90c8108de119827305a507e61c797b30c4105f60be903e83733aec82b861b203e00cc7f1802d0a8230ac97388a90596042c49e8f030cea1d844c24133a03e00cc099813702a73aec3a6901f18561ccc019905909625fb4781805b2c0e010416541378e6609943a690588267407c1138231045e3f8c75d903f008218c473b8e7309621a7c2c886c12212193a096c02f1965024e86686bc80771574099812d00763b9c7fe905705fa04dc615829d02a6402c35583151d7600cc62f8b27018a41cc62d894d10f2024c0898a6b20a9054e18a803306722c9c14e80bf020e402c781889b05b64162041c055010504de7fe812d00763b9c82b8fe318560b24c0c88a10e0e0b3c09b80591e0504de168933920b104ce0968319185504b67fe815303723aec0fc8133026e06e475d903f046e04b482a41f99ffa06e475d9823026604da0dcc235207e3e7409c813682a70a847fe81531d7604cc0dc8ffd03f2415411b903f309e0cbc1db88d685430a842ae8ffd045a3aecc27969720aa08dc159c3f9207d08b611a822c85430c940dc8ffd02a63aec0fc9055046e08b609b903e83f30c64ac241538472054a0dccffd1fc608b40a9c75720a904de7ce844703bd04b609b809380821634258852d0126016c24541299b2a561431d87dc80931ecc0dc938080770acc01d812d0642415c16890591ffa02bc15090ab01b64df4024803d059e13240948fe320a63aec781881b045607e482a412d854204b419c403b826200ea06ac0331c0d00ee159984f062a3ff406d80d51fc600ec8cd8c2b04563aea06ac4c91ffa))))) (q (q (q (ReplayFast.packedGroup 6 0x8c401990e513a904f60008f03203e3aec09bc8510263042c118803301bf26e401740838636000406f82251ffa3aec098905504f6020c80f8ee7021a00cc87286bc8263407c00080a920b25d4c38388bf0066407c0988225000204cc26f8ee7021a0c1a099c52b02021a1a098c225020a0c1a054c6b309ea192c054873081bf0c6c06f405b80b61c0a017c48f094e2474017905281bf3c0c0988ffd203e3aec08580011406089402a803301be04cc3258699091e129c829802f137504ce7818ffd203e042c02a80330002416417a82f92ea65664201841b11621c1c773886f117e026c07680ef061e4ac43888d9282633ff480f8ebb02160894000905504f6020c77380610cb206b426d898481bf3c0c75d901f021608947fe8001077609dc429827d08961a0420980610d720aa414d801f01be1e1a030c03300c2402a096c1010a4d04a6174844e809f41ec0274059aaf60064328910d0c561a742c381eb0d6614dc9e380588243137c29740eb8caa07ac397863481bf01c48998a9e81bb1cbc17785e081b323ecbd540a98836112c25784d52035029e35981e90c6e178204ec1490691024e0ba819681075164a0284c680b7070c02d859d0b4e037a038c7890861016e38086b70385013e7db907f01b5010e37b86e2807344cc9864001800200e41709057000200e402182cd203e416439b848520ae0b3480f90590e6e00cc3ac82df2ad63c0c75d810b061a23044a7804f099203742f4929a80b34744034404380720004170804320ae407c82c8737090a415c021901f20b21cdc02c82251fc600cc000875904c23aec836849e80b33f8c82b8043203e00e400082e120b21cdc02c8c2b059602f402d8c7d203e30ac31282e120b21a9c39b80330612435c14688c318a622945368fcd09e5016e82b901f0c4a0b8482c87370066016a02cc0591fc5016e3ac82df097e152478190531d76042c527405980b6407a021c039059a000201cc03320ae000480586ab00721ccc0218059203e1cec39b905520b2163412a845f05da3aec24784a71e06014c82980a32aa204b40858623005e22e445d8247217e21bc29a846d190a03b202cc0430072402c82b800100b2175a02ec24d0565016639986ab0e6a415432882d50bea099c7818ee7091e129c0519053050e22d429a4043807200cc82b80011fc6010c80f82c30e761cdc64b905520b20254615823d02cd010e000804320ae096c82a80390e6a175a021c05d00b200042eb805d2016415c7f180430001017680590571fc600e40198001192e0b2402e8c5f0bae1cd482a854902623aec155854a80bb00cc64b82c90002175c80590571fc600e4000873520aa1524098807705563aea01cc001007201741128083049e094c1288ebb089601c41748f0281070174112803920ae402c355803300023f8c3128083203e000c0499058812b097c04a40038612230c45f88a52182000a049c09304ba0256175844a8127089475d80710bcd023e46188a52be9020e1128259064e0ccc19a8ebb16720824264919880bb121404a901f011e00e4805803320ae000404982c700ba0bb47819551218222fc184830d02163aec3a6808280bb0b1c80f875900ba152481f844b1d760ba412380711e05024e80f90570d5600cc85d90530c46024c1768f032aa2434445e90c11dce25b445f86d7061a132408280da812742ec82990570eb256340494095a0ae402c01c808f064601641fc8315207e42ec829809520aa093475d8d95025218ecc0f8cde812b17d4049d0d11dcd023e0008fe3011e407c1618c2b00b708f411f805a811f402c7f180390002175c82b800100b2010e1fc804280b30c546154043a07e090416a83211d763c0c02f95f721fe3d5445c83612ae100e60008039044a010c127825504a63aec0388f0305da00cc3ac8d52808700e482b803300023f8c64b82c90586096c12c832b0652415475d8e0703c2152a01cd00b0066415c00080390086407c64b82c700b20bb47819551218222fc184830d02163aec2c68083811e12f202cc039008600cc64b82c7008e407c80590571ce239d4000905900b240fcbd9881f20b601747038e090b6e2034c278105061a22fc86095430152029c470894120e5017682c82c7203e415c73b8e730eb2194431881fb1d7655ec10b862708aa02e202cc033203e000402c8c610492091c02dc16720a9016682c8047203e415c00087590a923aec12386270616158ca8b8f028087158414140398066325c1618033192e0c5cc27400580863f1475682452039000601c822520ae3ff4019800101b2407c02e80051dce016482a873b046e3c0c02d80830241016680f8ee7044a0164781805b04d60b8a02dd057203e3b9c0198fe330320b9c451905911821cdc1844059806608941564005a03e00cc7fe9057044a001482a873b00b23c0c049805b022e0b9c04a8eba812741547fe82251fc609ec08b803d0b52123c9a14059806608da002c0af203e415c11280590e6e41641738f03000a09ac10a4005a03e12fc82980331fc607dc45188c11f3a0c1c097810b1d7626b40024059a03e089402c8f0301d63aec13a82e280bb036480f803320ae00e4112900b0d560174773809d1ee240d47ec90c11fc6043445f8ebb061209b41c5405d81b2402c80f80331ffa415c01c822500ba4154322861b0e76) (q (ReplayFast.packedGroup 6 0x318439c90590d660b8432a804b0c6e131c0758ee70e62139c0cb402d8072000431580550ca21a748868e731cee3c0c80f8ebb005a091c0a4402d8072407c75d8033000200bc016885d098e23148738ee680ab3aec7818053203e00cc7fe823100aa018482a40559d76407c7fe823100723c0c000813700b900e680f80031d76000401c8055020a043477380599f3a137c0ee81010a55015601c901f000600cc02a82ed20b2016482a87390bca2dba02cc03900aa0b7c02a8255007200040018033307e04740994055844a407c75d8ffd00aa016482a8645006604fa02ccebb1ffa01540008a030072089480f80030066020c02c905881071acc32584f505ce1cc417780dd014e273408e983e807300e482a901f1d763c0c0858053044a000c01980010106416439c84fb0c7e381c18784db118622fc45290c110d224ec0be900b0d5e028c145871724fe03b2041c0831d763c0c170865500021acc80f810b00a60894025863701de139c0758730810700e482a901f1d763c0c0858053044a00cc7fe80618c8a04fa01ccf03044a3aec01c805d04aa00b6000804b0d7218ac01684df055e1c02016cfe3005a407c085805300663b9c04d90e7032e230c46084e710b6218c0179561018d017680f8f0320b23aec085805300663ff402cc649027d00e675d8f03044a00e47fe825505c2012e7f1901f021600cc805904d060e17c404740399e06407c32580010d6618ac75d810b00a60894001803302621a6402581ed00b21bfc8da85c9007201cc28189ce80b300cc00082af055204fc1838ee71fc617bcbb788c28097407c11280608007000c191800300960b540018ebb00023c0c02d805900063aec041805d20a9020e041800300963aec73b8e73000218ac88080951fc609040a44095862a4f1202cc003062a3aec0258f03012a41640549055000204f4773802906420162054c0010c563b54166900b091e000409e8ee72f8a55bc42b409580060b5c02540838636000a02dc107027a3b9a02ccebb1e06014c000805b0992136c829898501b1000e75d8001203e0164001824b0ea64152001c0df00b21ccc80f804b1d7600cc00080831e060bb482c8095020a043477384df098e036c3a98fe3055e415430f80032015025609482ed20b21ccc09182df165a16dc2ef8943121e44bc80f800120163fc477381a909be131c06d85970d862ca2041c0df00b21ccc80f8ebb0066000408580a920b2025418788c3114a020c82a84fb03c20aa485d40df80b21ccc80f8ebb00660004112811b02a6416406f8105021a3b9c26f876101b61d4c82982af057e415430e900b00063f8a06fc04b023601643998ebb01be078c82a415382360bb4025411b844a0164399901f00963aec01980011e06042c08d905502a6416427d84db061e230c452885b02ce3f8c01684d3123a3b9c247856482cf136c12890c708a6112c290841903b1054e781901f0216059c08dc22500021d1c08d905880b3407c0258ebb0002016482a824b0372054c07082ed0252416439c8c7d0b6e06b4597810d1dce177c26f84c702421d844a1936f18da3f8c247905321423204a5292830f3906b60e78b9b02e215ec98041538372407c75d805920aa092c025803300023c0c085815320b21ce427d830f1186229404a84db02fb06b40004153a03e042c029824b0066195417082eb2016028c0a9901f0066000426380a71dce139c0be41b98002012c0dc901f1d76016482a81f1020a043477380ab09be035c0238afa83e3407c17690590e72078e80f824b00660ba4187844b1186094445281e08373407c75d805920aa092c78181b920b213ec80f810b049600cc39c830f1186229400084db012a06b60d681e18a823f8a0dcd01f1d763c0c085805902ce012a0cbc09b02fb1b7487340efa03e00cc80580a301de21a48714167a03e4154125803307ae054e7f191030a81016680f804b1d7639dc73980010ca218ac02c8225048e1a6c0a4c217207d016602580591d75037e06f804a80b3194402c8f0300ca037e12f82e90895016602c9059000218ac328901f0066042c08d80df0d39046e12f844b05ba025680f80332462402a02cc001012a0162025c04b0646012c3998ffd1d7600cc80f82310236099482c411b809602a63a4800081071d4c000404b9ffa3aec00080a900964154041905902923c0c167900b02a63b9c08d82bb09be036a0a9c23903ea226a0a4c23902cd020e16d8f03000204f477381f51d76041c11c805500021af432c88b1091e261443784db01de139c292404b8152020c75d8ffd02920b6c82c8001059e402c315813d1dce20047f182b5041a012c7aa8f9d088e05f20a4c0a901063ff475d8f0302a641640008167045605247f1822d221a1a8415a85151411059e000813d1dce041c0fa80552aaa22c442e886f2f8a03bc24784e71f3a04e42964153800218ac054808310a2054c27e83152585054e32586b30e620c54aee86fe8293000411582351fc640fc15a83b7303904f626f86048153020c7fe8ebb027a02a482c8649203e08c402a8033000204fc082810d1dce04ce26f813281533ff4041813d1d76407c05490550c8a08c402a8033000204fc082810d2a923b9a09fd0e5043102a60548000827b3aec80f823100663c0c085813f20aa04f482c90e52ea504fe80f8ebb0216) (ReplayFast.packedGroup 6 0x5f600b83f1193504f62ee815d009605f409e4185831a10ba0bec5dd02ba05ee0b3804a81d71fbc075413d891e0fc4c4640eb8326238206fd3a70f5e1f7202cc0330309012e0be80331ab2005c09b804b0a1a147c019805901be37d46f18e03239e37fa06fc0590066056406f84850da203ac6a44059806637bc6f08df306ba37a2025c017092a00cc0258d6b1c062d441ac8dfe809701640258033018a2d22025c1590066068c44989a91aae012c24240598066005c6f780591be504de28e8523006604dc6a741338e2a24ac44981590066261c0d18193192e0fac0994137802e00cc0ac835507020cc45a440ed8e2a5c6c0ac892b07525ef206dc5dd027a05ec09e80db032e03b42ee815d07ca0fc40488ca7196a14346718193026e32720cbc01701da35c206dc0ed01b604f42ee81aa81bf037c70440db8bba057409e801701da04141f880db198e031476d8167027903b6087813d0bba05741f283f1035a03b40cb41ad802e04f42ee815d07e206b408780ad085206ec09e81978bba065a0ddc7e90eee204c4d389290a7e06e64e0988c835b04f42ee817b002e35ac0d680291c5906b600b80ad1ad604f42ee815d07e24ef4109413d806635540be8033027a355a0c2c0171a9505a61fb89c2802f146400b414f8066382a030c03317f1014e3d985850ec60e0c3f1402faab655ca00bc5c5005e16142f68053087653f428b851109fe01cc22280170bba01840ae85c50b0a17b40e983e502532c64b379427012101862e2802f0b0a17b4029843b29fa145c28884ff00e6111400b85dd02ba018403e85c50b0a17b40e983f1174a04a404840618a2217740a78c9880a7171401785850bda075c029803325de2d2407784ff00e614446ab8a5f084a566c1ce80611a9d03bea408d3480a7014c04ac5dd02b9014e02981bb005d014e0178033032a2d24288837902b200cc2158c970ed60fac69a806123620e7444687dd1202474c32e81691a9100be27f81ad16ae06b404a802f26a61444048857502b203bc40581b900a60614ae08c0e8373056428883e5072e4adc44691d30372385c607817123c506e61f28397256e222485883f12cce2ec2077c095012205640d6802f26a614440778e231c721eec61341ad812a00bc09f809102b24d4c0d6802904260fc40b2879b1e361df40d041ad81224d4c221816702ca1e6c0ad802903435b6c5e34129831a05c4094402f805e02542ee81a1035705741f88b3a8343025428885dd034205720c2c15903090686048815907e254ec78e8fe9262a3a5c03e988c830b014c0c2892b11264adc0c6839707ce2ec20c2c1590e2a4d3c20887bb1c4500be04a85dd005e05ee1f9815c805f00bc04a809102b206140bd83e50f36059478d87771a4105ee2ee817b032f053c109417b82b216f41d095771b8d053e1f8815c805f144404a814f032e12042e785810bba024429881590a2e05741f283630f4e00bc5c0866b069a24bc480817b1211065e2ee8b7502ba0f945af95770121053e04a85170342024403e84810bba065c4468919256e165c0c984ed01c206b40d580e717ca053c5f541ad83a60e120d0c5170a22177404881a103570f940ae41a183424adc0c98db91b6e248c6d941a1911222348bf89251976388471281411b6d06162ee8184832f05642c0890123a624948c1817f0f8a1c520c2c15d02cf10a4493413f901603be1fa821281cf12042e7858102e2039c9aa9399133e1f0c2c9409589fe03bc1d28517027e059c242810f00663534019848911fe44bc85092b72506064c04a8ce682cf00cc0b3417d8066177487c815c82cf14446a4402d805a043a09fc0331aae04fc6aa41538b765c620a4d5cb216644d209fc7bd027b00a4087413782b214c43f485c302a22224490899d035613dc268977882672d740628da2811f1ddc04741318aea05640c041298aea4adc0ac91a8824b00cc55c411b80662fca085c0331639041e0198bec81df00cc5a440edaaee32da02dce050fd2016a075c5bf2bf611cc49285951346205206fce0d1c06379c6fc83d51be5016e7028d6b00b637d206ed6c720e903661d88d5481ab35145ed8b3d1b3d031e2ba8159235246c2054c18d17bd029e0408184814734343cd81651e9902561f68d34811f573465d40838e12068203bc171031a5d3a030c1590b86064c647807d1a9101760ac94f924c1016ec4a804a80b3170c1ad8b4880ab109407c80390132033c8524053968a2f1468987bb1a3d012e368849a807303e4b9b402f8ae61ddc2dd8542805b16ec9b240298eee10aa000c03920b200b401482d51ffa0004167900b005e000c75d813d024a3b9c19c8801056a3f8a01cc02d05b600a675d802d1e0600e401780030066000401480530672153c59340299d7600b4000813d1dce00a47818039005e000c019804b20b2014c19c8b2705460ad403b900b099243fc43097ae80a71574016404b805e00b40018ebb006600040258339164e0ad40f2404b90a21acc28a83170ea900e602d8000805f00b400180d4805b000c75d8001203e00b4082810d02163b9c02c8f02805b00e480f80031d7600cc016802f1ffa0bb482c804b20aa092c39c8c60809700b401c802f08ca3ff2017c00300723aec80f8231005a00cc2f28b26805b00e480f80031d7600cc0008f0300a6015401690550496))) (q (ReplayFast.packedGroup 6 0x295457081150136030c20481812876155c0b7884d081a604a0d5d073128644bc4a088d30af603b40c994192362066405e814d0cc9069e6538137192904860cb8b5b032e10642db80ed034e06ac0dc806d88324e5c1a1828d01da5d3418a83b701de06ec0ee931705ee0bc42b481772b02124403690fb024107760808073271106ee07682050736011416041ab832e06ac5ac41b9a07606b65ab847f164906ae09b8b46834f065c59941a181da106481d4185883203b41db8791016640ec2259431030a0c540388eea832f106419081cf0265061607687910b6610540cd87fd07be1164207417b82f62cc20bed23903de35d20bdd073128a0ec43369257012105a68398943225e16dc2e6853102b2538c3bd876f121611ec49b41678fd203b40c9980522425de41e6833b0ed61b1c140835682c34c5c2048298829f15ec0a78d4682b71d0c3a0865d0d8e09fcaca82ca826703b422740ef8ed6538c04840ed806600a41f990f8805300cc0148d57005203ba030cb3d1b1d015e0f58060805300a402b80ec805b0edc3df4029806605ec01481331a6900a601980291e52353a014c16707e200a40168ca90b6a498c5d2402d87e21fbc0168161194a44e43bb8090820f03ccab48bba81bf114420180de80a752545ea402d805a03b41f88053005b00b40ca802d01df0fc4653402d806600b40778106805b04dc016414f881204f209fc76b2b5e024209ed1292a1104de0c985b520e6250c8978409034d04ce1f88c94824b0ec4937410b985611fc65240eb87721e4c9f94029806603ac01480ef87e20f9464a40eb81d6015c01440eb80b200a600b8d511aae005c07781db0052399c2bd9509128242c40758d35310a100ca4a8bca81d715eca84894322d644bc4a085b50b9a1fbc9e580eb102a133c0034107805a042a077c10701de00a2085c9d31a69041e0148d57313e00b62bd9073128644bc0168007143e37fa014c0291aa9001e003802d83262872014c0330f7a041c3de80291aae1ef40148c9707d634d4b83894322d61fbc01640ed806603b2083c02901db005c6a840df9f265f740f982491f55036e2df8a12814703eca5e40618486285a014c3f1194e0f9400b802919b632d402cd0730326250c8978a1d012100a6014809080af0fc4029c0171941012e38a8090802f016402580171592016400b804b0146619a00bc0590096014c00b81d52bf227fa029c059002e02440ea804b26a60fc402980611762015cc46406180a601641f883e5009602449a98124802f016409f801680a705f402c4017809601649a980170122014c028806101be02dc06d40df827a2f6206dc18d02b615d40d58caf0341018606d8bcf1a32196c715405380b202440259353002e0fc4030805301da037c1e48b1481db02b4a138159030a100ca7240df80b20fc4c4680a382ce0162047c0331381014e047801700a614a2047c05907e200cc24781b880c301640488017015a012c9a98061284e05640c2840301c252f402c8091002e0fc4025935300c2063495b88892162053a030cc050052301a02cc0530096005c02c8061011e028c563851f0a1a2b4c20180dd815a037c06e95db01cb00cc07240dd8066037468440e597ea046c5f8926d020d037e0198bef021635aa051c0610096023c8b692ef03ad023e030804b00b2014c047803300f205940ac80a281bb00cca138bb88147171c28f94f101ba0efc0518f48811f0184029804b002e023c0eb96fb00f2100ca1380e4814712146a4866b1aa9023e02c805300f2005c056804b00c210940ac80510066171c2ea920125a225ec0c581a7111a249467392831aa90186025805900a60fec80a803301ba0efc03c803302b2028a02cc05900c20fdc02587f70b8e005c06f406180c20e9202cc379011e016400b8061009603b4085c077310e5c6a076c0331be2015c28f8de4811f016403080530066012c00b808f0b0a1ecc41280ed08ea065c5fa84690932417a076c51f00b1023e1b48bf680b300cc5a4808f00b2065400b849506b1023e029848480c3014c3de807902d20184b8e819480c31ef40298079002e00cc099819700a62fd40b4803300c2126404740e5821600cc5f781d701da0f2407281070b0644b2029c04b00a60144945813683432d149dd8d1e82b726640d0413d8f7a056c5da40db835a1ef40ad8bbc80a700cc02983f101b6270409e40db80a60fc402593530a16005c06d8ccd198e2ec49dd85231675036e02980db0121053e5d48cc32cce2cda06dc05307e2084c1f2804b26a6005c3bb80db024b084c3bb80331382623429f8925134647e402b8ba681b74d4cb8d8ba880a7012c2858033002e325c1fb83eb029e014c06d865d0d2204945628ab515362af455f848108c615c40c987ef18ae23fc24b414f8066005c0dd8df10a1637dc25c85cf192e0fac6d483f7029e125408787ef032614c42cd8893256d06ee0878523026700cc64b83f70066005c09987771aad06860c6921d034106b60c68999243a346a0adc79b02ca57e40ad41ab9c724eec5c240db8096142c039858501b6014a0cbc369009505ee1f289d2827b012c85680530b3e1d349c040df80a64e0c3c891b51039036e662913707060db48e0404b8bba05740cb813d01b6012c00b83b707e2037c048817b2912623202bc18d00ad065e2ee815d0096) (q (ReplayFast.packedGroup 6 0x3ca4087402b817e00c4019810d1a6a03b43c892ef032641cc4a190a1225e25042db85cd006600ac01a853112e213dc3fa88e1017a1184266934b1a95043601880331a6a00c40ca8f290055042e1dc81f482131daca718078818700cc61b89bd1aa902fe0198c970063068401880ed0bba030c1978419031e065c05f814b04121bc4ada95b30f1a0e241c3837328f251cc97181ed0522033439297990f2a194433d812d05f102fe01880c3017e065c20c88db16b2366c62385b72a4625148e984092669030e01880ed00662704b1b40bf817e604406180bf082a00c4191821303363d0c0859073128a474c1ce809102b204240bf410b817e503c0184109988a01ec5ab40bf817e030eb838943214232ec04840bf80620c8c20c8213026e350a04dc7ef0d7626bc045d12f11aa45ac0b34031890a00c420e8119013602fc0b480c30212156404541098b6e1354839894523a605ba045c0c302d202fc04d8031083a0464076831520e625044a2894d128e24548e9887924f2042c0fe857b0116421c04c8239029a044c6a28a93032604449df93c1017a04340848d731fb608c40c088470df215549058341016a35fc97686de811700c404d80bf02d2030c20e8119062a042c0fe9073128a24044a1912f020203f4039815b1a8a2a446bf81930912359c0be829105be09dc13c808b210a128c25993e3241614e422e417d846202f44b8807882b700c40b480c30227107408c8d9a816b087c17080b4822307f40768315083a056c3848111210e199c17c8239051e0874b9e80251fb600fc36387fa822307f40708111022602f4037823105be09da085d073128a474c2db816e818702fc0188559017e5dc44a1912f22d6030c08580bf02d2030c2db9771128644bc8b581ef1a85030e04d8169017e00c407680c3073a15640be8185188a30d42bd9771128a474c4a1912f0b6e4f2c0cc810d0e76061c2ab92d282fb0c0c0c240c381365dc44a291d302d202fc01885b702fa1564061410b83fa0ed42db81a9017a3f6c36388151022042c94441a98b6e06a40d18599029a06b489c41efa7961fbc40a80bd0ca506161fc901e82fb5dc44a1916b225e250446980bf0b6e064c9e591b123f21fbc40a80bd029a24ca0b4c0bf12c600c205fc031017e107408c8169194e41cc4a190a1197601e20b4c031017e329204dc0ed006205a404d8559168e03b4018816902fa026c20e8119030906b63b581f4830b2d64794807882d300c420e8169166505f620e80ed0f662dcc1db80ef1076112c93a85ab2fe505a610c8ede82171dac0a681f4817f03b401983b713825ba2018c031090901b620c81cf30ad00c601881850b6e41cc0778943128a44bc8e9806d02165ff405f8d9d13ba351c0c98c49076a07f49d1823d029a1804304861502f902fe08580312ffa01b40778185017e06b41da81fd274608f40a686010c1218540f78169212e34e20b4c14d20e6250c897894122fe1fd40c98141263248e4386870b14ce29a40b441ad8b6e41cc4a291d313ba5ff461a85b720e625148e989dd128245fc3fa819302824c645038a0b0e1a1c2c0b4c16900f102fe8398943225e03bc05f83b503fa4e8c11e814d0c02182430a81ef035a425c6de41ad832648e46b840bfa0e625148e985b7035a02fc62a41adb0e601e2085c06d0062042c0d09073128a474c0c285b71b3a2774624410b834200c40c285b7021501b601880ed00da026c5ad803100da03b404d8185083216dc7ff81ac80631774018423f86ca2baa11ec0ed238908e60769604846f03b477440d98756036211ac0ed02b908ce00b826e846303b43a2422d81da3222115c0ed160d08660768432842f03b4466421581da5892109c0ed2e11083600b96728237024408d4117822e13aa104c0ed0dd107ee00b837e83f303b41cc41f781da0e520fac0ed073507ce076839283e303b41c841eb81da0ffa0c7c617031d079600b919c83c703b424e41e186260cda078c0ed01e106e62bf843683570d4c2ad41a781da0f8a0d2c017058905ee076839e82e71ed495d41618836205a014c0292bcd053e00b905082430fcc825409f8c5a19e204dc419290a61e40b6839d27c20242036c185083203b4036809b08662d6a04dcedf02f62e1a036c185083203b40368433166501b62db8edf035900c6090809b013e065c839894523a610642db80ed062a0a349cb806d2076112c1ce837306e20dbc16082c3012211f49f080310aae0c0c0b792491889027e20c8033013e30ac18d89c10265027e839894523a615ec181807b15c203840b0409b8136053c6cf409b8242065c839894523a610642db80ed034e0c5404d903b013e05be6cd89dd188d027e839894523a616dc04f80c3986a02fe4ee8d42813f41cc4a0917f0af6066480f83030e6e4c6c622409b8136351407783b720e625148e98943225e25040768a8f017e311c0fe8409238a1ec487d8d6723c60f2c2ab817302de027c04840bfa0e6253443c8943225e0c0c03d954f000d026e07783b70f7a0c54839894523a6250c897857b083206bc2db80ed0fd206ac04d8c3503fa10248e287b121f606e405f81a5031607340b69647030102fe1a980bf018641cc4a291d30b6e00cc52c8a551a6e591c8f1836702e605bc1d941b9820214b204dd073129a21e44a291d30af600cc181807b14b2) (ReplayFast.packedGroup 6 0x57c071406f800e2f140378be681c7021404891550ed615bc02687fd0056001c5d88ad7289230140c593c081830b2c1638207222d01c608980ed0bba001c042810503b201c4b51802b009a02442b785b7237e25148e980ed000e05640849143103e1bec0608c0480e3044c048856f0b6e02148df894523a61774003810503b203b40158071076a59f2060cc0313ba2e52038c0070b6e2ebc61589dd176100ae015804d0bba001c042810501c601c4048402b8056021408280070bba104c20480c0825b339493f8cf88057013404281050122001c2ee81d9005601c600385dd02b204b2015c0ed0f2202ccaf983b71dc250c418a831b00e20d2c01540c183b204b407683b70899013604880c1282a0244060804d02b5044620b81108297104c088411981da308a060c0910ade02140609077128a474c4a1912f128242c40c6815902e24c0cc198970818303040038119176904f620b844e823304640ad80910ade16dc8df8943027a42840a5839d000e32eca2693e0829717740038085020a0764940413da142001c65d8bb082330edc2ee8007010a04140ec9281000e2e92060c091000e03045e38f29176d030604280ed0bba001c0828686810b024408c94150182021459f41198122021400380c1162e057c00385dd0259030604894170181030e0038bb48183030c02c83e9010a024408c80850186030402c4119800e52d49f0839d026d030e0428091000e0722042c09100b204f404280c320ee250c85085dd000e07645ab969502d1030e042813d00b20244a0b8091018620a40a540c3804e02442b780070b6e04648df89432142030c65d8c288187024401381190186056a090c603041d02160488085024105a665d8b588243505c090408580b204f404281130122052e0038bdd17b2597c0ac92e917b50216089808481df010401f81f4810b04f40488085073a0ed400385b727c25134242847f1719021602c8091027a052c0ad856f0b6e46fc4a190a101de02440ac80ed0642104c224822d0ffa15bc00385b7090a2f644f689bd171a021411687fd01da3fa40b4817b07ba0804877416980660d0cb9e849113810216209832101da07dc10a81f5068a0d0c100847128c6021410e81e305f20bc432593ce82b7001c5ed414b827a03b402c80910b6e00cc3f4814b031a41dc8c38943080644bc09b8321026627047f0836f288a02f44b8414b800e12144918bd8827b04f41db81212562100c2ee800703b25994599413d80b20edc076813786424fda096c16503b23c72090c0071631038e01381d902410166089805901c504660038bd88227505c048410da4fe2c62071c0071791030e3f49406816b038c165408f8cda1de43e4408d860601b6220818480732d645ab90f516b500c66a18d4522a2351a015c23d0c6e08da003c06d005600c4028800703365f5470c8039006200ac20e8ad300a2001c0cd93332892329201cc02b0062001c028819b2892322a003c02b0062107456997d5011a00ac0188051251600ac01897d5090a001c839894322d6339467b948d19d500c601c808f006200ac060408f806200ac01c9037057a325201cc031005600e464583f50de203bc40f4039806200ac01c8c8b07ea023c26a83270b49023e59f8485185a0c0c18a901e806300e40159073128a474c20c80c3033600c40478157016a0c8c0c78b5908ee329c1f38377051a5d344028c4715b6006c0068a01084502d683980310186066c20c89410056329c1f3828d1b3e121456d908701c20404be78d7e811f00c40158cf68063030c839894523a6250c8b5912f007216dc018808f02ae4ccc94481a3102a02f43638aef166611dc6548ca5016a30aa047c031018600ac0868cf90056023c83989432142024465d8cf4811f41cc4a1916b016a00ac20c9073128a474c048816502b23c740478111073a05fc03d8c2c80630ef40619073128200ac018411187ce58a2018c19b0832121464583e7051a2b6c84380e1020200c2061c02b01860ac2086c03900562cfa061c3bd0af600ac204813d19c902fe1498ada816b0eecc0093b680df057c5574007a0e613244a1912f000e339201cc03900db00cc037903700da34d46978d5680df00ac1d1406da0e6250c8508033144100e601c81cf0056106419081b1064210640e7806d08a20fd41dd8ede8073073cc2d81cf0b6e1064a428f43064201b4228816d031607ac1ce907324ba250c037912f237a00e2046d0371a864ccc6a2403199f25f3c676402b8bba00c401581df01da3e72015c02b017e00c42ee841f10d6616c07c8317051a05dcbaf82f72b0204bc248402b806200cc0158d34806b07e4b6781f6805700ac05f80310326043401a808d0fee03b40198b49021e41cc4a1912f29c605643b5923915aa0d52046c0bf021a00d401580310326043c3fb9073128e49e44a190a1121e44bc07685b70066538c0ac84f712e21dac05e8a6314be2b546a5938d099a3524ada8485018607f41948111011a1b0c21280b4822303b4b9a40b585221fdc36386f72416210405a87090381043601580bf006203b401a810d021e41cc4a190a1225e064c01994e302b213dc4b8876b08c202f45a4934b0759043605f8035006200ac076810f20e6250c850912f0326173401994e309ee25c43b584611ab2079c3fa92c71a9500d60158031032a)))) (q (q (ReplayFast.packedGroup 6 0x5a8404840b1809a00e4032806f003e0edc112839d0f4e160424283030cda2254084915d0d42160c282868f17a1013603283b716ae00e4037801f07ea013459e8b19013f10640e984ca809b002c5a3401f80720194aee83b71b3a002c01c806500de007c03d95dd0b8e08946a384850cda01345ee81d30d1e50e42568ad11d290136242866d060601ec1db82250292360428283150d422b44757401fabba2d6a008c32f0de207ec28e80ab0a2e0824ada87f915a2007c1c38011034a5e64328804c80df01941db803907ea0e74037832f0de20824ada876b070e1e34a39809128da00ac65187590cba57746c98715214226346c787a70f9901be03283b700160e7405f809f016201bc6c785810f4e01ec24283030cda240c8ae87cf1ac235e44c984fd10ee553c6b6406f876e002c1ce80070b6e15ec03787a7018502c65a980070219027e6a187a7168e34fc03d80070b6e02c404f40bf80720194aee83b7073a02fc03d8d93000e16dc0588bdc817f2dfc05f8b8680cb01940464059844a0162061d54d090902fe5c194612a99027eaa68be480cf26548dc8b0880cb577401cc31500ca00e403383b70129019e04f80398072019c032800b1a8a366c6cf8b3d04662f6a01cc5c3073a00e405f819301c502fe0058067073a351c6a18881012100e6005806500ce2d1c1198039087e2c6400b800b2cde414201cc017089e0244201803880cf01949a980bf17b60e74005806526a6106c05f80c3044a0f040338b5900f612146cd83030292198ca728d7e81872dac5f48ddd00f606342c0908d308e0384a5e8dc4817f01949a9800b073a170c05f8bc90326030c071c07b0812323a061d353163102fe0328225002e0f0403380bf2886121205fc18d16ae487404840ab803a003c0f481ed2d16035c37982c2813f0edc5644067802e106c285851d25161c8cb1d80730ffe15dca8f87b9263e081c28b875905960b0c05a809f008a003403381f880cb0c54032408f9a020c146e9406580ca0edc564808d80560572032c02b00ca36446c7800b073a515469f866901210196047802b00ca2d4c0468484811f00ac00580512516023c5be808d1c95023e028928b073a023c055808d1c9102ae028928b01560e7405b808d1a5902de3bc8a51090902ae0468dd0811f2d945a18b79011e2dea032c41b01da08949458723089e50042d587ff0aee07642b487b9039a063c1ba80ff00ca4c7c103804d243e0b2a031c1d5089d002e209800b00c61ff407140638826002c1f3837a809b030c05f97d30601007ebd980b480170f9c00f841312ce0a3418a83d901ee0f9c209828d07b20c544b3801f09aa002c031834506de0b0416180b702260c541f3828d08260f64031836f0582135400f896700160d1416180b701560d0c03486b3009a0774080822b2cee1cc2026c39d09aa040c0318091062a0f9c146841307b20dbc16080bd0232013408b8c44823332145cf4117873a1354005810302d20242081c3e708260a341ec831512ce007c08180f783aa148c09e85f9022e0d0c1b7838d01ee0b0cbaf86b30caa14343984117803e104c1f3828d29ee6204aa0410387ce104c14683d9062a259c00f84d5001601340318343068a0dbc16082c3016e02ac08b810300d2044e119811282070bb4b164069851a098cb26967704560882031d541009b0f9c209828d07b253dc18a801f0baa135485683b70b0a074c026806900c613d40b74063aeea040c08c806282df098cb2685fd0c1219443da985280d35dd417b82f10caa56040348119802a3632089c0ab0de602e42858102816f0bdc05b86ed0e4902de17b82f10caa1accac0873109fe02e2005c41307ce0a3418a8967003e13549a98803228a2bb405b933f107a002c1e080730f6e1c9c32b8119022656720b4d66b2491056e60080810bf504862e18a30818702fc75082271d5102fe75897d31f9101360cf801b017d007e0268d91003e0134061812d07ce105414683d906ee2014b3f819b1e860c54ba684d507820dbc1a180910582364c0908afd18fe2dec066815900f602e490f8e9082430c5414683e7073a0dbc04882c30b761b1c090404d800e007e061804d003e04b61db815c803f0f9c061828d062a013420983d9073a04b40ae836f01220b0c16085bd0d8e02f400f8121190a307a090c7a70fd20482096c39d1ca230847278171240a38fa090c7772c2a4fd2061c3e710060ddc20b933f0f6e1ee4401883d07ce002cba684d5051a0c5439787270cae06f422780732b3a04640978112803f01346428c1c8027001c63f400b803e004c005801b0185044e05c95812d9504267d584472045038e1f3828d289206741ec40c3ae9a492a058c57b02e202c2042c07301f60482038c1710d11016633896d2805701340158085020a001c2ee84ef00b101be8df894117b2570c6a1402b80de01c4048856f0b6e02148df894321424a0c01580c3031a6164675402b812215bc2db91bf128642840379283009a01c401580e31916104c10d40e3818602442b785b7237e250c850806f25060134aee80710259030e0378071012215bc2db91bf1286428494180c280df02442b7808500de063402695dd00e200ac071810902be45549e0876b1ae20fa43fe8ad519490426015807119e9038ea0a8d3324fe3412037c071005602440038bc500de) (q (ReplayFast.packedGroup 6 0xc9c00195d30896074c11680290b0a03ac06180311fd2402406380db262a00fc28e851101e241a437e86b90461036e3c5858503fa005c2ea832700063cb413b87d305ba5ea411882c30e1e41a2018c0030b0a030c0758327002e07f40f88239068e006c00680230c320a4411882c30e1e035a014c011064e016400b80030896100c026809100de0194014814d018e1dac38a892b112646c401840c783fa2a940dd803f067d02fe00881fd064e000c05f8aa5067e06ea014c1fd047200a40d3801b001a5a94500409583a623a2026c059012a013402c40c38d025e1a058c5b9075d01660088059143202c205fc01103fa000c0fa81f301de21d2058c05901da0194037802b0022000c23781fd016234fa02cc02b00b22b240ae40b78f621a4cc36816b2f321d640ff818280f71fbc0c981fd01da0c9c0018fdb058602f41408a6d27961dac44481f311a65a0202cc07b00b2286400840b18162020e0a6808281632854330833b0ed607ca041c7ef032607f40f881f506761dac8fc8a6d133a02f446998990461016602c802b002201ec19380030106363c23780a79a7e018c6c9408380f6076404140a385821c3ca6340598826016403d409f8006044203dc02b078a33c203ac1bf19e1019e20980599ffe004200fc1f5028e07ca008c011188e01d41978011003e000c033801703a6016405584030b8601345068c49171a17443f4818d292a60240b89089112e227c61687a30a9a1e9c89788d522d6242c4db8c4502ce12dc4178585217230d438486e1052901d60088c4700ea007c03381d300222c945c68485189206340e38c3d00de13fc61a8439187501d602680678022007c0ec80071881013600b80648073000c56580748023007c0018011002e03b41f3844508760764015808d00a22b4c3b2883b009a1ee408382a500ce0c0c01c807b07b620d4a9f883680f7212c696406796f62d0c1828b7c809b40640268d8e80b3000cb214011803e019c0e98003062a01bc03280a300f60044225840300b22f24542903f027e3aec117856d0fb9016603d8171292a22648e98131012100460e9809f02e200446a28d9f255a366a008c18d00f6074c22584030022016404840a380ce0194037801f03a604a204fcdcf17b1026e020824281331ed42c39782811f1064001962880df000c0a54067862a000c00f85a503b101960018e8e803f000c033801e80b3350ca2680c6803f007c001802b1b222d4c02c96731b7e0f9c6788d3f0326048202cc05900562d4c2428303046a019202cc06f0006016419780de80b300ac02c8d8e8107000c20d966480ef005c229406f883608fa033c017300d015eb54805680cb0c547be40638b86026a02cc02b062a000c02c841b046a114a02cc02b062a000cb328b53009a10047bd404d874e33c2008c171254e422c0d9400389aa000a005c7790f925c94242400380220cb400185dd002e075400583b7089e106c0ae400b8022000c048800b009a016462a8063004e146428f850d190231bc633926d18ed018e0c985310a32148c6378c871902036c2868c7680b3013400880030122005c196839d02b2016401380630a32147c28684032d4210645ca8b930d4613045cb4059873a0044001804d00b20cb404881d5002e146422784032d42148c048851f02b20e74033806f0a1a01946418c6924da31e2032c88115b20192037d3532aee2e7a033cc6b26a62e5202cc04d0022000c04881d5002e0cb4005839d0a3e14642278c4b189a61fc20c8b8e809b0044001809103aa005c196839d009a01640ac80670a32147422784032d4208cca268bff014e3012033c0590a32147c2868d71090a35949368d7c80b3064c2de857300b25774033806f0ce2569a037c57300ce143428f8027090a35a40748d5c80cf005c19680630806147c28c8027073a318c9908d7480b3148c02c40658b7a32ec3bb87ef26b501660ac839d0a3e55dc28c84851ace13846b9404d8022000c048800b0782350c0ea8017065a002c1ce804d004e018c96b851f080612b402c806502b25a8403383891e29019e2e38027002e0cb403184030a3e1464005839d10421f9c119857317ca056c12b8be080cb07941c481591e2901360ea8017065a002c026844f08060564018404d83aa005ca3e4003809a00ac096802b188200ac6c7802b009a0044001802700ca019ca2a839d00de12143fa81cf0cda16043e7898b22fe050441580831af101be015804d1b25019e015800b1a7d0196015804d00062f5400880270016019459e8d9280cb0e746eb8dd10f4e19b42c080670f9d0136aee80038006002c0088065009a000c046406580560e7404680ed17aa5a241d7400380563104008832d00ca03b420d844f0006028c80f811f00e6026405085fd040e55a40c4406580ca01b60158d9080cb0144005802b073a2b249458d3f19e202dc6c7404d839e0cb420c81328023135402680110016019403783b7186a311400b95dd18922cf404f8b8c80cb0134008800b186a019403783b7188e3124622896f00da2e3417e823280df013404a8065802201341ce9353171a01dc048404d8022135400f4039811e375200fc02b18810046112803907ea01940378011007201bc2e38065076e0894005839d003e013403d80b11a86121405f8bd903a61a3ca1c84ad15a20a5c6b240bf8816) (ReplayFast.packedGroup 6 0x4205bc2cb002102d637680108167081c00840b185820042053c0c90021028e0678010813f027c00840a1affa0042013d8210049002e013800a813f009c060404f804e013a04dc02708ad02660138642812f009c1ba4095804e0692048c0270e1d023e01380cc8087009c021408d804e0282045c027263d02260138e80810f009c9f64085804e1e52041c02725ed01f6013979880f7009ca144077804e119a03ac0272d6501ce013961080e3009cb05406f804e4dea036c02721dd01a6013936680cf009c6624065804e464a031c0272415018601390a680b3009c83d4057804e1862012c0270049004e0ea801280ab00cc5f740538de20042026c0330006297a025c3130021008e06b8022807f5a2c008403985860042016c317002100860108896804f009c001c003002100ae146801080530b1c00840278066298a011c2c90023004401989c10027005c7ce4011994200cc0158c968017106c1b28160801300c417b40038012002c01380110056364401580290012002c1968039042600b4201806f0026170c014801100120cb400180231b2500e601580390022363a01cc009002201bc014802b0026065c237832d000600e40318d3e807300ac00980111b2500a6015801119e200ac004800b004e00446c880290016002400190a9011900a601580110906004c237980917a9004e01c800a8023002c004800303aa0832005c00b002601bcaee8009065a0fd4001844b080656fc0e7801100560574b4e80911a7e2f540c985d31b2652543fa8897004235b2009c00b002200ac6c7806f0016004401583f52bba023c6c9843517a90046004800303aa56fa005c02b001608d4008400b8016004400b806c801700440768ac9002203b4028801700120cb420d8013039e521451286e50ad21bac042884100aa1cac04480872ad2002c2924013802203b400b802b00e9002e004801107ce03b400b832d0006140c039802b007e209c28a86a10052004c6188c512cae002a01fc1e900ad00a604d84a480230024001840700210086850912f12e24b1c27b4019831a4d8ca4a40118056002401481d51b2200640158011001200a40ea8065011a184401f40198056002401481d51b2200ac004802903aa2f54242818d0096104ca5f834312ce0a34014800903aa00ac0088611000600843f48d6d14fa078462080910a6200641f78d610a1235e2010c021005200240ea802b228a364a025c021005645140ae40198cde569a008c00900520754015801900ca004460f8dd51ca24d7c44f89b71baa394460f8e4b145a140c71b4011801200a40ea80110056006403285c3007f0024196800308de102401f40198022002419680d12d1628bc20980cb2f025114a5f8205068a0d0c03480312ebe560432a801902a900fe0118989184100c607d836a804734fc045889700a500860088009065a000c010802300de00c40ea84490122080c5ec40318056002419680031ba6393460e8e4f2b864d7c20585c31112267444b88d502cd008e00480310006008a018c009065a000c010844b0806004409b802b00623754b2c8c1e806300ac004832d0006029a011c1d52b79008601080110046000c015809f0062364469f85c30fde01ec3638815134e224404191b08063004401180031b9e2b32011c00900060754aea402180120cb4001845303aa00ac6c7401180ca0232004c011007e01bc00480592be61bdc0018791004202ccc0183f50b8e603c030860b00e607f4282869c8013004401f83f500060c542258419080601bc018876b0f121e3cb4c8091004601642ea85c70b0a05940588b3f00ce012c3da809901861f8c04b8651185a03ccb2d8009001a05e40b98e551cda091c7374031802200fc1fa8003062a112c20c806f00621f7440f94310df601340ec85c70b0a1934011c165004606ac51f4067a2fa2792026c01d001e035cb45404ba32253ea01fc03100220fd4001804d00b217742e381d317b2577418a806f17ba112c5e487a70fea100c35d89af13624284497815d009656d4030848503fa00fc5c6405980220fd40018059062a1692030d1eb0479012e3b5804a80b30764018404d80220fd4001804d00de577418a80610896100c03380591b3a350cae187f526be28dc47e8871113e151c2a989b7105e1c2403884850de214743ac8d650cba47b2038c1b71afa141427f8d651ae201f40629305022901660b885c707ea0634a4a8897121e01c459e87a721121f9c41194d50d8e016469c4071a92a2264480892f07ea01dc6ba851100e235a424280e70a02360203bd495112e44bc0c680c512e20242038c6fb0a22207c6b4876b0b1d019e5ad8b57167a2d1a030cd3f00c2364a02cc0c50b1501360d78e53006100fe2c081248063000c00883f5300d00a60019806802300a40388011064e000c02c8fff00625e2c05b850b00e500c6037805900060044193802900ee074c0388fff01d6161406181fd01da08b401880bf1fd240243c580db262a00fc2888163016a008c02686fc80530164008807101da0c9c001809500e203b403380650052366c01480d480cf019c038c02919ee01640018011064e01dc0e9802917b600441938059002e000c2258403005206340b88b59036622648e9815700e254146b985111acd0166014806c809b1ae40514029802201340378059002e))) (q (ReplayFast.packedGroup 6 0x4ee09d83fd020d024e089823c804f024c01341398fce4dfa09bc79b015104660878109026e04640a987770f4e011a08cc3c9023104de1e48d74808f056427440038006011a07dc00301f5036600180d880ab000c02a4035800600d2017c003005d016e001805a8267000c24a413180063432096c0031b5904a6001960e824b000c0ed412380063562090c0031a99047e0018e048233000c6f941178006339a08ac0031795044e00183c28223000c21340bb929609ec0774029819200a2012c02500da01c405d410d8a220192024c5bd009246ba085c24301dd042600183a48207000c24940ff801655dc03c40c180060a7a043c6d1010d019601980c08027108403281e50c66004a060c0031a9101fe3b580c080471a4c1dc80c7004501060018d56807b00f402080b6802f01fc04d40078006001c00b40f7883e00ac07b80de81e7031c08540ef80060642076c0031a9503a62ff955e8027200c0094017802e0d7a00cc0170031033600b80cc813f005c04f40e5802e03fa071c01701dd022600b808881bf005c06f403f802e00fa008c0170021001600b80048077005c01d40dd802e5942014c017005102de00b80b681af005cba640b1802e02c2060c017104102f600b9052815f005c7f14039802e00e2055c017207902a600b905a814b005c0cd841f07bd027600b900a8137005c75d4087802e415a03dc12f0bd901ae00b905480d3005c40f4067802e3e72000c0170001008e060827e802f000c011800301d203b400b81db1481018e2ee800b02b9017628f851908f101260af8078808f064c0544023802e001a010c715213625c200cc1e903da00e2009d09110761acc031400b8b0a013400580190026008402680490b3e0144856879300d10066010804d00d6167c9c0809b00d6019c2cf938124ce005c071806b00ce0194010807b0c76167c93385c50b5e0174009804d0046011c06b85eb017a100c2128069074600cc24281570032126478b407b80ce01ac2cf938124ce005c055406b80ce0084026801700d600e403d808701371e2c3c98656810f0b94569407ba15a017400987b309e220fa035c0210c7642b402e8013009a01a2032c01700c9019e2c28067009a42b43d98a2700ba004c034c09703ad019e011859f05724e0202ec04d0205004e00983690b0a008c28c8067104a017400b8069016e00e4035859f24ce0b949c0406b825e42b2034d0150a1a16140118519004201342ec863b011a100c035828105ca4e041a780990fce014428f838702e605b40198069276a063403d406b804218ec2c2805d009a1ecc2ec80870f160e1c32b87e327020d3c04c868100d6167c17a81232159021e02680210c760234201851f0a1a146401180dc80f7225c26188d5079a369a034c0e500a9019e010804d00d101962e3965080bb04e403290ac8043008402e80658b3e012202ec02100ce04e48564021802e01343b195f100ce161401181e50a32209404d839d0f661764032883f2f1a4e041a784030b3e1f9c03d90ad31020744097850d016e18c434e864f02da00cc043805d0042121202ec0f31b4201746f140879bf2369402e8df48043173c0dc8c5b1722008462e4065802e01343b195f100ce161401181e50a32209404d8087007200a43188064810f1d8c026809d0c62021a04ec585004607940338519104a005c05b82e5025e5d22043c2e5010d026e1dc826b04e21a043468ad300720b9404c4067abe21d8c0f2804d00461ecc2c280170bb2019c052809b077209ac340868d010e0264066806f202a14e48e08349013a005424682e509fe02ba066c6bf0d6600e2057c8250071026e05280670ec602bc05280672be21d8c0268023002e167c2d590ad019a0d9404d40cdabe2167c856843f09e102be011801724ce4e04428845f01570b9401c409b96e6214422f80b700720b9c057872f0a52033404d81d6814b019caf887630f6616140558a270c5e01242cf85a70b5642b422381d7009a008c21280a516e614a416d84e5210e023a055d5f10ec6019c0268023010e612c21e913b084a167c0eb90ac80cf1d8c026807b0092008c3b1868b0cfe0134043809905ca1a5caf8858503ca14444128017007200a4032c06506de0f42011c22900ce000c0558523004502ae05593530a4600cc4e640678b0a019c1db8523313e008a055d89f020a1ecc114963b0047161401184c52701008e38f871b01561d3428b8585002e1d8c011938481571c7c00b87470e961d8c055878b01150196b5788850ec5008e1c38065003a003c0f68022820f00cc0018b4882071614005409d8fb202742b54021831a0084a4a40899042022440f40f780c2183407b4101844a041a044c7f90111027e04580bf013d03fe2cf821081f735646aa88811aad036606c8a3281ef18242fe831f05e503ce0198de681e3000c0eb40ef80da0f82074c003006603b4673408381060712071c2e50051001e00381b4802352fc00840ab8156004201ac035002100ee01d8010812b025400840e189220042048c0910021023e047801081bf0ddc00840db85120042021c0430021035610b80108117022c008407d80fa0042069c1fb002101c6038801080b3016400840d18dce0042067c20500210336069801081970a4400840c9851e0042063c1fd0021030e370801081830cac00840bf8632) (q (ReplayFast.packedGroup 6 0x5440274005800e00040428485008a024403881090cd60014a7480c1015a01e400485c700350026003807129d203040428485008a042433580330012157c05281c5025216ac00d807f008d002600380710bd9001603a80018146000402780c5000a16f42988007001200cc00680c1032610e44b8802100622224447876b0b8e244400780270241003e25c81510272135a006c00501422e2c01840098002028c1e4804e8003003c00b800f002a0ee4004804d018e03cc3c58011009608e40008077001a01bc02f401183360adc20f808f01c100260048031003a053400a86610182007c1be841f0021007600380150016003c00480310b8600cc3b5801d029a008c060812d032646c400b888911260ee406388d3135207cc40a833b0d8e0f3c140804b0071008e0078015003a1dac00b801f8772031c00f973d01c100763b580f3002f03bc04e8016802b043c002800900620424007866b0e661ddc054801b002a030200dc0310eee15f42e1800700661fbc07f81290859005620f80d703362bc406f802b0022201403083432caa023c06a400f821a001a004c007021a00ec0508059000e036c084800501821fd410584ff004900162428009000e145c05f800f002a006c00280308037082404a8023008219f404e4005821e042440580052aee0302002c0bf000e00ac002801a802b001c28b80bf001e005400e80cf017600dc05a8567000900de0038517017e003c00a8023003500760038517017e003c00a8023003a00dc00dc01b008100de2fe8601013d006e0038517017e003c04b801a8047171c0298037041201f200ec0070a2e02fc00780152a5603f406484f9000a010400d85c700a600dc03e401b8062001c28b80bf001e043c0848033023219c4077957701ee0302007c01d001e54ac01f40158cba043c00385170066005400d802302324ff44258425011a01cc3ff80b30125008e084801b00621ddc03280d9022602aa00ac65d000e145c056810f021200cc3b5862d012e04a40118031002a036407a40238cba043c00385170066202c08c806501b20152004c4850012008c0778007002e0102004c007090a00241dc80b880131214003858530a201743d880b90d2603ac026800900ad02e604e804080bb1614bc587e3013a0172051c0330679017e04e80a30772031c025805f0215010e2e3804303c902be088814e814f01c403a813a814b109403a81ca814704146c2409d820a247a04cc10501e100b6016810681231464083408b8a1a041a044c12f020d0216291810680f704d4083407581f2041a038c1d1020d01b618e810680d7029c08340698146041a004c6130011019634a806480bb1a4403240598066048a02ac03301f5010e03a804301b9013e01980ec808b019428f81068083147403240378c121e34044403180660102013c50500c900060658000804b00cc090401b80a601a200ac0bf00a6031c33e813d0109002630780c300f9001605980b50071000605880390bfe181c309860f019a013c002808b0122016405180090cce04bc095809900020424242851f00ba0194b3c81030cd60154960811a801302c408e804e800b013c06680b1023a0bd4095812f000a184c038821d02a5001602780390c2602c400a800d0a7600240368005219e04bc73440058072002400a800d078e02c430380c3000a013c06686a50bfe04bc095811d05ea088c112801b004a017404e4025816200e42718525091e3bfc7c18f6f1eee3a5c78e80370aa1006e08284e71dfe3ec47bb84b51d2d002601c80b10c26030c027800d0036033400485a100f600c4006801502ea009c00040098a7600e435a86b7001204442ed94ca801302c402780cd0049001602780390d6a033430786130c0e02c40228005002a006c29d8145028e038c004807b00d6433c04585d5000101ee3098141024e0bdc041811080d7184c30780390c0e02c400284e300b200240278015008a1ad40a380e3028603342e58031004f03e40e8802680630444012c11d05ed002601c80b1000a051435a853b0d6e17642d6804f0c0e184c30784d90116121402c80090212172c28f80650cd65aec03540098016172a002c613019a00e435a80b1008a013c01882f5000a01c4abc821d01de4e0409f4005819a02c40228613009e00c417a8039000a01c410e81130291001600280cd01620114309804f00620bd401c86b70c1e181c012821d01de002408085852cfe039403d4009819a02c40228613009e00c417a80390d6e0014012821d01de55e435a80a5024a5baa002c039018602c4022804f019a184c0048111000a01c4abc8000800b0334309804f016200e429181d1025601c4882851f01de03a4002404f80721ad430786070162052c0688adf017205540528351015e013cb9e85dd016205740f881f9017a1f5c111921f017502f61dc81f0809f00e4058814b01a20554057860f15be1ad405283510bba013c0ae40af8c2617fc04b409d817a0274057828528cd0556078806682a75bac077404f8162034456f86130c1e00e4303804f2caa5cf40fc40d181a200e20a5c03901a200e406186b7019a070c0588039018605040004149821203bc066860f0c26181c0458485221a19b47f290470476408a0a0c0d11e8104fe30786130c0e0014045910c827b032c01c411580660452085c2790215) (ReplayFast.packedGroup 4 0x385dd000205740038005000200cc005803b000500160048005001a121400080070066018c0848079250624944d1961d01d9003600380010bba00140ae800b001200c403c8007000217740ae800b02124a0c4958893009a004c02480c0801300cc0008116800b000400385dd0066018c0ae805101a6000e09881368003000c0198001000a0f2419e4005800e0004020800900061214c4180048013001c0138024800300240018001021200140738007004a13fc0274001800e00cc004804f0a2e13fc2428121000a001c0018001013245b4018800b006606343dd81c702b2047a004c007021a013a001c007008a000c033808100f6026a001c0ef001a1b1c063806d000e0004007803f0162038414080030062010c01780ae800700cc00080030182002405680070fde20544ce89a711a6224449483cd079e46c4017833b029a002c01a810f0ed6143c076400f8112019a006c0ef018e01b40338089016d00260488006800b0454000c005000200b4004806b005100260038001000a01c4048802d0032003403a8083009e1684000800700e200140428075090a1704043803122da002403c400d805a01a401e80a6800b0004003809100e200148b6813300620214242800b011600cc09086c700ea53a4060812d0326205402d899d0a62)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40297 : (runProg 6 (evenMask 217) (s40297,get4 s40297 0) p40297).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4265 := (m.poolC true [19, 26] [16] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4481 := (m.poolC true [26, 37] [16] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 37] [32] 0 0 (by decide))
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
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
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
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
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
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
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
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h12 h14 h16 h22 h27 h30 h64 h76 h78 h87 h91 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u40 := (R u104 Z2049 104)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s40297 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u109 Z3145 109),(R (R Z7577 u64 64) u128 128),(R u1 Z3 1)⟩,⟨Z923,Z4248,Z923,Z923⟩,⟨(R Z1571 u78 78),Z5284,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2508 113),(R Z5776 u106 106),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R u12 Z161 12),Z3434,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨Z1042,(R (R Z4498 u27 27) u91 91),Z1042,Z1042⟩,⟨(R u43 Z1789 43),Z5412,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2663,Z6721,Z2663,Z2663⟩⟩,⟨⟨(R u87 Z346 87),Z3654,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1219,Z4703,Z1219,Z1219⟩,⟨(R u104 Z2078 104),Z5603,(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨Z2783,(R (R Z7136 u64 64) u128 128),Z2783,Z2783⟩⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z3845,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1345,Z4899,Z1345,Z1345⟩,⟨(R u43 (R u12 Z2252 12) 43),(R (R Z5692 u27 27) u91 91),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z2965,(R Z7341 u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3207 u128 128),(R (R Z7672 u64 64) u128 128),(R u65 Z31 65)⟩,⟨(R u87 Z981 87),Z4308,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u87 Z1613 87),Z5306,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u49 Z2527 49),Z5812,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u1 Z205 1),Z3488,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1124,Z4526,Z1124,Z1124⟩,⟨(R u104 Z1869 104),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u104 Z1869 104),(R u104 Z1869 104)⟩,⟨Z2679,(R (R Z6792 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨(R u104 Z386 104),Z3707,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u87 Z1235 87),Z4776,(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u104 Z2094 104),Z5636,(R u104 Z2094 104),(R u104 Z2094 104)⟩,⟨(R u87 Z2820 87),Z7190,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R Z665 u78 78),Z3875,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u12 Z1425 12),Z5207,(R u12 Z1425 12),(R u12 Z1425 12)⟩,⟨(R u109 Z2317 109),Z5708,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z2998 u106 106),(R Z7378 u16 16),(R Z2998 u106 106),(R Z2998 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3263,(R (R Z7747 u64 64) u128 128),(R u65 Z64 65)⟩,⟨Z1003,Z4432,Z1003,Z1003⟩,⟨Z1662,(R (R Z5358 u27 27) u91 91),Z1662,Z1662⟩,⟨(R u49 Z2577 49),(R Z5859 u106 106),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u14 Z256 14),Z3546,(R u14 Z256 14),(R u14 Z256 14)⟩,⟨Z1142,(R Z4568 u106 106),Z1142,Z1142⟩,⟨(R u109 Z1918 109),(R Z5480 u22 22),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R (R Z6880 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z429,Z3758,Z429,Z429⟩,⟨(R Z1278 u27 27),Z4827,(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2177,(R (R Z5659 u27 27) u91 91),Z2177,Z2177⟩,⟨(R (R Z2864 u40 40) u64 64),Z7243,(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z761,(R Z3990 u22 22),Z761,Z761⟩,⟨(R (R Z1463 u76 76) u91 91),Z5242,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u45 (R u14 Z2338 14) 45),Z5731,(R u45 (R u14 Z2338 14) 45),(R u45 (R u14 Z2338 14) 45)⟩,⟨Z3056,Z7423,Z3056,Z3056⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3372,(R (R Z7831 u64 64) u128 128),(R u65 Z118 65)⟩,⟨Z1025,(R (R Z4475 u27 27) u91 91),Z1025,Z1025⟩,⟨Z1731,Z5378,Z1731,Z1731⟩,⟨Z2634,(R Z6172 u16 16),Z2634,Z2634⟩⟩,⟨⟨Z300,Z3613,Z300,Z300⟩,⟨(R u87 Z1187 87),Z4644,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1988,(R Z5505 u22 22),Z1988,Z1988⟩,⟨Z2764,(R (R Z6970 u64 64) u128 128),Z2764,Z2764⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z3799,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1321,Z4851,Z1321,Z1321⟩,⟨(R u107 Z2233 107),(R (R Z5675 u27 27) u91 91),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2908 49),(R (R Z7289 u64 64) u128 128),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4194 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1517,Z5259,Z1517,Z1517⟩,⟨(R (R Z2457 u16 16) u40 40),Z5753,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨Z3102,(R Z7459 u30 30),Z3102,Z3102⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3153,(R Z7603 u30 30),(R u65 Z19 65)⟩,⟨Z930,(R (R Z4266 u27 27) u91 91),Z930,Z930⟩,⟨Z1582,Z5291,Z1582,Z1582⟩,⟨(R u113 Z2512 113),Z5784,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z180,Z3451,Z180,Z180⟩,⟨(R Z1067 u22 22),(R (R Z4502 u27 27) u91 91),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u107 Z1819 107),Z5417,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2667,(R Z6739 u30 30),Z2667,Z2667⟩⟩,⟨⟨Z356,Z3668,Z356,Z356⟩,⟨(R (R Z1223 u22 22) u23 23),Z4716,(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u104 Z2082 104),(R Z5611 u106 106),(R u104 Z2082 104),(R u104 Z2082 104)⟩,⟨Z2787,(R Z7174 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z3855,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨Z1349,Z4903,Z1349,Z1349⟩,⟨(R u45 Z2299 45),(R (R (R Z5696 u27 27) u91 91) u106 106),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2973,(R Z7349 u16 16),Z2973,Z2973⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3211,Z7693,(R u1 Z36 1)⟩,⟨Z991,(R (R (R Z4323 u22 22) u27 27) u91 91),Z991,Z991⟩,⟨Z1625,Z5312,Z1625,Z1625⟩,⟨(R u49 Z2532 49),Z5830,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3496,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1128,Z4536,Z1128,Z1128⟩,⟨(R u104 Z1876 104),(R (R (R Z5453 u22 22) u27 27) u91 91),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨(R u49 Z2687 49),(R (R Z6805 u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z391,Z3713,Z391,Z391⟩,⟨Z1239,Z4791,Z1239,Z1239⟩,⟨(R u104 Z2098 104),(R Z5641 u106 106),(R u104 Z2098 104),(R u104 Z2098 104)⟩,⟨(R u87 Z2829 87),Z7200,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z3879,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,⟨(R u12 Z1429 12),(R Z5214 u22 22),(R u12 Z1429 12),(R u12 Z1429 12)⟩,⟨(R u109 Z2326 109),Z5714,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u43 Z3007 43),(R Z7388 u16 16),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3321,(R (R Z7768 u64 64) u128 128),(R u65 Z68 65)⟩,⟨Z1007,(R Z4446 u106 106),Z1007,Z1007⟩,⟨Z1672,(R (R Z5362 u27 27) u91 91),Z1672,Z1672⟩,⟨(R u49 Z2588 49),Z5863,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z276,Z3557,Z276,Z276⟩,⟨Z1146,Z4588,Z1146,Z1146⟩,⟨Z1943,(R Z5487 u22 22),Z1943,Z1943⟩,⟨Z2736,(R (R Z6900 u64 64) u128 128),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z446 65),Z3762,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1301 u91 91),(R (R Z4839 u27 27) u91 91),(R Z1301 u91 91),(R Z1301 u91 91)⟩,⟨(R u43 Z2214 43),(R (R Z5663 u27 27) u91 91),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u104 Z2869 104),Z7252,(R u104 Z2869 104),(R u104 Z2869 104)⟩⟩,⟨⟨Z774,(R (R Z4004 u27 27) u91 91),Z774,Z774⟩,⟨Z1477,(R (R Z5247 u27 27) u91 91),Z1477,Z1477⟩,⟨(R u109 Z2363 109),(R Z5738 u106 106),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3074 u64 64),(R (R Z7433 u64 64) u128 128),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3382,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1029,(R (R Z4483 u27 27) u91 91),Z1029,Z1029⟩,⟨Z1749,Z5388,Z1749,Z1749⟩,⟨Z2642,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2642,Z2642⟩⟩,⟨⟨Z315,Z3617,Z315,Z315⟩,⟨(R u87 Z1191 87),(R Z4675 u106 106),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2012,(R (R Z5589 u27 27) u91 91),Z2012,Z2012⟩,⟨Z2771,(R (R Z7015 u64 64) u128 128),Z2771,Z2771⟩⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z3813,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,⟨(R Z1330 u30 30),Z4856,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u107 Z2240 107),(R (R Z5679 u27 27) u91 91),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2942,(R Z7296 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4206 u27 27) u91 91),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1549,Z5266,Z1549,Z1549⟩,⟨(R u104 Z2476 104),Z5761,(R u104 Z2476 104),(R u104 Z2476 104)⟩,⟨(R u45 Z3108 45),(R Z7492 u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z3180 u30 30) u64 64),Z7641,(R u65 Z23 65)⟩,⟨Z934,Z4280,Z934,Z934⟩,⟨(R (R Z1598 u23 23) u27 27),Z5296,(R (R Z1598 u23 23) u27 27),(R (R Z1598 u23 23) u27 27)⟩,⟨(R u113 Z2516 113),Z5794,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3456,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u87 Z1072 87),(R (R Z4506 u27 27) u91 91),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1841,(R Z5440 u22 22),Z1841,Z1841⟩,⟨Z2671,(R (R Z6763 u64 64) u128 128),Z2671,Z2671⟩⟩,⟨⟨(R (R Z377 u16 16) u40 40),Z3675,(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨(R Z1227 u22 22),Z4728,(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u104 Z2086 104),(R Z5619 u106 106),(R u104 Z2086 104),(R u104 Z2086 104)⟩,⟨Z2795,(R (R Z7179 u16 16) u30 30),Z2795,Z2795⟩⟩,⟨⟨(R u45 (R u14 Z627 14) 45),Z3861,(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,⟨Z1354,Z5198,Z1354,Z1354⟩,⟨(R u45 Z2307 45),(R (R Z5700 u27 27) u91 91),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z2985,(R Z7358 u16 16),Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z3236 u64 64),(R Z7703 u30 30),(R u1 Z40 1)⟩,⟨Z995,(R Z4356 u22 22),Z995,Z995⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5347,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2552 113),(R Z5840 u106 106),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3505,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1132,Z4548,Z1132,Z1132⟩,⟨(R u104 Z1882 104),(R Z5459 u22 22),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨(R u49 Z2700 49),(R (R Z6828 u64 64) u128 128),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u104 Z395 104),Z3722,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨Z1243,Z4798,Z1243,Z1243⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5648,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2834,Z7217,Z2834,Z2834⟩⟩,⟨⟨(R Z746 u16 16),Z3883,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u12 Z1433 12),(R Z5219 u22 22),(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u45 Z2330 45),Z5720,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u107 Z3028 107),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨Z87,Z3328,(R (R (R Z7775 u30 30) u64 64) u128 128),Z87⟩,⟨Z1017,Z4464,Z1017,Z1017⟩,⟨(R Z1676 u128 128),Z5368,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2605 113),Z5868,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z289,Z3581,Z289,Z289⟩,⟨(R u87 Z1178 87),Z4608,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1962,(R (R Z5494 u22 22) u106 106),Z1962,Z1962⟩,⟨Z2748,(R Z6920 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u14 Z466 14),Z3767,(R u14 Z466 14),(R u14 Z466 14)⟩,⟨(R Z1306 u91 91),(R (R (R Z4843 u27 27) u91 91) u106 106),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u43 Z2221 43),(R (R Z5667 u27 27) u91 91),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R u104 Z2876 104),(R Z7257 u30 30),(R u104 Z2876 104),(R u104 Z2876 104)⟩⟩,⟨⟨Z812,Z4016,Z812,Z812⟩,⟨Z1492,(R (R Z5251 u27 27) u91 91),Z1492,Z1492⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5743,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3078 u64 64),Z7442,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3392,(R u12 Z146 12),(R u12 Z146 12)⟩,⟨Z1033,(R (R (R Z4490 u27 27) u91 91) u106 106),Z1033,Z1033⟩,⟨Z1769,Z5395,Z1769,Z1769⟩,⟨Z2648,(R (R (R Z6597 u30 30) u64 64) u128 128),Z2648,Z2648⟩⟩,⟨⟨Z328,Z3632,Z328,Z328⟩,⟨(R u87 Z1195 87),(R Z4688 u106 106),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R Z2021 u40 40),(R (R Z5593 u27 27) u91 91),(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2775,(R Z7037 u16 16),Z2775,Z2775⟩⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z3823,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1336,Z4866,Z1336,Z1336⟩,⟨(R u43 Z2244 43),(R (R Z5684 u27 27) u91 91),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2952,(R Z7309 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z883,Z4212,Z883,Z883⟩,⟨Z1556,Z5270,Z1556,Z1556⟩,⟨(R u49 Z2491 49),Z5765,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u45 Z3117 45),(R Z7513 u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3201,(R (R Z7651 u64 64) u128 128),(R u65 Z27 65)⟩,⟨(R Z960 u27 27),Z4296,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u87 Z1606 87),(R Z5301 u106 106),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2521 113),(R Z5802 u106 106),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z193 u76 76),Z3463,(R Z193 u76 76),(R Z193 u76 76)⟩,⟨(R u87 Z1083 87),(R (R Z4512 u27 27) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R Z1859 u40 40),(R (R (R Z5445 u22 22) u27 27) u91 91),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2675,Z6779,Z2675,Z2675⟩⟩,⟨⟨Z381,Z3683,Z381,Z381⟩,⟨(R u87 Z1231 87),(R (R Z4772 u27 27) u91 91),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u104 Z2090 104),Z5629,(R u104 Z2090 104),(R u104 Z2090 104)⟩,⟨(R Z2810 u23 23),(R Z7185 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u109 Z659 109),Z3866,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1358,(R Z5202 u106 106),Z1358,Z1358⟩,⟨(R u45 Z2311 45),(R (R Z5704 u27 27) u91 91),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2994,(R (R Z7367 u16 16) u30 30),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3258 u128 128),(R (R Z7732 u64 64) u128 128),(R u1 Z44 1)⟩,⟨Z999,(R Z4368 u22 22),Z999,Z999⟩,⟨Z1653,(R (R Z5354 u27 27) u91 91),Z1653,Z1653⟩,⟨(R u113 Z2556 113),Z5850,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3521,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1136,Z4558,Z1136,Z1136⟩,⟨(R u45 Z1892 45),(R (R Z5475 u22 22) u106 106),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2714 113),(R Z6851 u30 30),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u104 Z399 104),Z3737,(R u104 Z399 104),(R u104 Z399 104)⟩,⟨Z1253,(R Z4809 u22 22),Z1253,Z1253⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5655 u27 27) u91 91),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2847,(R Z7229 u30 30),Z2847,Z2847⟩⟩,⟨⟨Z751,(R (R Z3926 u27 27) u91 91),Z751,Z751⟩,⟨Z1454,Z5237,Z1454,Z1454⟩,⟨(R u45 Z2334 45),Z5724,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u107 Z3042 107),Z7401,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3352,(R (R (R Z7795 u30 30) u64 64) u128 128),(R u1 Z100 1)⟩,⟨Z1021,(R (R Z4471 u27 27) u91 91),Z1021,Z1021⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5372,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2617 113),Z6073,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z296,Z3606,Z296,Z296⟩,⟨(R u87 Z1183 87),(R Z4626 u106 106),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1979,(R Z5499 u22 22),Z1979,Z1979⟩,⟨(R Z2759 u22 22),(R Z6929 u16 16),(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R u14 (R u12 Z472 12) 14),Z3774,(R u14 (R u12 Z472 12) 14),(R u14 (R u12 Z472 12) 14)⟩,⟨Z1311,(R (R Z4847 u27 27) u91 91),Z1311,Z1311⟩,⟨(R u43 Z2225 43),(R (R Z5671 u27 27) u91 91),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2888 u128 128),Z7276,(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4040,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1513,(R (R Z5255 u27 27) u91 91),Z1513,Z1513⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5747,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3098,Z7449,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3399,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1037,(R (R Z4494 u27 27) u91 91),Z1037,Z1037⟩,⟨Z1780,Z5401,Z1780,Z1780⟩,⟨Z2659,(R (R Z6649 u64 64) u128 128),Z2659,Z2659⟩⟩,⟨⟨(R u87 Z334 87),Z3639,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1199 87),(R Z4692 u106 106),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2041,(R (R Z5597 u27 27) u91 91),Z2041,Z2041⟩,⟨Z2779,(R Z7057 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z3829,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1341,Z4894,Z1341,Z1341⟩,⟨(R u43 Z2248 43),(R (R Z5688 u27 27) u91 91),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2959,(R Z7332 u16 16),Z2959,Z2959⟩⟩,⟨⟨Z907,(R Z4232 u106 106),Z907,Z907⟩,⟨(R Z1566 u78 78),Z5275,(R Z1566 u78 78),(R Z1566 u78 78)⟩,⟨(R u49 Z2503 49),Z5772,(R u49 Z2503 49),(R u49 Z2503 49)⟩,⟨(R u109 Z3137 109),(R Z7531 u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u109 Z3147 109),(R Z7588 u30 30),(R u1 Z4 1)⟩,⟨Z924,Z4252,Z924,Z924⟩,⟨Z1572,Z5288,Z1572,Z1572⟩,⟨(R u113 Z2509 113),(R Z5777 u106 106),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z164,Z3436,Z164,Z164⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4499 u27 27) u91 91),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u43 Z1801 43),Z5413,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2664,Z6726,Z2664,Z2664⟩⟩,⟨⟨Z348,Z3656,Z348,Z348⟩,⟨Z1220,Z4704,Z1220,Z1220⟩,⟨(R u104 Z2079 104),Z5604,(R u104 Z2079 104),(R u104 Z2079 104)⟩,⟨Z2784,(R (R (R Z7144 u30 30) u64 64) u128 128),Z2784,Z2784⟩⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z3847,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1346,Z4900,Z1346,Z1346⟩,⟨(R u107 Z2273 107),(R (R (R Z5693 u27 27) u91 91) u106 106),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2966,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2966,Z2966⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3208 u128 128),(R (R Z7681 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z986 u91 91),(R Z4320 u22 22),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1614,Z5307,Z1614,Z1614⟩,⟨(R u49 Z2528 49),Z5814,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3489,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1125,(R Z4530 u106 106),Z1125,Z1125⟩,⟨Z1873,(R (R (R Z5450 u22 22) u27 27) u91 91),Z1873,Z1873⟩,⟨Z2680,Z6794,Z2680,Z2680⟩⟩,⟨⟨(R u104 Z388 104),Z3708,(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R u87 Z1236 87),Z4777,(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u104 Z2095 104),(R Z5638 u106 106),(R u104 Z2095 104),(R u104 Z2095 104)⟩,⟨(R u87 Z2822 87),Z7191,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z3876,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,⟨Z1426,(R Z5209 u22 22),Z1426,Z1426⟩,⟨(R u109 Z2323 109),Z5709,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z2999,(R Z7379 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3317,(R (R Z7753 u64 64) u128 128),(R u65 Z65 65)⟩,⟨Z1004,Z4436,Z1004,Z1004⟩,⟨Z1663,(R (R Z5359 u27 27) u91 91),Z1663,Z1663⟩,⟨(R u49 Z2578 49),(R Z5860 u106 106),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u14 Z258 14),Z3547,(R u14 Z258 14),(R u14 Z258 14)⟩,⟨Z1143,Z4576,Z1143,Z1143⟩,⟨(R u109 Z1924 109),(R Z5481 u22 22),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R (R Z6882 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3759,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1286,Z4833,Z1286,Z1286⟩,⟨Z2178,(R (R Z5660 u27 27) u91 91),Z2178,Z2178⟩,⟨(R (R Z2865 u40 40) u64 64),Z7246,(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z767,(R Z3992 u22 22),Z767,Z767⟩,⟨(R (R Z1464 u76 76) u91 91),Z5243,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 (R u14 Z2339 14) 45),(R Z5732 u106 106),(R u45 (R u14 Z2339 14) 45),(R u45 (R u14 Z2339 14) 45)⟩,⟨Z3061,Z7424,Z3061,Z3061⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3373,(R (R Z7847 u64 64) u128 128),(R u65 Z125 65)⟩,⟨Z1026,(R (R Z4476 u27 27) u91 91),Z1026,Z1026⟩,⟨Z1742,Z5382,Z1742,Z1742⟩,⟨Z2636,(R Z6246 u16 16),Z2636,Z2636⟩⟩,⟨⟨Z304,Z3614,Z304,Z304⟩,⟨(R u87 Z1188 87),Z4648,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1989,(R Z5507 u22 22),Z1989,Z1989⟩,⟨Z2768,(R (R Z6981 u64 64) u128 128),Z2768,Z2768⟩⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),Z3800,(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,⟨Z1322,Z4852,Z1322,Z1322⟩,⟨(R u107 Z2234 107),(R (R Z5676 u27 27) u91 91),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u113 Z2928 113),(R (R Z7291 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4196 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1518,(R Z5262 u106 106),Z1518,Z1518⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z5755 u106 106),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3103 u128 128),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3158,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z931,(R (R Z4267 u27 27) u91 91),Z931,Z931⟩,⟨Z1588,(R Z5292 u106 106),Z1588,Z1588⟩,⟨(R u113 Z2513 113),Z5786,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z183,Z3452,Z183,Z183⟩,⟨(R Z1068 u23 23),(R (R Z4503 u27 27) u91 91),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u107 Z1828 107),(R (R (R Z5431 u22 22) u27 27) u91 91),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2668,(R Z6748 u16 16),Z2668,Z2668⟩⟩,⟨⟨Z359,Z3670,Z359,Z359⟩,⟨(R (R Z1224 u22 22) u23 23),Z4717,(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u104 Z2083 104),Z5613,(R u104 Z2083 104),(R u104 Z2083 104)⟩,⟨Z2789,(R Z7175 u16 16),Z2789,Z2789⟩⟩,⟨⟨Z618,Z3858,Z618,Z618⟩,⟨Z1350,Z5195,Z1350,Z1350⟩,⟨(R u45 Z2300 45),(R (R (R Z5697 u27 27) u91 91) u106 106),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z2976,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2976,Z2976⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z3232 u64 64),Z7695,(R u1 Z37 1)⟩,⟨Z992,(R (R (R Z4324 u22 22) u27 27) u91 91),Z992,Z992⟩,⟨Z1630,(R (R (R Z5315 u22 22) u27 27) u91 91),Z1630,Z1630⟩,⟨(R u113 Z2549 113),Z5835,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3498,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1129,Z4540,Z1129,Z1129⟩,⟨Z1879,(R Z5455 u22 22),Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6819,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u104 Z392 104),Z3715,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1240,(R Z4793 u106 106),Z1240,Z1240⟩,⟨(R u104 Z2099 104),(R Z5642 u106 106),(R u104 Z2099 104),(R u104 Z2099 104)⟩,⟨(R u87 Z2831 87),(R (R Z7201 u64 64) u128 128),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R u14 Z696 14) u30 30),Z3880,(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,⟨(R u12 Z1430 12),(R (R Z5216 u22 22) u106 106),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 Z2327 109),Z5715,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u43 Z3011 43),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3322,(R Z7769 u30 30),(R u65 Z69 65)⟩,⟨Z1008,(R Z4447 u106 106),Z1008,Z1008⟩,⟨(R Z1673 u128 128),Z5364,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u113 Z2602 113),Z5864,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z277,Z3560,Z277,Z277⟩,⟨Z1147,Z4592,Z1147,Z1147⟩,⟨Z1949,(R (R Z5488 u22 22) u106 106),Z1949,Z1949⟩,⟨Z2737,(R Z6901 u16 16),Z2737,Z2737⟩⟩,⟨⟨Z455,Z3763,Z455,Z455⟩,⟨(R Z1302 u91 91),(R (R Z4840 u27 27) u91 91),(R Z1302 u91 91),(R Z1302 u91 91)⟩,⟨(R u43 Z2216 43),(R (R Z5664 u27 27) u91 91),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2870,Z7253,Z2870,Z2870⟩⟩,⟨⟨Z775,Z4006,Z775,Z775⟩,⟨(R Z1489 u30 30),(R (R Z5248 u27 27) u91 91),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R (R Z2381 u78 78) u106 106),(R Z5739 u106 106),(R (R Z2381 u78 78) u106 106),(R (R Z2381 u78 78) u106 106)⟩,⟨(R Z3075 u64 64),Z7434,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3384,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1030,(R (R Z4484 u27 27) u91 91),Z1030,Z1030⟩,⟨Z1754,(R Z5391 u106 106),Z1754,Z1754⟩,⟨Z2645,Z6465,Z2645,Z2645⟩⟩,⟨⟨Z318,Z3618,Z318,Z318⟩,⟨(R u87 Z1192 87),(R Z4676 u106 106),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2017 u40 40),(R (R Z5590 u27 27) u91 91),(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2772,(R (R Z7030 u64 64) u128 128),Z2772,Z2772⟩⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z3816,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,⟨(R Z1333 u30 30),Z4857,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u107 Z2241 107),(R (R (R Z5681 u27 27) u91 91) u106 106),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2946,(R (R Z7298 u16 16) u30 30),Z2946,Z2946⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4207 u27 27) u91 91),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1550,Z5267,Z1550,Z1550⟩,⟨(R u104 Z2479 104),(R Z5762 u106 106),(R u104 Z2479 104),(R u104 Z2479 104)⟩,⟨(R u45 Z3111 45),Z7502,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z3181 u30 30) u64 64),(R (R Z7642 u64 64) u128 128),(R u65 Z24 65)⟩,⟨(R (R Z957 u23 23) u27 27),Z4284,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R u87 Z1600 87),(R Z5298 u106 106),(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2517 113),Z5795,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z190,Z3458,Z190,Z190⟩,⟨Z1076,(R (R Z4508 u27 27) u91 91),Z1076,Z1076⟩,⟨Z1847,(R Z5442 u22 22),Z1847,Z1847⟩,⟨Z2672,(R Z6767 u16 16),Z2672,Z2672⟩⟩,⟨⟨(R (R Z378 u16 16) u40 40),Z3677,(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u87 Z1228 87),Z4732,(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨(R u104 Z2087 104),Z5622,(R u104 Z2087 104),(R u104 Z2087 104)⟩,⟨Z2801,(R Z7181 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),Z3862,(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1355,Z5199,Z1355,Z1355⟩,⟨(R u45 Z2308 45),(R (R Z5701 u27 27) u91 91),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z2987,(R (R (R Z7361 u16 16) u64 64) u128 128),Z2987,Z2987⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3237,(R (R (R Z7704 u30 30) u64 64) u128 128),(R u1 Z41 1)⟩,⟨Z996,(R Z4360 u22 22),Z996,Z996⟩,⟨(R (R Z1650 u16 16) u64 64),Z5351,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2553 113),(R Z5841 u106 106),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3506,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1133,Z4552,Z1133,Z1133⟩,⟨Z1883,(R Z5460 u22 22),Z1883,Z1883⟩,⟨(R u113 Z2708 113),Z6843,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z396,Z3724,Z396,Z396⟩,⟨Z1244,(R (R (R Z4801 u22 22) u27 27) u91 91),Z1244,Z1244⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5651,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2840,(R (R Z7226 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R Z747 u16 16),Z3884,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1435 u27 27),(R Z5221 u22 22),(R Z1435 u27 27),(R Z1435 u27 27)⟩,⟨(R u45 Z2331 45),Z5721,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u107 Z3031 107),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3337,(R (R (R Z7781 u30 30) u64 64) u128 128),(R u1 Z89 1)⟩,⟨Z1018,Z4468,Z1018,Z1018⟩,⟨(R Z1677 u128 128),Z5369,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2613 113),Z5953,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z292,Z3589,Z292,Z292⟩,⟨(R u87 Z1179 87),Z4612,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R Z1964 u40 40),(R (R Z5495 u22 22) u106 106),(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨Z2755,(R Z6921 u16 16),Z2755,Z2755⟩⟩,⟨⟨Z469,Z3769,Z469,Z469⟩,⟨Z1307,(R (R Z4844 u27 27) u91 91),Z1307,Z1307⟩,⟨(R u43 Z2222 43),(R (R Z5668 u27 27) u91 91),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u104 Z2878 104),(R Z7263 u30 30),(R u104 Z2878 104),(R u104 Z2878 104)⟩⟩,⟨⟨Z813,Z4020,Z813,Z813⟩,⟨Z1500,(R (R (R Z5252 u27 27) u91 91) u106 106),Z1500,Z1500⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5744,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3080,(R (R Z7443 u64 64) u128 128),Z3080,Z3080⟩⟩⟩,⟨⟨⟨Z148,Z3393,Z148,Z148⟩,⟨Z1034,(R (R (R Z4491 u27 27) u91 91) u106 106),Z1034,Z1034⟩,⟨Z1770,Z5396,Z1770,Z1770⟩,⟨Z2650,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2650,Z2650⟩⟩,⟨⟨(R u87 Z329 87),Z3633,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1196 87),(R Z4689 u106 106),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2022,(R (R Z5594 u27 27) u91 91),Z2022,Z2022⟩,⟨Z2776,(R (R Z7052 u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z3825,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1337,(R Z4870 u106 106),Z1337,Z1337⟩,⟨(R u43 Z2245 43),(R (R Z5685 u27 27) u91 91),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2956,(R Z7310 u16 16),Z2956,Z2956⟩⟩,⟨⟨(R Z904 u22 22),Z4220,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨Z1558,(R Z5271 u106 106),Z1558,Z1558⟩,⟨(R u49 Z2495 49),Z5766,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u45 Z3119 45),Z7520,(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3202,(R Z7652 u30 30),(R u65 Z28 65)⟩,⟨(R (R Z962 u23 23) u27 27),Z4299,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u87 Z1607 87),(R Z5302 u106 106),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2523 49),(R Z5804 u106 106),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3464,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1093,Z4514,Z1093,Z1093⟩,⟨(R Z1862 u40 40),(R (R (R Z5446 u22 22) u27 27) u91 91),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2676,Z6781,Z2676,Z2676⟩⟩,⟨⟨Z382,Z3684,Z382,Z382⟩,⟨(R u87 Z1232 87),Z4773,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u104 Z2091 104),Z5630,(R u104 Z2091 104),(R u104 Z2091 104)⟩,⟨Z2815,(R Z7186 u16 16),Z2815,Z2815⟩⟩,⟨⟨(R u109 Z660 109),Z3868,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1359,Z5204,Z1359,Z1359⟩,⟨(R u45 Z2312 45),(R (R Z5705 u27 27) u91 91),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z2995 u106 106),(R (R Z7368 u16 16) u30 30),(R Z2995 u106 106),(R Z2995 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3260 u128 128),(R Z7733 u30 30),(R u1 Z45 1)⟩,⟨Z1000,(R (R Z4422 u27 27) u91 91),Z1000,Z1000⟩,⟨Z1654,(R (R Z5355 u27 27) u91 91),Z1654,Z1654⟩,⟨(R u113 Z2557 113),(R Z5853 u106 106),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z244,Z3524,Z244,Z244⟩,⟨Z1137,Z4560,Z1137,Z1137⟩,⟨(R u45 Z1904 45),(R Z5476 u22 22),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2718 113),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z400,Z3739,Z400,Z400⟩,⟨Z1254,(R Z4810 u22 22),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5656 u27 27) u91 91),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,(R (R Z7237 u64 64) u128 128),Z2853,Z2853⟩⟩,⟨⟨Z752,Z3962,Z752,Z752⟩,⟨Z1457,Z5238,Z1457,Z1457⟩,⟨(R u45 Z2335 45),Z5728,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3047 u91 91),Z7406,(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3353,(R (R (R Z7796 u30 30) u64 64) u128 128),(R u65 Z115 65)⟩,⟨Z1022,(R (R Z4472 u27 27) u91 91),Z1022,Z1022⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5374,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2626,Z6085,Z2626,Z2626⟩⟩,⟨⟨(R Z297 u78 78),Z3608,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1184 87),(R Z4628 u106 106),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R u104 Z1981 104),(R Z5500 u22 22),(R u104 Z1981 104),(R u104 Z1981 104)⟩,⟨(R Z2760 u22 22),(R (R (R Z6931 u16 16) u64 64) u128 128),(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u12 Z475 12),Z3793,(R u12 Z475 12),(R u12 Z475 12)⟩,⟨Z1315,(R (R Z4848 u27 27) u91 91),Z1315,Z1315⟩,⟨(R u107 Z2227 107),(R (R Z5672 u27 27) u91 91),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2893,(R (R Z7277 u64 64) u128 128),Z2893,Z2893⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),Z4044,(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨Z1514,(R (R Z5256 u27 27) u91 91),Z1514,Z1514⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5748,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3099 u128 128),Z7451,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),Z3403,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨Z1038,(R (R Z4495 u27 27) u91 91),Z1038,Z1038⟩,⟨(R Z1781 u106 106),(R Z5404 u106 106),(R Z1781 u106 106),(R Z1781 u106 106)⟩,⟨Z2660,(R (R Z6685 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u87 Z336 87),Z3641,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1200 87),Z4696,(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2048,Z5599,Z2048,Z2048⟩,⟨Z2780,(R Z7058 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u12 Z573 12),Z3830,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨Z1342,Z4895,Z1342,Z1342⟩,⟨(R u43 (R u12 Z2249 12) 43),(R (R Z5689 u27 27) u91 91),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z2960,(R Z7333 u16 16),Z2960,Z2960⟩⟩,⟨⟨(R Z908 u22 22),Z4236,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1568 u78 78),(R Z5279 u106 106),(R Z1568 u78 78),(R Z1568 u78 78)⟩,⟨(R u49 Z2505 49),Z5773,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u109 Z3139 109),(R Z7532 u30 30),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u109 Z3150 109),(R (R Z7596 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z926,Z4264,Z926,Z926⟩,⟨Z1575,Z5289,Z1575,Z1575⟩,⟨(R u113 Z2510 113),(R Z5778 u106 106),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z173,Z3437,Z173,Z173⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R Z4500 u27 27) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u43 Z1802 43),Z5414,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2665,(R (R Z6730 u64 64) u128 128),Z2665,Z2665⟩⟩,⟨⟨Z353,Z3660,Z353,Z353⟩,⟨Z1221,Z4708,Z1221,Z1221⟩,⟨(R u104 Z2080 104),Z5605,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨Z2785,(R (R Z7172 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u12 Z589 12),Z3849,(R u12 Z589 12),(R u12 Z589 12)⟩,⟨Z1347,Z4901,Z1347,Z1347⟩,⟨(R u107 Z2274 107),(R (R (R Z5694 u27 27) u91 91) u106 106),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z2968,(R (R Z7344 u16 16) u30 30),Z2968,Z2968⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3209,(R (R Z7687 u64 64) u128 128),(R u65 Z34 65)⟩,⟨Z989,(R (R (R Z4321 u22 22) u27 27) u91 91),Z989,Z989⟩,⟨(R u87 Z1618 87),Z5309,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2529 49),Z5816,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3491,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1126,(R Z4532 u106 106),Z1126,Z1126⟩,⟨(R u104 Z1874 104),(R (R (R Z5451 u22 22) u27 27) u91 91),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨Z2681,Z6796,Z2681,Z2681⟩⟩,⟨⟨(R u104 Z389 104),Z3710,(R u104 Z389 104),(R u104 Z389 104)⟩,⟨(R u87 Z1237 87),(R (R Z4787 u27 27) u91 91),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨(R u104 Z2096 104),(R Z5639 u106 106),(R u104 Z2096 104),(R u104 Z2096 104)⟩,⟨(R u87 Z2823 87),Z7192,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z3877,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,⟨(R u12 Z1427 12),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u12 Z1427 12),(R u12 Z1427 12)⟩,⟨(R u109 Z2324 109),Z5710,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u43 Z3002 43),(R Z7380 u16 16),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3318,(R (R Z7762 u64 64) u128 128),(R u65 Z66 65)⟩,⟨Z1005,Z4440,Z1005,Z1005⟩,⟨Z1665,(R (R Z5360 u27 27) u91 91),Z1665,Z1665⟩,⟨(R u49 Z2579 49),(R Z5861 u106 106),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u14 Z262 14),Z3550,(R u14 Z262 14),(R u14 Z262 14)⟩,⟨Z1144,Z4582,Z1144,Z1144⟩,⟨(R u109 Z1925 109),(R Z5484 u22 22),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,(R Z6885 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z437 65),Z3760,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1287,Z4835,Z1287,Z1287⟩,⟨(R u43 Z2212 43),(R (R Z5661 u27 27) u91 91),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R (R Z2866 u40 40) u64 64),(R (R Z7247 u64 64) u128 128),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨Z772,Z4000,Z772,Z772⟩,⟨(R Z1465 u76 76),Z5244,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u109 Z2357 109),Z5736,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3067,(R Z7425 u30 30),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3375,(R (R Z7848 u64 64) u128 128),(R u65 Z126 65)⟩,⟨Z1027,(R (R Z4480 u27 27) u91 91),Z1027,Z1027⟩,⟨Z1746,(R Z5384 u106 106),Z1746,Z1746⟩,⟨Z2639,(R Z6273 u16 16),Z2639,Z2639⟩⟩,⟨⟨Z307,Z3615,Z307,Z307⟩,⟨(R u87 Z1189 87),(R Z4652 u106 106),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1994,(R (R Z5587 u27 27) u91 91),Z1994,Z1994⟩,⟨Z2769,(R (R Z7000 u64 64) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z3810,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,⟨Z1323,Z4854,Z1323,Z1323⟩,⟨(R u107 Z2238 107),(R (R Z5677 u27 27) u91 91),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2934 113),(R (R Z7292 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4202,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1546,Z5264,Z1546,Z1546⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z5758,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R Z3104 u128 128),(R (R Z7482 u64 64) u128 128),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3163,Z7633,(R u65 Z21 65)⟩,⟨Z932,(R (R Z4268 u27 27) u91 91),Z932,Z932⟩,⟨(R (R Z1593 u23 23) u27 27),Z5294,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u113 Z2514 113),Z5788,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z186,Z3454,Z186,Z186⟩,⟨(R u87 Z1070 87),(R (R Z4504 u27 27) u91 91),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1833,(R (R Z5437 u22 22) u106 106),Z1833,Z1833⟩,⟨Z2669,Z6749,Z2669,Z2669⟩⟩,⟨⟨Z365,Z3671,Z365,Z365⟩,⟨(R (R Z1225 u22 22) u23 23),Z4720,(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u104 Z2084 104),Z5614,(R u104 Z2084 104),(R u104 Z2084 104)⟩,⟨Z2792,(R Z7176 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R u45 (R u14 Z622 14) 45),Z3859,(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,⟨Z1352,(R (R Z5196 u27 27) u91 91),Z1352,Z1352⟩,⟨(R u45 Z2301 45),(R (R Z5698 u27 27) u91 91),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z2979,(R (R Z7353 u16 16) u30 30),Z2979,Z2979⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z3234 u64 64),(R (R Z7696 u64 64) u128 128),(R u1 Z38 1)⟩,⟨Z993,(R Z4340 u22 22),Z993,Z993⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R Z5340 u27 27) u91 91),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2550 113),Z5837,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3500,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1130,Z4541,Z1130,Z1130⟩,⟨(R u104 Z1880 104),(R Z5456 u22 22),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨(R u49 Z2692 49),(R Z6820 u30 30),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z393,Z3716,Z393,Z393⟩,⟨Z1241,Z4794,Z1241,Z1241⟩,⟨(R u104 Z2100 104),Z5643,(R u104 Z2100 104),(R u104 Z2100 104)⟩,⟨(R u87 Z2832 87),Z7204,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z3881,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,⟨Z1431,(R Z5217 u22 22),Z1431,Z1431⟩,⟨(R u109 Z2328 109),Z5716,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u43 Z3016 43),(R Z7392 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3325,(R Z7771 u30 30),(R u65 Z70 65)⟩,⟨Z1009,(R Z4448 u106 106),Z1009,Z1009⟩,⟨(R Z1674 u128 128),Z5365,(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2603 113),Z5866,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z283,Z3561,Z283,Z283⟩,⟨(R u87 Z1175 87),(R Z4600 u106 106),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1950,(R Z5491 u22 22),Z1950,Z1950⟩,⟨Z2742,Z6910,Z2742,Z2742⟩⟩,⟨⟨Z459,Z3764,Z459,Z459⟩,⟨(R Z1304 u91 91),(R (R Z4841 u27 27) u91 91),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u43 Z2217 43),(R (R Z5665 u27 27) u91 91),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u104 Z2872 104),Z7255,(R u104 Z2872 104),(R u104 Z2872 104)⟩⟩,⟨⟨Z776,Z4010,Z776,Z776⟩,⟨(R Z1490 u30 30),(R (R Z5249 u27 27) u91 91),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5740 u106 106),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3076,(R Z7435 u30 30),Z3076,Z3076⟩⟩⟩,⟨⟨⟨Z139,Z3385,Z139,Z139⟩,⟨Z1031,(R (R Z4488 u27 27) u91 91),Z1031,Z1031⟩,⟨Z1755,Z5393,Z1755,Z1755⟩,⟨Z2646,(R (R Z6490 u64 64) u128 128),Z2646,Z2646⟩⟩,⟨⟨(R Z321 u23 23),Z3619,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),(R Z4680 u106 106),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2018 u40 40),(R (R Z5591 u27 27) u91 91),(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2773,(R (R Z7033 u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨Z512,Z3817,Z512,Z512⟩,⟨Z1334,Z4858,Z1334,Z1334⟩,⟨Z2242,(R (R Z5682 u27 27) u91 91),Z2242,Z2242⟩,⟨Z2947,(R Z7305 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4208 u27 27) u91 91),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1552,Z5268,Z1552,Z1552⟩,⟨(R Z2484 u128 128),Z5763,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R u45 Z3113 45),Z7507,(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3182 u30 30) u64 64),(R Z7643 u30 30),(R u65 Z25 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R Z4292 u106 106),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1601,(R Z5299 u106 106),Z1601,Z1601⟩,⟨(R u113 Z2518 113),(R Z5796 u106 106),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R Z191 u76 76),Z3460,(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1077,(R (R Z4509 u27 27) u91 91),Z1077,Z1077⟩,⟨Z1853,(R (R (R Z5443 u22 22) u27 27) u91 91),Z1853,Z1853⟩,⟨Z2673,(R Z6774 u16 16),Z2673,Z2673⟩⟩,⟨⟨(R (R Z379 u16 16) u40 40),Z3680,(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u87 Z1229 87),(R Z4769 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u104 Z2088 104),Z5624,(R u104 Z2088 104),(R u104 Z2088 104)⟩,⟨Z2804,(R Z7183 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R u45 Z634 45),Z3863,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1356,Z5200,Z1356,Z1356⟩,⟨(R u45 Z2309 45),(R (R Z5702 u27 27) u91 91),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2990,(R (R Z7362 u16 16) u30 30),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3248,(R (R Z7717 u64 64) u128 128),(R u1 Z42 1)⟩,⟨Z997,(R Z4364 u22 22),Z997,Z997⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5352 u27 27) u91 91),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2554 113),(R Z5842 u106 106),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1134,Z4554,Z1134,Z1134⟩,⟨Z1887,(R Z5461 u22 22),Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R (R Z6847 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u104 Z397 104),Z3733,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1245,(R Z4802 u22 22),Z1245,Z1245⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R Z5653 u27 27) u91 91),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2841,Z7227,Z2841,Z2841⟩⟩,⟨⟨(R Z748 u16 16),Z3885,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1450,(R (R Z5235 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u45 Z2332 45),Z5722,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u107 Z3033 107),Z7399,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3339,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u1 Z91 1)⟩,⟨Z1019,(R (R Z4469 u27 27) u91 91),Z1019,Z1019⟩,⟨Z1678,Z5370,Z1678,Z1678⟩,⟨(R u113 Z2614 113),(R (R Z6026 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3591,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1180 87),Z4616,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R Z1965 u40 40),(R (R Z5496 u22 22) u106 106),(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R Z2756 u22 22),(R (R Z6923 u16 16) u30 30),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u14 (R u12 Z470 12) 14),Z3771,(R u14 (R u12 Z470 12) 14),(R u14 (R u12 Z470 12) 14)⟩,⟨Z1309,(R (R Z4845 u27 27) u91 91),Z1309,Z1309⟩,⟨(R u43 Z2223 43),(R (R Z5669 u27 27) u91 91),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2879,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨Z823,(R Z4028 u106 106),Z823,Z823⟩,⟨Z1501,(R (R Z5253 u27 27) u91 91),Z1501,Z1501⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5745,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3087,(R Z7444 u30 30),Z3087,Z3087⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z3394,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1035,(R (R (R Z4492 u27 27) u91 91) u106 106),Z1035,Z1035⟩,⟨(R Z1778 u106 106),(R Z5397 u106 106),(R Z1778 u106 106),(R Z1778 u106 106)⟩,⟨Z2651,(R (R (R Z6599 u30 30) u64 64) u128 128),Z2651,Z2651⟩⟩,⟨⟨Z331,Z3635,Z331,Z331⟩,⟨(R u87 Z1197 87),(R Z4690 u106 106),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u104 Z2032 104),(R (R Z5595 u27 27) u91 91),(R u104 Z2032 104),(R u104 Z2032 104)⟩,⟨Z2777,(R Z7053 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u107 Z551 107),Z3826,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1338,Z4874,Z1338,Z1338⟩,⟨(R u43 (R u12 Z2246 12) 43),(R (R Z5686 u27 27) u91 91),(R u43 (R u12 Z2246 12) 43),(R u43 (R u12 Z2246 12) 43)⟩,⟨Z2957,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R Z905 u22 22),Z4224,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨Z1560,Z5273,Z1560,Z1560⟩,⟨(R u49 Z2496 49),(R Z5768 u106 106),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u45 Z3121 45),Z7526,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z3205 u128 128),(R Z7655 u30 30),(R u65 Z29 65)⟩,⟨(R u87 Z968 87),Z4300,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1608,Z5304,Z1608,Z1608⟩,⟨(R u49 Z2525 49),(R Z5805 u106 106),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3465,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1122,Z4520,Z1122,Z1122⟩,⟨(R Z1863 u40 40),(R (R (R Z5447 u22 22) u27 27) u91 91),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨Z2677,(R Z6784 u30 30),Z2677,Z2677⟩⟩,⟨⟨(R u104 Z383 104),Z3686,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u87 Z1233 87),Z4774,(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u104 Z2092 104),(R Z5632 u106 106),(R u104 Z2092 104),(R u104 Z2092 104)⟩,⟨(R u87 Z2817 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u109 Z663 109),Z3873,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1413,Z5205,Z1413,Z1413⟩,⟨(R u109 Z2315 109),(R (R Z5706 u27 27) u91 91),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2996 u106 106),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R Z2996 u106 106),(R Z2996 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3261 u128 128),(R Z7739 u30 30),(R u65 Z62 65)⟩,⟨Z1001,(R (R Z4423 u27 27) u91 91),Z1001,Z1001⟩,⟨Z1656,(R (R Z5356 u27 27) u91 91),Z1656,Z1656⟩,⟨(R u113 Z2558 113),(R Z5854 u106 106),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z247,Z3525,Z247,Z247⟩,⟨Z1138,Z4562,Z1138,Z1138⟩,⟨(R u45 Z1905 45),(R Z5477 u22 22),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2719 113),(R (R Z6868 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z406,Z3741,Z406,Z406⟩,⟨(R Z1275 u27 27),(R Z4812 u22 22),(R Z1275 u27 27),(R Z1275 u27 27)⟩,⟨Z2175,(R (R (R Z5657 u27 27) u91 91) u106 106),Z2175,Z2175⟩,⟨(R (R Z2861 u40 40) u64 64),Z7238,(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z755,Z3984,Z755,Z755⟩,⟨(R (R Z1460 u76 76) u91 91),Z5239,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u45 (R u14 Z2336 14) 45),Z5729,(R u45 (R u14 Z2336 14) 45),(R u45 (R u14 Z2336 14) 45)⟩,⟨Z3052,(R (R Z7410 u64 64) u128 128),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3357,(R (R Z7826 u64 64) u128 128),(R u65 Z116 65)⟩,⟨Z1023,(R (R Z4473 u27 27) u91 91),Z1023,Z1023⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5376 u106 106),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2628,(R (R Z6097 u64 64) u128 128),Z2628,Z2628⟩⟩,⟨⟨(R Z298 u78 78),Z3609,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1185 87),Z4636,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u104 Z1982 104),(R Z5502 u22 22),(R u104 Z1982 104),(R u104 Z1982 104)⟩,⟨Z2762,(R (R Z6945 u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨(R u14 Z477 14),Z3794,(R u14 Z477 14),(R u14 Z477 14)⟩,⟨Z1316,Z4849,Z1316,Z1316⟩,⟨(R u107 Z2229 107),(R (R Z5673 u27 27) u91 91),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u49 Z2898 49),Z7285,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z827 u78 78),Z4048,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1515,(R (R Z5257 u27 27) u91 91),Z1515,Z1515⟩,⟨Z2435,Z5750,Z2435,Z2435⟩,⟨(R Z3100 u128 128),(R (R Z7452 u64 64) u128 128),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),Z3432,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1040,(R (R Z4496 u27 27) u91 91),Z1040,Z1040⟩,⟨(R Z1782 u106 106),Z5408,(R Z1782 u106 106),(R Z1782 u106 106)⟩,⟨Z2661,(R Z6715 u16 16),Z2661,Z2661⟩⟩,⟨⟨(R u87 Z340 87),Z3652,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1201,Z4700,Z1201,Z1201⟩,⟨(R u104 Z2076 104),Z5600,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨Z2781,(R Z7065 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u12 Z579 12),Z3831,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1343,Z4896,Z1343,Z1343⟩,⟨(R u43 Z2250 43),(R (R Z5690 u27 27) u91 91),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2962,(R (R Z7334 u16 16) u30 30),Z2962,Z2962⟩⟩,⟨⟨Z920,Z4240,Z920,Z920⟩,⟨(R Z1569 u78 78),Z5281,(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u113 Z2506 113),(R Z5774 u106 106),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u109 Z3141 109),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3151 109),(R Z7600 u30 30),(R u1 Z18 1)⟩,⟨Z927,(R (R Z4265 u27 27) u91 91),Z927,Z927⟩,⟨Z1576,Z5290,Z1576,Z1576⟩,⟨(R u113 Z2511 113),Z5779,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z179,Z3439,Z179,Z179⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z4501 u27 27) u91 91),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u107 Z1815 107),Z5415,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2666,(R Z6732 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z354,Z3665,Z354,Z354⟩,⟨(R (R Z1222 u22 22) u23 23),Z4712,(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u104 Z2081 104),Z5607,(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨Z2786,(R Z7173 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z3854,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1348,Z4902,Z1348,Z1348⟩,⟨(R u107 Z2276 107),(R (R (R Z5695 u27 27) u91 91) u106 106),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z2970,(R Z7348 u16 16),Z2970,Z2970⟩⟩⟩,⟨⟨⟨Z35,(R Z3210 u128 128),(R Z7688 u30 30),Z35⟩,⟨Z990,(R (R (R Z4322 u22 22) u27 27) u91 91),Z990,Z990⟩,⟨(R Z1621 u91 91),Z5310,(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2530 49),(R Z5826 u106 106),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3495,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1127,Z4534,Z1127,Z1127⟩,⟨(R u104 Z1875 104),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨(R u49 Z2682 49),Z6801,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z390,Z3712,Z390,Z390⟩,⟨Z1238,Z4789,Z1238,Z1238⟩,⟨(R u104 Z2097 104),(R Z5640 u106 106),(R u104 Z2097 104),(R u104 Z2097 104)⟩,⟨(R u87 Z2828 87),(R Z7193 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z3878,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,⟨Z1428,(R Z5211 u22 22),Z1428,Z1428⟩,⟨(R u109 Z2325 109),(R Z5711 u106 106),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u43 Z3005 43),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3319,(R (R Z7767 u64 64) u128 128),(R u65 Z67 65)⟩,⟨Z1006,(R Z4445 u106 106),Z1006,Z1006⟩,⟨Z1668,(R (R Z5361 u27 27) u91 91),Z1668,Z1668⟩,⟨(R u49 Z2586 49),(R Z5862 u106 106),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3553,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1145,Z4584,Z1145,Z1145⟩,⟨Z1939,(R Z5485 u22 22),Z1939,Z1939⟩,⟨Z2734,(R Z6892 u30 30),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z440 65),Z3761,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1290,(R (R Z4838 u27 27) u91 91),Z1290,Z1290⟩,⟨(R u43 Z2213 43),(R (R Z5662 u27 27) u91 91),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2867,(R Z7248 u30 30),Z2867,Z2867⟩⟩,⟨⟨Z773,(R (R Z4002 u27 27) u91 91),Z773,Z773⟩,⟨Z1466,Z5245,Z1466,Z1466⟩,⟨(R u109 Z2358 109),Z5737,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3073 u64 64),Z7429,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3378,(R (R Z7851 u64 64) u128 128),(R u65 Z127 65)⟩,⟨Z1028,(R (R Z4481 u27 27) u91 91),Z1028,Z1028⟩,⟨Z1748,Z5387,Z1748,Z1748⟩,⟨Z2640,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2640,Z2640⟩⟩,⟨⟨Z309,Z3616,Z309,Z309⟩,⟨(R u87 Z1190 87),(R Z4673 u106 106),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1996,(R (R Z5588 u27 27) u91 91),Z1996,Z1996⟩,⟨Z2770,(R (R (R Z7008 u30 30) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z3811,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1327,Z4855,Z1327,Z1327⟩,⟨(R u107 Z2239 107),(R (R Z5678 u27 27) u91 91),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2937 113),(R Z7295 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4205 u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1547,Z5265,Z1547,Z1547⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),Z5759,(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨Z3105,(R (R Z7488 u64 64) u128 128),Z3105,Z3105⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z3179 u64 64),(R Z7634 u30 30),(R u65 Z22 65)⟩,⟨Z933,Z4276,Z933,Z933⟩,⟨(R (R Z1594 u23 23) u27 27),Z5295,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u113 Z2515 113),Z5792,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z188 u76 76),Z3455,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u87 Z1071 87),(R (R Z4505 u27 27) u91 91),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1837,(R Z5439 u22 22),Z1837,Z1837⟩,⟨Z2670,Z6761,Z2670,Z2670⟩⟩,⟨⟨(R (R Z375 u16 16) u40 40),Z3672,(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨(R Z1226 u23 23),Z4724,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u104 Z2085 104),Z5615,(R u104 Z2085 104),(R u104 Z2085 104)⟩,⟨Z2793,(R Z7178 u16 16),Z2793,Z2793⟩⟩,⟨⟨(R u45 (R u14 Z625 14) 45),Z3860,(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,⟨Z1353,Z5197,Z1353,Z1353⟩,⟨(R u45 Z2306 45),(R (R Z5699 u27 27) u91 91),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z2983,(R Z7357 u16 16),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3235 u64 64),(R Z7700 u30 30),(R u1 Z39 1)⟩,⟨Z994,(R (R Z4348 u22 22) u106 106),Z994,Z994⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5346 u106 106),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2551 113),(R Z5839 u106 106),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3501,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1131,Z4546,Z1131,Z1131⟩,⟨(R u104 Z1881 104),(R (R Z5458 u22 22) u106 106),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R u49 Z2694 49),Z6824,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u104 Z394 104),Z3719,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1242,Z4795,Z1242,Z1242⟩,⟨(R u104 Z2101 104),Z5644,(R u104 Z2101 104),(R u104 Z2101 104)⟩,⟨(R u87 Z2833 87),(R (R Z7214 u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z724,Z3882,Z724,Z724⟩,⟨(R u12 Z1432 12),(R Z5218 u22 22),(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨Z2329,(R Z5719 u106 106),Z2329,Z2329⟩,⟨(R Z3021 u27 27),(R (R (R Z7394 u16 16) u64 64) u128 128),(R Z3021 u27 27),(R Z3021 u27 27)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,(R Z7774 u30 30),(R u65 Z71 65)⟩,⟨Z1016,Z4460,Z1016,Z1016⟩,⟨(R Z1675 u128 128),(R Z5367 u106 106),(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2604 113),Z5867,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z285,Z3570,Z285,Z285⟩,⟨(R u87 Z1177 87),Z4604,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1953,(R Z5493 u22 22),Z1953,Z1953⟩,⟨Z2746,(R (R Z6916 u64 64) u128 128),Z2746,Z2746⟩⟩,⟨⟨(R u14 (R u12 Z460 12) 14),Z3765,(R u14 (R u12 Z460 12) 14),(R u14 (R u12 Z460 12) 14)⟩,⟨Z1305,(R (R Z4842 u27 27) u91 91),Z1305,Z1305⟩,⟨(R u43 Z2218 43),(R (R (R Z5666 u27 27) u91 91) u106 106),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2873,(R (R Z7256 u64 64) u128 128),Z2873,Z2873⟩⟩,⟨⟨Z811,Z4012,Z811,Z811⟩,⟨(R Z1491 u30 30),(R (R Z5250 u27 27) u91 91),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5741 u106 106),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3077 u64 64),Z7440,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩⟩,⟨⟨⟨Z141,Z3388,Z141,Z141⟩,⟨Z1032,(R (R (R Z4489 u27 27) u91 91) u106 106),Z1032,Z1032⟩,⟨Z1756,Z5394,Z1756,Z1756⟩,⟨Z2647,(R (R Z6566 u64 64) u128 128),Z2647,Z2647⟩⟩,⟨⟨(R Z323 u23 23),Z3620,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),(R Z4684 u106 106),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2020 u40 40),(R (R (R Z5592 u27 27) u91 91) u106 106),(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2774,(R (R Z7035 u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z3818,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨Z1335,Z4864,Z1335,Z1335⟩,⟨(R u43 Z2243 43),(R (R Z5683 u27 27) u91 91),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2949,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4209,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1554,Z5269,Z1554,Z1554⟩,⟨(R u49 Z2490 49),Z5764,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u45 Z3115 45),(R (R Z7511 u64 64) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z3184 u30 30) u64 64),Z7647,(R u65 Z26 65)⟩,⟨(R Z959 u23 23),Z4294,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1602,(R Z5300 u106 106),Z1602,Z1602⟩,⟨(R u113 Z2520 113),Z5799,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z192 u76 76),Z3462,(R Z192 u76 76),(R Z192 u76 76)⟩,⟨(R u87 Z1082 87),(R (R Z4511 u27 27) u91 91),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R Z1858 u40 40),(R (R (R Z5444 u22 22) u27 27) u91 91),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2674,(R (R (R Z6778 u16 16) u64 64) u128 128),Z2674,Z2674⟩⟩,⟨⟨Z380,Z3682,Z380,Z380⟩,⟨(R u87 Z1230 87),Z4771,(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨(R u104 Z2089 104),(R Z5626 u106 106),(R u104 Z2089 104),(R u104 Z2089 104)⟩,⟨(R Z2809 u23 23),(R Z7184 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u109 Z657 109),Z3864,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1357,Z5201,Z1357,Z1357⟩,⟨(R u45 Z2310 45),(R (R Z5703 u27 27) u91 91),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z2993 u106 106),(R (R Z7365 u16 16) u30 30),(R Z2993 u106 106),(R Z2993 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3252,(R (R Z7726 u64 64) u128 128),(R u1 Z43 1)⟩,⟨Z998,(R Z4366 u22 22),Z998,Z998⟩,⟨Z1652,(R (R Z5353 u27 27) u91 91),Z1652,Z1652⟩,⟨(R u113 Z2555 113),Z5845,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3519,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1135,Z4556,Z1135,Z1135⟩,⟨Z1890,(R Z5463 u22 22),Z1890,Z1890⟩,⟨(R u113 Z2713 113),(R Z6848 u30 30),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u104 Z398 104),Z3735,(R u104 Z398 104),(R u104 Z398 104)⟩,⟨Z1247,(R Z4805 u22 22),Z1247,Z1247⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5654 u27 27) u91 91),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2844,Z7228,Z2844,Z2844⟩⟩,⟨⟨(R Z749 u16 16),Z3886,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1452,Z5236,Z1452,Z1452⟩,⟨(R u45 (R u14 Z2333 14) 45),Z5723,(R u45 (R u14 Z2333 14) 45),(R u45 (R u14 Z2333 14) 45)⟩,⟨(R u107 Z3037 107),Z7400,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3351,(R (R (R Z7793 u30 30) u64 64) u128 128),(R u1 Z99 1)⟩,⟨Z1020,(R (R Z4470 u27 27) u91 91),Z1020,Z1020⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5371,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2616 113),(R Z6037 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3595,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1181 87),Z4620,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨(R Z1967 u40 40),(R (R Z5498 u22 22) u106 106),(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R Z2757 u22 22),(R Z6928 u16 16),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u14 (R u12 Z471 12) 14),Z3773,(R u14 (R u12 Z471 12) 14),(R u14 (R u12 Z471 12) 14)⟩,⟨Z1310,(R (R Z4846 u27 27) u91 91),Z1310,Z1310⟩,⟨(R u43 Z2224 43),(R (R Z5670 u27 27) u91 91),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u104 Z2885 104),(R (R Z7271 u64 64) u128 128),(R u104 Z2885 104),(R u104 Z2885 104)⟩⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4036,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1510,(R (R Z5254 u27 27) u91 91),Z1510,Z1510⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5746,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3093,Z7448,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u12 Z150 12),Z3395,(R u12 Z150 12),(R u12 Z150 12)⟩,⟨Z1036,(R (R Z4493 u27 27) u91 91),Z1036,Z1036⟩,⟨(R Z1779 u106 106),Z5400,(R Z1779 u106 106),(R Z1779 u106 106)⟩,⟨Z2652,(R (R (R Z6600 u30 30) u64 64) u128 128),Z2652,Z2652⟩⟩,⟨⟨(R u87 Z332 87),Z3637,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1198 87),(R Z4691 u106 106),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2038,(R (R Z5596 u27 27) u91 91),Z2038,Z2038⟩,⟨Z2778,(R Z7056 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u107 Z556 107),Z3827,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1339,Z4882,Z1339,Z1339⟩,⟨(R u43 Z2247 43),(R (R (R Z5687 u27 27) u91 91) u106 106),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2958,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2958,Z2958⟩⟩,⟨⟨(R Z906 u22 22),(R Z4230 u106 106),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1563,Z5274,Z1563,Z1563⟩,⟨(R u49 Z2497 49),Z5771,(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u109 Z3134 109),(R (R Z7530 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z3206 u128 128),(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z30 65)⟩,⟨(R u87 Z969 87),Z4304,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u87 Z1612 87),Z5305,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u49 Z2526 49),(R Z5806 u106 106),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3467,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1123,Z4524,Z1123,Z1123⟩,⟨(R u104 Z1864 104),(R (R (R (R Z5448 u22 22) u27 27) u91 91) u106 106),(R u104 Z1864 104),(R u104 Z1864 104)⟩,⟨Z2678,Z6788,Z2678,Z2678⟩⟩,⟨⟨Z384,Z3688,Z384,Z384⟩,⟨(R u87 Z1234 87),Z4775,(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u104 Z2093 104),Z5635,(R u104 Z2093 104),(R u104 Z2093 104)⟩,⟨Z2818,Z7188,Z2818,Z2818⟩⟩,⟨⟨(R u109 Z664 109),Z3874,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1424,Z5206,Z1424,Z1424⟩,⟨(R u109 Z2316 109),(R (R Z5707 u27 27) u91 91),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z2997 u106 106),(R (R (R Z7376 u16 16) u64 64) u128 128),(R Z2997 u106 106),(R Z2997 u106 106)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3262 u128 128),(R (R (R Z7740 u30 30) u64 64) u128 128),(R u65 Z63 65)⟩,⟨Z1002,(R (R Z4424 u27 27) u91 91),Z1002,Z1002⟩,⟨Z1657,(R (R (R Z5357 u27 27) u91 91) u106 106),Z1657,Z1657⟩,⟨(R u49 Z2576 49),(R Z5856 u106 106),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u14 Z249 14),Z3545,(R u14 Z249 14),(R u14 Z249 14)⟩,⟨Z1140,(R Z4566 u106 106),Z1140,Z1140⟩,⟨Z1913,(R Z5478 u22 22),Z1913,Z1913⟩,⟨(R u113 Z2720 113),(R (R Z6877 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3756,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1276 u27 27),(R (R Z4826 u27 27) u91 91),(R Z1276 u27 27),(R Z1276 u27 27)⟩,⟨Z2176,(R (R Z5658 u27 27) u91 91),Z2176,Z2176⟩,⟨(R Z2863 u40 40),(R Z7239 u30 30),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z756,Z3988,Z756,Z756⟩,⟨(R (R Z1462 u76 76) u91 91),(R Z5241 u106 106),(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 Z2337 45),Z5730,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3054,(R Z7414 u30 30),Z3054,Z3054⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3359,(R (R Z7829 u64 64) u128 128),(R u65 Z117 65)⟩,⟨Z1024,(R (R Z4474 u27 27) u91 91),Z1024,Z1024⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5377,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2633,(R (R Z6098 u64 64) u128 128),Z2633,Z2633⟩⟩,⟨⟨(R Z299 u78 78),Z3611,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1186 87),Z4640,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u104 Z1985 104),(R Z5503 u22 22),(R u104 Z1985 104),(R u104 Z1985 104)⟩,⟨Z2763,(R (R Z6958 u64 64) u128 128),Z2763,Z2763⟩⟩,⟨⟨(R u14 Z478 14),Z3795,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1317,Z4850,Z1317,Z1317⟩,⟨(R u107 Z2230 107),(R (R (R Z5674 u27 27) u91 91) u106 106),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u49 Z2902 49),(R (R Z7286 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4192,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨Z1516,Z5258,Z1516,Z1516⟩,⟨(R (R Z2456 u40 40) u64 64),Z5751,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R Z3101 u128 128),(R Z7456 u30 30),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨Z160,Z3433,Z160,Z160⟩,⟨Z1041,(R (R Z4497 u27 27) u91 91),Z1041,Z1041⟩,⟨Z1784,Z5409,Z1784,Z1784⟩,⟨Z2662,Z6719,Z2662,Z2662⟩⟩,⟨⟨(R u87 Z343 87),Z3653,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1218,Z4701,Z1218,Z1218⟩,⟨(R u104 Z2077 104),(R Z5602 u106 106),(R u104 Z2077 104),(R u104 Z2077 104)⟩,⟨Z2782,(R (R (R Z7067 u16 16) u64 64) u128 128),Z2782,Z2782⟩⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z3842,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨Z1344,Z4897,Z1344,Z1344⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z5691 u27 27) u91 91),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z2963,(R Z7339 u16 16),Z2963,Z2963⟩⟩,⟨⟨Z922,Z4246,Z922,Z922⟩,⟨(R Z1570 u78 78),Z5282,(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u113 Z2507 113),(R Z5775 u106 106),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u109 Z3143 109),(R Z7569 u30 30),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40297 ok40297)
