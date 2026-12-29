import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28270 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220433) (lf 16240104994854) (lf 3589)) (node (lf 16105366963338) (lf 32255041600) (lf 16105366963338) (lf 16105366963338)) (node (lf 31325522569) (lf 17342305170472) (lf 31325522569) (lf 31325522569)) (node (lf 64872167) (lf 16247770109988) (lf 64872167) (lf 64872167))) (node (node (lf 26883461764) (lf 204101) (lf 16383181627452) (lf 26883461764)) (node (lf 6588486161) (lf 13766999693328) (lf 6588486161) (lf 6588486161)) (node (lf 10892382737) (lf 8742240069410860) (lf 10892382737) (lf 10892382737)) (node (lf 34020383405) (lf 15971289976900) (lf 34020383405) (lf 34020383405))) (node (node (lf 55915157) (lf 213919) (lf 55915157) (lf 55915157)) (node (lf 24608853655) (lf 11840162648088) (lf 24608853655) (lf 24608853655)) (node (lf 108231) (lf 8881879926227002) (lf 108231) (lf 108231)) (node (lf 64875251) (lf 13074970474504) (lf 64875251) (lf 64875251))) (node (node (lf 58801304) (lf 14594742986782) (lf 58801304) (lf 58801304)) (node (lf 25684700831) (lf 8737565265909790) (lf 25684700831) (lf 25684700831)) (node (lf 113357) (lf 8741145121177678) (lf 113357) (lf 113357)) (node (lf 32823869) (lf 6204150870201358) (lf 32823869) (lf 32823869)))) (node (node (node (lf 83595) (lf 198949) (lf 13079533877290) (lf 83595)) (node (lf 14645748269) (lf 16520106008652) (lf 14645748269) (lf 14645748269)) (node (lf 61710027) (lf 14595931543592) (lf 61710027) (lf 61710027)) (node (lf 33483510503) (lf 14524550246442) (lf 33483510503) (lf 33483510503))) (node (node (lf 9434640309031940) (lf 216399) (lf 8390129521055848) (lf 9434640309031940)) (node (lf 63005356) (lf 24981304336) (lf 63005356) (lf 63005356)) (node (lf 6056785156821258256) (lf 17344184225838) (lf 6056785156821258256) (lf 6056785156821258256)) (node (lf 29150767) (lf 6483700898339848) (lf 29150767) (lf 29150767))) (node (node (lf 48049799) (lf 25007256592) (lf 48049799) (lf 48049799)) (node (lf 16257413657) (lf 8737564460603416) (lf 16257413657) (lf 16257413657)) (node (lf 23368217) (lf 14596199980096) (lf 23368217) (lf 23368217)) (node (lf 34022484709) (lf 8177086256685064) (lf 34022484709) (lf 34022484709))) (node (node (lf 60119717) (lf 13425307579436) (lf 60119717) (lf 60119717)) (node (lf 11263474171670576) (lf 14177439088670) (lf 11263474171670576) (lf 11263474171670576)) (node (lf 58987) (lf 14522125405192) (lf 58987) (lf 58987)) (node (lf 64121) (lf 8390117441460238) (lf 64121) (lf 64121)))) (node (node (node (lf 51712645) (lf 204075) (lf 16241447172144) (lf 51712645)) (node (lf 6589011495) (lf 17347415701600) (lf 6589011495) (lf 6589011495)) (node (lf 31864494789) (lf 17065547160620) (lf 31864494789) (lf 31864494789)) (node (lf 29152811) (lf 15971284734000) (lf 29152811) (lf 29152811))) (node (node (lf 27690344070) (lf 211297) (lf 27690344070) (lf 27690344070)) (node (lf 48588453) (lf 14595394670608) (lf 48588453) (lf 48588453)) (node (lf 108115) (lf 14043220836406) (lf 108115) (lf 108115)) (node (lf 29679209) (lf 11425702497288) (lf 29679209) (lf 29679209))) (node (node (lf 48575113) (lf 32263430160) (lf 48575113) (lf 48575113)) (node (lf 33738815155) (lf 14176633782296) (lf 33738815155) (lf 33738815155)) (node (lf 42523) (lf 7473132521691208) (lf 42523) (lf 42523)) (node (lf 64874167) (lf 14315683858444) (lf 64874167) (lf 64874167))) (node (node (lf 5513169417) (lf 51150894) (lf 5513169417) (lf 5513169417)) (node (lf 7473132551373956) (lf 8740314044999710) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 117349) (lf 28364526604) (lf 117349) (lf 117349)) (node (lf 31777377) (lf 8315216164049956) (lf 31777377) (lf 31777377)))) (node (node (node (lf 52252295) (lf 214327) (lf 15967641958456) (lf 52252295)) (node (lf 8468057615) (lf 14589757504528) (lf 8468057615) (lf 8468057615)) (node (lf 28105873039) (lf 8458016311513132) (lf 28105873039) (lf 28105873039)) (node (lf 16805829165) (lf 16383603694648) (lf 16805829165) (lf 16805829165))) (node (node (lf 75283) (lf 203117) (lf 75283) (lf 75283)) (node (lf 8470687283) (lf 17070915889168) (lf 8470687283) (lf 8470687283)) (node (lf 7755433910044820) (lf 14043757707322) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 32409246385) (lf 6908249828777992) (lf 32409246385) (lf 32409246385))) (node (node (lf 57750676) (lf 16514591809560) (lf 57750676) (lf 57750676)) (node (lf 97855) (lf 8458838260885528) (lf 97855) (lf 97855)) (node (lf 104091) (lf 7473270497516620) (lf 104091) (lf 104091)) (node (lf 8777846451450040) (lf 15966568210444) (lf 8777846451450040) (lf 8777846451450040))) (node (node (lf 14105727497) (lf 14182433463354) (lf 14105727497) (lf 14105727497)) (node (lf 14114132551) (lf 17065547159592) (lf 14114132551) (lf 14114132551)) (node (lf 62245573) (lf 14523737596942) (lf 62245573) (lf 62245573)) (node (lf 200969) (lf 8177090014781476) (lf 200969) (lf 200969))))) (node (node (node (node (lf 9739) (lf 206101) (lf 8175853332626470) (lf 9739)) (node (lf 6588487181) (lf 33865660480) (lf 6588487181) (lf 6588487181)) (node (lf 7614145052117128) (lf 28476211240) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 8671741968485542) (lf 14523743888422) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 11279883) (lf 213321) (lf 16798721298492) (lf 11279883)) (node (lf 15179471377) (lf 16515789248528) (lf 15179471377) (lf 15179471377)) (node (lf 13040392777) (lf 24444431406) (lf 13040392777) (lf 13040392777)) (node (lf 31869737645) (lf 16248990390376) (lf 31869737645) (lf 31869737645))) (node (node (lf 77335) (lf 217471) (lf 77335) (lf 77335)) (node (lf 8668024526163094) (lf 13764315336728) (lf 8668024526163094) (lf 8668024526163094)) (node (lf 114327) (lf 14183076237376) (lf 114327) (lf 114327)) (node (lf 125557) (lf 16236078462984) (lf 125557) (lf 125557))) (node (node (lf 26147) (lf 17068644167710) (lf 26147) (lf 26147)) (node (lf 50164894) (lf 21223201822) (lf 50164894) (lf 50164894)) (node (lf 114335) (lf 8883531878035534) (lf 114335) (lf 114335)) (node (lf 34021432029) (lf 8385994272825358) (lf 34021432029) (lf 34021432029)))) (node (node (node (lf 68101) (lf 207141) (lf 16240641865770) (lf 68101)) (node (lf 14641547789) (lf 14596229081166) (lf 14641547789) (lf 14641547789)) (node (lf 14651005509) (lf 16521157978152) (lf 14651005509) (lf 14651005509)) (node (lf 32407669449) (lf 14526160865322) (lf 32407669449) (lf 32407669449))) (node (node (lf 6316368399) (lf 211285) (lf 6316368399) (lf 6316368399)) (node (lf 91699) (lf 16517668303888) (lf 91699) (lf 91699)) (node (lf 30253883081) (lf 17070915889198) (lf 30253883081) (lf 30253883081)) (node (lf 32409243343) (lf 8383657005292552) (lf 32409243343) (lf 32409243343))) (node (node (lf 9855475836790792) (lf 17596432) (lf 9855475836790792) (lf 9855475836790792)) (node (lf 65368759) (lf 6556820569615384) (lf 65368759) (lf 65368759)) (node (lf 65385173) (lf 17344989535296) (lf 65385173) (lf 65385173)) (node (lf 65399509) (lf 8600947992350728) (lf 65399509) (lf 65399509))) (node (node (lf 5299825684777029154) (lf 13770112929836) (lf 5299825684777029154) (lf 5299825684777029154)) (node (lf 104131) (lf 17063668121630) (lf 104131) (lf 104131)) (node (lf 124645) (lf 14524541333512) (lf 124645) (lf 124645)) (node (lf 62065) (lf 12114507882516) (lf 62065) (lf 62065)))) (node (node (node (lf 3936775) (lf 220463) (lf 7331429738380336) (lf 3936775)) (node (lf 8468586023) (lf 17350645315704) (lf 8468586023) (lf 8468586023)) (node (lf 15146256012484) (lf 8738529217639468) (lf 15146256012484) (lf 15146256012484)) (node (lf 65919723) (lf 16795918460976) (lf 65919723) (lf 65919723))) (node (node (lf 10876100109) (lf 220075) (lf 10876100109) (lf 10876100109)) (node (lf 64317093) (lf 17344184225808) (lf 64317093) (lf 64317093)) (node (lf 124627) (lf 17066889347126) (lf 124627) (lf 124627)) (node (lf 29679153) (lf 8174200038640648) (lf 29679153) (lf 29679153))) (node (node (lf 7612489329617032) (lf 11222520970264) (lf 7612489329617032) (lf 7612489329617032)) (node (lf 13081846043802) (lf 17062862815256) (lf 13081846043802) (lf 13081846043802)) (node (lf 114397) (lf 8880507415730248) (lf 114397) (lf 114397)) (node (lf 31779385) (lf 22295890956) (lf 31779385) (lf 31779385))) (node (node (lf 14105727527) (lf 33865660462) (lf 14105727527) (lf 14105727527)) (node (lf 101959) (lf 8742238190362654) (lf 101959) (lf 101959)) (node (lf 27576869) (lf 28366627852) (lf 27576869) (lf 27576869)) (node (lf 13519336232763456) (lf 8315628480913444) (lf 13519336232763456) (lf 13519336232763456)))) (node (node (node (lf 9804456457) (lf 205113) (lf 13494536666172) (lf 9804456457)) (node (lf 5444222897855681550) (lf 23097004048) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 8389164252632262) (lf 7895341231806508) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 6561611424266754092) (lf 29981968444) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 47000211) (lf 201071) (lf 47000211) (lf 47000211)) (node (lf 5588619561984091158) (lf 17347405463568) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 45639) (lf 16517668307002) (lf 45639) (lf 45639)) (node (lf 32408720081) (lf 8385993467518984) (lf 32408720081) (lf 32408720081))) (node (node (lf 19662099985422) (lf 17343520503832) (lf 19662099985422) (lf 19662099985422)) (node (lf 17071663) (lf 8742237385056280) (lf 17071663) (lf 17071663)) (node (lf 25475661) (lf 8880645391555660) (lf 25475661) (lf 25475661)) (node (lf 32831035) (lf 13081412923404) (lf 32831035) (lf 32831035))) (node (node (lf 87595) (lf 16518895689786) (lf 87595) (lf 87595)) (node (lf 14112033289) (lf 32241638440) (lf 14112033289) (lf 14112033289)) (node (lf 60132005) (lf 16246153730062) (lf 60132005) (lf 60132005)) (node (lf 199949) (lf 7330466323521574) (lf 199949) (lf 199949))))) (node (node (node (node (lf 75397) (lf 217369) (lf 6697148158074922) (lf 75397)) (node (lf 14641550885) (lf 14595423774792) (lf 14641550885) (lf 14641550885)) (node (lf 8177645701662856) (lf 33855406120) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 15194165801) (lf 15349988228134) (lf 15194165801) (lf 15194165801))) (node (node (lf 44906123) (lf 211277) (lf 7331843934292030) (lf 44906123)) (node (lf 15183667729) (lf 27400363024) (lf 15183667729) (lf 15183667729)) (node (lf 13040392721) (lf 27400372270) (lf 13040392721) (lf 13040392721)) (node (lf 8460567284127916) (lf 16799283079276) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 8138259) (lf 201089) (lf 8138259) (lf 8138259)) (node (lf 8739122729) (lf 16513104891928) (lf 8739122729) (lf 8739122729)) (node (lf 111193) (lf 17069305270336) (lf 111193) (lf 111193)) (node (lf 13097123769017444) (lf 7331424369671176) (lf 13097123769017444) (lf 13097123769017444))) (node (node (lf 91811) (lf 26217568296) (lf 91811) (lf 91811)) (node (lf 8740698673) (lf 12528167971870) (lf 8740698673) (lf 8740698673)) (node (lf 59093713) (lf 8742245438120020) (lf 59093713) (lf 59093713)) (node (lf 34022742236) (lf 16236883769358) (lf 34022742236) (lf 34022742236)))) (node (node (node (lf 5511685) (lf 202023) (lf 12668021796912) (lf 5511685)) (node (lf 31855040165) (lf 15421668114516) (lf 31855040165) (lf 31855040165)) (node (lf 5984586550283113540) (lf 17347405463592) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 17074703682788) (lf 16383600024618) (lf 17074703682788) (lf 17074703682788))) (node (node (lf 4865508142411944966) (lf 210263) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 10774259677545490) (lf 27669331984) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 32401365705) (lf 17074673999918) (lf 32401365705) (lf 32401365705)) (node (lf 32275027150) (lf 5851894024521736) (lf 32275027150) (lf 32275027150))) (node (node (lf 9857679021583368) (lf 27691621392) (lf 9857679021583368) (lf 9857679021583368)) (node (lf 95803) (lf 8456776676568088) (lf 95803) (lf 95803)) (node (lf 59093657) (lf 17345794844736) (lf 59093657) (lf 59093657)) (node (lf 8883537143515348) (lf 19074653196) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 31052353159) (lf 14182429793324) (lf 31052353159) (lf 31052353159)) (node (lf 11427678725) (lf 8880226900676638) (lf 11427678725) (lf 11427678725)) (node (lf 124647) (lf 14311926571016) (lf 124647) (lf 124647)) (node (lf 57921) (lf 6203878945082404) (lf 57921) (lf 57921)))) (node (node (node (lf 37556871) (lf 207153) (lf 8176266991667248) (lf 37556871)) (node (lf 14914708015) (lf 14588952195088) (lf 14914708015) (lf 14914708015)) (node (lf 16247379040964) (lf 14591636570156) (lf 16247379040964) (lf 16247379040964)) (node (lf 62772939) (lf 15971285258290) (lf 62772939) (lf 62772939))) (node (node (lf 6581131785) (lf 209251) (lf 6581131785) (lf 6581131785)) (node (lf 64320149) (lf 17069842143248) (lf 64320149) (lf 64320149)) (node (lf 15727897109) (lf 8880504999811126) (lf 15727897109) (lf 15727897109)) (node (lf 15195230769) (lf 6907837511914504) (lf 15195230769) (lf 15195230769))) (node (node (lf 79507) (lf 21917368344) (lf 79507) (lf 79507)) (node (lf 17205014647962) (lf 8458013627158552) (lf 17205014647962) (lf 17205014647962)) (node (lf 113307) (lf 8880644854684744) (lf 113307) (lf 113307)) (node (lf 33485083321) (lf 13491852301324) (lf 33485083321) (lf 33485083321))) (node (node (lf 7663276581) (lf 14044993460278) (lf 7663276581) (lf 7663276581)) (node (lf 54366919) (lf 12530044393512) (lf 54366919) (lf 54366919)) (node (lf 30722629) (lf 28371355660) (lf 30722629) (lf 30722629)) (node (lf 201607) (lf 13078728570916) (lf 201607) (lf 201607)))) (node (node (node (lf 4758337232222555140) (lf 205117) (lf 16380765699132) (lf 4758337232222555140)) (node (lf 6589012497) (lf 26862440464) (lf 6589012497) (lf 6589012497)) (node (lf 8389164117101710) (lf 8458428628376620) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 32408721069) (lf 31730751548) (lf 32408721069) (lf 32408721069))) (node (node (lf 11415071251) (lf 199029) (lf 11415071251) (lf 11415071251)) (node (lf 24878343831) (lf 10878088920088) (lf 24878343831) (lf 24878343831)) (node (lf 36375) (lf 8458018190561338) (lf 36375) (lf 36375)) (node (lf 16593399697616) (lf 7330599735944200) (lf 16593399697616) (lf 16593399697616))) (node (node (lf 41758351) (lf 21918941214) (lf 41758351) (lf 41758351)) (node (lf 16545335) (lf 21223198750) (lf 16545335) (lf 16545335)) (node (lf 59095765) (lf 8881057708419148) (lf 59095765) (lf 59095765)) (node (lf 66451131) (lf 31165806604) (lf 66451131) (lf 66451131))) (node (node (lf 5372023466279846922) (lf 26894700608) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5912387943877872648) (lf 24444431400) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 31248999) (lf 28358768660) (lf 31248999) (lf 31248999)) (node (lf 208141) (lf 6697697377021990) (lf 208141) (lf 208141))))) (node (node (node (node (lf 75399) (lf 215327) (lf 8315629286219818) (lf 75399)) (node (lf 8200149541) (lf 17069324955720) (lf 8200149541) (lf 8200149541)) (node (lf 20223499) (lf 15420031537192) (lf 20223499) (lf 20223499)) (node (lf 6489131342348980264) (lf 16795915839526) (lf 6489131342348980264) (lf 6489131342348980264))) (node (node (lf 9432437527680004) (lf 221517) (lf 8319480261300286) (lf 9432437527680004)) (node (lf 5480322201191733264) (lf 33855396880) (lf 5480322201191733264) (lf 5480322201191733264)) (node (lf 15187874321) (lf 32241647662) (lf 15187874321) (lf 15187874321)) (node (lf 122479) (lf 13074970449928) (lf 122479) (lf 122479))) (node (node (lf 41758355) (lf 23128201232) (lf 41758355) (lf 41758355)) (node (lf 16255315497) (lf 7048714587756568) (lf 16255315497) (lf 16255315497)) (node (lf 23374361) (lf 15420568410176) (lf 23374361) (lf 23374361)) (node (lf 33484564181) (lf 7331836686534664) (lf 33484564181) (lf 33484564181))) (node (node (lf 5263725831013024772) (lf 30107549736) (lf 5263725831013024772) (lf 5263725831013024772)) (node (lf 8740172337) (lf 7049677465744414) (lf 8740172337) (lf 8740172337)) (node (lf 58981) (lf 8882984538136672) (lf 58981) (lf 58981)) (node (lf 63039) (lf 7331837491841038) (lf 63039) (lf 63039)))) (node (node (node (lf 18098693) (lf 216361) (lf 13080339183664) (lf 18098693)) (node (lf 16241464267940) (lf 16522781974624) (lf 16241464267940) (lf 16241464267940)) (node (lf 5984586550283110412) (lf 12804923350060) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 17074703681736) (lf 28366108720) (lf 17074703681736) (lf 17074703681736))) (node (node (lf 21243958406) (lf 212315) (lf 21243958406) (lf 21243958406)) (node (lf 49112723) (lf 33317486608) (lf 49112723) (lf 49112723)) (node (lf 16520780028104) (lf 7190418176373814) (lf 16520780028104) (lf 16520780028104)) (node (lf 15195757161) (lf 7329637663262728) (lf 15195757161) (lf 15195757161))) (node (node (lf 24870465161) (lf 30089971216) (lf 24870465161) (lf 24870465161)) (node (lf 8202769947) (lf 8457051554477080) (lf 8202769947) (lf 8202769947)) (node (lf 8741146621743256) (lf 17074673999936) (lf 8741146621743256) (lf 8741146621743256)) (node (lf 60983) (lf 19879962636) (lf 60983) (lf 60983))) (node (node (lf 15829951136902) (lf 16518892019756) (lf 15829951136902) (lf 15829951136902)) (node (lf 28642218693) (lf 8880501778585630) (lf 28642218693) (lf 28642218693)) (node (lf 120483) (lf 16795907975176) (lf 120483) (lf 120483)) (node (lf 32830017) (lf 8174203796737060) (lf 32830017) (lf 32830017)))) (node (node (node (lf 39657095) (lf 205107) (lf 8600953361059888) (lf 39657095)) (node (lf 14910510631) (lf 17337741750288) (lf 14910510631) (lf 14910510631)) (node (lf 11757088458443790) (lf 17340426125356) (lf 11757088458443790) (lf 11757088458443790)) (node (lf 8812479994762410) (lf 28368205880) (lf 8812479994762410) (lf 8812479994762410))) (node (node (lf 9575649051678728) (lf 207209) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 32797451412) (lf 17070110579728) (lf 32797451412) (lf 32797451412)) (node (lf 6128983214411523092) (lf 8742241411588150) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 15194169905) (lf 8385581150655496) (lf 15194169905) (lf 15194169905))) (node (node (lf 49102491) (lf 14178129583128) (lf 49102491) (lf 49102491)) (node (lf 21723960603692) (lf 8739763483875352) (lf 21723960603692) (lf 21723960603692)) (node (lf 108235) (lf 8881881805275208) (lf 108235) (lf 108235)) (node (lf 33481405113) (lf 23638073356) (lf 33481405113) (lf 33481405113))) (node (node (lf 14107824677) (lf 26221248570) (lf 14107824677) (lf 14107824677)) (node (lf 54365831) (lf 14041878648872) (lf 54365831) (lf 54365831)) (node (lf 64344805) (lf 32804497420) (lf 64344805) (lf 64344805)) (node (lf 207763) (lf 16239836559396) (lf 207763) (lf 207763)))) (node (node (node (lf 13764332424324) (lf 219457) (lf 16244131530812) (lf 13764332424324)) (node (lf 8737021457) (lf 30089957392) (lf 8737021457) (lf 8737021457)) (node (lf 15187877453) (lf 8740315924047916) (lf 15187877453) (lf 15187877453)) (node (lf 34020383461) (lf 32807643196) (lf 34020383461) (lf 34020383461))) (node (node (lf 40184467) (lf 203659) (lf 40184467) (lf 40184467)) (node (lf 33201943223) (lf 7258858749180952) (lf 33201943223) (lf 33201943223)) (node (lf 114393) (lf 8458842824288314) (lf 114393) (lf 114393)) (node (lf 16593398636720) (lf 6908799584595976) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 81561) (lf 14040692201502) (lf 81561) (lf 81561)) (node (lf 8470158879) (lf 7189452882466846) (lf 8470158879) (lf 8470158879)) (node (lf 58043085) (lf 8742244364378188) (lf 58043085) (lf 58043085)) (node (lf 129661) (lf 16243326221324) (lf 129661) (lf 129661))) (node (node (lf 12804953031818) (lf 27700010048) (lf 12804953031818) (lf 12804953031818)) (node (lf 31327621829) (lf 24981304360) (lf 31327621829) (lf 31327621829)) (node (lf 62771943) (lf 15348108648484) (lf 62771943) (lf 62771943)) (node (lf 211217) (lf 13078997006374) (lf 211217) (lf 211217)))))) (node (node (node (node (node (lf 5637) (lf 198933) (lf 16377544472614) (lf 5637)) (node (lf 88621) (lf 32263430208) (lf 88621) (lf 88621)) (node (lf 31327621769) (lf 26862452776) (lf 31327621769) (lf 31327621769)) (node (lf 62770855) (lf 14522670142502) (lf 62770855) (lf 62770855))) (node (node (lf 71179) (lf 206149) (lf 16795500060732) (lf 71179)) (node (lf 15179471401) (lf 14041878648848) (lf 15179471401) (lf 15179471401)) (node (lf 15192072783) (lf 8882977558814764) (lf 15192072783) (lf 15192072783)) (node (lf 32408705709) (lf 16246167885892) (lf 32408705709) (lf 32408705709))) (node (node (lf 76421) (lf 210303) (lf 76421) (lf 76421)) (node (lf 25683644055) (lf 12527360036888) (lf 25683644055) (lf 25683644055)) (node (lf 126675) (lf 8742241948459066) (lf 126675) (lf 126675)) (node (lf 65923827) (lf 13487288907784) (lf 65923827) (lf 65923827))) (node (node (lf 18979) (lf 15419376713758) (lf 18979) (lf 18979)) (node (lf 25684438174) (lf 8878302755313694) (lf 25684438174) (lf 25684438174)) (node (lf 129757) (lf 8881882610581582) (lf 129757) (lf 129757)) (node (lf 32815677) (lf 11701385712654) (lf 32815677) (lf 32815677)))) (node (node (node (lf 99979) (lf 199973) (lf 13491852310570) (lf 99979)) (node (lf 14642600461) (lf 17069861826636) (lf 14642600461) (lf 14642600461)) (node (lf 54367883) (lf 16520084232232) (lf 54367883) (lf 54367883)) (node (lf 32407670473) (lf 28364535850) (lf 32407670473) (lf 32407670473))) (node (node (lf 9434640309819908) (lf 221519) (lf 9434640309819908) (lf 9434640309819908)) (node (lf 63005356) (lf 13768878748688) (lf 63005356) (lf 63005356)) (node (lf 28105874121) (lf 17069842143278) (lf 28105874121) (lf 28105874121)) (node (lf 29138479) (lf 9776435043336) (lf 29138479) (lf 29138479))) (node (node (lf 78361) (lf 26221245456) (lf 78361) (lf 78361)) (node (lf 16255308313) (lf 8878301950007320) (lf 16255308313) (lf 16255308313)) (node (lf 31765017) (lf 15420836846656) (lf 31765017) (lf 31765017)) (node (lf 34022484693) (lf 8317823746088968) (lf 34022484693) (lf 34022484693))) (node (node (lf 15691169481860) (lf 23128211500) (lf 15691169481860) (lf 15691169481860)) (node (lf 35395) (lf 14589757521950) (lf 35395) (lf 35395)) (node (lf 6381115388755739682) (lf 14522662278152) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 64113) (lf 11427313110036) (lf 64113) (lf 64113)))) (node (node (node (lf 43330181) (lf 207147) (lf 16378886649904) (lf 43330181)) (node (lf 8468586027) (lf 17347424090208) (lf 8468586027) (lf 8468586027)) (node (lf 31867642573) (lf 17340426116140) (lf 31867642573) (lf 31867642573)) (node (lf 32298539) (lf 16246162642992) (lf 32298539) (lf 32298539))) (node (node (lf 14177456166022) (lf 213345) (lf 14177456166022) (lf 14177456166022)) (node (lf 48588437) (lf 15420031537168) (lf 48588437) (lf 48588437)) (node (lf 43603) (lf 14592978747446) (lf 43603) (lf 43603)) (node (lf 15195755089) (lf 6696456399899656) (lf 15195755089) (lf 15195755089))) (node (node (lf 56963721) (lf 33328787472) (lf 56963721) (lf 56963721)) (node (lf 25684694683) (lf 14588952215576) (lf 25684694683) (lf 25684694683)) (node (lf 38427) (lf 7895344989902920) (lf 38427) (lf 38427)) (node (lf 64868023) (lf 15964957591564) (lf 64868023) (lf 64868023))) (node (node (lf 14103629349) (lf 30115938350) (lf 14103629349) (lf 14103629349)) (node (lf 8036082504795268) (lf 8881051534403614) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28627557) (lf 29975139340) (lf 28627557) (lf 28627557)) (node (lf 31777345) (lf 12116655366180) (lf 31777345) (lf 31777345)))) (node (node (node (lf 70153) (lf 217399) (lf 16242520913976) (lf 70153)) (node (lf 14914706983) (lf 16513910193168) (lf 14914706983) (lf 14914706983)) (node (lf 28105870991) (lf 8739491290320940) (lf 28105870991) (lf 28105870991)) (node (lf 6561611630829422668) (lf 16795920558136) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 13380115) (lf 204141) (lf 13380115) (lf 13380115)) (node (lf 7664854567) (lf 17345794844688) (lf 7664854567) (lf 7664854567)) (node (lf 8600134121530516) (lf 14181197185082) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 32409244369) (lf 7330462296989704) (lf 32409244369) (lf 32409244369))) (node (node (lf 81439) (lf 16518886776856) (lf 81439) (lf 81439)) (node (lf 8740697631) (lf 8740313239693336) (lf 8740697631) (lf 8740697631)) (node (lf 128667) (lf 7895482965728332) (lf 128667) (lf 128667)) (node (lf 17144228196536) (lf 16241447165964) (lf 17144228196536) (lf 17144228196536))) (node (node (lf 14107824649) (lf 14594750326842) (lf 14107824649) (lf 14107824649)) (node (lf 10890808841) (lf 17340426115112) (lf 10890808841) (lf 10890808841)) (node (lf 62245541) (lf 28357195790) (lf 62245541) (lf 62245541)) (node (lf 201993) (lf 11704606938150) (lf 201993) (lf 201993))))) (node (node (node (node (lf 4650039322884967428) (lf 211225) (lf 8316590822030374) (lf 4650039322884967428)) (node (lf 14642600491) (lf 33874049088) (lf 14642600491) (lf 14642600491)) (node (lf 8177095005538440) (lf 30089969704) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 119401) (lf 14524549197862) (lf 119401) (lf 119401))) (node (node (lf 40705675) (lf 214345) (lf 16386939738172) (lf 40705675)) (node (lf 8737018385) (lf 17065547159568) (lf 8737018385) (lf 8737018385)) (node (lf 15187876425) (lf 24981304366) (lf 15187876425) (lf 15187876425)) (node (lf 34019318445) (lf 16248993536104) (lf 34019318445) (lf 34019318445))) (node (node (lf 8139287) (lf 219519) (lf 8139287) (lf 8139287)) (node (lf 8668436978551958) (lf 14039194292248) (lf 8668436978551958) (lf 8668436978551958)) (node (lf 126663) (lf 14595394670656) (lf 126663) (lf 126663)) (node (lf 16807945813) (lf 16373517940744) (lf 16807945813) (lf 16807945813))) (node (node (lf 84643) (lf 17339227109406) (lf 84643) (lf 84643)) (node (lf 50162846) (lf 17063668112414) (lf 50162846) (lf 50162846)) (node (lf 115297) (lf 8459670947676244) (lf 115297) (lf 115297)) (node (lf 17419646130396) (lf 13488094214158) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 3412485) (lf 208165) (lf 16378081343530) (lf 3412485)) (node (lf 14645746189) (lf 15420862808142) (lf 14645746189) (lf 14645746189)) (node (lf 10891856397) (lf 17345794844712) (lf 10891856397) (lf 10891856397)) (node (lf 33481411273) (lf 14527771484202) (lf 33481411273) (lf 33481411273))) (node (node (lf 10611335695) (lf 212309) (lf 10611335695) (lf 10611335695)) (node (lf 10770410849977362) (lf 17067426214928) (lf 10770410849977362) (lf 10770410849977362)) (node (lf 32401366729) (lf 16522768597038) (lf 32401366729) (lf 32401366729)) (node (lf 16524813913294) (lf 10188751906824) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 9857674860046344) (lf 51150864) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 33468804761) (lf 12527362665496) (lf 33468804761) (lf 33468804761)) (node (lf 56994457) (lf 15421642156096) (lf 56994457) (lf 56994457)) (node (lf 34021427925) (lf 8601222870259720) (lf 34021427925) (lf 34021427925))) (node (node (lf 5299825134215644166) (lf 14041901471788) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 100933) (lf 17338547077150) (lf 100933) (lf 100933)) (node (lf 117443) (lf 28355622920) (lf 117443) (lf 117443)) (node (lf 62049) (lf 8174888844025876) (lf 62049) (lf 62049)))) (node (node (node (lf 10228231) (lf 198961) (lf 8386960908909616) (lf 10228231)) (node (lf 6589009423) (lf 11840162639888) (lf 6589009423) (lf 6589009423)) (node (lf 16245767640260) (lf 13766999703596) (lf 16245767640260) (lf 16245767640260)) (node (lf 62248651) (lf 14524552343602) (lf 62248651) (lf 62248651))) (node (node (lf 6581132809) (lf 221537) (lf 6581132809) (lf 6581132809)) (node (lf 64317077) (lf 14183613110288) (lf 64317077) (lf 64317077)) (node (lf 108179) (lf 17341768302646) (lf 108179) (lf 108179)) (node (lf 15195742769) (lf 6204150064894984) (lf 15195742769) (lf 15195742769))) (node (node (lf 79387) (lf 13421544225816) (lf 79387) (lf 79387)) (node (lf 17205419664554) (lf 17337741770776) (lf 17205419664554) (lf 17205419664554)) (node (lf 113363) (lf 7895482428857416) (lf 113363) (lf 113363)) (node (lf 16271069753) (lf 12117457523724) (lf 16271069753) (lf 16271069753))) (node (node (lf 7661178377) (lf 33874049070) (lf 7661178377) (lf 7661178377)) (node (lf 20746823) (lf 8882975679766558) (lf 20746823) (lf 20746823)) (node (lf 30726757) (lf 28368203788) (lf 30726757) (lf 30726757)) (node (lf 197891) (lf 8597103459721252) (lf 197891) (lf 197891)))) (node (node (node (lf 9808650761) (lf 198973) (lf 14319173532732) (lf 9808650761)) (node (lf 5444222897855679502) (lf 12079120) (lf 5444222897855679502) (lf 5444222897855679502)) (node (lf 7825252091006094) (lf 8458291189422124) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 6561611630827837484) (lf 28374507580) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 47001235) (lf 205711) (lf 47001235) (lf 47001235)) (node (lf 5588619561984085014) (lf 17074673999888) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 45591) (lf 17067426218042) (lf 45591) (lf 45591)) (node (lf 32408720049) (lf 8597099701624840) (lf 32408720049) (lf 32408720049))) (node (node (lf 19662099983374) (lf 11841668929566) (lf 19662099983374) (lf 19662099983374)) (node (lf 17071647) (lf 8882974874460184) (lf 17071647) (lf 17071647)) (node (lf 24422989) (lf 7895895282591820) (lf 24422989) (lf 24422989)) (node (lf 63035) (lf 25517651980) (lf 63035) (lf 63035))) (node (node (lf 7931189803) (lf 17068651507770) (lf 7931189803) (lf 7931189803)) (node (lf 14114132489) (lf 33317477416) (lf 14114132489) (lf 14114132489)) (node (lf 8601235784829092) (lf 16383592684558) (lf 8601235784829092) (lf 8601235784829092)) (node (lf 203021) (lf 8174891259944998) (lf 203021) (lf 203021))))) (node (node (node (node (lf 83589) (lf 220441) (lf 6908254392180778) (lf 83589)) (node (lf 8199099917) (lf 15420057501768) (lf 8199099917) (lf 8199099917)) (node (lf 104011) (lf 14045636759592) (lf 104011) (lf 104011)) (node (lf 16267907625) (lf 14526159816742) (lf 16267907625) (lf 16267907625))) (node (node (lf 53302923) (lf 212301) (lf 8176268870715454) (lf 53302923)) (node (lf 5478632320136138768) (lf 30089960464) (lf 5478632320136138768) (lf 5478632320136138768)) (node (lf 15187876369) (lf 27669332014) (lf 15187876369) (lf 15187876369)) (node (lf 8882986311850156) (lf 11700575672328) (lf 8882986311850156) (lf 8882986311850156))) (node (node (lf 14433815) (lf 21917347856) (lf 14433815) (lf 14433815)) (node (lf 8739122713) (lf 17062862802968) (lf 8739122713) (lf 8739122713)) (node (lf 25473621) (lf 17344184225856) (lf 25473621) (lf 25473621)) (node (lf 13097123365570644) (lf 8175849306094600) (lf 13097123365570644) (lf 13097123365570644))) (node (node (lf 84517) (lf 42762280) (lf 84517) (lf 84517)) (node (lf 17071677) (lf 8456777481874462) (lf 17071677) (lf 17071677)) (node (lf 15491736383696) (lf 8882982927523924) (lf 15491736383696) (lf 15491736383696)) (node (lf 17419646130396) (lf 16374323247118) (lf 17419646130396) (lf 17419646130396)))) (node (node (node (lf 9705989) (lf 204071) (lf 6908804953305136) (lf 9705989)) (node (lf 31856089765) (lf 16521171361876) (lf 31856089765) (lf 31856089765)) (node (lf 5984022775292528652) (lf 17074673999912) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 16524007557320) (lf 16795916888106) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 4866635141830415366) (lf 214359) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 49114803) (lf 28476211216) (lf 49114803) (lf 49114803)) (node (lf 32405562061) (lf 17349552955438) (lf 32405562061) (lf 32405562061)) (node (lf 32275025102) (lf 6203737748031496) (lf 32275025102) (lf 32275025102))) (node (node (lf 9857679021582344) (lf 27700010000) (lf 9857679021582344) (lf 9857679021582344)) (node (lf 8471737907) (lf 8738251655375896) (lf 8471737907) (lf 8471737907)) (node (lf 65385161) (lf 16522768597056) (lf 65385161) (lf 65385161)) (node (lf 126583) (lf 13075775757324) (lf 126583) (lf 126583))) (node (node (lf 24471487622) (lf 15416291016748) (lf 24471487622) (lf 24471487622)) (node (lf 5840188786643076100) (lf 7473126884546590) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 118467) (lf 14527762571272) (lf 118467) (lf 118467)) (node (lf 49729) (lf 11429460593700) (lf 49729) (lf 49729)))) (node (node (node (lf 39654023) (lf 208177) (lf 8177091625394224) (lf 39654023)) (node (lf 14911036943) (lf 15413589061648) (lf 14911036943) (lf 14911036943)) (node (lf 106063) (lf 15416273436716) (lf 106063) (lf 106063)) (node (lf 62772907) (lf 16246163167282) (lf 62772907) (lf 62772907))) (node (node (lf 10876099081) (lf 199017) (lf 10876099081) (lf 10876099081)) (node (lf 64309909) (lf 17344721098768) (lf 64309909) (lf 64309909)) (node (lf 15725791765) (lf 8458842287417398) (lf 15725791765) (lf 15725791765)) (node (lf 29678129) (lf 7330049980126216) (lf 29678129) (lf 29678129))) (node (node (lf 79499) (lf 26212335640) (lf 79499) (lf 79499)) (node (lf 8740173357) (lf 8739488605966360) (lf 8740173357) (lf 8740173357)) (node (lf 114379) (lf 8458844703336520) (lf 114379) (lf 114379)) (node (lf 33484559065) (lf 15965762901004) (lf 33484559065) (lf 33484559065))) (node (node (lf 6587435529) (lf 16517144830006) (lf 6587435529) (lf 6587435529)) (node (lf 60658375) (lf 12804923349032) (lf 60658375) (lf 60658375)) (node (lf 30722597) (lf 28374507532) (lf 30722597) (lf 30722597)) (node (lf 203659) (lf 13491047004196) (lf 203659) (lf 203659)))) (node (node (node (lf 4758337233298133510) (lf 208189) (lf 16793084132412) (lf 4758337233298133510)) (node (lf 15179472429) (lf 27400359952) (lf 15179472429) (lf 15179472429)) (node (lf 107089) (lf 8739903607184428) (lf 107089) (lf 107089)) (node (lf 34019333837) (lf 31733897276) (lf 34019333837) (lf 34019333837))) (node (node (lf 11415071237) (lf 202101) (lf 11415071237) (lf 11415071237)) (node (lf 33200369331) (lf 10878090492952) (lf 33200369331) (lf 33200369331)) (node (lf 60951) (lf 8880230658773050) (lf 60951) (lf 60951)) (node (lf 16593399697584) (lf 8175024672367624) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 50151055) (lf 26213908510) (lf 50151055) (lf 50151055)) (node (lf 8471207455) (lf 13765120643102) (lf 8471207455) (lf 8471207455)) (node (lf 59095757) (lf 8459669873934412) (lf 59095757) (lf 59095757)) (node (lf 65922747) (lf 31703726092) (lf 65922747) (lf 65922747))) (node (node (lf 5372024290913567754) (lf 27431573568) (lf 5372024290913567754) (lf 5372024290913567754)) (node (lf 5912387943877871624) (lf 14043220831272) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27577927) (lf 29969381396) (lf 27577927) (lf 27577927)) (node (lf 197903) (lf 7331016079339558) (lf 197903) (lf 197903))))) (node (node (node (node (lf 83591) (lf 217375) (lf 8385998030921770) (lf 83591)) (node (lf 6588484109) (lf 17344202864712) (lf 6588484109) (lf 6588484109)) (node (lf 54368971) (lf 16519547359272) (lf 54368971) (lf 54368971)) (node (lf 6489412817325690920) (lf 14523476500522) (lf 6489412817325690920) (lf 6489412817325690920))) (node (node (lf 9434636550935556) (lf 210255) (lf 8389849006002238) (lf 9434636550935556)) (node (lf 5480322201191731216) (lf 24444431376) (lf 5480322201191731216) (lf 5480322201191731216)) (node (lf 15192072721) (lf 33317486638) (lf 15192072721) (lf 15192072721)) (node (lf 29679183) (lf 14311925749768) (lf 29679183) (lf 29679183))) (node (node (lf 48049811) (lf 26217568272) (lf 48049811) (lf 48049811)) (node (lf 16255315481) (lf 7259820821862424) (lf 16255315481) (lf 16255315481)) (node (lf 25473609) (lf 16520084232256) (lf 25473609) (lf 25473609)) (node (lf 65399539) (lf 8176261622958088) (lf 65399539) (lf 65399539))) (node (node (lf 10280713976038404) (lf 32255041576) (lf 10280713976038404) (lf 10280713976038404)) (node (lf 17070649) (lf 8457052359783454) (lf 17070649) (lf 17070649)) (node (lf 51747) (lf 8883534293954656) (lf 51747) (lf 51747)) (node (lf 61039) (lf 8388193296097294) (lf 61039) (lf 61039)))) (node (node (node (lf 18106885) (lf 197931) (lf 13492657616944) (lf 18106885)) (node (lf 31721609898) (lf 16522790363232) (lf 31721609898) (lf 31721609898)) (node (lf 28105348805) (lf 23102250028) (lf 28105348805) (lf 28105348805)) (node (lf 120427) (lf 29976721456) (lf 120427) (lf 120427))) (node (node (lf 14177456166022) (lf 215387) (lf 14177456166022) (lf 14177456166022)) (node (lf 63796915) (lf 33855406096) (lf 63796915) (lf 63796915)) (node (lf 16522794081484) (lf 8457055581008950) (lf 16522794081484) (lf 16522794081484)) (node (lf 29679213) (lf 8174062599686152) (lf 29679213) (lf 29679213))) (node (node (lf 40184457) (lf 30115938320) (lf 40184457) (lf 40184457)) (node (lf 16524801579) (lf 8738526533284888) (lf 16524801579) (lf 16524801579)) (node (lf 47691) (lf 17349552955456) (lf 47691) (lf 47691)) (node (lf 65400563) (lf 11704333781004) (lf 65400563) (lf 65400563))) (node (node (lf 15829951136902) (lf 17065547159587) (lf 15829951136902) (lf 15829951136902)) (node (lf 30791799493) (lf 8739901728136222) (lf 30791799493) (lf 30791799493)) (node (lf 124611) (lf 28362950668) (lf 124611) (lf 124611)) (node (lf 32825953) (lf 6204153822991396) (lf 32825953) (lf 32825953)))) (node (node (node (lf 43851399) (lf 208179) (lf 8390122004863024) (lf 43851399)) (node (lf 8468059663) (lf 11840967949328) (lf 8468059663) (lf 8468059663)) (node (lf 11759150178276366) (lf 7261747651579948) (lf 11759150178276366) (lf 11759150178276366)) (node (lf 121453) (lf 14526164535352) (lf 121453) (lf 121453))) (node (node (lf 9575653213215756) (lf 209257) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 32795871380) (lf 17344989535248) (lf 32795871380) (lf 32795871380)) (node (lf 32940337813) (lf 8882978900992054) (lf 32940337813) (lf 32940337813)) (node (lf 29663793) (lf 6486037360566280) (lf 29663793) (lf 29663793))) (node (node (lf 49100435) (lf 14182424550424) (lf 49100435) (lf 49100435)) (node (lf 11126791401141292) (lf 8880500973279256) (lf 11126791401141292) (lf 11126791401141292)) (node (lf 128723) (lf 8742243827507272) (lf 128723) (lf 128723)) (node (lf 17144231350488) (lf 13080339177484) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 14103628297) (lf 13770116599866) (lf 14103628297) (lf 14103628297)) (node (lf 8106588688450694) (lf 14179318126632) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 61196997) (lf 14522663851022) (lf 61196997) (lf 61196997)) (node (lf 209815) (lf 16377276037156) (lf 209815) (lf 209815)))) (node (node (node (lf 26879528068) (lf 222127) (lf 16381571008572) (lf 26879528068)) (node (lf 15183667759) (lf 32241635344) (lf 15183667759) (lf 15183667759)) (node (lf 10892384785) (lf 8459665578967084) (lf 10892384785) (lf 10892384785)) (node (lf 32408718029) (lf 16385215880254) (lf 32408718029) (lf 32408718029))) (node (node (lf 76435) (lf 215971) (lf 76435) (lf 76435)) (node (lf 24878337687) (lf 8455127409114136) (lf 24878337687) (lf 24878337687)) (node (lf 111303) (lf 8881055292500026) (lf 111303) (lf 111303)) (node (lf 16593130201264) (lf 7331012052807688) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 115359) (lf 14044987168798) (lf 115359) (lf 115359)) (node (lf 16543279) (lf 7259821627168798) (lf 16543279) (lf 16543279)) (node (lf 66435797) (lf 8882981853782092) (lf 66435797) (lf 66435797)) (node (lf 32831037) (lf 16380765699084) (lf 32831037) (lf 32831037))) (node (node (lf 16105367230114) (lf 28505319488) (lf 16105367230114) (lf 16105367230114)) (node (lf 28104297097) (lf 13768878748712) (lf 28104297097) (lf 28104297097)) (node (lf 64869095) (lf 28362962980) (lf 64869095) (lf 64869095)) (node (lf 213265) (lf 13491315439654) (lf 213265) (lf 213265)))))) (node (node (node (node (node (lf 5639) (lf 202005) (lf 16789862905894) (lf 5639)) (node (lf 6588487205) (lf 33328787520) (lf 6588487205) (lf 6588487205)) (node (lf 31329718921) (lf 27400372264) (lf 31329718921) (lf 31329718921)) (node (lf 64868007) (lf 14523475451942) (lf 64868007) (lf 64868007))) (node (node (lf 3938827) (lf 209221) (lf 16248963387452) (lf 3938827)) (node (lf 8737020433) (lf 14179318126608) (lf 8737020433) (lf 8737020433)) (node (lf 13040393745) (lf 8883527314632748) (lf 13040393745) (lf 13040393745)) (node (lf 34019330765) (lf 16795923703876) (lf 34019330765) (lf 34019330765))) (node (node (lf 109205) (lf 211867) (lf 109205) (lf 109205)) (node (lf 33201942183) (lf 12802238992408) (lf 33201942183) (lf 33201942183)) (node (lf 108183) (lf 8883529193680954) (lf 108183) (lf 108183)) (node (lf 64349875) (lf 14311925774344) (lf 64349875) (lf 64349875))) (node (node (lf 20003) (lf 16514593382430) (lf 20003) (lf 20003)) (node (lf 50164918) (lf 12528165346334) (lf 50164918) (lf 50164918)) (node (lf 115423) (lf 8742244632813646) (lf 115423) (lf 115423)) (node (lf 16807942717) (lf 12113702576142) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 99987) (lf 202021) (lf 14316489177130) (lf 99987)) (node (lf 8199096845) (lf 17344739735628) (lf 8199096845) (lf 8199096845)) (node (lf 8247326714725514) (lf 17069842143272) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 33481412297) (lf 29975148586) (lf 33481412297) (lf 33481412297))) (node (node (lf 73231) (lf 201041) (lf 73231) (lf 73231)) (node (lf 123057) (lf 14593515615248) (lf 123057) (lf 123057)) (node (lf 30253883085) (lf 17070110579758) (lf 30253883085) (lf 30253883085)) (node (lf 6597218146260130862) (lf 6694807132445704) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 7656975881) (lf 16795152) (lf 7656975881) (lf 7656975881)) (node (lf 10985779033828392) (lf 20417895448) (lf 10985779033828392) (lf 10985779033828392)) (node (lf 59093717) (lf 16520352668736) (lf 59093717) (lf 59093717)) (node (lf 66450165) (lf 8388192490790920) (lf 66450165) (lf 66450165))) (node (node (lf 85543) (lf 26217578540) (lf 85543) (lf 85543)) (node (lf 101059) (lf 15414394388510) (lf 101059) (lf 101059)) (node (lf 118501) (lf 14523467587592) (lf 118501) (lf 118501)) (node (lf 64097) (lf 6204151675507732) (lf 64097) (lf 64097)))) (node (node (node (lf 51718789) (lf 208171) (lf 16791205083184) (lf 51718789)) (node (lf 6589011471) (lf 17074693664880) (lf 6589011471) (lf 6589011471)) (node (lf 31867640517) (lf 12530047020076) (lf 31867640517) (lf 31867640517)) (node (lf 28087851) (lf 16247773255728) (lf 28087851) (lf 28087851))) (node (node (lf 2285640201) (lf 215393) (lf 2285640201) (lf 2285640201)) (node (lf 64320179) (lf 16519547359248) (lf 64320179) (lf 64320179)) (node (lf 109267) (lf 15417615614006) (lf 109267) (lf 109267)) (node (lf 15195755057) (lf 6907562634005512) (lf 15195755057) (lf 15195755057))) (node (node (lf 56980121) (lf 33337176080) (lf 56980121) (lf 56980121)) (node (lf 33738815147) (lf 15413589082136) (lf 33738815147) (lf 33738815147)) (node (lf 63003) (lf 8458294947518536) (lf 63003) (lf 63003)) (node (lf 127609) (lf 16239836547084) (lf 127609) (lf 127609))) (node (node (lf 7663276583) (lf 32263430190) (lf 7663276583) (lf 7663276583)) (node (lf 8036632260609156) (lf 8459663699918878) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 30724709) (lf 28366102540) (lf 30724709) (lf 30724709)) (node (lf 31769153) (lf 7330466055086116) (lf 31769153) (lf 31769153)))) (node (node (node (lf 9804452357) (lf 219447) (lf 6909218343910456) (lf 9804452357)) (node (lf 14910508559) (lf 17063668104208) (lf 14910508559) (lf 14910508559)) (node (lf 32132931215) (lf 8880228779724844) (lf 32132931215) (lf 32132931215)) (node (lf 6561611630829422636) (lf 28369779772) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 13381139) (lf 207213) (lf 13381139) (lf 13381139)) (node (lf 8470687271) (lf 16522768597008) (lf 8470687271) (lf 8470687271)) (node (lf 8599858840176788) (lf 14593515618362) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 32409244337) (lf 8174887233413128) (lf 32409244337) (lf 32409244337))) (node (node (lf 19657937923086) (lf 17064347627544) (lf 19657937923086) (lf 19657937923086)) (node (lf 17071675) (lf 8459662894612504) (lf 17071675) (lf 17071675)) (node (lf 8811378329097370) (lf 8458432923343948) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 17143959761080) (lf 16791205077004) (lf 17143959761080) (lf 17143959761080))) (node (node (lf 5334235587691431944) (lf 15419384053818) (lf 5334235587691431944) (lf 5334235587691431944)) (node (lf 14114132549) (lf 16800808) (lf 14114132549) (lf 14114132549)) (node (lf 64342725) (lf 15349981936654) (lf 64342725) (lf 64342725)) (node (lf 206089) (lf 6486041387098150) (lf 206089) (lf 206089))))) (node (node (node (node (lf 69253) (lf 213273) (lf 8177090283216934) (lf 69253)) (node (lf 8199099941) (lf 14045667956808) (lf 8199099941) (lf 8199099941)) (node (lf 8177644761352328) (lf 32241647656) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16267921993) (lf 28363487270) (lf 16267921993) (lf 16267921993))) (node (node (lf 44899979) (lf 216393) (lf 16799258171452) (lf 44899979)) (node (lf 15183667753) (lf 17340426115088) (lf 15183667753) (lf 15183667753)) (node (lf 10891858449) (lf 15418152481838) (lf 10891858449) (lf 10891858449)) (node (lf 8882986311862476) (lf 16798746208360) (lf 8882986311862476) (lf 8882986311862476))) (node (node (lf 6565383) (lf 221567) (lf 6565383) (lf 6565383)) (node (lf 8668436843023510) (lf 14588952203288) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 126615) (lf 15420031537216) (lf 126615) (lf 126615)) (node (lf 16808995413) (lf 16785836374024) (lf 16808995413) (lf 16808995413))) (node (node (lf 85667) (lf 17343522076702) (lf 85667) (lf 85667)) (node (lf 25684438174) (lf 17338547067934) (lf 25684438174) (lf 25684438174)) (node (lf 24202299093072) (lf 8741145926484052) (lf 24202299093072) (lf 24202299093072)) (node (lf 34022746348) (lf 14312731080718) (lf 34022746348) (lf 34022746348)))) (node (node (node (lf 9703941) (lf 197927) (lf 16790399776810) (lf 9703941)) (node (lf 23801976485) (lf 17070130262094) (lf 23801976485) (lf 23801976485)) (node (lf 14651005453) (lf 16522768597032) (lf 14651005453) (lf 14651005453)) (node (lf 33483510473) (lf 15971283161130) (lf 33483510473) (lf 33483510473))) (node (node (lf 10615529999) (lf 217429) (lf 10615529999) (lf 10615529999)) (node (lf 10774259678340642) (lf 26862452752) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 32405562063) (lf 17072526508078) (lf 32405562063) (lf 32405562063)) (node (lf 32275027174) (lf 7328538151626760) (lf 32275027174) (lf 32275027174))) (node (node (lf 9857679021583380) (lf 27423184912) (lf 9857679021583380) (lf 9857679021583380)) (node (lf 65368729) (lf 7049401782529048) (lf 65368729) (lf 65368729)) (node (lf 59093705) (lf 16521157978176) (lf 59093705) (lf 59093705)) (node (lf 66448101) (lf 11701380979724) (lf 66448101) (lf 66448101))) (node (node (lf 5299825683971458054) (lf 14044990838828) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 11428729413) (lf 8458014432464926) (lf 11428729413) (lf 11428729413)) (node (lf 117411) (lf 29966235656) (lf 117411) (lf 117411)) (node (lf 62017) (lf 13076581087252) (lf 62017) (lf 62017)))) (node (node (node (lf 10231303) (lf 201009) (lf 8598067143015472) (lf 10231303)) (node (lf 14911036967) (lf 12802238984208) (lf 14911036967) (lf 14911036967)) (node (lf 16247379040970) (lf 14041878659116) (lf 16247379040970) (lf 16247379040970)) (node (lf 62248619) (lf 28366633010) (lf 62248619) (lf 62248619))) (node (node (lf 10876100105) (lf 202083) (lf 10876100105) (lf 10876100105)) (node (lf 48581269) (lf 15420568410128) (lf 48581269) (lf 48581269)) (node (lf 109141) (lf 7191380249055286) (lf 109141) (lf 109141)) (node (lf 29678185) (lf 11700580406280) (lf 29678185) (lf 29678185))) (node (node (lf 15482395) (lf 13424765463576) (lf 15482395) (lf 15482395)) (node (lf 17205419664538) (lf 7472851201331224) (lf 17205419664538) (lf 17205419664538)) (node (lf 113355) (lf 8458432386473032) (lf 113355) (lf 113355)) (node (lf 31773241) (lf 22832763916) (lf 31773241) (lf 31773241))) (node (node (lf 14107824679) (lf 26220199990) (lf 14107824679) (lf 14107824679)) (node (lf 27038279) (lf 8883525435584542) (lf 27038279) (lf 27038279)) (node (lf 28625477) (lf 55343116) (lf 28625477) (lf 28625477)) (node (lf 199555) (lf 12666411184164) (lf 199555) (lf 199555)))) (node (node (node (lf 9808654857) (lf 199997) (lf 15968447265852) (lf 9808654857)) (node (lf 90673) (lf 24979722256) (lf 90673) (lf 90673)) (node (lf 8389164252632206) (lf 8739766168229932) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 34020383467) (lf 29985120316) (lf 34020383467) (lf 34020383467))) (node (node (lf 7400970914441363) (lf 209263) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25684176563) (lf 17349552955408) (lf 25684176563) (lf 25684176563)) (node (lf 42567) (lf 17342305173562) (lf 42567) (lf 42567)) (node (lf 32408707761) (lf 12250336224264) (lf 32408707761) (lf 32408707761))) (node (node (lf 10066995192540174) (lf 13423424854046) (lf 10066995192540174) (lf 10066995192540174)) (node (lf 8471211567) (lf 8883524630278168) (lf 8471211567) (lf 8471211567)) (node (lf 32815701) (lf 8458845240207436) (lf 32815701) (lf 32815701)) (node (lf 66451187) (lf 26324531212) (lf 66451187) (lf 66451187))) (node (node (lf 5370334616419582986) (lf 17343529416762) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 5912387943877872708) (lf 33855396904) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 118375) (lf 16385203297294) (lf 118375) (lf 118375)) (node (lf 204045) (lf 12254362756134) (lf 204045) (lf 204045))))) (node (node (node (node (lf 99973) (lf 210207) (lf 7330466860392490) (lf 99973)) (node (lf 14645746219) (lf 16519560749128) (lf 14645746219) (lf 14645746219)) (node (lf 20748875) (lf 14183076237352) (lf 20748875) (lf 20748875)) (node (lf 6489413298765219912) (lf 14527770435622) (lf 6489413298765219912) (lf 6489413298765219912))) (node (node (lf 13904191757451) (lf 215373) (lf 8177093504442430) (lf 13904191757451)) (node (lf 5480322201191733288) (lf 32241638416) (lf 5480322201191733288) (lf 5480322201191733288)) (node (lf 15192072777) (lf 28476211246) (lf 15192072777) (lf 15192072777)) (node (lf 8882779749193900) (lf 12112894105608) (lf 8882779749193900) (lf 8882779749193900))) (node (node (lf 40185491) (lf 21918923792) (lf 40185491) (lf 40185491)) (node (lf 16257413687) (lf 17337741758488) (lf 16257413687) (lf 16257413687)) (node (lf 23374409) (lf 14183613110336) (lf 23374409) (lf 23374409)) (node (lf 13097123769010260) (lf 8316586795498504) (lf 13097123769010260) (lf 13097123769010260))) (node (node (lf 10276865685341188) (lf 51150888) (lf 10276865685341188) (lf 10276865685341188)) (node (lf 8740696625) (lf 8878989950086174) (lf 8740696625) (lf 8740696625)) (node (lf 52837) (lf 8883532683341908) (lf 52837) (lf 52837)) (node (lf 34021169372) (lf 8316587600804878) (lf 34021169372) (lf 34021169372)))) (node (node (node (lf 18094597) (lf 207143) (lf 7331017421516848) (lf 18094597)) (node (lf 23667758244) (lf 16521179750484) (lf 23667758244) (lf 23667758244)) (node (lf 5984585725245949964) (lf 17349552955432) (lf 5984585725245949964) (lf 5984585725245949964)) (node (lf 17073763371208) (lf 14523746509872) (lf 17073763371208) (lf 17073763371208))) (node (node (lf 27824823947) (lf 221527) (lf 27824823947) (lf 27824823947)) (node (lf 48064147) (lf 30089969680) (lf 48064147) (lf 48064147)) (node (lf 32405562057) (lf 17350626701358) (lf 32405562057) (lf 32405562057)) (node (lf 32139496654) (lf 11288263542792) (lf 32139496654) (lf 32139496654))) (node (node (lf 40185481) (lf 28496930832) (lf 40185481) (lf 40185481)) (node (lf 8471737899) (lf 12802240574488) (lf 8471737899) (lf 8471737899)) (node (lf 56988313) (lf 17072526508096) (lf 56988313) (lf 56988313)) (node (lf 62071) (lf 11702186289164) (lf 62071) (lf 62071))) (node (node (lf 30917873314) (lf 15419380383788) (lf 30917873314) (lf 30917873314)) (node (lf 5840189336398889988) (lf 8458289310373918) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 124651) (lf 15352396292104) (lf 124651) (lf 124651)) (node (lf 32830065) (lf 6696460157996068) (lf 32830065) (lf 32830065)))) (node (node (node (lf 43848327) (lf 197939) (lf 8319478382252080) (lf 43848327)) (node (lf 8468059687) (lf 16513104883728) (lf 8468059687) (lf 8468059687)) (node (lf 14919441935) (lf 16515789258796) (lf 14919441935) (lf 14919441935)) (node (lf 65918635) (lf 16383602121778) (lf 65918635) (lf 65918635))) (node (node (lf 10884489741) (lf 201065) (lf 10884489741) (lf 10884489741)) (node (lf 24742807700) (lf 15420836846608) (lf 24742807700) (lf 24742807700)) (node (lf 6128983214411523140) (lf 8459666921144374) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 29676113) (lf 8174474916549640) (lf 29676113) (lf 29676113))) (node (node (lf 95899) (lf 14040690628632) (lf 95899) (lf 95899)) (node (lf 16794286651) (lf 8880226095370264) (lf 16794286651) (lf 16794286651)) (node (lf 128735) (lf 8459669337063496) (lf 128735) (lf 128735)) (node (lf 33484559033) (lf 16240641856524) (lf 33484559033) (lf 33484559033))) (node (node (lf 14105727525) (lf 16518894641206) (lf 14105727525) (lf 14105727525)) (node (lf 52792967) (lf 23102249000) (lf 52792967) (lf 52792967)) (node (lf 26511909) (lf 31193878540) (lf 26511909) (lf 26511909)) (node (lf 205711) (lf 14315683870756) (lf 205711) (lf 205711)))) (node (node (node (lf 4758337233298133508) (lf 209815) (lf 14319978842172) (lf 4758337233298133508)) (node (lf 8737021481) (lf 27669319696) (lf 8737021481) (lf 8737021481)) (node (lf 10892384841) (lf 8880641096588332) (lf 10892384841) (lf 10892384841)) (node (lf 34019333805) (lf 31999188028) (lf 34019333805) (lf 34019333805))) (node (node (lf 18969802318852) (lf 205173) (lf 18969802318852) (lf 18969802318852)) (node (lf 25684176551) (lf 10878095211544) (lf 25684176551) (lf 25684176551)) (node (lf 12041175985327126) (lf 8458293068470330) (lf 12041175985327126) (lf 12041175985327126)) (node (lf 8495820645179568) (lf 12662653087752) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 25677346447) (lf 13765814292510) (lf 25677346447) (lf 25677346447)) (node (lf 16545327) (lf 11840973199390) (lf 16545327) (lf 16545327)) (node (lf 66437853) (lf 8741144852742220) (lf 66437853) (lf 66437853)) (node (lf 65918651) (lf 31972685836) (lf 65918651) (lf 65918651))) (node (node (lf 25144153739) (lf 27669332003) (lf 25144153739) (lf 25144153739)) (node (lf 31325523653) (lf 16517131430952) (lf 31325523653) (lf 31325523653)) (node (lf 27577895) (lf 14522669618212) (lf 27577895) (lf 27577895)) (node (lf 200975) (lf 8175441015762982) (lf 200975) (lf 200975))))) (node (node (node (node (lf 99975) (lf 218399) (lf 8597104265027626) (lf 99975)) (node (lf 14642600485) (lf 14183635393612) (lf 14642600485) (lf 14642600485)) (node (lf 61709003) (lf 17069305270312) (lf 61709003) (lf 61709003)) (node (lf 6489413298765205544) (lf 15348110221354) (lf 6489413298765205544) (lf 6489413298765205544))) (node (node (lf 4830535838627795972) (lf 213327) (lf 8390123883911230) (lf 4830535838627795972)) (node (lf 5480322201191206928) (lf 14592978742288) (lf 5480322201191206928) (lf 5480322201191206928)) (node (lf 6056784125626454032) (lf 33855406126) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 29679151) (lf 5991119685426184) (lf 29679151) (lf 29679151))) (node (node (lf 41758343) (lf 51141648) (lf 41758343) (lf 41758343)) (node (lf 8739115545) (lf 7893139524179992) (lf 8739115545) (lf 8739115545)) (node (lf 25473561) (lf 17069842143296) (lf 25473561) (lf 25473561)) (node (lf 34021435093) (lf 8316999112361992) (lf 34021435093) (lf 34021435093))) (node (node (lf 10280714512909316) (lf 23128202284) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 17070641) (lf 13765120655390) (lf 17070641) (lf 17070641)) (node (lf 54887) (lf 8883536441438320) (lf 54887) (lf 54887)) (node (lf 56895) (lf 8319473818849294) (lf 56895) (lf 56895)))) (node (node (node (lf 39129733) (lf 199979) (lf 14317294483504) (lf 39129733)) (node (lf 31720821924) (lf 17072537792608) (lf 31720821924) (lf 31720821924)) (node (lf 31864494795) (lf 15416273427500) (lf 31864494795) (lf 31864494795)) (node (lf 29153899) (lf 15349990849584) (lf 29153899) (lf 29153899))) (node (node (lf 27686409350) (lf 217435) (lf 27686409350) (lf 27686409350)) (node (lf 32664022707) (lf 14045636759568) (lf 32664022707) (lf 32664022707)) (node (lf 16522794081480) (lf 8879268049220662) (lf 16522794081480) (lf 16522794081480)) (node (lf 15195757137) (lf 6203875186985992) (lf 15195757137) (lf 15195757137))) (node (node (lf 48575125) (lf 32255041552) (lf 48575125) (lf 48575125)) (node (lf 8471209515) (lf 13764315349016) (lf 8471209515) (lf 8471209515)) (node (lf 47643) (lf 17350626701376) (lf 47643) (lf 47643)) (node (lf 65400551) (lf 12116652214284) (lf 65400551) (lf 65400551))) (node (node (lf 6587436581) (lf 17065547171372) (lf 6587436581) (lf 6587436581)) (node (lf 30791801541) (lf 8880639217540126) (lf 30791801541) (lf 30791801541)) (node (lf 100003) (lf 29973563404) (lf 100003) (lf 100003)) (node (lf 32825921) (lf 11704338502692) (lf 32825921) (lf 32825921)))) (node (node (node (lf 52240007) (lf 210231) (lf 13493731358776) (lf 52240007)) (node (lf 14914706987) (lf 12803044293648) (lf 14914706987) (lf 14914706987)) (node (lf 11759150178274318) (lf 7472853885685804) (lf 11759150178274318) (lf 11759150178274318)) (node (lf 16806894125) (lf 15971286831160) (lf 16806894125) (lf 16806894125))) (node (node (lf 9575653213215752) (lf 199021) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 32797444244) (lf 15421642156048) (lf 32797444244) (lf 32797444244)) (node (lf 32939281045) (lf 8883528656810038) (lf 32939281045) (lf 32939281045)) (node (lf 32409246441) (lf 12112897269768) (lf 32409246441) (lf 32409246441))) (node (node (lf 49100427) (lf 14594741413912) (lf 49100427) (lf 49100427)) (node (lf 21732013667372) (lf 8739900922829848) (lf 21732013667372) (lf 21732013667372)) (node (lf 108187) (lf 8882981316911176) (lf 108187) (lf 108187)) (node (lf 17144231350456) (lf 13492657610764) (lf 17144231350456) (lf 17144231350456))) (node (node (lf 7663276553) (lf 14044994508858) (lf 7663276553) (lf 7663276553)) (node (lf 102985) (lf 15416273426472) (lf 102985) (lf 102985)) (node (lf 61196965) (lf 14523469160462) (lf 61196965) (lf 61196965)) (node (lf 222127) (lf 16789594470436) (lf 222127) (lf 222127)))) (node (node (node (lf 13764332424324) (lf 200005) (lf 15970863194172) (lf 13764332424324)) (node (lf 15179472401) (lf 33855393808) (lf 15179472401) (lf 15179472401)) (node (lf 13040393801) (lf 8741140557774892) (lf 13040393801) (lf 13040393801)) (node (lf 32408717997) (lf 14527778299972) (lf 32408717997) (lf 32408717997))) (node (node (lf 78485) (lf 199555) (lf 78485) (lf 78485)) (node (lf 33200369319) (lf 8736602387921944) (lf 33200369319) (lf 33200369319)) (node (lf 126681) (lf 8459667458015290) (lf 126681) (lf 126681)) (node (lf 124531) (lf 8175436989231112) (lf 124531) (lf 124531))) (node (node (lf 59063961) (lf 14182426123294) (lf 59063961) (lf 59063961)) (node (lf 16543263) (lf 7470927861274654) (lf 16543263) (lf 16543263)) (node (lf 113365) (lf 8883531609600076) (lf 113365) (lf 113365)) (node (lf 32828013) (lf 11289068849166) (lf 32828013) (lf 32828013))) (node (node (lf 16103487915146) (lf 30107549760) (lf 16103487915146) (lf 16103487915146)) (node (lf 31329718981) (lf 14593515615272) (lf 31329718981) (lf 31329718981)) (node (lf 61198023) (lf 29973575716) (lf 61198023) (lf 61198023)) (node (lf 215313) (lf 14315952306214) (lf 215313) (lf 215313)))))) (node (node (node (node (node (lf 9735) (lf 205077) (lf 7331428396203046) (lf 9735)) (node (lf 8200149547) (lf 33337176128) (lf 8200149547) (lf 8200149547)) (node (lf 8177645701663940) (lf 27669332008) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 60657319) (lf 15348109172774) (lf 60657319) (lf 60657319))) (node (node (lf 11278859) (lf 211273) (lf 16386402865212) (lf 11278859)) (node (lf 15183667757) (lf 15416273426448) (lf 15183667757) (lf 15183667757)) (node (lf 15187877393) (lf 12806265531438) (lf 15187877393) (lf 15187877393)) (node (lf 34019330733) (lf 16246171031632) (lf 34019330733) (lf 34019330733))) (node (node (lf 55913093) (lf 215423) (lf 55913093) (lf 55913093)) (node (lf 8668436978558102) (lf 20417892376) (lf 8668436978558102) (lf 8668436978558102)) (node (lf 114375) (lf 14045636759616) (lf 114375) (lf 114375)) (node (lf 8813030826419378) (lf 15961199507464) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 22051) (lf 16518888349726) (lf 22051) (lf 22051)) (node (lf 25684438174) (lf 12803044301854) (lf 25684438174) (lf 25684438174)) (node (lf 114383) (lf 8882982122217550) (lf 114383) (lf 114383)) (node (lf 34023009005) (lf 6697144399978510) (lf 34023009005) (lf 34023009005)))) (node (node (node (lf 6836920372497540) (lf 204069) (lf 15965762910250) (lf 6836920372497540)) (node (lf 14645746213) (lf 14596220692558) (lf 14645746213) (lf 14645746213)) (node (lf 105037) (lf 17344721098792) (lf 105037) (lf 105037)) (node (lf 33483510501) (lf 14525355555882) (lf 33483510501) (lf 33483510501))) (node (node (lf 4165213707) (lf 206161) (lf 4165213707) (lf 4165213707)) (node (lf 63005356) (lf 15418152481808) (lf 63005356) (lf 63005356)) (node (lf 32401366733) (lf 17344989535278) (lf 32401366733) (lf 32401366733)) (node (lf 32409245391) (lf 7328125834763272) (lf 32409245391) (lf 32409245391))) (node (node (lf 7656974857) (lf 42762256) (lf 7656974857) (lf 7656974857)) (node (lf 48590489) (lf 14176633773080) (lf 48590489) (lf 48590489)) (node (lf 56994505) (lf 17070110579776) (lf 56994505) (lf 56994505)) (node (lf 65399525) (lf 8599298724896776) (lf 65399525) (lf 65399525))) (node (node (lf 7394316839) (lf 13767023562796) (lf 7394316839) (lf 7394316839)) (node (lf 102083) (lf 16513910210590) (lf 102083) (lf 102083)) (node (lf 120549) (lf 14523736024072) (lf 120549) (lf 120549)) (node (lf 64065) (lf 11702191019028) (lf 64065) (lf 64065)))) (node (node (node (lf 51726981) (lf 216367) (lf 6909217270168624) (lf 51726981)) (node (lf 14911036971) (lf 17349571573872) (lf 14911036971) (lf 14911036971)) (node (lf 8318658068976836) (lf 8457054238831660) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 62773995) (lf 16385212210224) (lf 62773995) (lf 62773995))) (node (node (lf 6581132813) (lf 217441) (lf 6581132813) (lf 6581132813)) (node (lf 47008405) (lf 17069305270288) (lf 47008405) (lf 47008405)) (node (lf 108227) (lf 16517131436086) (lf 108227) (lf 108227)) (node (lf 29679185) (lf 7329775102217224) (lf 29679185) (lf 29679185))) (node (node (lf 29173822089) (lf 33874049040) (lf 29173822089) (lf 29173822089)) (node (lf 33737762475) (lf 16513104904216) (lf 33737762475) (lf 33737762475)) (node (lf 12182188888462362) (lf 8739769926326344) (lf 12182188888462362) (lf 12182188888462362)) (node (lf 31779433) (lf 16789594458124) (lf 31779433) (lf 31779433))) (node (node (lf 6587436553) (lf 33337176110) (lf 6587436553) (lf 6587436553)) (node (lf 8036632797480068) (lf 8881876168130590) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 27576901) (lf 29976715276) (lf 27576901) (lf 27576901)) (node (lf 29672001) (lf 8174890991509540) (lf 29672001) (lf 29672001)))) (node (node (node (lf 5509489161) (lf 201017) (lf 7331430812122168) (lf 5509489161)) (node (lf 14914706959) (lf 17338547059728) (lf 14914706959) (lf 14914706959)) (node (lf 32132404879) (lf 7473128763594796) (lf 32132404879) (lf 32132404879)) (node (lf 6561189211801688108) (lf 28371355708) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 13383187) (lf 209261) (lf 13383187) (lf 13383187)) (node (lf 8470160935) (lf 17072526508048) (lf 8470160935) (lf 8470160935)) (node (lf 8600133718083732) (lf 15418152484922) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 32409232049) (lf 8315624722817032) (lf 32409232049) (lf 32409232049))) (node (node (lf 19662099985430) (lf 17068642594840) (lf 19662099985430) (lf 19662099985430)) (node (lf 17071671) (lf 8881875362824216) (lf 17071671) (lf 17071671)) (node (lf 25475669) (lf 8739907902151756) (lf 25475669) (lf 25475669)) (node (lf 128635) (lf 24711819276) (lf 128635) (lf 128635))) (node (node (lf 5335924988247821320) (lf 16517681700922) (lf 5335924988247821320) (lf 5335924988247821320)) (node (lf 10890807817) (lf 30089960488) (lf 10890807817) (lf 10890807817)) (node (lf 64342693) (lf 15352397864974) (lf 64342693) (lf 64342693)) (node (lf 198925) (lf 12116923801638) (lf 198925) (lf 198925))))) (node (node (node (node (lf 71301) (lf 214297) (lf 12117460672554) (lf 71301)) (node (lf 6051088909) (lf 14183098522696) (lf 6051088909) (lf 6051088909)) (node (lf 8177645701663880) (lf 33317486632) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 16270021193) (lf 29974100006) (lf 16270021193) (lf 16270021193))) (node (node (lf 53288587) (lf 221513) (lf 16799526607932) (lf 53288587)) (node (lf 15179469329) (lf 16800784) (lf 15179469329) (lf 15179469329)) (node (lf 15192072781) (lf 26862452782) (lf 15192072781) (lf 15192072781)) (node (lf 8882986311862444) (lf 16386966215788) (lf 8882986311862444) (lf 8882986311862444))) (node (node (lf 14430743) (lf 199041) (lf 14430743) (lf 14430743)) (node (lf 94777) (lf 15413589069848) (lf 94777) (lf 94777)) (node (lf 8670640303869078) (lf 16519547359296) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 16807938645) (lf 6909211901459464) (lf 16807938645) (lf 16807938645))) (node (node (lf 87715) (lf 23128201256) (lf 87715) (lf 87715)) (node (lf 8740698681) (lf 6556821374921758) (lf 8740698681) (lf 8740698681)) (node (lf 59095761) (lf 8881883415887956) (lf 59095761) (lf 59095761)) (node (lf 34022746332) (lf 15962004813838) (lf 34022746332) (lf 34022746332)))) (node (node (node (lf 18092549) (lf 200999) (lf 7331841249937450) (lf 18092549)) (node (lf 31856089771) (lf 17345008171086) (lf 31856089771) (lf 31856089771)) (node (lf 14649952781) (lf 17072526508072) (lf 14649952781) (lf 14649952781)) (node (lf 8742248285587656) (lf 16246161070122) (lf 8742248285587656) (lf 8742248285587656))) (node (node (lf 10615537167) (lf 221525) (lf 10615537167) (lf 10615537167)) (node (lf 10774259140674578) (lf 27400372240) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 30253882057) (lf 17347405463598) (lf 30253882057) (lf 30253882057)) (node (lf 16524813913294) (lf 8172963088050184) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 5047131659050690568) (lf 27431573520) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 33334586520) (lf 7190139271932952) (lf 33334586520) (lf 33334586520)) (node (lf 65389273) (lf 17070915889216) (lf 65389273) (lf 65389273)) (node (lf 66448085) (lf 12113699413004) (lf 66448085) (lf 66448085))) (node (node (lf 5299825684776764422) (lf 14179340426284) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 13578310213) (lf 8739489411272734) (lf 13578310213) (lf 13578310213)) (node (lf 120551) (lf 14526151952392) (lf 120551) (lf 120551)) (node (lf 57953) (lf 16237689075732) (lf 57953) (lf 57953)))) (node (node (node (lf 10235399) (lf 203057) (lf 7331842055243824) (lf 10235399)) (node (lf 8468585999) (lf 20417884176) (lf 8468585999) (lf 8468585999)) (node (lf 16247378252996) (lf 14179318136876) (lf 16247378252996) (lf 16247378252996)) (node (lf 65920747) (lf 14526162962482) (lf 65920747) (lf 65920747))) (node (node (lf 10884489743) (lf 207203) (lf 10884489743) (lf 10884489743)) (node (lf 64320165) (lf 16520084232208) (lf 64320165) (lf 64320165)) (node (lf 15727897157) (lf 8880230121902134) (lf 15727897157) (lf 15727897157)) (node (lf 15195230801) (lf 6696731277808648) (lf 15195230801) (lf 15195230801))) (node (node (lf 81563) (lf 13425302336536) (lf 81563) (lf 81563)) (node (lf 17205419660442) (lf 7895063669542936) (lf 17205419660442) (lf 17205419660442)) (node (lf 128733) (lf 8739907365280840) (lf 128733) (lf 128733)) (node (lf 33485089513) (lf 13079533868044) (lf 33485089513) (lf 33485089513))) (node (node (lf 14103629321) (lf 13770115551286) (lf 14103629321) (lf 14103629321)) (node (lf 19172871) (lf 23097530408) (lf 19172871) (lf 19172871)) (node (lf 28625445) (lf 58488844) (lf 28625445) (lf 28625445)) (node (lf 199939) (lf 7331015810904100) (lf 199939) (lf 199939)))) (node (node (node (lf 4757210232804084740) (lf 203069) (lf 16243326221372) (lf 4757210232804084740)) (node (lf 8737021485) (lf 16797712) (lf 8737021485) (lf 8737021485)) (node (lf 8389164252630158) (lf 8880503657633836) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 32408721101) (lf 31193878588) (lf 32408721101) (lf 32408721101))) (node (node (lf 76309) (lf 218023) (lf 76309) (lf 76309)) (node (lf 24878343847) (lf 17350626701328) (lf 24878343847) (lf 24878343847)) (node (lf 60999) (lf 7895068232945722) (lf 60999) (lf 60999)) (node (lf 32407659185) (lf 6908387267732488) (lf 32407659185) (lf 32407659185))) (node (node (lf 41760399) (lf 13425303909406) (lf 41760399) (lf 41760399)) (node (lf 8471211551) (lf 11840967954462) (lf 8471211551) (lf 8471211551)) (node (lf 32815693) (lf 8740320219015244) (lf 32815693) (lf 32815693)) (node (lf 66451179) (lf 27938289676) (lf 66451179) (lf 66451179))) (node (node (lf 5372024291182269986) (lf 26886312000) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 5911824443228325896) (lf 12806265531432) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 29151847) (lf 14522665423892) (lf 29151847) (lf 29151847)) (node (lf 206093) (lf 12666679619622) (lf 206093) (lf 206093))))) (node (node (node (node (lf 71303) (lf 213279) (lf 8174891796815914) (lf 71303)) (node (lf 14641550861) (lf 16519569137736) (lf 14641550861) (lf 14641550861)) (node (lf 28088907) (lf 14595394670632) (lf 28088907) (lf 28088907)) (node (lf 6489413298765219880) (lf 16246160021542) (lf 6489413298765219880) (lf 6489413298765219880))) (node (node (lf 10346570253) (lf 216397) (lf 8388199738548286) (lf 10346570253)) (node (lf 5480321169996402704) (lf 33317477392) (lf 5480321169996402704) (lf 5480321169996402704)) (node (lf 13040390673) (lf 30089969710) (lf 13040390673) (lf 13040390673)) (node (lf 8882986310277292) (lf 18269345800) (lf 8882986310277292) (lf 8882986310277292))) (node (node (lf 48050839) (lf 26213891088) (lf 48050839) (lf 48050839)) (node (lf 7664849433) (lf 11840167893016) (lf 7664849433) (lf 7664849433)) (node (lf 31765077) (lf 14595931543616) (lf 31765077) (lf 31765077)) (node (lf 34022484723) (lf 8386955540200456) (lf 34022484723) (lf 34022484723))) (node (node (lf 10280714513697314) (lf 27700010024) (lf 10280714513697314) (lf 10280714513697314)) (node (lf 17071665) (lf 12803045880862) (lf 17071665) (lf 17071665)) (node (lf 54885) (lf 8742247048732768) (lf 54885) (lf 54885)) (node (lf 63087) (lf 8386956345506830) (lf 63087) (lf 63087)))) (node (node (node (lf 9710085) (lf 208167) (lf 8175442357940272) (lf 9710085)) (node (lf 16241464267940) (lf 17070935568468) (lf 16241464267940) (lf 16241464267940)) (node (lf 5984586550283113484) (lf 17350626701352) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17074703682760) (lf 14524551819312) (lf 17074703682760) (lf 17074703682760))) (node (node (lf 27824823943) (lf 210267) (lf 27824823943) (lf 27824823943)) (node (lf 63794867) (lf 32241647632) (lf 63794867) (lf 63794867)) (node (lf 15421268400328) (lf 12806267106358) (lf 15421268400328) (lf 15421268400328)) (node (lf 123505) (lf 6696318960945160) (lf 123505) (lf 123505))) (node (node (lf 48575127) (lf 28505319440) (lf 48575127) (lf 48575127)) (node (lf 8202774059) (lf 7049676660438040) (lf 8202774059) (lf 8202774059)) (node (lf 65385113) (lf 17347405463616) (lf 65385113) (lf 65385113)) (node (lf 31780407) (lf 12114504722444) (lf 31780407) (lf 31780407))) (node (node (lf 30913938566) (lf 16515802652716) (lf 30913938566) (lf 30913938566)) (node (lf 5840189336935760900) (lf 8739764289181726) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 120515) (lf 16246152157192) (lf 120515) (lf 120515)) (node (lf 32830049) (lf 7329778860313636) (lf 32830049) (lf 32830049)))) (node (node (node (lf 52236935) (lf 202035) (lf 8389847126954032) (lf 52236935)) (node (lf 6319525391) (lf 17062862794768) (lf 6319525391) (lf 6319525391)) (node (lf 11759150178276422) (lf 17065547169836) (lf 11759150178276422) (lf 11759150178276422)) (node (lf 61707947) (lf 16795918985266) (lf 61707947) (lf 61707947))) (node (node (lf 10884489737) (lf 202089) (lf 10884489737) (lf 10884489737)) (node (lf 32797451428) (lf 16520352668688) (lf 32797451428) (lf 32797451428)) (node (lf 6128138514200037396) (lf 8881879389356086) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 29676081) (lf 8315212405953544) (lf 29676081) (lf 29676081))) (node (node (lf 41760395) (lf 14044985595928) (lf 41760395) (lf 41760395)) (node (lf 16794286637) (lf 8458288505067544) (lf 16794286637) (lf 16794286637)) (node (lf 114331) (lf 8741144315871304) (lf 114331) (lf 114331)) (node (lf 33484550841) (lf 16790399767564) (lf 33484550841) (lf 33484550841))) (node (node (lf 7661177353) (lf 25007259706) (lf 7661177353) (lf 7661177353)) (node (lf 60661447) (lf 13766999693352) (lf 60661447) (lf 60661447)) (node (lf 62247653) (lf 31730751500) (lf 62247653) (lf 62247653)) (node (lf 206083) (lf 15964957603876) (lf 206083) (lf 206083)))) (node (node (node (lf 20437077124) (lf 211265) (lf 15969252575292) (lf 20437077124)) (node (lf 6589010449) (lf 28476198928) (lf 6589010449) (lf 6589010449)) (node (lf 13040393805) (lf 7895890987624492) (lf 13040393805) (lf 13040393805)) (node (lf 31871310509) (lf 32804497468) (lf 31871310509) (lf 31871310509))) (node (node (lf 18977855382532) (lf 207221) (lf 18977855382532) (lf 18977855382532)) (node (lf 25684176535) (lf 7047752515075096) (lf 25684176535) (lf 25684176535)) (node (lf 111315) (lf 8880505536682042) (lf 111315) (lf 111315)) (node (lf 16593399685296) (lf 6697693350490120) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 7824008685366414) (lf 13770109259806) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 16545311) (lf 7048715393062942) (lf 16545311) (lf 16545311)) (node (lf 115421) (lf 8881882342146124) (lf 115421) (lf 115421)) (node (lf 17351060346042) (lf 32779565068) (lf 17351060346042) (lf 17351060346042))) (node (node (lf 31590275755) (lf 27669333568) (lf 31590275755) (lf 31590275755)) (node (lf 27030030985) (lf 17066889341992) (lf 27030030985) (lf 27030030985)) (node (lf 29150759) (lf 14523474927652) (lf 29150759) (lf 29150759)) (node (lf 206095) (lf 8597653483974694) (lf 206095) (lf 206095))))) (node (node (node (node (lf 75403) (lf 220447) (lf 12667216490538) (lf 75403)) (node (lf 8200149517) (lf 15420594372684) (lf 8200149517) (lf 8200149517)) (node (lf 53843595) (lf 17344184225832) (lf 53843595) (lf 53843595)) (node (lf 6489413298764681256) (lf 14523744937002) (lf 6489413298764681256) (lf 6489413298764681256))) (node (node (lf 9434640309819914) (lf 215375) (lf 8317831799152708) (lf 9434640309819914)) (node (lf 90796) (lf 16517131430928) (lf 90796) (lf 90796)) (node (lf 6056785156821782544) (lf 17069305270318) (lf 6056785156821782544) (lf 6056785156821782544)) (node (lf 15195741743) (lf 6202225919532040) (lf 15195741743) (lf 15195741743))) (node (node (lf 48053911) (lf 26220194832) (lf 48053911) (lf 48053911)) (node (lf 16257413673) (lf 8456089481795608) (lf 16257413673) (lf 16257413673)) (node (lf 31765065) (lf 17344721098816) (lf 31765065) (lf 31765065)) (node (lf 66448115) (lf 8387367857063944) (lf 66448115) (lf 66448115))) (node (node (lf 45435525) (lf 26217569324) (lf 45435525) (lf 45435525)) (node (lf 17068593) (lf 14039999610910) (lf 17068593) (lf 17068593)) (node (lf 58983) (lf 28355598344) (lf 58983) (lf 58983)) (node (lf 26267245665342) (lf 8389842563551246) (lf 26267245665342) (lf 26267245665342)))) (node (node (node (lf 43324037) (lf 203051) (lf 15966568216624) (lf 43324037)) (node (lf 31721609892) (lf 17072546181216) (lf 31721609892) (lf 31721609892)) (node (lf 31863445189) (lf 16515789249580) (lf 31863445189) (lf 31863445189)) (node (lf 28628523) (lf 14526162438192) (lf 28628523) (lf 28628523))) (node (node (lf 27690344074) (lf 207763) (lf 27690344074) (lf 27690344074)) (node (lf 8527424342803602) (lf 14183076237328) (lf 8527424342803602) (lf 8527424342803602)) (node (lf 16522794080456) (lf 13768341880886) (lf 16522794080456) (lf 16522794080456)) (node (lf 15195757105) (lf 6485350165793800) (lf 15195757105) (lf 15195757105))) (node (node (lf 24870464137) (lf 32241649168) (lf 24870464137) (lf 24870464137)) (node (lf 25684698795) (lf 14039194304536) (lf 25684698795) (lf 25684698795)) (node (lf 42571) (lf 7262026287585352) (lf 42571) (lf 42571)) (node (lf 65400503) (lf 22027454476) (lf 65400503) (lf 65400503))) (node (node (lf 7661178405) (lf 26221245486) (lf 7661178405) (lf 7661178405)) (node (lf 8036632798268098) (lf 8458839066191902) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 8530729332999330) (lf 28363475980) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 32817729) (lf 8174478674646052) (lf 32817729) (lf 32817729)))) (node (node (node (lf 43855495) (lf 213303) (lf 14318368225336) (lf 43855495)) (node (lf 14910510607) (lf 21223193616) (lf 14910510607) (lf 14910510607)) (node (lf 11759150042745870) (lf 7895066353897516) (lf 11759150042745870) (lf 11759150042745870)) (node (lf 15195216429) (lf 16246164740152) (lf 15195216429) (lf 15195216429))) (node (node (lf 9575653213214728) (lf 200045) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 93751) (lf 16521157978128) (lf 93751) (lf 93751)) (node (lf 8600134121530564) (lf 13768878751802) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 32409246417) (lf 6697143594672136) (lf 32409246417) (lf 32409246417))) (node (node (lf 79509) (lf 15419375140888) (lf 79509) (lf 79509)) (node (lf 21732014455340) (lf 8880638412233752) (lf 21732014455340) (lf 21732014455340)) (node (lf 128715) (lf 8883531072729160) (lf 128715) (lf 128715)) (node (lf 17144231342264) (lf 14317294477324) (lf 17144231342264) (lf 17144231342264))) (node (node (lf 14107828777) (lf 14181219474490) (lf 14107828777) (lf 14107828777)) (node (lf 10890808901) (lf 16515789248552) (lf 10890808901) (lf 10890808901)) (node (lf 64346853) (lf 15348102881294) (lf 64346853) (lf 64346853)) (node (lf 198921) (lf 8175853064191012) (lf 198921) (lf 198921)))) (node (node (node (lf 26883461766) (lf 202053) (lf 16245742149692) (lf 26883461766)) (node (lf 8737020457) (lf 23102248976) (lf 8737020457) (lf 8737020457)) (node (lf 15187877449) (lf 8881878047178796) (lf 15187877449) (lf 15187877449)) (node (lf 34020383437) (lf 15352412020804) (lf 34020383437) (lf 34020383437))) (node (node (lf 55915157) (lf 201607) (lf 55915157) (lf 55915157)) (node (lf 25683650215) (lf 8877339877325848) (lf 25683650215) (lf 25683650215)) (node (lf 111255) (lf 8741142436823098) (lf 111255) (lf 111255)) (node (lf 30729779) (lf 8597649457442824) (lf 30729779) (lf 30729779))) (node (node (lf 115353) (lf 14590448019486) (lf 115353) (lf 115353)) (node (lf 16539167) (lf 8456090287101982) (lf 16539167) (lf 16539167)) (node (lf 66435789) (lf 8459670142369870) (lf 66435789) (lf 66435789)) (node (lf 32827965) (lf 11426507803662) (lf 32827965) (lf 32827965))) (node (node (lf 8245948021818506) (lf 30115938368) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 29178038921) (lf 17067426214952) (lf 29178038921) (lf 29178038921)) (node (lf 61197991) (lf 16246159497252) (lf 61197991) (lf 61197991)) (node (lf 216337) (lf 15965226039334) (lf 216337) (lf 216337)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x782873207a9e4e7918f0a63383422e586be43790e23e98faa47991c63348cd62d0a221368c1ea7939e0a7918f0a2e5862a7718cd23358c7635b8da28529e4287dcbf2356510318a9dc6782873207a9e4e7918f0a63383422e59d3678c874601a885e87d9d5a1639de237f91021d987ba88d8faa4718cd635b8da28529e422fc8c6588dde3274d9e4607a9e4e2e5862a7719e0a1cc8f0a87d9d5a1639de237f91ea3a48e21440c1ea7939e0a7918f0a2e5862a77190fe4408fa63ea91c247a8cd6888ce2235b8da28528e8a790a21f2fc8c6187fd1d647a61f7217806a1d18f0a2e589a61af876e87490dd633de0a07a9e4e872853278c808675689a663361f319ba20a87b86b5436d1e6402cfa643786bd3e8ccca14aa24246f453318a9dc60c583462ee8bc67909e4636883be37d97bd07ade0a87c862a87f84628889d3688d853218a9dc6169859e1649d5a77d9de201887320c481c61ac90d643690de3e68fa23e990aa426900a87d852a18b81e914cc66288d862a87ca1fe118a222771831614c811a35984027928b5e8709d8e0c28bee167859277d9de21cc838a88fa21d14cdd3618a9dc6753818e04285a61679d5a77d80621cc813214ca24b3f4a24347f909988de1f218a9dc60c5a236198a24a763a2420db802e02d8d6675384a6792624b18a9dc60c5849a125a2477929d4e0468d65890c62a77183162d78c061009e4a04684a6753623f16f85c6763a23b0d9836a00b8b5e100623787ca1fe74d862a118a2227718316169859e1649d5a77d9de201887320c481c61ac90d643690de3e68fa23e990aa46a900a87d856207a85be1718b322cf862e18d9d8e30ba2330daa22f2ff9e4187fe1f22f3862a77183160d185a616785920079d5a77d9de21cc831288b86b24358f9a87f90aa76385c687d622f0c586620fc61f318a9dc6769830e473859e1649df67789e0a74d873219ba1f1473dda618a9dc6866848a47380b675351cf769862a7718316866848e0db8c067924fb73ed91cd887e21e14a622b47e9059889e1ba0f962237918da6771621f4278352418cfa641851a32d18fb6468621b346a2173248c962b2620b18aa20a77162137699dc6866848617f9e21883d05a47e9095882dd3604384120f66207417a20347f9079228c31687f83462d28b4e22861ff006801e0db8b5e0fe61fb32683f987dc1c615544c312a84c276961e70c5a1e542ccfaa42c4d2f0aa8699130c4c61308d2d87cc10e10986b20f6a1ef86e90d587ac3160d1615f0c58c9a85761e70078345878c74a0238bd21e161df1d2808e2f48789404c67e359462b18a853d3eccfb240458cf74d9e326d99e46225885e11598ce2be89cd86ed1fa41d48a30db802e0fe48972288a9a225618f20787aa401e18e0b0462b86e9e322f484667919e0a74d845a769833e0438c7e101862a756900677885927938b967938f0a75680620438c7e1019b668778cd2472c1424728fdf45f8fdd877c74a21387861e3a1db29391e32be89c5401c0621d2810e0c3866e07183e641d8f9a3f3900605081ee213899a1e3462b31f830e166858e1699df67789e4e19b8b963c28dfe0f9907641f8f9a3e990d647890ae1ad8e2218a855986edd361169da604384667918c7e0c39e0a1018b9a217806a8769de219b83e686e9075876c06a1d1858e1649d5a79389a6050876e875cfd6874d1f243f61bb3e6a1b9873c10e10b8141872c3160238bd20d161c747c9049870c0b60db61bf32b81260ff61bb3f38141466cfa64668b4534bdd4e792811a32983f9349cd262d38d2d86cc30e02684ae0d55a7f3fc957f4829029060c9ea40c91f6459417f05f802e06048ff55fa1b223f891623a95ad55fda7e23f958a23c957d69fda7e6a288f66a65a7f249890e69f560718f862a190960518cc632191965586dde0a1cd9df586cc93224689026b248ff565959e23f957976cce8e3668efa6ce5d9f7679db276f84ba7745db3123848678b5d9f7659db21289d9d86bc2a686ac1262b25d3b86a9d3a767848a7525d3b127848674e61ab76f9d3e12d9d95869cb7e3548d21868c11a3268401867d1de446619b7639dc61209da531ccc722d28c6d75dc3920de9d7585ecb0a252883623547fb2c3a1791fac7fa1fa8a1d865cca635748233ba8ee62df481720889f620561931d289ba2f2878d57cc15257c4ca33288c9e2b255f3579815a57c618f0a882a6013618b4618c3f480915530ecc3e2ca8c390abc2ae04a486720a8865861c84623861833b78b7d85fcb0e1e8883625188d585ec7a223761772c2895e2b98b2585cc836223616f75e9db60e69dc9359cca61004d633598b5e358616b098a16740a920a405521740e9192485514b0fc83fa0aa8caa32b8ac91a5d0fa47f91491a4c6962b18691858cc7e332615f0d1801e0fe615b2f78c823524d0b2ec8c5d339cce63428b7d855ccea3438b7d854cd8635ea109853c2260b3614b7929e4635f9dc5851c30e12e866a0f743330c18331) (ReplayFast.packedGroup 6 0x15f802201281c207581ee26689a678c85e62ed878a1fa878f2fd8b7d179cb4e409884e1e345e30149d721629e4e2e98586756806e6d99b6a19485e21798c721ee87ea3e94c6f1619d5a78291ea0149d720c1858a7938ba601b833a41291f2470904247e905a02783226daa22288da23e2f68bea2fb9e42792a1468658402211803e04688d615f87a21948c6d88fc3220149d720c1840200f811a15f9d4e16f809a0d6623774d90760149d720c19da6043a2360f88c7e3209e467928dc21526237769805212c9e4a152853e3708479888dd361619d5a78291ea0149d720c1858a7938ba601b833a41391d6403904a47c8fd6470904247e9076416809e31d9026213a22288d9da60f884b27928c8e11e853d88dcc760149d722e98c9a7918f0a332a23335b8549888cb6e2d3805275c806e0c88306002801204381ee769899a2698ca678c9e4a1e38bee008835a16f857d409cc760149d722e981420439da63269025864cd7288f51eb02785867569e0a1629e4e864805275c83062e9806e0ce904e47591ea41291f2470a2223a39e41864cdfa0149d720c18ba601b833a41391d647aa191888cdfa2d88b520149d722e9a1463188e8a864cefe38861470149d722e98d6e3728dd67929e463c2a23d3e9de321d189a61da409f771805275c809e0de9d8e17783220eaa231173d07e154d1f24128339027ddc6027a14617783220d986620149d7202d9d4e7828552410904a47e91f241d90de3e99da612281121734fa70149d7210c8fa5851c09e17783226d88b620da5b630c885de15f80320d950130c88b5e2da837600c857d3e7de4a7888e27320a145268d046890852919dc32200b803e0dd8b6215f409f7718322763809e125a19a12684927539e4a788811a404409f771809e47e904278285530149d7210c85521629e4d174c05275c806674d45530c18ba60cb409f7639dc618785520c8805275c83064169076161858a7569e0a79384328888f9e769a19219d866a19c8efe0149d720c1806e0ca904e47591ea2e99b6288d83e22ce8b4232283520d58e22389809e39b89a21748a8e42f920245c62370439d353e7c05275c83067719e0a10c806e0ca904a47c91c22e9a2363298c9a3e7a24d88dc05275c83067719e0a10c806e0ca904a47c8fd674da236753811a100624f7919e4a852a23f31e8cc988dc10a0638131888c05275c83067718432756806e0ca904a47c90de76386628648fa6769619341d905a0f783da2ce800a0d54fa7198867e78887221ac4b3341291f243786b1173c30610283d9170c10e0149d72019830641085c20f88b2e0ce45c3410805275c8066788830641f8fa642b85c2763833a0ca8b322e9837e7939df6782866a1629de2173855919eca4e28745c3410805275c8066788a22279085c20dc9de1180cdba31943732ff831a0149d720c19b666da833a2e08b9e2e98baa7919e4e78c8e0a1d28b7e3388c623198e9e1fa860202f8371170e2227908bfe0c690420149d72019830619e833a2cc8b822e78ba62ea855a1589e467939e3216f85c2071837277d9d5a0068eaa8648d063186223410805275c8066882c3062e4833987cc0c20dc4ecb022a1913aeceba27e8ec946bd1f246b61b30ae82b601358cf7538c0602d837547bcdae30b51cf2fc8c8e36e8d59440c30e41690760d5800a0f84fd347f8fd1439cda679150ab2bf8f1d409de463c28cd13f6d07e418a1b13eed0d61ac4fb32da8d593e7cf0a7914f973e580153c6c4a214a4cd70c285c6156488b41691fa425852521fcf9e005462b2f18d1d14cd1f247041eb222887e2b2405318a9dc6014806374d843e782405378281ea793853201880520239e320219d5a3bf8cd5368d1fa42a4cd72698ba277d8da23e681c63354da337f8cd71609de12e5c2621cecfba409406314c9df678281ea793862a7718cd67568f1a7918b963c28b36369873a1609de237f81c63ec9d3601886be3e690e63ed8da13eccbba0d08df66414fab2af88993e6ce2607b8fb247b4da33c68cd675681ea793899a2699e321d2878e2138da13c6ccd6756853277d9e0a07a9e4e0c58bc60d184621609da64739de20c3866e37f81c6158a20a42b91f241f4cd714c859a77d4b373c68a9e3ca453378281ea793862a771873274d8cd614c8b2e2cd8ba278ca1ca1189da6473810e0f890763e690d67829e4e3bf86bd14cde0a07a9e4e3bf853138ac0ba28745333358bc674d862a7719e0a1cc81ea793910238a8532118858e76991ce756830e04380621af90d643790e23e68fa63ea90764798fda0f881422d0884e389899a2699e32471c74a1e34e2b18a9dc6782873207a9e4e023808678c9d5a26986be4378fa64798e9238a510318781ea778910214c808616c51030c48cd618a9dc678287321189da6473a1f1436c0c22874cd7440808e1d2862a7719e0a1cc81ea7939e463c298ce0d08b96335884e1e3a1e22668a4e471858e7788dfe4368e25471db664784cd718a9dc6)) (q (ReplayFast.packedGroup 6 0x7539da60ce9e4a30183692cbc0b60d94063070806277146b70279df60149d720709dc60e886b5268c09e77d81c2771872a0149d720e885e2769840a121837241191fe426852a2688d9279249a30279df60149d720709dc60e885e276984861ca840a0dc904647f909a14a90e630181c277185e276984860279df61ca805275c840a0e8837241191fe426852a35b8c8e35645e30279df60709dc61ca805275c83a217889a27539d361adc43606383721ad8525268c4b60279df60149d720709dc60e88322046a1a20fc8d66101a14a26883711ade24241145e312d81c27718322128849e89144b70279df60149d720709dc619884b6788872a78284322cc83730279df60149d720709dc60e8837112dc6620279df60149d720709dc60e8830619f9da6102837241091fa41d84b6792848e32083dd12dc09e77d805275c9e0a0709dc6769840a1cc83a20dc904a47c90de1ad8ef241191fe46a904247e90761788b2e2ce8c7e7918f9e11a84b53e7c09e77d805275c81c277183a235b8dba7908e273a68c2d178c1c2771805275c9da610283220c183e60f78112866a21263344b70279df60149d720709dc60e88c762cb8b3a31f9e463478bbe2eb9e4e7908e9647b41c378285e212d809e86d81c25ea471f3608c2d1afcc0635645530488ac912dc4b60279df60149d720df83b2763855279044b712d91ea74d45d32998a1d12dc4b678881c20279df6782871e159988a1bd9875130cc9a0fd44b778881c20279df60c8805275c84c20df83b21749d8e7909da61709d4e12d9e0a178866a61c44c378881c21309da678285e219a97a5130de2207083220149d7213083f63269d361149e45130c1c20c8979e0fc83f6130802e2d7836e76345d3070809e77d83220149d720df83f67638b5e17445e301485e275c46832868291174c3f200b836d154c32217f8bfe0da433b32084be04483e1070c1c2763833a02d8682769840678285520dc904247e90760c8836e0d98c0617f8f9d170cbfe87045530279df60c8805275c83b288b836d0cec1c276386827699d4e0ce84b612f85c2788433b1a09da604481c276384060149d720c19e0a154833a0dc904247e90760f88c82170de4a30186bd0dcc05275c83060dc433b101805275c83060ce45530279df60149d7278281c2763868276984060c183b27908bfe1af833b788866a0f6907647e85c274d41c31a09da6101809e77d805275c837e070833a753809a12b830617483562ca8b3a0cb85523e945d30c1905a41791fa47f904241e832e2cb8fa5070c05275c837e101830678885ca78281c247e90420dcc5d20ca433b0279df60149d720df8e261a09da60ce9e4a0dc84060279df60149d7286d900e7908dca87d4c6f40290490cec09e77d805275c837e101830632084b22fb8c6e0d491fa417904247f907a0f880060ce50e302c8a1d389c5be38950cf47590e1403c3062e48e9a0cb864a41191fe43343730dc9d353e9c11212b83e1389c2e61c54c6f12c8bee44046bf0c885fe0da437331d868276984060149d720c1806604386be7918c8e7829e4a0ce904247e90760f983e2389866212c9e2276385fe404433b101809e77d805275c83060ce832a2e4837e79083727634b832b889c51afc0521a08cb611e468374d9e0a101845e7918f020149d720c18b9e019809e782833a41291f2437a1b61af45cf04683f9162cb063c741ef2bd8f1d070d05a41d81ed027c05275c809e79181c21139e09070c09e791805275c858a7938ba607086620c19e0a3c28c6e0148fa675c455386e9041027c1c202782aa154409f070809e0149d720c1868e1a09e0a7699e22161858a1069d5a793806e2e9833a41091fa41d8e267928dc2403455302783220149d726d99b6a173884e07a9e3274d8baa01d8b8247a8551441d17e44151eb0149d721129e09154c05275c830605085523f54b83041810e769845e87e45cf070866202785ce2e0900f152809d2e0c45e7699d36043805275c806610183063758dc27909e4a2e08c828899041173c1c2027805275c85ce19f9e0a7889d3611280664038dc23ce9e49403de0a0708662349900e3bc904a47c872643786b5409e22a410500f0149d720c18b827908bae3488b5e3188eaa7938ba60ce4fa701b85867564b83014a20a75c45e70c18339173dda674d805275c9e0a10681c2198809e0c1806604385e63498dd63709e427928b9217345e70149d720199e0a10681c2198809e6d99b6a3bc85e62e08d223258cd32c18ac92e0c1c2198805275c83062e08c6f0ce904a47c90de1ae45e7043805275c8066782841a0c18dc233c8cda79285e6173cc8217383e5179c05275c9b666da8baa2e49e3279081ea3758d21070c05275c9e0a07085e31129d3507bc4aa19a83de0f68b3a002835d075cc7e33441c347a805275c83061629e4e2e98586756806e0ce905245f910641391d6403904a47c8fd64709e0a02783226d99b6a74d9b627638c6e0e19e4285185e2) (ReplayFast.packedGroup 6 0x189de115fc32215f45c30c685c1407c31e86f48a311688a13ebca5a85d49bf412962e4d189be62b8fae53f8aee5f198960368a461918b0a0bd98b25ba90164088216895920a4778b2640a911a27d8a4a88d98a2627901e626891a89d501f85e814a61d82d53ebc9be62b8f5262a49bf2bb8b0a58b904a2978b2653f82f623980ce5ba89be5f197a62569896626989e290879620a815622c9136482910e3fc90161f881ba0ef98b126fd62e2bb8b0a29782f65ba821641294fe0338b2662a854e147a2ae62580fe3089dca26f861e18b988a8a18e7e3af8bb23198b5e2fc8d1e7748d7677349bf4128aee2c28a5e53f98aa147962e033854e2c982f65ba82168ab80fe6d298963089dca29088e662ca24240790223aa91f64778ffa44681ba1f981561d5989e26f894a3eb62af239a176254989a627882a05581ba3fc920a40a91360b58f3a22d58b30bda2d60984f173af8eba8898e763c5534b2998c5a3b053478ae93468ab42ef2c482ed4d1d8a63d798aa4d1934a3d298b25eccb0639297b23ae62d708596e9271ca522714c572c18a663928ebe3ae8f1e39e8c568a449c72be898a08289c58aee2ae629a2ba8b4cf4a62c62cf1e98a1d8b2c75a1f762c70b2a2c32a188b1271ce5227156df0878a3a09896de2cc62bb8aea2b58afc83622662bb58b904a8ae98960368a523ab98a22b3861e28e86526228b3608782624078f5e47d98aa4628cfe2cc891262662bb299a2b74d1934a3ca8f5e62a62b32998c5a3ad4f2b2c18e4a8898f1e3caa2918abd8a68aacf5662b61b72be898a082a1b58a9cbf631a4f2b33c8e5a3ca50ff333853314c90fd5e9cb0a5e962a32ee8c658a7c2160b3629b3928ebd8a5d60209862933b78eda2df511747d911543cccf28a4503b40e90f21d06213392a2118a4ccda2df628f2ba97c563ecf5a3d998f942bd1f242b628b33f8b358a1ce7e39286523af628339f86563b1627f392865a3ae627b32d8f2189dcc26035875a1f957bf29597bd89ce25244349af26189ad89bc9be74d8776348626b8948ff1895c8e65f1895a259a26a625989e626910e055879620a920a895626b5f1895a625a23662751032949101899cbc62cd6213196a211898c31616b58771bf98753ebd89a1d698a10d1c5ae0d185b1175d0c21754017005917e3eb57bf39797bd897cbae2df50f71bea14d0d1c0860d1500343d9001896d6023fe625744d88b1894d20a44d624f3b88e4a3c762471468516544624341280fe76da1fb03380d658c42670c7a1f9094c266275825188fc6f687d5103262910174dc98a74d62373098a3e035879624087e188bc9fe2868ebd889ce7a3108eb5884cb368848ebd440ce464406223800885a7a457bf2628af65ef616f7f583c685b621333c8cda534509343d909187dc34e17561f325587f9423d212477908d876ca9e2a8869986dce5e27161a3232817d860c98a8766147261875a26a50bb48290b96dac796458d20a45889e9478c98a47857c72c2896a2968b255f0d212450d1de45057ab034826107bce5e07b504b41297c23d697a95efc20227157bb2648ac95edcbfe31957b33108f163b68f1d5e9cae62598b253c5cc4e3c58b7d5e8c9e2095532303482553c5ccda3b78f154c7c0a203d51032bd89c52e0c98a2e0503f43d903d412d7aa41291023ae931e4c88f4e3d98f625f197ba5ef8aea2c28a5e3138c422c98ebe3748e768608f15430d1f643056df462960347d901d534ce7a39d8b7d440d7aa44096de5ec97a21959602085904a3d394d25f191425eb91de5e9903641e57b34128f4e53497c645097ae47797a640d9b69440d1025ea57af2c1a145534cf4e3d98f625f197ba5ef8aea2c28a5e2c988e6259895a25a94d25ec97b65eba19b20a8156852c79622c61473b88f1d479d1f247950ef43b9029793cbae3195df712fa085769c98a2bc89c5756c98a2715d371dc89bd6dac22641e5b6326289bd633e1660964103085907903fc0fe006810161ccaea3c746032fc8bae180579f305861e3b1520703487dd47bce363938b7d464cb063c850ef4829181412d0ee412500f28c898640350f346490f147aca663168ec546ad20a48151573b891132bf8cfe3c851033d982f65ee460f39f823e159865218350ef3d397a9439c7a2207507b1b1829a0b350771f9905b4559202444504b39297c5403c9b2096900b45592024064e4338b8e422df4fbf46490393e7d02a48290ed2cece522948ebd2ccca3a2c64b2f1908a4609849a3038905a47e8fbd1adcc0e3028a1d178cca635644b72e28e8e30b43730c68c0e87c41c32dc8b5e02a836d027cbae34840630279df60149d720709dc60e889a20188372866846a5e743731ad9d4e2689d8e12d80620dc904247e905a0279df60149d720709dc60e883220c185e20469e223599e4a1268bee0d485be1c246b72689d8e0279df60709dc61259d361cf86b5268c4b6018837241091fa41d83220149d720c189a278885fe40486762cb8402))) (q (q (ReplayFast.packedGroup 6 0x7a1de8610384327df5e877e3841a80b44231089fae7b8843681f44231089ec210c9e85108c44a10f9f8d074c5ba074857d107c41e9029e9a1089e7d902c42e902441f7b99fb2107a0517e0e426109844a7e064277aa841a7a243070e18305908c3860e49f85907c27603b4dab36a8c31357c8ca357641b0c6837600ea1558c2ca268c26417400919543bca2643b64132528b25903dfaa7b7843681e640b1149f79901cca60fd5f630e79f61900c8b629d8b198ffc16e05a804d8fecdf62328de58fdcb4e35763f32be9b618ede3b64614a7f40d914240c81561e5916629f88b18fbe1563c863eb211804d8f9cc328f8d17641563df2bfa3db3458f2146ccfca46c63d720a88b58f4c4e27ac63cf3d495c908ecd023c8423308e82318f2d1163a387d9432cb6a3484fbf3ef90c9628cad61d698a18bcc7968bc63bf8718fd57dddf768f2a3be807844a7a563cb102843610c9e998efc41a1079eb17dde3be7e19e7a1099f758efe3be79d843e7de63c7102843a10ca0518f0c41a108a0818efc4121039e7d80ee08a7b2842680e590f8ef990e1bf86ea5c7590f5c286ee64363bf1bd86e21be970d633c216633a29d8bcc0d28bc63bb2fe8bf628763b7449886d8e1cbb28e14c6f31b8305096c21e09649af1d689ad8ecc3ee2df620388090998ebc0d28eac75a78763a71e8895620763a33ae8a16393881e8dbe36e203639f3968b358e6cd3237963973108eb943bd0ee8d763932bf8cfe223638f2998c5a20358ab28a98a98e2c11a01363872eb8b358e0c8ca25e462b32686298dfcdda2c9637b2a68b258ddc5960b050bb42e90158dccb06893636f02091c58dac7522b2636703581b98d3c6fe8d3636307782c18d7cace2c6635b1d6a0e98d5c2aa0b063531bca34f05482d58d2c6e60b463473238b7d8d0c01e2c090058cfe1d61d962ff055a2fe22d41b305581b18cec1560b262770a6a275629c0ce47e49bf26f82fe62963372f087851edc7b628758a326a98a221c48672b5886662889a98ccced245b63078c182c98cbc0ba1ed62b72f2877d8aaca162075d771e888d1629d8a675da2aa26f8a6e8ad632b2b088998c9cbca1e2632305582d122bc79622b61731e28bc222651a7253a1713e5cf964698c2d8c7d0ee2c6631b15e8e0d8c5ce125eb63132f491c58c3c9222c6630b26c8c3e4618b198c1c9e222c627b89e886d8c0c6de0a6a14d8bfca860b262fb1e889758bdcee23c850771d68ad641d89ad89dc6ee8a7521389d92118bcc21605582568bbd60288e6197255a1958bac796055a2ea88e587761d89b18bad1161f857a31f987e226997a18b9c9e209862e32af889d8b5c2aa3b8a2d58b7c0a203c62db45090358b5cf223c78aca2ef8c9634862d333f8faa44462c72f28b358aed00a094456f3a0856e38362af2dfa2832108d4e234627745088b589bcaee5f162570ac82ed891c07a03c62432d88e61416c7e615ad05a26a423708d856988fd16688ed03244fa2c5870caee74d61bf3918b35869c9e21f748cf32888ce21261971e888d5864c15a7cd6187889a1778a48f1d778c83e2245d778b498a575ccbbe34751df09091dd74dca5e2c958b323498af27d8b2562ac75a26b8862628d12e456423308c804d15ac56a076589f2f28785626c8362344b472e48331005c0162d14063018805216b58972968b25622cbb61e1587740282555bacae22928b2522bc82a22b420f08387855b7ca163b1520b0228785480cbb61df51ff1e8880d47ec62e5b751f702b8a1d47ccbbe2f08eb6285880d477c23601351db21888ae8949121475c98a89b51bf323a1a5452c31e45251b739ca23d467c4fe891517f0c7a2393e9cb8686444c30c784c118fc30a3e9463318f86311dbc38e75d455f0c4855d156c31215645630c48561155c31215543570c283550d7c30a0d743530c283510f8c30e0f843db0c383d90f9c30e0f943df0c383dd1d9c7461d9476b1d187690cbc7461db43070c1832d26cc98626c49ab26189a90cdc3060cd432b0c183293f1d1f23f1487f47f887d43ed1fe43e504747f904545ed1fe46f512f477912d3ffd1de3ff50734779071459d1f6459516b4809169449d202449516f482916d43ad0ea476517743a91b5442d0ea442514f45f914d3fbd17e3fb4fcb45f8fc9434d1d64344f9747e8f953f9d1fa3f94b474678b452a3d17a2a3517345d8a8d45bd16e2a3516b45c8a8d27ad16a27a516745989e958bcbea0d6c30a0d64af32938af274d54ff29ba2810cec30e0ce45cf0c785cd4d1c31a8705137301a195446cb0e8614d670c78d651dfc74a1df478b1d28789383c99238341db26581d90ddc31a0dd43f30c783f12c9cb0a2c9436f0c6836d0dac31a0da43670c68365273c98a27349c326289c1272c98a272484b1d488491e0c74a1e047871d28785235cb0e23547b71d387b5100c31e10043f70c783f50ffc31e0ff43fb0c783f9236cb0e23648d32c388d1237cb0e23748e32c388e140ac05275c5023) (ReplayFast.packedGroup 6 0x622c7f262266372d78d19381ce063bb663302880ed98bcb4e2da8e6198acafa16789cd27cc9f22b26183351815a8f5591b1bb86fe64649cf86089cd989d57e8d458a32be8ac94eaccb662842a33388b7d08dc2a208d53a74e993aa01362fb206a2fa205662302a80f5987c8da23887a225f661b53d80d260d49cf87889cd985c91256251d729391d5984c51a14894f934fcd3e8f5660f006801e05c660b296895243964eb467850a41261b720a81560b2a2da22c60e789681bd7b2c51a14390492cbc6c6085a5528598b2d627ca4a86d45731d3898e28741ff7d88a5662781fd076c5720765e6f7b289a679b41db08a81d9834c3220c686117d6e07682289a67d455ab7d6a0d2269a0e51f6c92624788f256a456b2618ad645a40eb15a87d9039c0e600080e98ccc29a8cc53174c5931a01341ff07f91e1756caee292820a75649af2b589ad92fc31a92f620f0e4a20d233ca9a233507728a907547ccbae47c641f1bfa4e98f0c07a907630b2b3a3090c1cb920c1440b102a3c18d4c2268d449bb2f289b9904cae690442af21182ad981c11a0fc5de32c09de195bca4a95b66032ba9d3597fcee207b63eb23788da1eca3e919ec98a19e48cf04788cd476c82a476512f248887244ba35d0acc2b22c48ee22bf8ac997ec74a2be820a27065f78319ece217a0b997cce4a2cd63f3294a3f17d8cafa7d865ef2928ae26d865eb4d88d364dc65e73bb8ac97e3cd5a2385f732b18f211dbdd627e3876e7dc83a676465e32b18589977c326107844e7e046871a18ac9976c91a62865bb2c18752263a5b98c8c6ee8c865d7253a3931d287528e45f632959f618edcad223b882a8eda35d44bd12e4635cd33d99cd1974c74a1d48afe33f889d973cd022cd5fd700a803a03b5f8f7589dca7e383827f5638f1d2874e8e365b73d7a5b5972ca6e8a165c72be89c1970ca6e263874e39f822e28750ef43b82cd96de5b62df65bf2c1a5bb3b882aa2b265b73d893fd96cd3e61d693f596bc95647f656f2b889c126ec9ba1e2653739197ad722cbf23278b7d700e53671d5bf395b9bf210c844e7225bf36fc844270065ab55a9a32969c91a6865cf34ff9cd33d5940d6f9dbe673c89a673465a36958f56697659f60798123869821966cf4a69459cf6738f566756597965995a3d49955965cf563d799614e4d3924e58b7d964cca6173658f3519a4d95ac3f20fd801e95a658b054815a5de65876cb8f4a6ce65830c8831e1a8657f32c8b7d95ec5661c565772ab8aaa2c4a5661a665738f88c2d95bdce671d843a6fe656b2d3a1e9959c5ea1c5656317aa55f2ff83696dee55e6e39b9e10c9b79957e55e6fc843e6fe655f10d844a71d655b3d998fd3f1cfc641f65573d9985d954c29a8a7654f2eea54b01fa1e9951d0523f280dd950c0e23f2905194fcb5e348643f104a43d94ecf666cc65376d683a66fe653320180f594bd0de42b855994acf5652165273d29a69948e4ba179651f5058f4a4ff651b2ff8375945c0aa0dd651302a80ed943d92e3d5993587bc66e0f9a1ee1ae650b34d994d941cc060da65033af8c6193fc0b60d964fb3d2956993dcf4a3d1995593cd926055951d93bcc7a33364eb1b586fa644615b22aa159939cf4264d64e33d2992d707dbfa71d837a70764df01e80f592fcbfe92f64db02a836d935c0aa0d9648702a9cf72ff836d723dc8e3d28f426175c8f921986d71ec18a04c5c0f06280920375027409a4996f2dc8e6f284a27035bcb6f29c79723dbda73d849e72364d33d29749932cba637f8e215c7c6d61b386ca5c74a932ab8a9293282c1933d0d63bf86b992ee4ba41464cb2c28b12931c1fa0c064c316382c192fc36e00e8b7d92ecfde04c43630d8861192dd8223d29815917d4de3d994f1708c0969235c0f13384c66efa45e7035bcb129849a6f2a45e70864b302aa4af301836d92ac5ca0d464a70258359928cc820f8649f3628bde30c649b02684ca923649331ea491925c0aa013649335d8f02332648f2fb8355922ccee2df582b60c982a23b9825921cf5661864833d59b3191bcca691b647f0468d6591ec5a60b06477460a35d91ccec63af8c4247b635f289a35d91bcc0635a646b53c8f4a53e6203044848a8808525919cc064d164630198329917cb0e2c4811a02d8185916ca6e3b164572998a6e03e645301a87668758135913c0c202d88d5912cc9a11785cd8f9cbde8f9643f043a43d8f9cb928f9a445357cc8e3018dbe35764470198331910c7f6878643f320848e14ba20388083e1883c09a883624b14ba24a04e620f2fa849614ba20e0d5643b2948af63919b6190dcd521eb88d10abc16a0ab64332008bb6020878906cc8f606c58a328a98a190bcb020b0642b7ac9f86114a081909c47e0fd4cd737f8cd5902c0822ed88021e162c73268bc61188d217f8c34e1bd9fe17d8c1fe2705d7b2f0a2c5758dd7a0ea83920f09d6175edf620ed838675e5f637d89d657dfdf961129ec97a1de868139fae102a07d)) (q (ReplayFast.packedGroup 6 0x54a851a547585f6178f623d99b2d9e1cf5a3d59a65617e78669a4f773dd98166178f866164f773dd8f823db98693ddd8663dd986d9f8c11a10067df9f698663d7985d9f6cf563d49859905e41606d67d72c08836253a6919f4c092015818a0385e7b0a080ed60bde7a60b424b29089e209287e19f3c38a92a642b32a83fd8dacb120a7a369135c34e1355f932bb8b251ecc8d223687b205c5e8b29b8ebd0d5c09a125835503ec0aa03e5e7b79e9e8a10c84367b95e8b79e9ec6112a42979ec44e114843a7ac582f7a2982e79e845690a582f110982d7a2df927a2843e7ec47b71ad87b59f2ccaa0fd67c72c1a2f59f0e66a3c8670b894957e8c151ff25191fd2a2c92e9c249e7248a31e8d442d30b582d227889e62a18a8a22f97c23cf67bf3d389bd32bccae0fe65d73d7998d469e5d646967bb08b8e7e195a0d19e6cd3667467973d98f4a69866fb3d2a799275c2d60b489d69be6717894957e9c56403145a3658c6d036900914227488b947ce77a3dfa795432c0360108171233cac2233501329991f126bce828c6467f28a89ad19dccae43245ff17f867e19d901210057a329097a18b5cb068b562d32c1a2d129fc90229f505b28a905961dca3261d67b73128eb59ecc9de3cf67af99a85895fdc0ce5fd56df27d96dd9e8c20a0b0679f3d98f5e55b594b0558152652511330185e11dcc7723d58f662c08ee2444a24e9e1676f242a4779eba4759b1c7161a662ff07ea3551dce7a23d287729e78f66505a6c669447733d2a76e3d5a7963d99576055890a1dc999639f865653f91ea30598229e680d628d87961f8910e894a7ae3ce88b91dcc90a0558f660898e721be82d68bf91828d79a621dca79a28d8a7d9b1c2aa2c08836253a6c69c18cf622667af242a2c19eacd0625888999e9c2aa90b67a33d9a7819e7cf66504679b3d99a259e5cf6669e582f1119e7d53bd4ee034982d9e4c7521d2889d9e3e3725b4678b69e8f7669c67873d79a719e0cf5e3d29a759dfcf4a5a5677b3d29a799ddd5d63dd95dd9dcd0160986627989a35d9dbc2c62c583018bfc90a55fa2528b08f3a8bf51b718b91b59d8c0ce9d8676b2949da59d9c0da47e40cb03281e6095676318b82619b1ceea353a6c59d7c03a011874e05c88d58b0e25255f81560b582d2278a2c19d6c2160b566c72c38836253a6c6626675308182c1314cc529d4461b27f86191b9c6e665b675713b81b99d4cc462df674f20f81299d2cd1611e636b263a3699d1c50a06d67432429a119cfc18a7b8673b227889620d89799cdccfe258888d9cce71a0b0672f3458f259cae71a90b672720d894e22667231428516412671f05795b59c6cb022b0889d8bfc90a8bf6717055a71508dc1f608d67178bf89e222e671314780d6772634b0a6a3499c3c8362519d75474c8362c18d163c88b362268946474670b03481b9469cb0633f883625391a690d911275ea2919c1cb0e90d97b9989e62646067039ab85961a866ff2af889a25891d32b18abe47482c18c3cad28c357bb2df88225ee66fb29e8b198c1c1568c142cb0b2a2fe29ea2524608b31900d03655f9142460a4018d2c1528d24b7308281ee2b18b71485d2160b666f78ee8c619bccbc247166ef0aaa5819bacf5660551d322789bb02289b945ed0ea41b41f345e91d1076c1f207666e70e39c219b8c79623a87dd87dc2261bca1f59b7c21685a82c9438c0ba43859f70168335679d9e667d99ed0add5c6564875a56941db0ad81d985ce17222466db9b684f213d95d99b6d532148996569fda7e06e66d7653815654c64eb13c81b97b2d19e93a9eca53d66d30fa86a18c8c29a8c866cf2ea85e59b2c0b605c666f1d6a66e22bc8ea22b47731dc9f619b1ca022b2477b1dea5ed9a4cd0622647571d5a69199be66e9ae66c31d6a6b99afc82a9a866bb28b8ad626a62cf3a1a2cd9aac15620aa6a99adceca5eb66b32f0877d9abcb068d5564f054964d396ce5a38f8b7d593c156593513325696e921bc92604b913221b668b296a6899aac2d68b6a6a1212ccae21266a783a885e7b766a323d88b1866c91a8664b832928b819a7ca5a1e88952204669b24681bd44cc1b640091319a5cff206e6693077a56d8dbc9521e88a5a8dba60967dc75a67d6613984986921bc92604b8cbe21b49db20a815623da1b60b289da9a3d16a40b668b2548b25139c4e654761ab86a91499a1cbae317668320a856999fcfca038666b2a7a66999ee2da8f5657b1a8a57a1a766772b082c134fc8f205782da8b68d3d99ccd6643282a62b2666f45091592a3d1422a3666b2b182c1999c0da09866639908ab223866372d2a6357e3cb661d38b6e1d49f8d997c0d62468c2641d665b08b8615995c0a205c665358680d65286313023a311993cc9a100664b75e877d896e25a06e66472018c71074c1d216b4b732be82c12d6cb5a2dc8d21990c3660da80be1ad50cb04984012d4cb52432663f32683fd21cc3160c7846921ac86a29d887198ec9fa27f8611) (ReplayFast.packedGroup 6 0x1e582168bb97a95ece1665ea56470bf964158ec2fe42a550f29080d28ba50db2858e768ab47b743687b503aca2a1d688ea1e580e9542d6ea2e0a5ee2ed808a62287f22598c65541c80625f536b39e8c423b153674d9a06a7f9837a7e753674d99f8a0e29f6d4d9c37e0e89fd146dc21e46d50ab42aa55a26f50aba1389be3d898f64da936663e820e5ec4b533b690aa2d455032bd8a523918f15279cad227954ef8f2913d525c0d21e5815a24081ba89a88b94d8cb02223519f7f39f0a12ba01d402c5ea941420f26f950e0bf8f623d3900a5438a5e187820e64196465e9a1c20bd98de256970663a86d608598fd083d50e402a6022398f6258e8a5e18782f6467820e4b592da3ca420f402950e58e861e2978f6298088e60bd919e5e9820e256904a1b59362530949654295065408a2a08580da53b82614d8d04a9c8a1fa4d8963262d98ba085a2c228ca7714d8d36258d81568b08ff29005363085a25a055935f4d8935e3ca519f03f8b0a41298c25bf854e467963e544821603697aa8969b4a405815655f98e2040a4128b5988d58ed50e26f900a4128f4e3d882f658ea6028a388e625496fe0bf98e246795121b5963e055a2c2033a69558ee26e641550f26f8f66543900a1969639543c9be956900a4128246a1393664da8f6263d8e4a2718f2a63b8a662cd98be33f80da634a64a1d6950e03fa7222469dc23769e31a13cf6626f6763087a761861e43a3918af675ea1853efc21e46d8fbe8d361f787d8fbe8d45d772559d752eccbb23988b6231a500b40289be19782fe63e589324898a5571cad6571500b8f1900a1939641402d00a26f904a1878b7263ca84e5c08216a1498921b1a16a54568532c197ae168a355a13c9be0bd98f99b7c1569c5a695402d90a26f425f402825d86fc0ce0a6a6dd642cf4e3d69909083e43a86f8bc2083625b034a25a5ea655b3d3a55963fcf626418f6663f896a54698ca53b97a90bac2ea045a84b1ec817da11d9323d999555f6d7da5f28f7e5f34cc72358d6930dc4068724273029827203b453314c8cc52cfcba61f483b64cf904e415a1fe45d8e222cf8c35027cdd602768432858eb5a0fd0469fd683b21581a655e6837021a1e9a0cc7ba03c40732698072071676b2c1a3bd8d2c1fe1e0631f29689528de9d75702c79624088b90f2c34e0f25093424914566ddc6e71a85c670259b371c8f0a724456f3b6856d66acafe345a2f5669ce529da598f3518f3d65de15697c429329b865a0a457eb39e8e7685557278d289228c74f9f1119e111d0c7423e78101598c0d25ea873e06e553f54f99aa3d9998d54fe83266d953e39299b23d6998d54fe83665d82f65c9a83266d998e1b2989e66982fe598953ea0b97e9a0de8325eb99b5478c20a47868333d3998da0bc21618ea169a0ac6ea3518ed63cf6827299881d9f0c8ca358678b2c1a7c19bdcbba9bd65233d78f46618455f004800a171855e937cb3e0d664531b582169aa63bf340a2f5875c9128d75ecb3d295cd135c4ee13559f79e28f6e3e09a75083d102083a439407d01e32685520ff4af325d8af225e591300d804205e58878ef8141620c0aa93745073dc9489140deca26f850260685125374503140850655b587f875814161ec7d291444531148b9e948533f2e999f51b7d9165c486de64447031c098794cec2aa1a2a1a91c0c7029ef98851c0c9be8f19882297933e4ce8f2a3d8987d183c70218363c73d689bd2cbc0d22cb45d33198c6239f85d1367cd9e854a0fa35ca0fd367e1028438d9e845440ba09a3c6102a01da09df867ec84167de639f2948af6a06616b0338a3285aa551884c3ae0e59f65571c91a416c75a41655c333ca39d56fcd4e75d428b0b9817d09bc28a09b8a1d56ec27e01ea631559c49a352554b97c8e4a9e0a819530d26a55954a329ba21149ad26a3d995b949bcd0297c526b57182f6530926e1b182fe528a55240c96023d695c23d8926a56f526f552926e571cf4e57168232569d35a07c6525ec681b3c78eba3af8bf68a45f732c19f71560cd1697c553b2baa24d53bc7962908216405873a55fa2528a788ae2a08f3627a526f2baa24ea06526b8a395822908aea49b926a2978e4a8a18f1654e861e08794ee098681b3d695c1a05ccf62df67833938bae3ae4fdb3f6863d95fc98e2648ab22ada57d994e7826998f4669b569b5a694ef53b80da03395815a6e6525a668132ed8789a03c8521f38765a02c4063486807030836d3e6cb4e35641c737f81c63e6678727f85f69ff585f6178f529e162cf08b8a6a8b3680331f83e59ffc3720dd80be28750274098335969e5a655a67fb00b801e03d5f833d58f425745e7700b801e03b441f1079f82115842a79d5fa781d9fa60de9ff535ecd7a93b4113044833a0598fee42167f72e483359fcc37e0cd425b18982599fbc2260b557ab29097a99f9c29e0bb62bb8ae867d8bee7e68be897d9fac7a620667e72998a5e25f552b21088e1146c51a145851e64c451b)))) (q (q (q (ReplayFast.packedGroup 6 0x5f19489544c6265ea543350c864608495123d69489544cf6219154533de8f865245433191945250c8aee1d287525448966224551308495120bf8f5a4b3551308492660bd8f5a1e594464a2931223a931552dcd0205354330849432518cf5a191545319182123d6932b734947d191c212499874a00a8b662d5803a503932a495946252d93e203d8c6a2408c26035a2367909e36447873a5149cf21d2896696ca56e0be81de4a9864609454b7084940e5149cd23d093fe8a39415518d2e60849cf2084940e4ca925649981564fc945f291864686f545b95b85a697b5457292a5f9514d4060848f5250353f30bf92a54c5c29a085a1b522dc15a22d49db056a755084d31608489da4c0cf4a50549db08493024f989da3928b6e2dd8b7a2d98b5696da28a501530349993024c582121d28f5e5018f4a505a43a4fd8e4a49b8b3626f8cb604ba3b54c5c21227693fd4c0c21249552bb3d2928d4abcb6e2dd8b7a2d98b564a5e5b64c3526b053841f977841d3b4c74a00a804a011803a4c0a43a4c54adf00a804a011803a3d29315276c2fe08489da0bd92e5276c212499926a2b792a6495874a90e93f62b5829a3b589d92b7d4160a692a63b48ade49589db08589d949ac29a084926649581564f9932e4a99406085890e8ce90364508ffe3eb93e21e580d222e8d9206e457340f921a40d914234d86ee9ec88b9084d2661d2926a4fc92965148f4e51694564b4929a90e85724ae821241e902e518945e4ab54630a6882a3b58569517d5123d892c5516d26649a93f24a594523d382fe0a6874a4b4a43a4aea3023b5902e3d892c64cba6824ab54570bf94534fc92963d99266515945126acade261875a28aa33244891522188efa26a54575158f4e4be54573b5882a0a6856a40ba32249d54533d9943e4dd94763d3a5d252153f33d9926a0bc93f1508d26e053541b3d394854fcc2f64af52973d9930649a82fe4a5526b3d98b762de8b562db8b6649a82f696d94764fc9426091802a00e927603c80d249d92662db80462d9803a4e18d6a05e8d460569d514fcc2461d2874e2998c5a7f588194f0c74a51aa43a523536325aa38d49ad2663d98f623d386ca3b586624d881020a6902e40c90365808ffe49a94864be94763928b3633fa68250f526b3d38f621d28aee87088e649a948e4a0a43a4fc946a50b8fae9a0944149acf4e1d297c64cb93c24fc925e4a3882a90e856a49a53f3085815659853c31d29436506a43a20a856a5085363091874a00a803a4c693064c3a43a29795128a3930248b80f24bd92ee034875a787a2861c3532f29797a54bec74a521a43a51852b71d287524d8457339f8571499d3f24998f66515526752d92b64fc874a2c28f5a3d3945a517a5ba90e92660bd93c251492fa1b2a82e4cb5513259a391543c2aa1c354b752d8f664fc4f173948f15540cb0a96e4f172958f1552dc2fe51545732c28a5e15c537b39f8b1208f85714ddcb762de8b562db8b6696d53732ad8aaa287536f32685cd4d7cd827ce535b9058b194d5c21654342a333e82a14d4caea2c950eb43a90894d3c2e699552db3d59955097ca2a097867d4b5c59e3ad48b31e5875a20aa6e289c88b148dd2361d2a43948dca528615233167a26687a434789883450c2c30a2fb91a1481dd6a0e39f6542aca5e8a1456f38f856d3c5c2022724b8b08099a51c0c75a481414f8f1814d083c0d228f82168ba8e9a622414f42a82f605387020838b8a5bf420f1c0820e9ef9705083c70208390aa29797a64dd96ee5bc92da4b5a6022ba8f1654088e62568e125be94b65bd8ad61d68a2a20a879626a8866454915a894a19e9a8818a9b8470342a8a5e083870248c97a64d6935626f8f4e4d398dd48cc7022e2963a42a8a5e083963e63582162b98fae9048b2663098e22398a421e5951203481568baa23a3058ec63998a7e4598a828ce47031c0923226f8f6254452331c090aa297820e26f8f4e48d9232546934f2ba8e4a3c547031c090aa87089be3d38f624d3935263a895a641535342a8aee29789be3d8820e4d4936e4dc95494d4d0aa297a1c2256935d4d3d0aa29789be1b58f623d3a1c22398aee085884e229815662d82d640d91428f5937a54593524d38f2a25c551742a89be3d8820e4dd936e97a8c554ded0aa64197c6632470321390aa08387024dd89be42a8f620bf963d4ddca5e5f1896a31691ea2b8a3a11c0d0aa1c082fe58c47031c090aa87082fe58d89be2568f6258f4703866914640f89be05590aa2c586d60b48d461c0414f42a970205398f22b896ea2e299025f1895a25998c654598e6636964662d89bd4c8ca424c84f97290a2f1053c14e6408b8b3d889bd053d0aa26f990a0bf964205398da259a2d1053d0aa26f990a8a398c654580d20858a2a35b93764de8b162b5875a24698ba40b903240d8c3e44596023ff867e26a87e609880ca59881e22e2863a05387de1e7879a3e558bb8d3870162dc796914588f45891529b0588b0558902) (ReplayFast.packedGroup 6 0x4e9c2aa3b8a7c691286a14e2c54a0b982fe870861e0a284da052853e9f58f5a3d393894e5c91a78c538b6be95de6af979a5b6891a085a2591eccf4e6b842eb0b9828a1528dd63778dca4e5938e17084da05282ea5baa31e2bb82fe87087121c58b260aa89fa27f8566184861e0b081de1ec938a4e7da5e3d09a614e2cf5a3d39b291ecd38a1ec8f5a4e78f4e6af539f19f915a3ff939e4e8cf4e577539f24681ba90080d258947b31ec981e68895725a480d68ae47b33d09a26608a65e55d42eb0b982ea2a687128bf83010bac2e60c082ea8bf87110bac28a0b9854a3728dde1ec811a0ba8a9e95e87114e5c8362c088994e4da261d69a614e3e7c61c4538b4e29a3a3d09a3d4e2cf4e3d69af94e1da1e246956d4e0c02e0108046401537f1a1a47d3a0cc8212c8e814d8ce7e1c54e83708a2060f846871a286851e3ce821e344f713d84f2148995513dd52613d95c94d3de6e7ae533f4cfa0ae366a0b54cfcd76360a0a94c4e6d6054a71d3b4ced24c493853b4d3824cf934e06c895a9808ed14d3d38e3d693814d0c0d278d533f4e08f624e2532f286a785044c4be04446df5c786dd114c066114532b0159c0d0b2c40e0b2531b046934d01ccba201c40eb2b580e9084ca4208453072b498914c0cb9aa03529b011929918ac46218a52f70eb933d4bbc84256f40fb01f80f94a3c7524a348cf7e381b1212cab22334127049884932bc12632b52df13c84e226f52d34d18b5e17352bb329a6714abca9e9bf486f144886d44bcad244b40cb28c80c94a7cad662a529b010a3414a5cafe9cd528f9d781b108ecaea08e528b082a629499d7c2702518f39e8bfe91649d73fc8ffe55f918e27549af3b989ad491d82e11fc47e0534f1b1cb8f1948fcb022be91c53e5c10e61f4b1394898592b7cade2c49f8a0e49fc12c4c3860dea0a52b7e01a7f483aa7db48ef23b8ade85b83be0ee9d912b7c8ee75f9fca0f09fe923bc8ee2b7838e0e49df92b7c8ee76d839e81b48ef0e2839a0e59dc914cc8ee56b432f2e685320cb43df9f698650b2c48e320866e0f742b328b89861e5988d084c9028bc41b308481b22b78f5a06c421308482ca0aca76a05342b32c482ca08482b20b181b2499804600e81763e591563d5943d3e5e5ba9ab97ae9f18f5616992766de815623d8dda6f342cb2c481b20b294312c4d502084c2b206c821249993b24c093ca3e18f724f493da8a382fe4ed9246240820e4a742cb3d481b10acc2b208482ca2c482f64f24b130b282b22c481b23e5a5ba3d094853e5c2f60ac4adf3d09415270db6216989c10b2cf5606c42b306c93062c282124b781b296e932906cc2b208482ca4b781b24b98b0a96e8f4e4c642cb06c8aee2b781b20b28a5e2c988e63e5923e2c292ba4998ade49581564fd81b20b2928a4cb93624f993e228a88b203493f13e5cade0b281b2499874a90ea56e50581de0bf92a6495928a4d88f964f8528b3d1940548fcade08493b12b7c2ca06c8b0a2b782124998f623d3923e4a2a5ba523528b2c2a5c24d8932e540928e4b4944a62d943548fca5e8a193d92b7c2ca06c926600a804a011803a2b7923e3d893a548fd32e4e893624e7923e1e5a4520bf929948bcaea8ef4adf06c8b0a0848ade4dfa5ba3b4cf4e4e54adf499815e00e8b6601182b206192662db8d6a1c5928906cc1b24ff81b208493ca50682d32a4a5b90acc2b206c82f608493ca2c4a5ba50642b30bd93fe06cc2b20b2926648b929606c890a2db8b762d98b563d2931a0b4939106ccade00e804605d922e2c58212499874a1d38ed225b8a66316881a03181b205592ad06cc1b24abe3724b741b31d2a43a8dc890a4ee93c68d79182465a7164008d3206c81ba04b84da51493413b4c74a90e890a8e38ed20559f326f3a5ba4ee93c61d693b53b4cef21d292f64b78ed24bb875a73fa5b92b7cb1625d803a0118176499922e2db8b663558ade05592ad2b7c90a2c58b6e2dd8b7a2d98b567cda5b62b7930d4aee5ba50552974c08b1296e92cd497cef24b3523b299881948bc212491922e2c4a5ba4ae522f497926623b922e48e82d30578d461bfa31a0b442b34c087720ac4adf34d890a3d28f3a91d93c10accb164c082b22db8b762de8b662d592964558add4c4cf664e042b34c0875226382b24b353030848f664ec52cf3d993010b2c2ca2c282124f5a5ba5248f4e50342cb0b293122c4947e08495164f5528b35186f67cb42cb51b926608493d6011803a0b181764a292ce51f82ca34c95490b2c216055890a8c682c9552d28a05596326f6951796e951551bd28a499874a55293120bf947e2429f6251ba35e460a71658ccd464e3554b55282fa51f554b3d9940d546cf4a51f55173d29491518c21685a54533408de550ccf5651d53073d593054cacf424c64d3f3d0a529084d46208446473e1948d084c2124ca821219182fe4b34647191821250c94528a392665228fae0bd94464c486c60a6821634f938d514c21219194322bb9452)) (q (ReplayFast.packedGroup 6 0x6b805a0e9832a4148fca2628bf2149841a0c68026701809603887ba1f3a81271445271368ba511cdb4601683a60ca9046426904e87f84da15783262f887ba4339c5a24f8bf237189426ed81961499c060c6841a11c45271578406125852614b8e927168bf20039c429a1841a3a28eaa0c88f7a719a4ca70f49436d184da2f890ce716893e37187ba192a38124fdb461368be24339c5a1ee805a0e9832a410a22a71888be7018bfe24f894235f9c5d2f8db4601683a60ca90523f284da15783260d29bb66e0847206880e20259c064348d5e7188d92250dc5a6d18be2718464b6d1864a086894271690ce3c650d370d855e10183266e084723579c62362a3e5433c55e0c98b3e11c4f1b1929b460169c360e9832a4148fca3f7855e1019b8206880e22f9c00a04c494370d805a0e9832a4148fca410a22a250834a6ed8be671888be1709c052f9c3a6016832a4148fca0d29bb69199c060258be60384e933699c5d250c7ba70d89422f9c1a26e04be301683a60ca9046426904288a855e101800e71088be3c69c069589c4d250dc3608689427188bf224f8ba7157832611b494301683a60ca9046426904288a855e10188be7018bfe24f9c5e35f852e12993466ed493f2eb8dd231948bf126a6e5086ca9627b8b25039c1ae0e9805a2e48db21f5834a30c8c3a24f80e203989422f78be62f88a4620a821a459913e22f464b6d1864a1524b3f26287ba1f49c52220a6b112dcab6264898a2a58c3230b84b61ee87d23a29c667148bca8ad8e622208f21192c05a2cf9c5a0ed832a4158fb61929c5e2e7855e1018a9627b8b263739c629249c452cfca9627b8dde2c9432b15784060ca45f32fc8419176c5f2176455f14f855d192ca9627ba37d157dc367118432053441b264898e2eba3450e8dc3671184320c9846a053400f0039c360e89c4610c832611a9049003dc460039c060c68992263855e7188c0692c9b461068c8e2df8bae2ef8bc27169c667148e963bf8b3d106dc460c9841a4f5455f1579c460039c061cd864a2e98bfe9369b460eb8dab5f28d466034ba71878a0627b9c5a3b18e9a9639935192cd322ac8a0207f88e1157cf3a713434b024819603840df1f49839003c00e0df898a0d290523f2855e2ea8ba62e49c527199c5a90c9b826d180660258b2a03880de1ee824e26e9bdd157c55e6e046173728549157c34a41390d20df9c4636a9c6615785be1cd8e92192455f0df834a414904288a8da241386167148076711832626589923f7844a1579c3e15f866243393d936ac3260df834a410a22a36890523f786167148076711844a1578daa70f53db1cd86b136acaba2a5a375157c55e05088562179c567178daa11a9c361cc89bd36acdda152493b2ae8a968d8461741591764148fca3f7800e0df83262629b82019893a711844a1859b460258b2a03887ba1e0884e0514617262a4327168bea4f69c5618587ba36a46172ac898a2a586154f6c98a1fd878222093d711e814d2cac18a2ca493b003837e020808a6d19bde025824e24e932a2cac1a26ed81fe70d461785c87810d2c37e0d2400f0df800e41790460d2db82918844a711400f71385ca0df898a0038da2410834a58b835a7168b2a9fc80760169c5290c9b450d2c37e2628002025a7f29fd9b462ea9c5a90c9c51003dc4671385ca281861e282834a185837e2ae8ab626489961a7857e70f8666155855a003a4dd389d05645d8e25106c44e1069c5d27cc9ee27c493b0e0805a093a5469fc46971d9869624e4d4b2fba49a45e8d4941ac8aa926906a3fb81654f2c40e7b953c74f193ca7a5842a7ac53cb115842e80753c77b1a032109a081107c5a61074f9b2179cf91dccb4a3e642eb2169d050b5c92e24d9a8907fc2e61c5828a07f82d60b987121dc82e94e9c98a62842eb17c82e9275c03a011817117cce8a17c8f56275538b28aa145295cf4e3d89b39176c5f217642eb0b987161c4828a07f82ea295854a2568dda0c0a7c64e251f3046a6c9295c2e61c5871207f82ea0a2854a2568dda0c0a7c653f85db9499a790b5c95a15241ff0b986c205285da07f83022bba1c22c98a5a295975255c969268882160b590325809322077a3561c44a570b985da1c487161dc8a560b9871207f83022bb8b2629685da3d0957664e969668982168d390325809322077a355295cf425d549d73d09a6d07fc2fe176814a1b082e6136828a98382ea1c4871653f81fe3d58f4269b877315993a507fd75255c82fe69a877268e93c62488e1227581ba03191f269781fe29590e547ce30a077a6ae47c53c75eba7794eed3ba249891e56153bb55e89366a145db0b9828a1c4871617693ba0c08aee2c989f627e89fe15986129b2811e91988d14f0c7cea0e53bb0b987161c485660b987121c593a60bf82ea4e2d4fe17ccf663d68f4e6cd45db0b987161c4828a2c385da17c938a0c082aa09ea3562a58a9e09b86a202e93b704681714e2c2e61c585da1c48aee2c993a62969389) (ReplayFast.packedGroup 6 0x3c75453392a395512e03a5129eee104a059512c43e1039ead4f2cabe90da2914f1d3c671d9b8e1099c394f1d3c6712843e6e153c7104840e6e744174f1841651284124f2544b105a05210f9ea9105c44211184167a654371259fc5506d4d23af5167245875a21a47bf1ef91654fce3ba31a53db3108e414f5c2165ec532b2d2a2414c0c0d25b94fcb3f29329485c6b6936514f2b18aa28f6416b05a91193eccb623ec510b2bfa72d441e61a5884b132c48f4a61a50d3585875a58650cf15d8e0d413cd162bfa7391bcc8d22358d3205292163cf46e7297a4111b7c3fa32b83f60ae8ac91b6c6de1b986da1bc972d1b9c6e65c8504b18d960618e86225995047396a2921624b8397b920a2e0504329b865a8a64f9b2909116580a2e61f74d7335ca4ed3c6cb9a01a876505ec11a05e463718d960e581962518dcf1a5f886366074f1b18996065fb4e933728dce2074db3119a1c90cccb920ed833135fcc8212c83e135ecb4a94f4d5f6aa875a6c54ccf6838f666a14be32948a1d2eacbba318477b2bf88911dde5ee1de877625c4ba77868efa7844a7f29fa3392cacb2a760402300880f52cacb2a7ff44af12b84be801446b11a846f7dd814d102c46e102814d2cfddba0e7a07d2cac3b67d942eb0ba8f9a7434a5769d8f4269c49bf6068f4e61a498f06384a614b49433d68a5524fc446738493b7449d223a59cbd23ec46205348cb35f8c7a2178ccd199c31e264898e199488f6fd83aa737488b3c29d191c8cab22628a968c4a1de1fc8899199cc9a8974493124a7cd0bac8560ba464b17aa4fd0d0c342053455f0cf814d14ec3963a044b73c29b550e8c48e928432b01f9e7909fd10a3f8814501bc8be126838e222400f01b9c367119b8210f800e6fa827e006833e01f904a26f9b460f0838e1cc87227169c067109c4e17aa51909fc06e70d9c466e0800e6fa827e11c858e1669c421cc832a9449b4606883ba537432b7109c3e01b9c362818a0a70186120c1c38a17197e109fc1fa11c406f09f800e6fa83061199c5e7119b8201b9b462ae8ab62a5832a7198f263c283a211c858e70f86a260086667138b2a53e43a30039bea0ca9c4201b9b460c58a0627b83960f19c067168bfe2ee864a940432b0039bea0c9caba2a5a4790c1c00e6fa8aba2a5a47a01b84720039bea0219c666d18a0228189ee872859a87a9c527108bba7168ec22068e960f180dd01bc47201b80a28f0406f09f9c420039bea2ad8a062a589ee11c85a6719806e952a54e2d28bc67168ec27118f267178e963c2830661b406f0039bea11c85a6719827e01f83162ae8ab62ac898e26289962a5846604a9c463c99c5e0138f0a02a806e7019c5e6e09c420039bea2ac8a062828a96714889e217858e1849c3e17199a10c1c39a9369c0509fc00e6fa80e7166847101be31287787f6226400f28189ee0039c421578406039853a716806e6f7827e01e85a256ea5126ed9c060e1809a0c1904288a962e16f8eb6197406f0c9806e14e9c5a2e480e60039c420a083a203f87ba12d9c060e18bea0ca905645da23230c44b7039800e710828203f853a2ae8a0228289ee9448082203854a25aa4d60c085ea0bb4327157832612d846a0039c420398282028853a27b9e7603f817a96b8549204c0829bc44b7039808212d453b14e893a6f7453b039898a90c9c522ea80760039c42157840609f80fe1ee88061799c5641491061d988566e045270a080fd12dc00e710828298c44732ae8a960b0413b1ee80fd039cab22808a9627b9b4604e84b671585266ed819a0398bae2ed9c5e2239c5220488521f39579039c13a6d1853a0e09c062ff831a0399c3611c864b3758dca95f453b12d9c566d185266ed819a0248a022ac88d6192805a0ca94ea53c905223ea67d149db4604e80e670d85c27018382016832a4158fb6414910612d9c5615784062ad8ab2264898e2628a021528dd63729c5e71888d232c8b9e4c08d7a6448c52714884e48044b704e80e670d84a3377854911cc0e61529c3504ec64a6d1805a7168b920ed832a41490563f2917604e84721ee87d60349c566e0932a2cf9bb671784a212d8bda2fa934670144a335b8d7225e88ca71844737169b4601683b60ca905645d8b921499c561288472718452704e9b460699b81128c0e670d841b373854904edb4601683b60ca905645d90523f28fde2e480e670d864a15784061069c561289c6204e80e202480966eda466701413b37387ba6e08526213813a042a3826ed45271ee897d128db460168b920ed832a4148fca41591761069c562f784722cf9c5e35c84b511ccbde3608c31106c7d603880920259bb670193469198bda7188d8630c40e76d1805a15784060039c420e9832a4109056411a22a45d909a11c9c5606b80e67188d9622f852e70184a2713a5627168b921f5a49d039db4611c9c5606b805a0e9832a411909a4159176414914e3f2855e10189821069c5a36c87d60398c3a3e28539106db4611c9c56))) (q (q (ReplayFast.packedGroup 6 0xc0561f5878f4a5cc561f3d2961d6f8dcee73389a66f85d5375183c27c75d1b1459d0f3d395d962ecf7262e5cff55d95723db956973ec96a1765cf3938993971ed56e13b8519719dc6678383ba8305c670f083be77a5adf6b798196e7cbfe3ac9b9d718c75a781563358c848e1229f25717e07e0eca061716cf3a81c43a70e99d6a0f09fad0e9c3aa0e99e0d481d2060e9837a7605c57126a48d714e7c61765c4f0bf80fd712c49a1299efd711dff676087f68d2a2dd710cb024525027409a00170fc7ba1e15c3b06b81967c65c3731e9179708cda6364a115464e2924645c0f065852d702d4de3d394f9701cdce9f05beb024819a05941ef07ba311016c05a92e83316f7c7f2878550737495056f6c5fa287492b24a82d724882d514cc532567517b22f917a55951b39f491b230c5bcf116811a4525bb72f18466952587f01a81aa215a33e051476701a987e1d9427f01a8446217827e3c6587b2fca2a124ac92a247a61555ecb86217987924ad59e24a95796e7cea29ff5b8f0429c796e1c4ea1465b832ed920a0b05b6330f93896d2da32695875a6865b4726996995ccc0ce5cc5833101854d551ccaa9f849172459599536d54603694d957bd49e59e95e3035960d4c0d30257b80d657853030339301057d83293c8152057956160cd4be5d0815a5c4573303498315a7d4a6035969d45ac82a45a54bb6d19b4a1b297326b694b96d2db3657a5b471b59b361bb96695cddb465d386ca5cd5b471b586ee6745b3b0a6a68d6c2c0d229091165809b0945ad16a40b913a8c141233598ca6048a5e5330ccc232e8cbe68f4cc369d8cc268d511f687875a68d4d3734d911d6cddb3653780da5565b3703480ce6015b270349e41649cd3a34d99256c6e79a6715b0b86993216bbc7d681e58eb76ea07a1f3a075413c78a413565f8ef814d3c5cf16574505376e818a7c244df137850a5494fcb3f2905120fc01e20f54ef99b94ee22b54f363a952613c84ea53c565b596875a5975ae331ca07d6b7c4f25f453ab38493a941bc30a41b483f20fa171698da6240d5adb03480d658252af34192ad5c9cad25c955672fb95656b5d5ba8fa4d732e18d714e0c01e4e05a833619a814cbca0a4cb5ac3631a6510ccc05a0cc4f1b2178f19433cee6433529b00b92994bbc9564bb484b2a988496a2ce468e745733b58571436ce7a436531723d93152d4cb522cd5a8312fa1595eec6c6a0b53572409355352c8aa1328d490aec2ba20f97b9698d14268b594b3dc95d95ddcf625b45717652971605697755c7cf626c256db3d396d9353cd465c7484335383ee2105a2f20a9a2d434c74e1d490d168bc8ea85258ef3d998ed080c65a39482015e5cf4e5e559af3af8eba39e8c65080e22e0804f1714598612e2c0ce18e8261135cd4613542033948b8a0808f1619682929028eb9669cf4e6c9595b3d3a7966c759136448f8e3df9af5644dae63de9aed642c8d606c590739f86522ce59038858d1d5d9cd0605348b328a88ea22c4e872b997650fac9564bba43639643630fb83ea2df804e3a1836163fd5ba53458fb534a47163dce7a39d82a163cce7e2978ebd63bcf4e5e3570b1b4970963ac51613c97cd639cf4e3d99aed638cc5a96b58df83e9faa0e19ff9286c9fe2868eb5636cc5a299a5ad5b3cf4e5b358d73d38f6666b56cf3d996cd5c2c6ce9079709634c94a62658cb28786b6a0153732b9847a227889a257a1dd076e1b208b85660768612013a4da0fa8c0e4dc86a1090c242477a1b29b458c73d88f4e94e58c330887e562fcd1292258bb3df95cd62acae6252a2bd628e5ce053589387983f9623cf7a6cd58437c29df680757e311d814d135c15a13557c390984095ecc62654f522f48b814d5d9c9669a441bb034890206e57239688f5a3d99b195c7c15a702511f23ca3d532cc37a7ea4b972e5911d210c84232c5707866a2da8c857031e98d695bfe61e25d469b2af8ac21a656fb2a68abe3c750bb9d890ba46d526766a814d1f8c93229080d205587e24d5513fa0a8d4605692651f8cd8224c8796702913e451911640087e236b81b9337ccdea0556132ee8bce3b050d323881b1083c90208347b368b87b23d99ad51ecc7b253082f65d990d21459841434d0d23d69add434c6d698088e63d89ada8a3895a6a098426b080d6055a2c29a547b74349611182c1261a14607181860a1ed49c387889c15bdc5fa17d87b55bccd3a94256ef0498ac95b9e4b63d38f6661856679df9689598e79669556473d6a555590cf663d6995951ecf6651e53333d9933151ecf5a51e563f9ba981d58ed63a58f843210d9eed58fdf7e822563b7ee9f9610f9e8d58dc9f627e8c1158ce0561299f0558bcee21a8560781d9eba109a025061cd5206155bf766a05622f9fc5428dd2e7ba88be7a44fef3fb90a156ec74e1d488d206c4417105814d552e42a3c8551752388d1540c9f6a10548f9648cae235538b2b5938951bc4c29f28f2138ecdee2fc8df52bdcaf63b68e3a) (ReplayFast.packedGroup 6 0x2ee8dee820a0627d8896a0bfa1e281d8c6a03f8bda2ff9dba7f3839618d85be929905e43e9eb22178f1a58580d2539449717691920cfdcd24ff8f5a51f414763489f6904413f023889d017c05e491849617b833d001c13e001814517bc94217b8fae16689c690ba1de9c6407305d807238a494377d8a55197c9422c484ee19749435768f4a572433f125805e2c092460c5a7922508fae0cf8e062978eba3b18bce534883a318889d381dc223eb8bf6202433f3eb8bf62c09c222ee880a297850266b89c60cf85a61e2a731318c9c687748232088caa38194192fdcb022cda78a3c889ba8b8494349184965f49ac11cbdd0e55b451b392985d125cdee017894e06c89622598de649180eb5f485da31080bb2ee80ba2c08316271a1de227a71a20e82c25348b7e47b858e38340bb2c08abe99a889e021820a1e2405f491805e02e80ea0bf807e3799c2298c80ee02a8496146465f93d996503acde65f480ea17bc59a1cb40eb70880ea250872d03addda7aa873e644a44297d40bb0178de610592465f49c2202e956e74694f502edc225f48bf66b08a5e31882f6786811a47c80ea8c7817602e85ee20640eb878865e22980e9318dc6626f4bf75f48a577088809250c5a63ae48ff271a311202c942295465f87888fe25ca0fa83a9ede83f80521f49e950c9d56e65295d5017d246017865e708880a97c83262018f750c9ca9201f8bba31980f603f8bf6029865a29b9e8a0c9a3b9202e64631c985e2029f91197d2460178dee01f88062ee8316318865d3a8e6fa6864c634c790d203d80fe02b82fe29b865a25b952a63e465f20180fe0bf81fa19748cb68f8f4a68c48c72948afa2704497712a0061259f251cbe78a6b0465f9e285d917bd28a8c4432f3ce9ed507cc85e01a89a60cb40eb70d9d2e7849e163e79e067608c7a2e6956607c88c9017d24601780ea06c88c61ee8a66316865e3aa8b3617b91e28c445ef140840670885ee1cb94f66e1956d1cbdc2278681a21709eea7b99eda7bb9e9231e8b9a79e838e126a6123e8465f31687ba2ee83161cba3121978f151cbdc2217b872e0689ece1cf83ba60648c703a805e491a1e22318eaa3ac859a2cd89ca3a894c23e29be631890fe0e39c0943fe00a7fd89a67d14ea38788eb22ee859a3aa89ca3a890fe319897223f8bfa0149cda6d150ff7868eb23aa89ca2cd8ea237b8c4225b8b0a8cb9855231d24687880ea1cb9e1a1709ec637b896e8789e1a1709f7e7ce40eb017924622988c6316a31e03a8eaa2cd9ac103acbba0c580ea1d2a3123c5da8a6b048c7229a1e203a8eaa3ac8ea21668b3627288c63c58f8b7818ba60ad4f173aa8eb22728b362c388a67088c6245e9c0a0e3a0027fd8efa0ad4cd393e9575318ceaa3ac89ca5309be21949b9d231c8a687880ea1668b0e7089e1a61585c22319f3103ac0ea1cbc26e74b9e1277a9e061cf885e557426f7e3873e97d94e613a952103adc2278685c270d9f39017d2462ee841670880ea31c8c622ff985e8c7865e09b859e2cd805e3dc465f8c487f25ba426f31c8a5a2c29eae7ae9e1a068811a6e682f601ca6f503ad2461059c2237b8cd21669f6e03a87ba1fc896a17b826e9e29cfe62e8f163e295dd09bde1a170826d17bdd2e7849e163e79e063c68c7a2178b9a43f426f0689e920e3828a7b5872e58f40eb2ee859a305a1e231aa2a625b8bfa2c2a56e1678b3661594c209b9572556955e558957638680e909bdbe22c28c6a2fea2a61cb95aa09b8b2219785ee4fc58576d19d2e7849e066158ba6217851668f5b470689b9a7b69e727bb826e6d15f6f2569df61764cd32ee83167db81b20499f821ee87f225a8c463349e1a1709f3a0689e927b3838e1cf963d334df961cf9cfe7e39f728a49b566d68cd17e5dece831827e82e5f8f537955e0eea5f57e0cbba8788c6a25b8bfe7ce9f7e7e083ba1cf94dd7e0dfde97d838e5395f7f87881a27a49ece7b6838e1cf8b222c798066029b36270875a0bf96197dbc95a7d8d7d21765f3b74b9e127609dea781838a1cf885e6025f3774b9e122179e057ccdc367b2dd2e06a80517b1dc227ab9eba70d81ae06888a625c9edd7aed59e55b873e97d5eaf74b9e1277a9e061cf885e68d5c370689eea7b99c367a45e1b7869d2e0639d4511dc1a27b6441711d84157aaddda1cf99127b3a0c6216a0bd7a5c1a209f4f9f3e79d2d7a3df827b295dd786c1960689e6145ee11a8478c7a786a11e45ea00979ecba63be9e6f0689ee55f4cb36169a789146c51a5f452db4b6996177ece425348ec627d8c113ddcf768709ac13ddcc722029f923dd8f6e1459dd93dcd86a6068f726195ddb67d9a65755d06271541c70f0838e7ff407302c8175017c05e7609e060e29dea167859a1608ba67869d5601c9dd9017c38e0eea0027fd9fde0178b9a167859a160a00a7d19fda2698efa0715df71678b35764d5ca3d595d575fe5863d0a4813dbd5da5728f6e57558577558ba67869e0626998555ccc2e6)) (q (ReplayFast.packedGroup 6 0x2e815e0378aea182840a81f8b128208d9a0bf9df603fa06276e89424414b132ba92d5102caea71d9c727dc8ca22cd8bf2355a68a3928d09037c15e02e81220178aea3c8941a1028df6259941a2ba8f221028df625681b28a38ee22cd93a62f3a2923018e4a878a07681f82fe77d80fe8189dba23b8e9a037440b3b68dc68e19c8a07cc2f64a3415f02e82fe0578122820805e07ca1c20bd840a2c4a07e2d88fae7aca1a25499f092d8c1f28208b1281f8d9a1cb840a0bda1c27aca1a27c2818a76ea44281d885e68d89c33d39af526fce2a181cf463d89695102c1f2820840a477a07e366840a87082fe35885e22548c0603f876e26f41f382081f2270a07e3668605270caee2fc8bba317860b9a28d6107ce08210281f2477a07d07ccd9a202415f02e81f229782f62bb93a237d8966256896a048805e8689f0a057860a2708e7e46449c31c589c1182dc7271d840a4e98ca61828b6219489c35c2a07107cc0ba4e88df6048a07e01782fe2bb8966256896a8209246878a07603f9dba1f489c207c8e8e3be9abd270ca4a27041f3822a62e07c53a302e94a601743270c98f5a4e854a72bb97c6371a1c217b92452c4cbf2178841502ec0ba2c494a554aca66464552731880fe81d9dba3e8c10a062957902ec0ba01781223e894a5548c85e1d94fa397c84167ac92468208fa2232885e23fa07553ce6fa6ac40bb048805e371a07a82094a64918c5a318a076214a5f22328cc602e54e70e09db9414d0527ac54a70179f6271493a551fc19a7c254370a1826a287541b0c5831e10253a71028ca65f045830c594d263e91ee16053632179e914b7c1ae7b247ab1ea836d048c05e4b781214cae5b629552df5f48b064b5cf22327a7c65f052cf3d698654a2d28a0de83927eb528b7d983aa7ff51f3590a50d143d3a61e244e7144850e13950fb43e9b8671e50fb6b794f53e3c4060fd48c72d2a3f5197cf8e67d448b3da9a6d048c122017924610590fa47788c619782fe87082f61cba1a2786807e03b80aa12289bd45ecf4655d50fb491917a43e51df2fc85e1464d2d63b1517b2eea21d43ec80a231cda636ba109048c05e04888c62c09246105a79202e8fa33298f8a4a6a7a61004f9f54c8f4a54944df1378cd24b79cf1137c14e3d984dd3e2c5a61668eb9383d4b23d294a5231c41649181220178e0e37d88c62558ca635a8f772998e39231c05e23181213c5cea21d69661231d2462318e0e37d841635b8f160bf895a0bd80fe91ba1a27869c0a0719d523e79d828839e0d3c5d2468788df6232896e8fe8f163dccf6653c4f173a89662334875a7b6818e7c54e0f371a1c23318bf21058ca6491831647b92460c58c4e1058ca6371a1c233194d22fc8b7e3c5859a99a85831608e0d3c5cebe27d90ce0af4e9f39f865247a4e3b4da859e8894e071948eb9331d2ce0bbd4863d3a51d08cc2320bb4c033008d692d8cd6a25b8a5e4da4123048805e2c085da2598e3a226883620e8d69122cb6206384892d8dee20e49e91122df1e0e49efd09bc26e7c184827bf426f122943506bc1ae0689edd048c5da01792462bb97c617b8df625682fe03fa1e22c28416329812691b8d6a2d8826e91f84020489e1a0419b9a7389cde733957a6d5426f1768aee331a35605f859a786826e7ce4cc70bd85d917bcbf22ee8c690c9d5763d095710afe47e3298676331419f70e9e0a0679d4507cd32a35a405f07c83260af805e49185ee97c832601782be07c82fe3eba0828218d7603f9dba4418e2a6cd80ce74345ef3eb8bf63eba0828218d761819ae10c9c2be2c482be01792465f485ee82041f30c9a5f2491805e0af83262c48a5e0bda1c20bfa0828218c7a35d8e0607c859e8218f3a81c93623ad41f307c9bde81d4e0726fa062250a07e6f7a07638185a67d4a5c638a863a0939a5a76e88064474e2b5a38f4e5b54e07818a08a3af8efa39f96d65ec9a752c4e5f26b04a575018f6651d49430f1839a76e9fce208c07e94443270af805e820a08635d92460c9a07e61782fe1819df68188e9a2089865181c2fe76ca08a3dc8606208ce9a69c863a5b44607167a06117be08635d9d7d0c9c2be017a0828218d7649186060bf8aee31c8a5a2c9a64676e9eb25f485ee3dc832603396ad181c2be017a0828218d7618192451edd1de18446077ac85ee6bc8f566b945ef217885a81d9bde81e42bf4918dee37985ee0af894e06c80bb3108c5a02e42bf37985ee4918dee017a0828218c7a35d9bde81d82be07cceaa166a08a7d49eb23be81f10afcde631688c637b9bde81d8bba0c589428188de63108c5a37ba08671c9c7625682fe2bb8a5e06c80fe4649dba5a686067d482be10581262088ac9181dc7271d824e26987b682283963ce8e9e7f3a072181a7fd250cdee3799bde81da0827ac97d221788cb63988c917bcde637b924617b8966253896206c80e917bd24637b805e17b859a7d49df6176896a0bfa1e203fa07695b859e76e969a269a08917bcde6) (ReplayFast.packedGroup 6 0x3ac3162c0a7922ee80ea3118c5a12541070178b029c980ba23f8106258889a2258de22ac8aa62af8ac220e8f220b089b68f087ee1ff80a63008a1d041c0ba01788fe2fd81065b949b72ca96e523fcb02377889a2258abe2b08f220b08b6202288fe17641072ca8526041437f4b58ea1041ccca041a0c20df9fad23fc9c6a04475f83d9ff61329f1518fd1ca35c44cf7829d2e0649d45037c0de7fe44af529a10e7c784ce836440b49a9e1503ecb9e23f405f26d805e03e875e3728dce102a4b29198cce12ba0fa014a0fe7b79f1a3e8a0e912bc81612b863e32788ff83b87d6781463f20584ae2e78c9d102c9b601780fa1d78dca3738d6e30e8406116840a01f88fe83ea0fe8129ffa18fa106167a0be0e696e518fcbea31f8b863a38efa85891ba470a1ba46b863e30a9f1a1ee931d23fc8ca12b88fe17644af12ba0f212b8c2d102ccce10296e5333c3161d28bd2023a1e28c4923e293820a863440b1028d492c3cb9e60a440b205840a2c38c9f6839a863df9a912c3cb9e2c3a0f92e7c7ca1f39e0d2c3c0520e79ff926dc05e03e875e11e89b65b98c0692c8ca63728dce0cca5060db900a177802e359869a9138d6926dc05e03e875e5b9875e3728dce63788ca2c3a22226d83862169fb12c3e10a2169ee129ccd0a26d81927c783867be49b779f83867b847ab19483311d7d7d22c18f22327a7c6372a78a11e840200ba3c297c860a92b8b29041c7aa33240fb03e97d203e8b063c88ede2afa7c62cd8106378a78a11e8eca100954600ba3c21d7836e3038b1218285a20cc475f2ca8e4a18243330cc9fae75a83c67e643330cc83ae0ec9e0d179d7ca3d997cd0cce0c20ed9de9050e10e81384be7c7410701780fa14f84062c18f223b68ede2aa8ab69f18b368e18dde92f95ba9e2847a0c784025518c524f681069fe91f20cc89b650685a2019860a2cda78a3b28a7233381423f5a1c62dc87b21798b9e1d7a0f129cdf36884a5f526dc70a1c4823e0bc93f226d8a711eac39a0e19f99182d64658f43331829e91057deea7a484b27a640fb0cc805e30e845a17688ca3c588fe03e8dde12b815e83c40fb17688fe3c58de232880fa3c585da3558fa62c3a46a44191de299a7ea1ea8819355c07e93680aa9158e392c3cf161768fa62c394fe39f952a3834b0f17683660da801a3dd8b0d03ec8ca176a4fe4d194fe3dd80fa8788e29102cd4a10293628004ca30488c7b07f8ca130ec53e017415f37884ae0578c2f2159ee5114d95a598440b3529f360e7a10a2179ee10cccd6e017840a378847a14f840617683324e9845293594fe2f8ce9e03f44533c588ca176845291a91062f89e0e9cf9f1d2f8ce8a4e88be27be818a75a4be33a28b92911905645d8c2e30e8bde1ee91de78544532f8a10a7eb9e0e7c79ee2062810a1144be33a293a25298c7a0ed83b26d69b567cd9dea17a83660da8372990801a02f8e7a2f88a661e04c7b6fe9bf67ec9fb67be9d6a042818a0f1805604c9f9a3f885ea3eda64231e8eae35554a750683b67859d461339e01506dfb67be84ce7e853a37ba9e7e4e89d2d4e9c8ca176a4fe02d934653f817a2d289c625580fe1df8e2b7cd8787383a46a58791050ccc5da3a28f162328e2a1e19ffe8009e928019f662178bde0cc9ff676087f6020a34a03f47874e9878538ac5da3a288ca38a9ffe8009e928019f662178bde0cc9ff676080827114e2b1768e8a3c581fe5068e2a0e19fb61319fa1506e10e131a0d938ad41a1319fb638a9ee9506dfa238a9ed54e8cbde0cc478718287864e88e2b2fa8b9230ba3e29114b2b38a8b294e9c7860e193a384384ca7c74e2b38a83860e79d694c4d3125c652d73d394f10cccb920eda5720cc526b766833a7514b0f25b8b0e38394fe29ba34a0dca6422ac8b11383d26a38380da9be958549ac0d6033a6fa5a7520b39f85ea3b151df25b8b0e58794fe29b837299851076188f666084fa77669e1612f9d453c5dcf23d38f666574e2b7eb9e0e0e09ffd355cefa2e99fba0eda1112f8c98a2f84d4b83b9e060e79ff5328cd4a328a00612aa055352e04283884b27fc4ccb7ff9f660ec9fdd328c4c612e9fc531ecc7a3328fa62e79fad2c4c8e248e896d250cf161d69959102c40a11e47877ed84ca7be460b7ba84ca798447b11e9269102cdde102a0fe7b9860a7c881927a38c4e31688ca215a0f2271877d182cdde83f9ee617688ca3138c5a215a0f21df87864828afa983829e0b0440b3778942328840a1828b11102cd6e10288c9342de920649efd102c4ae216a40a7ba9e7e74b9e627a48c7a1024ca337789428409faa7fe8ca203784c607fa0d5328d7da0e088ca782a40a12b4b1304681722c48b6331685d92c4c29e17688ca31384ae6e08afa1df494373d860b00685da2328c4e316878612be6a621688527b6440b0e08d49048c1228019fc612f9efd057e10281284be12c9f1a1709ff9048c12212b84b27c9412381584ca7c140df84084ca7c6405f0178122))))) (ReplayFast.packedGroup 0 0x49703a97d22c0889a2b082c2169859a3ae85d9))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(1,18427031855117),(3,55399466),(5,276136600307031751799606276),(8,26882151046),(20,14315832778760),(22,1893062500639052809),(23,16593128101948),(24,8599305172590600),(27,2001853407536357385),(28,2272956331818531495562),(39,8354807868908204),(46,31734194236),(50,9857475144854533),(55,4294756621164247087),(57,55407269),(58,8495682801474213),(62,8176261616931388),(63,52506761),(64,19662509981209),(65,8495681578289212),(68,2002345645007969798),(72,8385585185585199),(73,27702433451),(78,39916105),(79,8318657665518213),(80,4295601320978577455),(81,32002907853),(83,88108),(87,8385585164082700),(90,16383070518923),(94,27693751942),(95,54082703),(96,10106035520441366),(97,4349895001157473414),(103,7328125829538321),(107,14301717078537),(108,105667),(110,4902700982944932366),(112,61689481),(113,8174189823676937),(116,8601641915870372),(117,6561611423455139883),(118,156188888824558804483974157896836),(122,4511953607518947994),(123,17419635624613),(124,59089091),(127,50160271),(128,65383065),(131,4262747667444241),(132,2784586084132881),(134,59090640),(140,1792762621682010100868),(141,93843),(142,17419645338285),(144,1182384330036077824388740),(146,5912387393178317335),(148,19248976242696),(150,9857680237408788),(151,785376304128700459016),(153,31854777994),(155,5992769762910767),(156,24869933700),(159,3840053633884173),(162,54099599),(164,17131724417160),(168,4367980190405057186),(171,27827715723),(172,1118157802722487996950),(173,4547101556921633296),(174,566865534806482019595142283),(175,8424898378167467),(178,10492578945065515),(180,66422459),(181,8458294943588881),(186,8318039591262733),(187,33881687648),(193,6407961430483495),(194,7335878853892539431),(201,66187280),(202,24873603718),(203,25530497036),(204,8175440755718185),(205,20079519484420),(206,20493313791503),(207,65126595),(208,60115500),(209,16798202291372),(210,4758337853920645636),(212,10351222040580135),(213,10351221367918095),(214,10351222039006726),(215,10351222040579590),(216,78678242767141770455531385930720388),(217,47795846),(218,60386471),(219,60378758),(220,52260007),(221,30917873286),(223,33881690184),(232,10492577332614666),(233,8174062588158505),(242,2731128867670863398920),(246,10488934797694474),(247,17074701262888),(248,10492233332577802),(249,10492234943190538),(250,2337935146644851229858),(252,25009673866),(253,31455795371),(254,31452124810),(255,16105367230090),(256,31455794826),(258,2752858284947670063112),(261,61956266),(262,62759601),(263,16867991824941),(264,15966583967789),(276,33881696340),(282,46224548),(283,23667496100),(284,108180),(285,6900817919746569),(286,61953188),(287,31721605164),(290,8881871199191104),(292,10351223251427879),(293,8495681589320357),(296,61186737),(299,1126066473751256128052777),(301,7433265167522312),(304,31858448555),(307,7328125829521928),(309,5443132183260451345),(311,33881675825),(313,29647405),(317,16522764386865),(320,63002673),(321,8742243157729345),(323,2309958116912689132676),(326,34021433568),(329,52523657),(332,4330717656757084688),(334,2001606773200131081),(340,4511425704497862283),(341,21035958691346),(342,21043475934259),(343,43321900),(344,21043475932690),(346,14680278365934618),(347,66447031),(348,5174113714444189198),(351,16655125669522),(352,605641024690673104713778341),(354,66450676),(368,61165199),(371,31452124815),(372,1135521152922279992716950),(373,7588217796536585238),(374,66187488),(376,32275025067),(377,58743848),(379,17074569449637),(380,16455825729186),(383,25682597543),(384,32140284616),(385,33862771224),(386,65126440),(387,33469329055),(389,62771889),(390,8670293209736358),(394,17349582608037),(396,12527377609257),(397,17066897732136),(399,1025761565116072203268),(401,8882980645827137),(402,25684168335),(407,17350657106529),(409,16317849118379),(413,53310635),(414,8670639898856598),(415,23376050819604),(416,8705408049162376),(417,4006951489216804523),(420,25550480554),(421,529828845200978394488836),(422,27296102066),(429,8142874722520726),(431,32275027111),(438,12806291750975),(439,4511848055746156715),(441,33479302861),(444,503892537513942713401881622),(448,1549749397164411139404305),(455,6489413230045743144),(456,16249124653733),(459,33885839376),(462,221977),(464,600638190227451559449),(469,30254860821),(471,4294334408696035375),(473,1804118820301838858),(474,11406619797654020),(475,8174891275718697),(476,63037157),(477,4403973252630029006),(478,17413998744772),(479,15696548434117),(480,14595962014340),(481,17347425415177),(482,15696547383940),(483,4457805617201508002),(490,4493760600897255465),(492,28507678796),(493,1163494810061402775557252),(495,3885168428410611206678),(502,15420841304653),(504,3981272690733585),(506,4439755275991616150),(510,16383207117454),(514,33888002160),(516,16315023723145),(517,15970888681608),(520,22457692297),(527,7755158359740555),(528,4512095310435940013),(530,32131618447),(537,1071499419523797518348),(538,11688643994617868),(539,2038869295147262478),(540,46226083),(543,7081983121665035268),(546,4403690527253647421),(547,8177296161661481),(549,31730014916),(552,23801450149),(555,22967089928777),(556,2996110820121608),(557,6020684891277516305),(559,20218437193225),(561,32275024590),(562,33881692236),(563,63014542),(564,16383207118022),(565,14321487285390),(566,16383207117966),(567,16383207115918),(568,16383071587470),(571,8175442374234153),(574,31854512684),(575,8495682801474225),(581,4042410656237130256),(586,16520107311697),(590,4403832719413408364),(591,8318019688487437),(592,4547524319130194501),(611,2805926620675386121741),(616,5316783586016496644),(618,1154455548531271038495),(619,32812922551),(620,11970670340647444),(622,32935873173),(623,33885859864),(624,8882981850617921),(625,127701),(626,16796599290004),(627,8600133716494996),(629,51199119),(630,4902736579503858184),(633,1750498178957590033),(634,15207769473322006),(636,17209454072986),(646,33484296343),(661,32271074928),(668,2142818482708957647377),(671,1089945952003782355985),(674,4903334301642531342),(675,11795160795485210),(676,223),(695,4186670920545378345),(700,8601509584806606),(701,66447061),(707,562001294089973856766031912),(708,308823616131027814758550150280),(713,30256771280),(714,8174203805136937),(715,2182315153502777873),(716,24202299088921),(717,66447596),(718,33484810936),(719,4185542257601958439),(721,10281058111080964),(724,17418840563884),(726,16524537583779),(732,129749),(736,8600685085300936),(738,5047132279674252305),(741,11581713253936136),(745,8601222872594440),(746,17074703682725),(748,8883537141147848),(760,17143544230025),(761,9432437527678468),(765,34019056328),(781,51726893),(783,213845),(788,4367979984651125922),(789,8918784316895394),(792,33472744101),(795,2237308258629996581),(796,33349030600),(798,4293666183745140783),(808,8386066765084719),(811,53303467),(812,3752770632618889767),(816,8882981849825325),(817,66175171),(820,33881620496),(821,10774465837557287),(823,4367980190407951522),(825,4566173758384342178),(841,17349582624940),(843,33604335282),(845,22967492581902),(847,33881687673),(851,22962927590929),(855,2217651986957105928773),(856,63037134),(862,16524544678060),(863,10492576661261834),(871,8390129546748476),(872,199475),(874,27677982760),(876,31861334693),(897,33484296375),(905,5282166642213679656),(912,4566420599288202402),(918,8918513877615778),(928,2001149307240846345),(929,16591646725293),(932,4349893976151122568),(935,33483494071),(942,33484296376),(946,32936921749),(948,99886),(965,66175022),(966,22279759104525),(970,8918789691376802),(987,8883536467648528),(988,58753585),(994,33481116309),(995,31455794733),(997,11440149525961220),(998,7586881547922321928),(999,33881611280),(1002,17280321822925),(1003,59087561),(1004,63824111),(1005,208749),(1006,26671762928684),(1007,1938375791358481),(1009,153353),(1010,10311773026261513),(1012,201485),(1014,1913118077396995599),(1015,207629),(1017,199439),(1019,156431),(1023,217873),(1024,221969),(1025,7753915220167812),(1027,2092913038010362900),(1028,17143019446473),(1031,2310120247737564354731),(1032,14311925769224),(1033,571397925437635027226861060),(1034,14311925762056),(1038,10102389892739120),(1039,221983),(1040,34022485145),(1041,8917757425976482),(1042,17066897736249),(1043,1196976444633620991269508),(1044,6202225922695185),(1046,1071787896534285455880),(1048,203559),(1050,524930602805904386298886),(1051,5318266220830557223),(1052,217897),(1053,1876493624525727752),(1054,19662509981206),(1059,196399),(1060,171823),(1064,5304618468047348236),(1066,34022474423),(1067,203571),(1068,204595),(1070,3100010634031633),(1072,215863),(1074,42810511),(1075,33081648827),(1076,62490254),(1078,2301077688738366981282),(1080,8670640303840903),(1081,8177645703238280),(1082,188203),(1083,1750392832935080982),(1084,4566174034208326818),(1085,38400704026),(1086,62971953),(1087,4402420800562690086),(1088,34022468244),(1090,17419646114477),(1092,32274994855),(1093,215881),(1094,16383070510219),(1095,4330647013131848256),(1097,213837),(1099,1948973774624793100),(1100,32405564111),(1101,16524806543015),(1103,4157194558529041),(1104,217935),(1106,7826077119501962),(1107,34010913435),(1109,34020367035),(1112,14539266403634198),(1113,5984763572326273548),(1114,576978741138354081641489),(1115,14539541818414106),(1116,14785832423035930),(1117,208745),(1118,33852522512),(1119,25012295335),(1123,17142202322585),(1124,17144228196517),(1126,7155734524663464994),(1127,3176526907431739439),(1128,7335878509758284834),(1129,17418428455586),(1130,211839),(1132,529875341137308366412297),(1133,21310432104985),(1135,1145021352219998379661474),(1137,15696548432516),(1139,62773993),(1140,34011454125),(1141,2254834587440967422636),(1142,1016519721563463126084),(1144,64073941),(1145,203637),(1146,17144230548152),(1147,8777776389260450),(1148,65126446),(1149,4439367835568378503),(1150,1750639122602799624),(1151,8177645568496324),(1152,16040145817797),(1153,5851894030295593),(1154,8776880609914535),(1156,13483184410629134),(1157,7825802240273545),(1163,17418433164844),(1164,17410903067268),(1165,17419511114402),(1166,8776878598490248),(1167,30659676804),(1169,61956260),(1175,51182177),(1177,34010920492),(1179,34022482605),(1186,8174203785208361),(1187,54625950),(1189,8918235100058308),(1190,53815435),(1191,1948551218563944980),(1195,17281535285933),(1197,31730014915),(1198,4512023977606608043),(1203,17074671878696),(1204,23130361487),(1206,17074701262894),(1207,7329706377503249),(1211,32408182473),(1213,20081805642249),(1214,8776328017920084),(1216,7047752504058377),(1217,3418182885061137),(1220,8880639217523727),(1221,1425851497190273553),(1222,25680486025),(1224,9856644067895313),(1226,2236387737540340319906),(1227,15835324567191),(1228,30107533864),(1230,4006951487739353259),(1231,8390129538359856),(1232,2143357926889411850769),(1233,60378767),(1234,8777846453801656),(1235,4402421487757451276),(1236,34016178384),(1237,3664613341934097),(1238,896327513966534466572),(1239,4259570595923810318),(1241,3753480931387678761),(1242,17143556845752),(1243,31854777999),(1244,4259329128054479530),(1245,58820209),(1246,17140191948447),(1247,2208392868297508214415),(1248,57747595),(1249,8458008250325568),(1250,23380213668425),(1251,34019049118),(1252,4547101271830858304),(1253,1921996996149471355400),(1255,17350649751616),(1258,4421872182921302540),(1261,22992723590),(1262,7895344994361928),(1264,7191366691199497),(1265,29976777773),(1266,2338043234479824012450),(1269,10102938835628561),(1270,2338007347317143078050),(1286,4294123165022445092),(1288,34022482476),(1292,16522790367856),(1293,8670639495393929),(1298,16791219267629),(1300,17419511123640),(1301,59091651),(1302,30254925989),(1303,2181820919266419214),(1304,785105595571998831121),(1307,17415604361387),(1310,33344800321),(1311,3175535892848714249),(1315,8423386415454379),(1317,1984368424414622225),(1320,8918789685593241),(1325,34020383276),(1326,7049677486718473),(1328,55617552),(1332,8777913827689634),(1334,7049664031629321),(1337,3175323341894733349),(1339,293080321850639226738347076),(1343,33481125529),(1344,33484296391),(1345,8354737942796425),(1346,16798885462741),(1347,25683377307),(1348,5046604515971968017),(1349,7332601490135211),(1350,17072546183800),(1352,1967092831817308682),(1358,34022474427),(1359,32260022326),(1362,4565961478006462090),(1375,211743),(1376,34022464173),(1390,62496963),(1391,2715964798449518404138),(1392,66446053),(1393,2093335253306581512),(1400,5353049675538953),(1403,13764313231369),(1404,3716535675418321423),(1408,215833),(1409,6908254392180781),(1412,8777844433973413),(1419,17411173078170),(1420,8385581942858287),(1421,16386434642598),(1422,16791217694765),(1424,33344750126),(1427,7258430177813007),(1430,1885177189232777915416),(1431,17418431854124),(1433,17347412787224),(1446,14595412502537),(1459,17347412787736),(1462,8883524629201432),(1463,33481133752),(1465,66175016),(1466,59091664),(1467,2309849960703451027098),(1468,17344989553263),(1469,2051487105161051336359),(1470,66447563),(1471,4331844944100693134),(1472,16455415993031),(1473,2784866608102929),(1474,24469078591),(1477,8739901728104975),(1479,8742244632796225),(1480,33344825428),(1481,1750498179494460945),(1484,30114918543),(1485,16517680390207),(1497,32408705580),(1501,8742237385032216),(1509,8882975676596766),(1511,17144223945273),(1512,1551520861901215186039304),(1513,32405565645),(1514,9856648229432337),(1515,66447547),(1517,16524007018663),(1518,1533514917451936273),(1519,66431641),(1521,32405567689),(1524,66443429),(1528,31721608236),(1530,4566420737120361122),(1533,3609428950698435081),(1547,31721605165),(1548,63005229),(1552,4293630996130062383),(1559,65134816),(1564,34022746337),(1565,2092913033848825864),(1566,16524813635749),(1567,1804294742163609613),(1568,26887400073),(1569,10314249611252740),(1570,2784589441151505),(1571,4548369557966078017),(1572,16111004374693),(1573,30256767177),(1574,16383207119558),(1575,66437845),(1576,34021171756),(1577,1750639122602799633),(1578,31734472397),(1579,30256767175),(1580,8389372021939914),(1581,1425851704154010129),(1583,4367838968524921506),(1584,3027304756852055626248),(1585,33885896769),(1586,8670640303853206),(1587,1587452352362197524),(1589,17347420652086),(1590,17143550546628),(1591,4186670233060145193),(1592,8777499089408708),(1594,3753903139802347568),(1595,17347414360606),(1596,17143957909687),(1597,4494292362021395106),(1598,2300969356057775796386),(1599,4494292155469242530),(1600,1192254240421764630403226),(1601,65383095),(1602,14320815146638),(1603,25012288575),(1606,15418152484383),(1609,27678531136),(1629,4566420392583453346),(1635,13448829772528687),(1641,8882982924363841),(1642,34010920621),(1644,8599510254410288),(1645,3807524265697766960),(1651,17072543793210),(1657,2328115997152212191802),(1675,22962928652814),(1688,19733113246222),(1695,10103418794548232),(1696,12885122160547343),(1712,66183392),(1717,4294759441364491396),(1718,6554748382093833),(1723,3753194564818591753),(1730,7586881547914192913),(1734,8458430507155514),(1737,2143574099672466469393),(1741,26860335625),(1742,5174431198833309215),(1746,4042698398648797760),(1752,28671613377097),(1754,7444104398663094806),(1758,29976774701),(1760,8213104414526106),(1763,9432437393461764),(1773,31856085641),(1778,4295286040600321071),(1779,4006951485856107151),(1782,2051487104609281724054),(1786,4866742897996469257),(1788,16247773284397),(1792,7858231651104809),(1793,32132915855),(1795,2805924439038158183945),(1799,7858231926880297),(1807,15695472822345),(1808,7825389253645962),(1811,59084937),(1813,10351839843208710),(1814,13080352028720),(1815,4185826481357738533),(1816,3535613033972004872),(1817,8175436977693225),(1827,33887993896),(1853,61165190),(1854,17350657417929),(1869,33479309520),(1870,3428939867694849544),(1877,13975830168358406),(1878,64078549),(1880,6203878968185385),(1884,8883330312688812),(1885,16593392080073),(1886,66439877),(1887,17350657163376),(1892,17074701262864),(1895,4294123993434185224),(1897,16796599294612),(1912,27971127435),(1918,313802034176543690432666750114),(1926,9776435061265),(1939,16524545215688),(1947,8310941582369289),(1949,39917193),(1953,8174891812573229),(1954,17144231325849),(1955,33887993872),(2006,4402421487757457456),(2012,66443419),(2013,23666968621),(2020,59093200),(2025,3537025986808805417),(2040,3429221056229695017),(2100,16929735394966),(2105,9892312562014216),(2131,19662106279450),(2132,8319469927309884),(2133,4566173758381447842),(2135,16317162804901),(2137,147225),(2141,4566243645827679394),(2142,15489719176334),(2143,27836912270),(2144,11757088459218449),(2146,181077),(2148,2198914543412146101777),(2149,16589230019214),(2150,11757019470249489),(2151,217929),(2152,32132906127),(2154,4511425704489997978),(2155,8811378329081483),(2158,199467),(2160,65389264),(2162,51730597),(2163,9436912354597380),(2164,203589),(2165,24202297252425),(2166,29712021170),(2167,28506688165),(2168,27432946341),(2170,30646815364),(2171,2237519157361923594),(2172,16593392079502),(2173,2127673134846066193),(2176,978832084474884268047),(2178,20080191621636),(2181,8354875116201114),(2182,1192254240421764630419610),(2185,17143962128088),(2186,199463),(2187,33484271767),(2191,558052381718727142157326),(2193,13764335571590),(2194,271158736221818028792484868),(2195,34022471867),(2196,211791),(2197,13081841052814),(2200,32797451427),(2203,63292105),(2205,38401752601),(2206,1570163696784568648766476),(2207,34022477977),(2208,16592989691590),(2209,34022469815),(2211,34020377289),(2212,8918925657080994),(2213,14818675486108680),(2215,19662099985433),(2218,8706511870202504),(2220,17144231355081),(2221,16864779538629),(2222,1533938094001367048),(2224,14536653850295825),(2225,16524537583269),(2226,3026854291336740506632),(2227,8142873914863257),(2230,171807),(2231,13764333998724),(2232,17280321821380),(2237,34019063995),(2238,2300951271014707333256),(2240,38401764895),(2243,24202298038801),(2244,28507736741),(2245,66418293),(2247,32002907849),(2249,16864778488452),(2250,16247379040923),(2253,16313948932740),(2259,19660086717457),(2260,19661164658193),(2261,57767572),(2262,3753896878814827068),(2263,47270111824),(2264,57750549),(2265,4902736167321215502),(2266,33612203679),(2267,4187377981426866377),(2268,66450107),(2270,30255718603),(2273,66441957),(2274,3500820990655270020),(2278,16593130184815),(2281,8495405637407368),(2282,1811208445866451172360),(2283,927338724283623000257041),(2284,2236207379969595496098),(2286,8213862748890262),(2288,39129734),(2291,16522770956304),(2292,6196578976277004),(2293,11759150178277902),(2295,34022726317),(2296,185125),(2299,2338025255404732766882),(2300,33484286660),(2303,3735817413582200452),(2304,4902736169602916878),(2305,32126884011),(2306,31326309001),(2307,7330466055092269),(2308,30255718093),(2310,4566173758378302119),(2312,6203733590430247),(2315,53818516),(2316,31328406153),(2317,16592452820682),(2318,34022468292),(2319,2021521471400058893),(2320,14389802781321),(2322,31856088719),(2324,1425851497995579921),(2325,17140310936708),(2326,17144228180121),(2327,58740752),(2329,62738063),(2330,33881608208),(2331,32132126375),(2335,32126883471),(2337,61165193),(2341,3500680253165605508),(2342,20218434833935),(2343,6489096157701104168),(2346,5299826304730288167),(2348,62738057),(2351,16661581514919),(2352,29574908570),(2353,58801301),(2355,26678876468268),(2356,15414401990686),(2357,47795849),(2358,60378761),(2361,33318797358),(2362,4902735617424890888),(2367,47795855),(2371,33344749614),(2373,30917873289),(2379,21799390178355),(2380,16039725567108),(2381,34022468283),(2384,5280754788997532676),(2386,30646815369),(2387,31317904009),(2388,19662107328025),(2391,61172903),(2393,25684168350),(2394,25009673893),(2395,30254925972),(2397,15349590615207),(2398,17205012544666),(2399,4295746193206367394),(2400,33603536538),(2402,4546887279372411407),(2404,32123213455),(2405,33349025838),(2406,17344982457408),(2407,8883532681478184),(2409,7895056149420608),(2410,7895344989905472),(2413,4367733418503521393),(2415,17415879103675),(2418,34022452889),(2420,34020367043),(2421,16517127503926),(2422,2093475990794936844),(2424,66447515),(2427,32808217284),(2428,66450156),(2431,66431675),(2432,34022474448),(2433,25009673871),(2434,15973171958408),(2435,41492101),(2439,4331844943832257678),(2440,26887393924),(2441,1750392831999753745),(2444,20438651524),(2445,17349582638796),(2446,14936870577318),(2447,16311525660298),(2448,15284770008231),(2450,17414535352517),(2451,31858448010),(2453,21243958409),(2454,8668436978551961),(2457,5047132831447527958),(2458,128660),(2461,57775764),(2462,10105484690102798),(2464,14680278366460442),(2466,30256766665),(2470,4902630614198654984),(2471,15489718126728),(2474,1425851497592925201),(2475,66418324),(2476,16315023724741),(2477,17413459768981),(2478,11971017158466116),(2479,11757019469455886),(2481,8808968038726810),(2482,22455852682),(2483,20075359783428),(2486,17349552931377),(2487,1984404021099373064),(2488,5911824375046506504),(2491,65631907),(2494,33875345992),(2496,8918858940109978),(2497,298910405483810527054027113626),(2498,7442766772962079761),(2499,31998188233),(2500,2142997639541859570193),(2501,14538715573272081),(2505,16593127055053),(2506,31729223828),(2512,3718009644050841617),(2513,4902735617156455436),(2514,17413587686564),(2515,14110350187659),(2516,57750661),(2518,19662099984910),(2520,9857678891561489),(2521,1750639125022396953),(2523,3418735867608593),(2525,8883536440377872),(2528,33482459832),(2530,66443412),(2531,4566099943175020568),(2535,62964240),(2536,57780890),(2537,53835412),(2538,8494579525980845),(2539,66447508),(2541,8777846451187913),(2542,33468270233),(2545,66443451),(2546,33737496747),(2549,32400841389),(2550,32271036968),(2551,33349025832),(2552,31455794831),(2553,25543126158),(2555,19662106279438),(2557,20080190573060),(2558,52500105),(2560,10492441101620746),(2562,8460567284127789),(2564,16040144767620),(2566,1197059743353617554960546),(2567,8918789685604002),(2568,17143555274959),(2569,8776879538801800),(2570,26266698544687),(2572,10463783487561),(2573,30646815381),(2575,27020857723396),(2577,32271032366),(2578,8388201361776266)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28270,get4 s28270 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28270 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x376860a6378a72041409f01781220278bae017846285741071978f5a122409f027837a6b0805e1538d16048845e2eb8c9a54195ba36d8d660418c7a18f410726d9ac22488105153c37a2e1809e0178bae0488b523128e7a2fe854e1408c3a03f454f153837b2e1809e01781223748dd656e877a31e8c9e32c8d0690288ca7e988560de4cb3327805e3268bae34a8c4237495ba326831e2eb8b7e32c8a5238c91e132ccdd290c9de20994c9f0178c9a0c78bae37495ba32c4b87017985e3758b86027437b7ac9e920de9e7d2e1c60a707805e61785da340814e04887ee2cfcb062cf827699aa6ae4074b3f79d82651fbdbf671c84366e6409f2cf809e1fb863d2d4dac2326831e3488b524ca8ce52cfc09e1fb805e3748b3e34081ae91a4b3f2cf809e1fb81220178c9a0c78b8633f8c9e91a4b8737495ba2eb8cb234a477b316805e3748bae326831e5b98cfe48d8eae6028f7e9ac98128d69805027cb3e0178bae0488c9a0c78dd6117a44a0278d1e4348b522df8c4a2fe8b860178122326845e3478afe51b8cae099a5361de801e1e24ccf3b886dd06bccce363a07a06b9e09363c1a606a9db9333deb206b9d2d327cc9a0fe811a3324b3f017985e37587ee182448b3d995cd057cf6e3dd412305781226b043df01f8ccd048cf8a122815e04883de01788760288cc601f8b3e30bc07e2f1831687aa45663d91912cfcc5a03d448b0579ac2057812212289cb07196e521dc26e3c5448b05781220f7805e3e28dd231696e60df8c2e1668eaa3ac848a34188ca87898ea272845225090fe0e39e05122c59a5b9814e87298ea272865a13f845259985360368875057c1220f7805e3e2815e122807e1608f8201fa27e98c45832f18d0287a448b0578122122863e071cb3e0719fcd122cf8a0f7805e3408fa5057c05e1608cea34581220578f820f78f8a2f18316122807e98c950663f9041122c15e0f7863e017858233a8d163e281222f18c2e1668eaa440a3121228eda162448b0c58c9e363a5b61228e2d327c3163598a56327848a2df45830f7805e3e98f89057c3de048805e3e28bc60c58d6e33f8cda3408dd2310814e95395ba32790f28a485823ac8c2e3ab8f7e057a0793e9cbc687a8e4a021a7ad3dde086360a07d3dbcd9236ba10d071cb3e07140bb02e8f6d21dc41276643df21d81223e88fa69f683de5f584fa3dd4fa73e88fa613ba5953e9cf7696541c70719d8114dde727b689a67bb415f05785364279062428841256f4c2f30b9d827f783ba7f34c9f4b79dba7ac81a681e4b9f3279db921dc12221d8f89057cf7605784123e9487701785da340814e2f1a1ea182808601f8876167a7ad21dcc2e21d8b9e1049fcd3eac05e119853d3e9dfc6126a0553e8cfa63e84db738b8d8f3638db68214e2f81e8d928404b5338b8b513e9cf5e7644fa38f395cd3e2c12211a4f8309b8a1d3dfc60a3ab8c5a605980a244980532ccb0632c44eb13a84ee3344f777f3a01e12ca0853abc60a2c1933232ccc424f6a17531ee07a32c9ff92fdd28a7f3a42281f47ef2fd92067f3412304887ee31e8a1d1fbc05e048853e34087ed041d85e04189b62468b066aa8c4a3a8ce4285d4e3b0b0829e0c04e2b0a08b060c082de0b041230488e0f3838a1fa118f622874e0f0178f1635ccd0214f463f18f8f623d99859359e79e5724b8721e8b85030c0c29574d5758c9841352d2da0f79d9213b98410f1dc6681fa0620f19db9328d2da0f79d9213b9c5e7e143a70e99f8676e83b681f4c9f81d87d281f419f0678ca276e45d3201807e98844cf32784cd030cbfe73d80c21744d0b01f80aa208a2ce03d4ccf9159191102de0a7519d9a783840a78590ea6a04ccb7869051328d47e81e4c9f3279ede0629f19327c1a60669e61318c19688040a702991f509bc26e4674c3b71d9c7250d4b3f2cf83920e39e0d30bcc2e0e3838a77a4c2f76e83968184c0355d80d66894bf748194e67e14aa72a98f212e7de927b3839674b4b8723889792d8ca9e3ea4aa72a7a2e1287cf5e64b49b768d8f666b948ff2a8a32921ddfc680f839676647ef31e8f151e1da323d59a39197d5723d5956918fd81a3d798150d9c36675f45ff299a8264399701174c0be174450f4638ec629980fd12bdc1a72c85c67264497125a10a35da10d125cd82366a115122c97e312a2f902ec0ba3e08f6a57440bb9dd95cd017c05e15280b90d9c65e0d9988e69a43673e18489041d4723d9940103ac9324ee405f04197d201780ea12589621768b02318889e2b08f8a0b043332c082c24a68aba45241070178b029c9810611e80ba23f87ee05e89622fd8dce14f84065b98f1618f88760cc808298843330cc84ae17a85fe959917e0d9836a95d829e1a2801a2d2850d18fcb02213889e2b082c2620863d05ec0b605e463f5b9833209e878674b9e0e7859e127819d46042806a18f47ef9c9a46e37841070178b0202e81061fb845a8728cae22747ef04180ba5f4805e1258dce3288f15) (ReplayFast.packedGroup 6 0x17fca422e5a6e117acc1638495c5177d7765a445831e591d915cc9e25ea454f6c28ffa034a699151ca42034891a8b2454339f822e1958611005c79a1e78015143cf621cb44cf3d696d9127cf5268844773d19a250f1cd6e3d183c5102d88a5e7935506ec1561028ff206e44633d69ab5102e7163cea2c10f7ce6a44f43c769e8f5269d43ab834a4961ed43a7091863218b99910dcc6ee1ba9711097c0da097431b5d586fa66542db0a685720b6419f06794bd09bc6ee57a41c724c80d21519dc5070c6ce1b59729067c6ee550417b1ad9345057c63218d412355c9a222469a3902ed4e287c94e9027c462872405f017809e02e80b604885c205ea4da9358c0e14f854a3768d02057411f05fa6ca04788d105ec19e176809e02ea4fe067817a17087aa5b9419f017812235c854a048417b3ea812302780ba02d805e919819e93f9cf607181c26b08df211a812205e94fe25580fd070c05e02780ba06781c60708d024b48469070c09e02e805e06793462d981c202d9cf6617a3c238a850d071d3463028b4a02d9cf695283de1768d02617419f02780ba06780b673da4fe17696e619483c5067c09e02e93462d980b673d805e067846a0e9936e340863d067c78601783c618f8d0229c41431f48475048d36e34085d903ecb2a23240bf03e812102ec09e01780ba02a80be050a4da9359cf6303854a376815f17694fe03f887603b414302f85da02780ba9368c0a3038c0602a9cf693580be53f83de03f8a6611a920a3b196e63c59bca19785f502fc05e02f8d7215280bf02780ba02a805e02fa4da73d8c060578cfe3408142053415f057a7de352a59615383aa3284143041875e07191f102fc09e02e80aa017a4da070a4d673d8b663018c0e14394fe2c485ea17780fe79d80ee299846a100808209999aa1a6880e34096fd02ec05e0dc80ba02f9e8e0d98dda13340bf0dc80ba3329e8d02ec0ba0dc805e02f819e37684ce3758dda91a8f9e14f8406117846610281420ed849d067c54a02fc0ba0dc809e0178cca434831a91a8f9e3558c9a1539c020e98bfe2eb9cf6957a4be199878e00b80be63284023a989ad02ec372027805e301826e0678dc216080b909bc09e301805e323854209b86bd150cdc235644df0aa869d067cc8e3569e8e36f819d09bc05e36f837a36e809e3018c8e0dc85fe0df826e1379dba6bba07d09bc37e027831a0178d0663d82a22328542250a6b209b4373017888e35c83723328105223c3723e885831528cc90dcc05e2238d0214f805e223809e332858273d836e3018371160cd02006802e160826611a488f1528cca20545f717d9bd9197c88e71c450f0c6a78219794d21434b1389f88210dccdf2027805e33f8d0291783a60f1a1ca1948e4a0dc96fa2c44b2b250837d2c3c5325724a73027831a0178bc687a807e0f1860a5b99452336865d127dfb67be84be7de43ab0e9a4d617a941a1279f0a0ea9f1d1afc09e0178c8e1af4a0f3d59a21127c49e272dc5a821449f129849e838465f3908eb9061c8f62489a45048e0fa78287d283a409f048863e027865e06181222fd9ac239287863ae48c303fa63221dca66020880d197c122152409f01791ce0274187048985d02bc0ae2034123017809e36e81220618d021768cc621d80a230b805e02781863408dba370865d21dcd0236e8dc22724187048805e0278dc2964818611a8bc695241c704ba3d1061c09e0178dba37081c65b9809e0178c8e230812296488762f18316160801a007802a0218b063a882c20b78185230c05e0278dc236e81c61824877370846909bde0683b87d683a4123017809e370812209b8d02118887509bc05e0488bc60278dc232388c23c5989209b48c30178122230807e16048c3017809e36e8dc20718cca91745e73d29411150ca5238c8eb50fdc29e543437b1d387526424123027805e36e8dc22fd96e634081220538bf60fd96e5048c05e0278dba3708bf609b85e5037cc9a33384c1027c09e150815e037805e0488c9a0c7985e6b08a560de9ac2017863e2fd81c6118807e48c4543017812211780de150437b9e08379205cd669e78f6255a4787167877b166a7ad1d7c7863d68f666ba40df0178122037854f1188bc685740df153805e037809e2fd8cfe5b9454f01780de341853d037c0de027854e197cbf65b9454f017812232680de1178d2a9128dda027854e404805e048845e197a7fa099465f048805e9128dda0278b2a133a469153dc8e6378a727a343f71fb9b7a32683f63b88b060aaa1a9122e5be2308125037c0de0178d02053848a6de87ee0488b3e017448b02780de2fda45e048805e340814e332811a98f9b7a1fb82d201781220278d029178cca046a63e5eb860a326831e33c94d23b88f123908c120aa87ae5bb437b77e8eb9037c05e37695ba0488c9a0c78cf2027837a53492369128d0232b82661308e0e236802e0078ee203791c61d7848a9158eb63c48e423048a0228386dd122cb2a2058b0d0dee44a)) (q (ReplayFast.packedGroup 6 0x327e74a0534c6728e8ec1315c2f664345af15985ad2eacbfe2ea4c2f30b843e1039d25314d49a58280d659b4c3b98f954930bdd2a1099d952dfe0c63a5a10914dd44a2df9f5a14d84127d389a68114b7f30b8c3a4d3433795083350dacca6191402b00a83692dec02a3274b1300a8b112ddc02a8ff41d300a81d11d0c02a1d043ab00a83a91edc02a1ed423300a82312dbc02a63e42bb00a82b9076c02a07643eb00a83e92d9c02a62f424300a82412d5c02a4f24b2f00a8cdd2c3c02a4114a3b00a94d10a8c02a0a84a2f00a90f1275c02a396493700a94a1243c02aa07490700a8c5121cc02a9c147db00aa2911e7c02a3ca475300a8c551d3c02a47b474b00a91bd1c0c02a401468300aa155191c02a2df404f00a804d15fd612a0d43772d28b4e0ff802e0dd404300a8b0201045731ee8c6514cc1aa90f450754f8cbe32e99a113cc50613c853223d890a6b945332c385071f68506241890e56645071f6959624d9ac513cdafe14c89226b2448f80b9ea610fa04d11bd14e053437b37684790cfc31e0c5887211b42ef3b8a6ed0b4c2169d68bf640c873e8a541f300a831e8e241b33b8a7c9011c02a2cda7822ba8a5ea06402b01181b207c802a52441f307c8d3e00acb7200a41b33bc81b234f81f3515802906cc02a0118b6e2dd8b7a2d98b5606c948a515a5b506cc04606c951900ac0460b481f200a8f7a141402b07c82d200a804619194910b4c02a0bb941507cc2d206cc1f206c42ef0118f4250342d3011802a0b48f4a34f94910b4c02a0bb403b2baa68900ac02a06c803a07cc95a07c403b011833d00ac04600a803a522944250c82d24f49282011948a3eb82fe0bd942e4b194062cb930d00ecb662de8b762d58b6e96d81b21d3803a85e82f6275403b01194463e193e500ac04606c8b6e2dd8b7a2d98b560dea5b62baa68a31782fe3d8802a00e80f2011874a50393f64f892a64958c1e1d693410dec37a06c947651a8aea9a2942e1d68b562d98046317948a28b874a00a803a0bf928203c92c624680d278d8e8e3a6a6ba456915e867873a15c87010dec0462db8b762de8b662d58b1696d8f56522404706c802a00e868215f8cea12380f2011875228e94264ff80d21e7894e0de92b656e8ed237084f11e7ccf215f848e0118a3a509875250f891a33a80d21a0802a00e80f21d28b5652192fa0b4875a78c926e87a879e0534cf328e80463d393fd13cc4f21b4973276f4a3b15f88ce06c4753011857e06c88ce49d40474978f66011448f06c874a636404733c8cea28e857e1a0874a2db804649592e6505a43a9748ed24fd93e62c182d2248a30e8da93b210091824628ece1ba91aa445848e34c8f3e2778e724e6937a29987024f8448f4958a3a8c3919640081b21d2802a1d4803a4349d7605280f24f880d21d68a8a768848e78f4cf333a8a3a15f8f66495941697493e68c3918255fa2760b493b133ac57e1a081b24a988ce3d992bd233caeea08457f23382f615f4a571f29e25233d376295479f011879e3768b6e01183fa11e468329b81b21d2802a1d4874e011803a19681fa0bc857e05c928e63888e2371a45a03d86810dec1b2233894e0de4ce767299be1d699c1333ccce5c386d66454ccf1bf86d25cb4cc7393961216e4cb355fa759328c90e2409a1d327c31e8ec4c7b35d8d8284c4c4f3648da68504c3b1039e6a2699ea130bc43e1099f4a269a025304e0a27d589a682c492b109a021199ca4219949172d3840103ac0ea24a958624595c9302cb9a548497b345a3de474897a2d8436b8a4a3ed0b5d18e0da40eb0b580e92fdda7e9d640eb03a9aaa2469ae52e5e1664c84b870558d352d4c0ce839a76123fe42e34188fd2cfdb3a9544b3b3948b3a3ae8e7a5424b2b2b598752c4ccea85594d29ed4af308588f68b0a6aa40589d20984877035887529ccd522384a133c09e5512fe02282584be7c345e323588da1eb85e1273c59a27349db28c90b926dca3226c45b339ca1f515fc9d6233402300c8021074de8a5fa8b35012e5ca392904239d81d239ea22e23a85b20a4857e953804a65d49af875a18a4e2494314784fa5f248f303598c122ec0d627642035ef820217644d7135908e22e48eb0c8a26122ece721bd998d223cb163d789b51cbc9221cb48772b590591b3c8ea1b341b723c81b518cc8f618c44ff1a984fd160c8ea16043a718e83a521bc0566e348433ba88410d8ca124cb42bb0c78361010c0420ae47ab10b8f95135c6f613547771dd8af11e7df7698f982d1e6c912556478f3d59a4d134c4d242488b91e1cd4652546f320986f11d0de8a3ae8c4e43646cb3018df10dcc6ca0dc44ff1b184fe18e87411cbcad204b93591bec92e2489a0d06dc51204b815620a81b621b8ff229ea709005ce1e00546cf1d68a2a1e594ed160c75a2b585811afc1561028796399a23d1ade2b64808eb9199c62e999465f20a879623a9162448886117fc63a03685fd18cc1568b08ff204ba745143c72e1439179) (ReplayFast.packedGroup 6 0x11fdc2e70c8f0a706436b2ad8ab20da888a73743e72e98efe284425f1ec891a685421b68f891a68942076899a3e4e495766088c024e540231fe80226b541c70818b0a256811a2bb86420718d1e212a31e2bb81c619d8b0a256820604686428d581de0bd8abe08e8d1e23396ea0bf825e13341c72c2895a081811a2bb864234788ce0bf82f6086a84a91f847e0aa86866f3a6ca2b282c2995a60e5baa68a2c9868e1e081c60f985a2412970a155447f2c2895a081811a2bb86420c78ca691f82aa21c897a11f421b256821911fc34211f464332b88a62808d59081c61a25688d62a682062c942bf3d68f4e65a420725688d60818a9a74d8a62133895a0bd820685e88d62a69d362968a4a2b082c2077825f0af8f5a3d3979a6af9afa6ca986e085825d0afc64218e8f4e61b420725693520fb89f635482be357922d07dc20607d804d1d5c65a2db461b27d895a7e445577b49dee83393c283243ef23788da27da3790f9c95a0c783ee876869a21c897a2f5847e37298b1004e1ba368855615680122d083e5025c09626888bd0dadd167448ac9071c9fa18641bf2fc836906dc56619385a9051c2160919a7214481b668887e269381be68e8836051a41225289f607188d68b78cea60c807e11a41bf24c80d21448cbe04b81be3fd8ffa4499602459886a4c8875669741b700e8fae69381b668e46971f2806a2e388561a54e33530955a1d6955d333d9963d299890dcc372333479b96989221e6491f247956a24981d1247c922247956d38bcf4e6c14e2b22b858244e8efa6d848b72428d4622d49772f1897512ae0927f484aa80a41d72e681d5387cbc63379765383e0727b584128104dc70aa88711b1c9be1b1968e3d6a78d1b1c9be2c18dc657d968e4b096723d98f5a07484fe5b48a5e1c396c2383953e089a30240b8e4a30f80463c78b36588861e14586c61a98d7a9eb814e5ab81de19f96a1383d68e3d696d226f8f6642a81d1371d68e3d982f60744db71dc98a930ece7639e87da1a08f250abc2fe617804b8dc81fa89f865a012414f0ab814d101c40630e41b310181b10ddc4060dd457f101857d2decb7a0534da79ea814d23fc8fe05341c710181c5037c40603743331018331364c4067104843210814d0aec2ba05341db076814d363d3720534b672d9814d090c2420534d83101990135ed5820534267101826535cce860534d678f7814d357c4065234d5b1019515355c40635e46df10186dd352c406407450310185010a8c2a20534d3f101936d34dc4069524d2b4ab814d349c4064ce4d23101a7c9347e7d60534d17101a60532bc40632b4d131019d71343d1d2053423b08e814d341c40686a44c310184c12d6c4062d64d03101a54d33ec40695a4cf3906814d33bc4069014ceb101a5910d1c4060d145cf10185cd1d2c4061d246831a0814d338ccee0534467119814d116c45a053445f117814d0fbc3ee0534cdf101a1e914fc40614f43f310183f132ecce20534b831018d252ddc40634a43ff10183fd0fec4060fe4b13344814d2bdcd0e053497b33e814d25dc40634748a710191491ddd10a0534773345814d0abceda3c382ad1c3d6ea2b88a4a4408e4690e8af61c398722cd808a3b788828cd8b12475402b00a814d1c3dd7a395a5ed178c8262afa27913fc1d213f82f653144ff55b850e3d695d617882fe97c8d16053953a52a955213f94f5178e1c255b86d60bf94aa0b1959e17895ae254958a1b494c2992875a54e90aa1c394f603f80da78746d3391a43a75e8b81178d59e8708a5e49e8aee229882a25c85e25308e461dd8af661c8b362c48ede47545e31b582fe52a89862b584f654e955113dced62cf44f37dc93aa978425b5b580d26ae42339e08e4a1f68589074dac207496ca6998cde67e82325e281023d69b2e2719b1628c90325808e4a13c953e09681de9eb44f36998f5a6cb865269982325e281d25b28f5a6cb8e4a2719b160858cba0539472560a7ae1d4985a6b981de6aa863a097423333a82310abcd0e2c442330a782c2699829e9d495ca07496ca51c81de0829b161b482ae08c84f26b98ad613d85e26aa878225f80ea35780d283a87368ae45e3699985e299a28663144f707496ca699953e1c28626087900e8c598c513cda6665584f657284f285f9afe3588d462dd44f36998cba13c814d0abccba053829e9d486d26559a660ab8d323519afe44688461e8a61e13cc97a63142af32e814e0a7a7521b4820a51c84f235887723ec82ae21185e26b0897625f985e392a5f22998b1125de17e41344f300b829e9d486d2699995613d95ca13c89766bf8b77056854a7c4497769984f657281d25b2a70e6aaa246034854a77444f313c884698744f35729afe25d84f286446d307d9a6665586d213d94720b98b766bf8d62351854a8254ceb2c19ac1074ccba0539a6651c98c66178e4a19681d1337da663d3851a6cc4cbb6998cba6cc86ae0174cbb1469a6667e86a601746c71b1903a41e451b14697ad))) (q (q (ReplayFast.packedGroup 6 0x7339cee72c9cde003885e3a588a2612839a7064a2311c859a169858e28483467388a2227c88a200343472ee8345288c4721669cbe1639ca670b85c62818a0a18485a627b8ec224e9d1221097ed141c4721698ab62a58f26284858e16688922818a0a6ec9b9a6e49b966e89bae27c8f0a00388a21849b7e1718506668934a21499ba6e98e963779ba9284c4721b4893f24f9b9a6eb84426e2493f284893e71c4a1310f845672149f310a84266eb47ab01a885e1ea8f1927ac51e60849e327885161479a59278d8121489851274c99a21789a37428f0a733499b6e68f0a6ec49670438c09224caba2a582c22ac8a9622786d2224490300389026e6840e6e24903109841271c4893224895e25883162ae8ab22648a062a589ee22787722d9a42e16685a6240892b3b08365240cc4a0d948932ac8a9622448bb22e87ed123c48e109841281f471b198871923fd606104843e811488b222892923cd6061039ea118ddea618d9ee122fce0e2229eb522edb8a10c9b7522ce07a1129f890f5c3d67a7488b10f840e7a7484372f839a70b479f831839a800473f988807e11e46d32f18086337466732b8686154437b0de8469197cc9a2f18b75193caea27c935118dc40e7b0455332b8d2215483f118cca6e4da41b306c8f21160cb5e16045ff299a3a5160cb6a23f457f1cd805d14cd06e0d744f723a8c6513cc59a15f44cf24c88f10c8c90222e42db36585310afc21e199407701da6cd06fc31e06f426332e884108cc3223828645076ce4a2cd945223a823106ec64e07640f323d916900dc6ee0b640271a38aee5f18f5a09886d608e8216009803603c958e5688a4206e95b20af81028a7955629e8a829f18b7232d94c2160875a3cd865d0afcf5a09886d608e802600d80f206e8aee5f1958e1a395a256c8796290821640d903e45088ae3cd89ea2618b7253042b7698a75906ed2861a395a22bb97c6563895a44c8b2653089f68a095c22d58b0e3c78d5238483ee4e2814a32c915103cc026098823a08586d63d68aee5f180f20af895a06e8b269d68a2240c96020ad42bf3d680262bb97c603c868e6a3826208e82161b59a9e23da2c2914901627482b72e2983903cc026098823a1b58f5a1a38a4203480f20ad9ace05589020b442b71a380263d680f208e8a4209882161b581ba9d690325808b8a61241bb0988aee5f188bd03cc23a0348a4200982621b58f5a2bb97c60bd891a0b4814a05482be5c54037009826208e86d63d68f4e2bb97c61a395de6af9afa29080d224698b60b488be6c44027098823a0858f4e2bb97c61a388ce009803656995b656489c60ad85fe53e40370098a5e1a38036496879d00dc68e2bb97c6098823a2338a5e00986d2530803626186d62b5882a13da372490879d00dd2621e740272bb9d362398a5e233823a09886d63d397c61a3802600d86d21ec80f250e879d03cca3205582d203480ce60940376a49ad206e873e62240272bb9d3623988ce098823a1b58f4e13384f229080d20b4815265380d22338aee5f182fe1a386d2992863600d80260bb93be51380f250886a6718454f29798722cda2263b68a2d13cca5e2338aee5f19aa2507879d133caee74d88e6098823a1b5815662d86329d69036450a3d635194223d38aee5f1994108ec2621b58f4e2bb97c60bf868e08e84ce52c96b65aa88ce24696be055a2c23fca40258a423b09886d63d68aee5f182fe1a384f252b96a65ac891a08e850a18c96ba25681c644c8b2699296c627d875a827a0ea817a12210a81fe84f8dc2237423b3d682fe13c94ae2bb97c65a9868e5ac92ca098823a59794b62af8ede59d8b365c196ba256a43627544f350888ce09886d60bf868e18d92aa48986324ac42633d68f4e0bd82fe09895fe4a4863657e426313c8b7213c82623d682f65e092fe18d44f30988f5a3d382f65e689c65e142632598f5a3d382f61a3826253397725e680d2233977a21a88b1098c9663d68aee0bd8262222850a266891a1d6812e13ca362153499b1a3976e4bc8635098cf5a0bd8262222c88a532426352d8b363848aee5f1868e266a64a2598a423d682f60bf80d2268891a1d6938a456915e867873a1f789e2098873603f9e05268d4225db49673d68f4e2bb97c60bd97624ba86365d748ff28b87da3c841272bb8b2627b868e2c28ee20aa97ae96f81269c048bf05281520af488b48a8637297879d0afc95a2338aee1a396ea2c989f623582be2af823a5be8f223848cb618d8f5a65146373d6993e54b995204ba5d90e9cf42688415f057904a0e9863521cc38676144c77889d8e1319e490e9c3a65a4486b962931120fd5f259395e51a3d7a62968a4a259868e3478d725d988fe20e8896022a8121e28de22d28d691a3d7a62928a5a27b8ae62598b0a14f883e1a38d927dd46cb2ff86c91a3cc3622588923878ac29d44557159855519ddb3657b45572ac8b0a1a88d261a6443b10e9bee6ff84426fd443b10e84321139c8510edce210e9c71) (ReplayFast.packedGroup 6 0x218342027800e262a3120c58c362648b6622083062ae8a0227b881e17c8bfe90b8a06282858e184806d0d0c08630d80123bc898a8c48ab22818a9627b87222268da6257830e16989290c3c086262a3122aea42d0c1c08630d898a8c48ab22a58da615242db27c9ce210b9b990b2dbb21159d21004c98a021a3122ae8012169a42d004c012072c086262a3122ae859a90b4013004812b2ae8a96930401326280868c4812a07297662ad8776004a6da43e89ea55d41cb26280868c48ab604a87762ac8a062a589ee1c8889a3698ec2257836504acc360214013021812a30d898a8c48aba2ad87760729c6e71c9c6a72188fa00441cb262a3122ad87762ae8a0627b8db21169ce2729872200386a23b0893a19b9a0904ac98a021a3122ad8ab22818a9627b8cb63c9812a72c9c6e07284566e5412b0218c3604a41cf6ec9b926ea8a126df412b32d812a2ad8a963c9808607387227248a0627b8ec27208e9669e41cf2ad8a963c9898a021a3122ac8a0627b81c904acab62a58cb63c98086262a3122ac8a0627b812a072c45a1c88da6363892904ac73671c40871ee889211c859a169834204a808607381ca71f99b209f885e6e2401300386a219b99da60086ba1888012435427f68f984e18e81fa5ad41cb1ee889211c859a169834204a80860738cb62ae8a96072827e0ef83ba0e2836a11f8bfe936828b12d9b7109fc1ca04a808611c85a6224827e274980909fc1ca1ee889211c859a16985060d0812a02181ce1cc872a7339cca2e689d2266876609f987e04285227359bc60a2895661141cb1ee889211c859a169834204a808607387ba0b287327339b9a21781c90b2ccb668f98220ef83ba0b29ba27409b5e20182e90b2c8522179ba66ea88066cf41cf72c9c6e72d9cc63c29b962179a3e072d84e145827d04ac342141847216385a616687ba0c58ab626489822a58ef23c9868223e8bda003830e04a9cb271b9cb67319c966e587462e88dfe19b810e01a86ba43790d642ba1d2479919a86e8012158876a3888c8a32183da07281ce2678e6e45c848612085d504acab611c858e14185a62a58f260c589921a0859a04a8a0628286120b28c4a0e542cb28189ee3b0839504acab611c85061698a963c98316264868228089ee2ff8965021c342141847216385a6166898a2818a0a0b68612021800e23e9ce27489c8672f873204a934a96783be0ee9d129219b6d04ac342141808600388fa72184721669cbe73887321699d222818a0a16382da184898a4449d1e04aa59e0ef8baa744412b0d08506021800e23e9c8611c859a72f9ce21cc858e0b68a06282861216989ee3b08c4a170a4da6f49b6e12983ba5f240872818a0a11c859a16382da18485be0d08506169831604a808672c9cc672f9c9637f866e28b855a17c90b273090820b2412b7249c7271a866e004a4cd021c4721638a06282859a0b6861214185a602187ba0c58a0227b830673889660f48a0628286122ae8ab226585f22ff934604a83aa0d2430728185be021831626289ee1cc830672b9ca60e88ec272883be96743a30f48a0628286122ae8ab226585f22ff9caa4d18c8204a83aa0e843071cc866e0048fb90b6c3060b6800d0c1c3421418472163859a23e9ce27219cbe729873229e830670b4a7b28089ee957a4d62064a2f28089ee20680aa8f042db0c5889211c859a169858e14183420b683d25f88a0228189ee957881a2038ec29459cfa98d43a36d39bc20ee8c610d2dcce6e69b5673a9bc601a810e0ee83a23f18349259c81a07e88210b6ca0627b82da3b0830a0e5c1fa057430b28189ee3b08ab62ae83d21a8898a72c9c6e7319cba7259c1619b83925fe980238697fd0b6c3d25f885f201b88060b69b9671b9cb67319c967059cc204387462e88dfe320830a42283a10b6c2da0e5896628b9b7d0e5cab62ae83d21a89c6a66d866e0e54a2f2ad8aba0f486a21cc89667049c2670a866e21599c1259c732120838a5f242db71c9cb26e69c1a73a9cd60e282d901bca2e01b9c726e69c1a6d5896673a4a2f6e59c6e7059b527308967043838e3a0406f259806e6e449672ad8aba0f486a219b89661cc99b60e549675fc996e66d85c60ee9b4101bdc6a6d39c1272a81a21cc806d0e5d7de65b863a07e96510d0c5060d0847216385a616688921ee83162ae8ab62818a0a2a5845a119800e1a88f2628b896618487aa7389cbe7299bae70b866e17199725f782ea0e588066db49672ff861695f47ab1ea9cce2599b991eaca06282861229e8a823c28b6a1ea9b922d09b7d2dadc9e7098b4319b85c665e4a8374287aa6ec4a7b6e587aa72d4a2f28089ee2038a0611c859a1698ec22ad8a9614184663c99cfa1524a232818a0a18489ee3b09d0a72d9c9e7099d023c28a131718e9666e439b28189ee3b09cce73b9cb27379b9a706885e3a5839a612450711c858e169859a28089ee28483462069bb628489ee11c859a169858e0d18a063b088921418a22115842e)) (q (ReplayFast.packedGroup 6 0x227435f819a06e1f49db50d6e3560b0829e5cd428b59286ea59a423b0a2823a034801108ec23a59f428b6a48f4e683414f2cd814e3c741473248eed01bcd6e6178f5201b82fe177406f35b985e3d4806e3d883c668e8fae12780120bd975205187e23439a4d01bcf6235b985e3d4801201b82f65d4406f35b985e2bb8f520f189260a29a4e9a2849e0d68a760d79a5e1d6836638498725eb99d689d903201b9b090d9c0d2085938a61d9152077957e9aba276675435b35b985e2bb8f520f1828a693a68a12789260d683669f18f226758ece89d902e15a835e69743673d48d6e61783c62498aee0a29a4e9a2849e0d68cb60d79a5e261875a2b58862448957e45b8f328a7435f35b985e62783c50d6caee0a5829a675a7c632d82c2077929e6279a5d0a2c2162e1914640fa34e64d427f0a2827d0d2c8b27af43473289a4a24c9a110d0c8fe23c43272bba355061c02619d40732858071041c75e06181050c4cb0e2dd430f68388f6684430b1c9805d0c1ce7e0baca5e3b140af01f80fe03b896a29680ad0b6c74e3ae42cb0fd82c1061c8f624881863d69b010accf5a6ab428b0a2a0120e09e250a2c3b621c427f7ef9f6a0e79d6d088c68e01741d73778eb9073ca6e1d541cb9f1840506fc6fa96a41bb24ba74106dde5e798840e796419f4cf8dae31340e70398c51058ddce3c09db904ac2162e5a759049c8ba1fb843e1129bed039d4da6b697f5027c68e1b1404f29b865639f8cc608b82929ee856606d854201f8d3602a81b9004c01204188160138f663d395d2017a37255380871a99421013d24e0048cd2205810624d8e4a57092362cd96fa5378cfe336955e28ea2b21e680fe19d8e329929e3225b8dd23768dbe3ad8eba78d9dc278f89f60e48f3a2389d8a1929e1d004cb16013801214384fe3d8924e1c394c239290aa54e804661c9536550861e19686e25278a320bd94be0a698ce01bc1de99a401301389c6013a1c2530802600495761a3955e256896a558955a38a8d465474013009868e557924a4938d6e0138e8a2c580123bca6028a3854e48d8f92239895a5568e125308e3248792225588a2a4e288662618fe6454915a894a19e68b88ae9b880920428f36351805621f81620889b69013cb1601b84fe009804e0bf949d01bcf623d49571013c3262ba80260bd868e8a3924e55c94be557955a39a8a460858b7257094c21608b0e01381de01b895a55882b2384a7ad01bce6a29182f652f821601381de1a3955e2b589868a3955a01b9562049882a1b395420678f2e2cf406f2baa67690d404f261a28e556868e557924e2ba867e454915e6da91621ce95622568b5690d82563c888261f18cb64a740134948f6649480123d8927d004d2720099251003c98a004a1de039800e013854a2628ab22a5889e1ec806e28189ee3778ec65c88ab62628a963c880264e7406f0ba9ba26eb88526e9404f2ae8a9611986d20b0400f2a5800e2ae82c1003c00e1b48465003c12a0139ca62a58aba738806e00382c22289c2e06f80e672f85c6116831226280128779d061d185a60b28ba237f80861988cd642d90b241991a20278c761739bd106fc9922fb8bea7479d122ee81bd027dc2e026801228189ee0d7835a132884274784f217b9d11021cdfe1718cee3459d1e6f48bee132809a14c8c763e3406f7389ca60399cbe26280128779d062ac8a962278aba2ad83d219b86a21cd8ce5013cab22a5898a004a1de2278aba2ad804e228800e1a882da11c85a63c9806e043808631f9cce72789a287b408716988a200380e601a885e0729cb209f8efa73b406f26280128778085013c09e11c8ab22a5898a004a1de2278aba2ad804e116800e1a885a63c9806e021dba26e69b92266866e679406f2ad8aba11686a20038a0628280e61848ab22a5898a004a1de2278f2601b80867338b6a72d40872818a0a184806a21781ca12b99a101bcab62ae845a1a8898a004a1de039800e2a58f261ea810e274847e0a2805626881ca01b853a72c406f0158a962ae845a00380121f487ce072836a7359cea3779879013c09e11c8a0628280e61848ab22a5898a004a1de2278aba2ad804e01b808616985c63c981ce1159cce6d5885e66699a21f483460da41cf26280128779ba226699a21d6999d027c4722818a0a03986122ac8a962628012877889e2ad89ee1698f260278d0202184f20e682ca1158f0a073409f039809e169898a004a1de2ae8ab6116800e1a887aa1d8875a07581ca6e4899a19b99ed075ca0628286120049cb27269c1a17197e6660863a07e9659072c10e8738fce3f8a1ba3eda802075866e3c29cad027c5a603181de2818a0a184898a004a1de6e89cce7279d0a7099cb62888f0a1718c1609f999e2169075021db961159cb101bdc9a1159b91013dc1a1159b7d004c1ca0048ef2021808e262a3120c58a0628289ee0c18342027800e01b88020c385a61638ec2013830a1848276057404f2ae899602a804e9d3827698c406f) (ReplayFast.packedGroup 6 0x1ac06a0e59dcd01ac42a1109d95015cb36107a789008cc9e14f8469002c6c63eb9a726929a1e08382f65d3400794b86b1000c012017800682080027c8818e7b940030bd800a000a1a2845400b001800a8204007000a1160089e1218580068424023000a1160089f227b981a6701a0fd001c0227c880028459c060089f2202880068008bea015853e7b9806a7ec847a0198b922d193b641591761528d6e30c805e1ee809901ac07e03b82867e4805d015c0028459ee6001a002015854a7ec8dce372822283fa10a01783c2069879e8c49e120a080ad008dee6064802283f405b0bf86c5015c00284583861528dca84240070018023000841a8454007000a11692c9e12301a0fe06693467c84003000801214fa082001800b83f81aa7b94003001a0fe04d805a7389ce67b9802200081aa069a082784845a038807e028832a07fa05298c80f6831a0de320810e29a826a12e83e205e907e800906292a4003008805a7389ce60029e1201f80028008822988934629a8d0a99040030168136000845a81484b253540037b9800683f81368208d96126852e427909a4188fd271580022f9400b7b9800683f813601680c60158092800806a8208d96025800a1ee87ce213a1e283c406b016845a01aa051024c0227b9800604d8d321709346535a4fe303811e08f8d46001a0fe854a10a04d805a34c9ce653a869662683b9008dee6001a0fe04d805a34c9f2204288aa06480227848092044a052116a08236584a67038fee6fa40230c5807e00840070019e1202ea08279b8011001c0ba10580ba820813601681327b980aa8008bee09381f27c88356063810a4178fd200141f3028832902ac05a7b9807e02ea08204d8d327389ce602a882298885d229a87ba1fda10a0e4a0f22e3a49e45d90a62639f2207c822a485424f04c9ee602ea082093905e3f482727c8818e042800509cc0ba0168132093a22a425a082126a0c601f813634c80a24c6a0de1ca852a94c8391093e0822fba0c604d8492926a0de4c69f2104cc0ba82085020168d028e640bb01680ba14f845902ec0ba8144007001805902ec05e2c8813278480ba0044133016853e7b9810e320813604ca0022fb84b23f68d7e7c8907e02881fe418832a8378352172a0c504cc05a01782fe20840bb14f9ee67389ce601a818a8009f2205e80ba0b8817d01ac1363a0810e7b9400704c800601a884e910a0f104dc1367c8824e09c853e0169ee6116a0520be828e83f42fb0ce90863f7810a22a819204c8002044428f1528dde017a10a25a873e149879d09cc24e016853e09c845a814427309381367c8853e7849ee60ce90863f7886d093c1367c8a0827b9818e00441370939e1204d838e820424f016807e98c81670bf805d016d246016813707f8f3a83740e32fb8bde10b40bb152895a017409b0be80fd016df227ec924611e809a12892467ec9ce2739a10a01683b20ed83868319e12800a4da935854a303805e17d896a04d405b016a0f28429fb22e49ee601980ba784818a02487d20cd40bb8428bde7ec9ee601992467389ce602ea4d615280e2017a0c625a895a5bd81370a380fd038cb9214f854a2d18d6e38940bb7eca10a2e49ee60199025016e10a02e805a78487f6149405b7b9818a7ec810a491853e01640bb7eca10a2e49ee6019a0c60ec80ba784818a02481667d7824e03887ba04d89ba846424f7eca0c60ec9ee6019a83e3f041670ec80660938fca9fd4137842a0c60ec8bde2e48b7e4bd905645d871d030c7ba26e40bb7ec80821fda622409409b0c79f227b98d3283f819222a80ba784809a8428d9e1a5a0f202080c283183b2008c02253a40c30209ce2739827200894ea0e1a00248587fe988409b02e9e127c89ee683f819222a8066042a486800809a13281663fa8fd2030a0f22158135030c3c290c40bb7c8a0fe22a9ee6064810a34c843e84280c22ed80ba1ee843208897b6800838210e40c37c89ee683f819283c88964f088561fe959502ee0fe7389ce62ed80ba0eb8382831a0022ffa55e73d836217e801a0f087eaa0440bb7c888aa34c9ce2739843a80080ba030443f2e48bde36183b61f591b110ec09a13290690eee0f2878a3120ee8679002c49a892852e0029d56427443348083c35ba805d0e3c38e0f0842f80085c28424427197868e18a434b0d2a40d0cfc06e2024043169846a3268bbe1038b762c08d121a381266de833e3e38d3e2298d2601085da28e8c4209e868e2ef85a22db89fe89583010d2c34a10c843e7a0440f169846a6de8f12101c12603741db0768e4a1de43f793999390f6caa22ae82aa15440632cd80620f9984e53e891a60f43d314f92450f1d6ce59943bf6358ccd0eec9fa8aa41cb2ba81c90e8e6be20a8a8d09ec27a916439f0e783a278843ab0e780520e8e1221f4a1290e7c39e78787d6849439f1f38a550e6dbf210e8d910e5c40e76b4393820a10a362a11506dc1b67c084267c2438b12386350dace0e22288bd0d9cb02)))) (q (q (q (ReplayFast.packedGroup 6 0x36ea31e2c98a6203f800636e895a2c989f62348ac22afa2822989d361a3a31e5baa6b20fb8dd602d80ae071a7e20b08d2e16585661618186057820677a8efe77f40b72b094b65be840e0b040af0018dba2568b2627d88d22af84de0048a6274da31e00d8dd602b80d202d80260a240b7256800636e83ee0bd8b2627d88d2211817202d80122989d368c780361a38dd6066823a24680e102bdd9e066400706a8ac22af895a2bb8b2627da28227b82f61a380ae98296ea9ac80362c281ea9608006137869a1b7845e37c8d5215d82a1001c68e25680ae98280365baa6b20bd81ea19881aa2b08abe2bb8b2627da28227b82fe02f8b0a1c585be07c8dfa074857a07186de00186767779de61f2902107cc1aa2af8ac21a3895a02ba60a00d96ea9ac82f607aa5822bb8b2627da28227b8b0a95e86de0a8845e35486ca58d41eb1c483720e741d31a8869e15e871506ac95a2bb8b2627da2820bd868e02ba60a5baa6b200d88d22358dc243281aa11a8bc637187120dc83a906accea91f897a371409702588d902bc95a1a381aa32e897a5baa36e02b80fe2568a622c9828209d8a9a16e85aa90d823102bc68e25696ea20482fe02b41ab256868e07a81aa0c59bb637c8c8e354874a0748b7506ac1ea1a381f23708c8e11a812606a41f325681f107ac95a07a81f314f8df107acbbe2f1895a1a38dc211a834a108963a2bba1c20718e8e9a2812100fcc9a0fe8d3e007803e6b541d30c58eda2ba89d63c741bb1a388fa06acb762c294b62ba80dd066c0260fd41932d88d65031c0c62a88aba2ab8ac614f819230d846a0aa8d49064c53e30d924503ace5e2cd40c730d80c622083d1031cc36031853e6de924604981e9031c53e30d846a2d8868e13080ea031417b2a68abe3c8411f004811e2cd8e1228d89ae64a97465c9a7c6672411f0528b3638480122448ad228d89ae2c6992a46582f240096862a284ee60441132af85e23c8812e52d40877899e0e19a9da9012c2420ae4037012811200d811e021802654e8f6200d8f4e6ae411f3d98035012c03605e8036064804a0479759064c036066819204480363d380223d98f62016942a6ae84fe1c39aa65ee9835069ce4a011c8ea011419b00d811f009811d064cf62678405b0098059044c036044804a009846105ec2f60474147098874d044c11e00d404b3d8803700d80224f7804a685814668980360219236283404b0519a26012803602193de2b38a260088a0e556817a2c682f2462890e59e9602044997d05ec1ba46986f9051c0363d2808504cc4e2056872d012c0360df804a00d80868dc8a0d012c04a66f41139d89805012c036008973a0a6955a02193de283a6fa1bb9236685a76e04491a61be90ee085804a59e40375568036683813204482fe59e82f65ce82160c3991e04dc1568d38d4699e413304d9a260e98136233813104dc2fe59e82f65ce813666f829a3b5a2761bb902e0519a1e127817a39c90aa65f417b0bd973a04d99be0a682fe59ea27640b8ed61bb8146687903e4868f3e34e991d051c03668382fe59e82f65ce82162bb88ce25691326888b266858e6a27d86f215a41370bd8aee0aa8ee25eb814604d895a19385569b185960c9414748b8137687953a127403700d868e04cc476687403700d868e687894a980806d00dc2f65ce868e687955a0bf967a0448346085815600d99be2bb8f46689a24e01b404f07e804d047cf66021c086677811e686408768682b2686805e00880860df411f3d69aae8dc837d044da120449a960098f626a641133d99a11043caea297a6023929422053897103dc21e54440eb4918aaa2ad8a9e99a804203a8ee615440eb99a8caa0c78cf628e8cfe1a38b2e0518c421a2827a286830234fa255031cee217640bb60396e2084960d027c2fe02796b502ac2165ea40236179ac202a8d7a02aa5f2392a3729eb86d2130802102ac0aa02e8f6207440bb3d980ab03a9ac22c180ba617888e2998ad204380f6012a5f2392a2861d48d56162863e97580aa1f6950275e901248e88e60318f5e47e86c503dc0ea04380ba6178a666b08b0603d410f3d7940103adac22c180ba617810e03a82f25a29a32247881602e985e29981d26b084e604b8b728a19a5618f998a28c8b5103ac0ea0c0410f29993fa03dce4a05340eb617804a6b040bb6b0985e8dc985e6b0a5f215280ea25f80ba7938bfe617863e392a5f201280f6194a2869eb9366163a63903dc81618f80fe1808a1e1c284ee131a0920c2867502ec97e03a88161529ac26178e4a1628eda97c804a02e8e06286863e03d8a1e1c284ee12a870a03f8cf2301a4fe74ea7e652e84bd03de2c645f8add038c4aa803849a84b40bb6179ac202e804a97c8e4a2d68d5616287da793863e2f18e0660c87da03f80e21db83767a140e3758837611a40bb1469ac102ae3863aa8c4a1f68f1d028d7ae103a6ad026ceba3b18e7a1d34097046a849024caca3c38d8101fc97618a8c9232593c62408ac9) (ReplayFast.packedGroup 6 0x51d6e6051806269b80da057853e176802234788ca061865a0f141870178efe3bd8f063c586f639c80da18796e60d3815e14f84da00485da3a2802235b80ce46d90be43190c20598c3e41c920e11489b60f283ce3cf938a079a20a2e48d428f88c29036d6e60048f16059845202696e600480623c580da051857e3d385b20bc978d051c0120188f160179a6e6918ef613540db0368f161bd85da16f82d600886325b9834e057853e0188142017814615f9a6e3c0818638d874e0a882621c2a015061c1d61d041470d385be7f89fee0518709057c0123c5815e05dc4ee5b9415f0368f161bd8e72059845226185be004806205085da008815e046871605482268d4a09a7c3903240d8e4e0c0a60e05f8ffe07392ee00da3265b98a2a82387be05d415f3c5816611480120bc83c628c90ba5b940db059845200480623c5805e3bf9a6e5b9857e16c978e0bc809b27683c5018cf66004802217680da00d89c63a784520ef8ace018811a0bc83c6026a59a24298a65b9409b036803600885da3a783be004815e255809a85f96e64c188c9018c5da271845228980da00d80223a783be3168a663c5a626279890a232a59a01891fd026cc5a29992ee43987a2026865a23040db036892e00440db03683c608080da0f181860bc8119061c4525b9a35e465900205dcf1600484ea054a365046d8ee04640db03696e5059c9c617640db03681660ef81762cc918a44581ae176990611496024618c3e0918a360668186077825626c81aa09241af17699061148a361ee88ca03e89ae1f981ab3848c16381419b17681660ef87ba03681762cc918a64196020918f9a09480fa07781872c08e3905dc5da2b399061144167176a7662b389c6114415f3d985e5050d4823d393f9046e4d25d5411727598a1038c65216b40931f4838901cc1f61c040473af833d00fc0e200d400314f8012332803e34f8012332815e061803e00081ae221887a088805e2c2894a11a80462f1809204582de05d801a3374047004815e01781ae000803e220846a516895e00d80d20888166011859a14d9699011c6c626f804601b403f0048cca1058cea000815e061805e2c28ae619989ca068832e7ba4003004815e0618cca06b80720008416046814200f8cc21429c760178b1e229403f004815e06b805e25a803d050c0123328072105811a072805d01cc0720048cca34f846901cc012057818601c8b821978141061dc720689b9901ccbc60048186050a80a3248d564f18cca01781ee2ba98728858e4a0458072317a69e0b7817d01cc05e4f180120578cca06b82f60bf8b2206680369828072206419b2e780d214486c5050c15e06b8dd20e2805e25a803687881422e741870048d3e332415f33281ae76e9b566d69d2e0578436104800275a9d9a326811a0ff8186122865d061c87a088a5be18a41832588035057ddba1119d2d04ac59e273412310988f9038ca5a7e440bf00885da52da7c602dcf5a3d999fd02bddbe7ad818a7c3409f2ab83d9025c46a6de8405018c0c634740532968035003d89600d4007001a26e00d40071ee9c4e001895a1a38b0a01481c644c806202580360bf8aee23380120bd800e0278c2658380363068c2628f80d202b825e24687c2261973e6488e6a08581828d340af40a9e46782844e3c08c6d027c036048969264d975203481521bf9b667539e22212937d003c05200488ce0bf809600d9132071895a1a3800e68e81225a49a5e034875a790920278c400f0bd8012025803644c8006256868e003809e9f1a64a07a409f00382fe025803601481c6256868e3d0821a6c99695003c06200380063729245025c06200380061e88a5a3a49245018c8ce2bb82fe44c80520718006256868e0bd80962af8ac23c8a68a3789b820618bb20f98205014c00e001847900fc2fe061400f2bb80520bd82fe003803e25680061a396ea9a28df68c4a60e07f80368b7845a07a83261638691014c00e00f8006256853e37a8cea105400f00f895a0018df6018895a014800e11682f60aaa579003c95a01880520038b0a0bd82aa341a579014cabe01440635f1803e1a3a1e200d895a0bf82f603f81e900fc95a74d97c600f8bba31a85ee2fe88dd014d8ae235403f5f1895a74d85ee00f811a001895a2c286421168ded00fc14a5f18bba2569d3600184162c98c6a07f8a6290d80fe2af8ac21a782f62569d365ba97c60018bba31aa43605e8bb22b08b26298801200d868e35b82c2061859a01483e6018891a5dc809e67b945e6be4007256800636e83ee02b82e61c4803e52d8ee24d48d3e27d88d22b0a57900fc03e02b895a0018dba0fb82e61c587121b0a31e00d814a1a396ea9ac8bae159861a8a088d22a68ab22af8ac22c986a229881c64c681ba2ec85b607780120818f425a4812a5d4403f02b895a0018dba0fb82e61c49d362a68a9e2a8a58200fa57902bcaee02b403f0018dba25688d2285a4360fb8bae326874e326a7e200f90ce2de40af2568006)) (q (ReplayFast.packedGroup 6 0x288ee25cd80961b1803a674a5523b39a7240b829a0128022454910e2c1821602a9a362dc9a5a9a09a4a9a280364e180d25ea938a3a697a1028c09600e86c60128022454821603199328d3903645080da0288b7269640db00a8d65028c03a69c8b0668d80a26928f1e9a28e12447a6b9031ce4a61c40bf0698021012c6c6085957e01240ab00e8096405957e0ab86c6085804b8d3993100ec022012803a02a8f5a42a9a0502ac03a00890aa02580220bf86c62c584fe2dc80c65ee92cd00ec09601280be0088b1613f97360bf86c600a953e1c18626036810240c960203d803600e8fae04380a9036c0223d69a061c399f22ba802a35e810e67aa68a00da64a03980fe8ea40c73d69b2102fc0222c584fe0bf86c64f38b7251997ba4cd404b00882fe1b18ee29bb82aa00a8aea8bd8af602f861e189953e9d4856608d856e012a57902fc0220bf802a00486c649980968dc80ab3d6821600899626bca34e40c9036580914202a80a200d803a5c74097008809654e97364c28096008870e5df974e3d984fe29782ae2c1802a3928d7a42aa5e205380fe5da87069d480364c087828ea40af25a8035028c8f6860409b2578035017c0ae01781960689e65017dd320639d4900ac09a02884c214f89024f180a201780220bd8029028c53e02840b70bf8021026c53e01781b210540975e48f5a5d340871a38021018cfae008405f2ba8021015c95200d404f009802100cc0d208582122ca9a4100ac0de0dc87120da4023008802a013942214fa5f22c181da025402b013802200a91563b8875e2c197ae0bba7c60aa965e3848bbe32d8cda2a4a5fe0c49722004812e97680361e98c469ab8eca1038596376962e20389ee341402b017806200c9a46004802a6739a6a39a8056013802233f80c605e929600d83de47c405747c875e04180f900cc04e2c18032015a4c64e04057013802a01799ce2c1802201895c24fe8582469875e00c974a646801204b83fe47c87120f54033013802200a805e2c195c201893fa1608b0e1eb8d520a7816a0ff803207d82c100cc29e2c195c21608b0e1eb8d52006803205b80560b088e26b58dda10396f9018c04e00a805e0088b725c895c22c1808603685822c3809a018878d026c01200a809a1d791f20138b725c88a2604c409b013802200a8b0633f80c62a94087013802a01780222dc97220219a4e004890a8d79182894809a1d78cfe031817a4a5803635391f1026c82a22d91f1021c04e008802a0178b06570940a1608b0e2dc9722018d1a61d787ae3548a262b38012248a30e04b9186449811275d88e200d811e1d68cb644b405f00a805e1a980b500ac04e00894b62cd817a00a88e6021947a5708e3e0188b06160864690d8105021c02a239804e00894b605e8b360218b4a2d3a3862f38de2004819235a81be865a47e11e4087239804e00894b62cd8b063c88d2a1d7801204189224fe8b55018d4b605e8afe226402b013802252d8b36384817a2c18f223b38ede34a875e00a80be03a97220049642182947a045806200d83ea3d98ad62618f7201787263d69b02351815a03e89de0e88672134406326b80d628a938a1d68876454915a309a2528678ffe35387de93a9b021e4814a29c402b0048022013806203694b62cd8b063c88d2a1d78eda3b78e1200a8c16241803603a860a03595c65c8402b013802252d8b063c88eda01880da026802a6738f5639a8b3634a875e47c80fa6918d520218de503ec82a351a82a0569211021c60a03699ce0138ede2cd8e1205e80222d58d521eb8956238803607fa7e20358c2602195c603f97be5c840db3d593f9026c04e5708021018c012008804e52d80ea5c8940a69a8b362c18f2234a875e384817a8d789ae460803689483ea693882a22da50d013c022176809a0ef8e7e194804e018822e18c82f207e8292936871299640630178062036804e046809a0ef80221768e9e00d865215f87260048f160f180d20c08be277b82e6750815a03e8d1e38b40fb00885da02683be0368be23a7803600483c60348652059857e03e86b677c411b1a986ae680404f02683be00885da0368e9e00d857e01787260048f16013860e0f1811a05493d69d640db02683be00480620508f16176805e0089a6e3bf815e0518c163168c4200d96e613a80d6641845257188ca036853e775816238d8b2d036c01200885da0518c5a00d96e6035805e0189a6e3bf8c1602683be036990611495c634788c9051c15e036805e0189a6e3c085da02683be39f80123c5802253f83c617f803605180d23ae8ec6294818606f9b4a8ad9e3a78c8dda05d9dc1061c5da05196de0368062050802225388368a0a4360b6415f02683be1768652176809a0ef8e7e00891ea03f822e18ca4da996861215982f21c44147176809a19483bd036c09a0ef85da1948f16004806269185da02683be39f802247a8036353914640096e63c58322004409b03696e600480623c585da0518f4e059865a0269b1d) (ReplayFast.packedGroup 6 0x7e3ba15c4003000808660c400300d802e000801211a8cae49188861308d3e6de81261a1805e008802a1a3833e1309b7a0cc8042045963a3bf80e2007403701a807a24f80360fc8d222a48b0286b403701e8cae2c082aa2278bd201880aa00d407b00a812101ac02e000806a22080f60d0807a3748092060407b01a802e03d8022221807e004800a144809a25280d20bd82aa0bf817e20f813101ac02e000802a01e806a02186ae002808210a80222528d625bca035020c07a021800a00a80222528d625bca0b501ec012144811d01ac02e01a801200882fe02680d2578402f2c080820aa82c201e8276022846a041802e045a8320268301022c0820aa8b0234080221a3809a252807e04688c60184037060803601f808d020c082105814211a408333e84c249140632c0841632b809e227813e04b80d9009c326016401f0708319006e7c60164007001802201880262f08006008805600482f605f8aee02b800a0268b0a028801e34680c23248c9a04d9bd600684de020401f001802201580ae002801e03b9925007c006008805600482f605f809a028801e020c3721c48155009c02200182f602b800a004805602a8082022a7c64e3837231e8025022c49605f808a030935e7d040c33d18869022c17e35d8d9a3c0886a7cf40830018022018c0ae0158d61006cbc2006a219009e136366a139007cb069ada355006c2aa0a78711001c0220188aee0018bc22209c3e037801e022a356993837a00289c601b40072bb80c6030a35600480c6030a78a2bb82c20a9a66a11c806211e82f60448b0a4ae83721c484022d7812a006808205c81560568d760028006377836e09f802636a415b7bc9f2a0629e29055de2e7bd818a7cb41375bc8f7a649412b2f280da70f868e394833d031c062756847a04480c605a8129031dd5a0448aee0aaa75205a80c504ac0c6037801e24541130189245023c08e00241030b28c56017408f358819d018c0220bf802204080628c48ae204a8b39018c1022f4808e70f811201880ae04d40630448bd2023923e040a31270f80622c94113040a3120c0829e04b41030238bd20088ae60558102056815d040c0222b98112008868e2f4808e03681022ce80bd040c0122f4808e03681623948e5e008868e00280b604e816a05b810203580d25898f6a58a41031a3800a0409dc905bc68e0028c22307986e3de981d05ac68e152416704e8166034962a1aa960d059dde619b9da9058cbd202380da7568021057c0da044415b167859a76941570148a4a036414f19498f1052c00600241473748bfe15c41432f18d35046c19e04641230488021047c086002411b3798009016c012008811a0028f62016411b009805b008811a870811e65b811a01680060028f4642a99d9016c8e601697f203399c605080ae0029b1a147a6de0bd972d050d9c60468a5e047996e39f805a0bd840a5cb41336ef9bba15481b503bc02603b411f04581325cb85be643802204c811e0168aee1a38006004800e67099c605582b504cc04e047c0ee04781165cb411f00880120028f62046a1c201682c616f87066438aee09193ae3d199da01280fe67099ca04799c601580d21d68e4a97ca5e204e80e69d491c6787411f0558b868b6a7ed046c022046811e67699d604c813701b800904ccb0601682f6001800e5cb99c60838011047c11e008400f02b800d046c11a008412f2bea7a1046c11a047c06e0098009046cf42675405b02d805903bcf62002405b00880ee016966903bcf6259a40a702980ed002c00a045c2f60084113014809a2c9410f23d813501fc02a01f4107099839901ac06a00040f730b8001012c0f60124103148894103fd2361c340fb03a8b3503dc02a11b40eb00a94b5039c02a2bd40df1ee877d036c7ba1e240c71ee878102fc7ba31c4037251803502ac7f200d40a31fd8035025cc4a00d4063293803500ec02a30e400b00280625e5809601880220bf86c600e8a3200286d60bf86c62c584fe0cf8f4e1b98fae8709b0e09688e605582d1025c09600280a261a4097018800a2708062002979601880222c584fe0bf86c6033863a00e8a322bb800a0858b8a405957e02886d62bc9b0e9a2809600d40a33d38061025c2168ae81de0d682c20a582cd018c022002974e0189a3602582fe1b182162c584fe2bb833e870a68a23980aa69240970189a360029a7600882fe2c584fe00e86c65d3981a0338ada00d911e4e1833e025953e18b82be3e6901a40c912a30f90f64e28a863be8861025c6520288305018c0220bf86c65d3800a00e8a322618062025803502ac13664c40a317a98f1025c2fe1b182162c584fe0cfa1c21b98a5e23986be692403b002809600e9a59025c00a669800a00ec9c60cf400b00480b602586c608580aa00e94022c180220288ece2b18ee267497360a6a55240b800a1c39a5a0129a369a09a4a9a280365ea861e02f404b2c1802a1dc8aa63eba42e26e8b35002c03a008802a0128db6002404b))) (q (q (ReplayFast.packedGroup 5 0x2bb82f62c2a28600a81a6392a5f200d871a187858a97880e600380265d199866048fbe64a402700992e25189325009c0022ad82461f6803a3ad80a68eb8095000c012045801a02d803e0118002033801a02d803e0098017005803205486fe2fd400b1818009012c4ce00240030009809011c0025cf40433d1800900fc00259f403313e8009009c002648401f01b8009006cf620024017008800a24c88e600f400f2c1a751002c04a00580220bd82fe57a800e2bb800a5c480121e184ee5b8401700080222bb800a0038796004804a0058a420858212622935608381de1878c16009829a4c58a7e68e8e660ba4017000804a00380222bb800a0bf801259f80165a580425c18019005c00200882fe01280120038aee002967e866913a30f8f425a49d36001970600981de19f9686394a3f1003c0222bb800a0bf814a004800e0058042011a78a384804a00081de5a09a2a0828031005c002003802205282fe01296820858aee0028a4200480d268a8016007802607782564068c3e19f812e69040170008022052804a6948f426938aee002801268a891a00382fe5a0821629080d24fa93ee89d902e40c8c3e445960209589c669089aa4e2854603281e220b88323858015003c0220bd814a0129741000c11e0008022870806d002c00e002404b0138009011c0fa002404303a800900dc6621b6402f8dc805900ae24e016401f0aa8059000c02202682fe04e80220bd894a05f802a008868e002800203b8f46608400300780221a3800a0268002001801221380d6147854a74f9d667709d2a0198076042988500ac04a008401f000802a9e9805a001a72a11988fa2c4802295b84724a6804a2c883161a3800a0bf809a2c28b02004801e02f816e15780729c4802e1648e620598e024388cc900bc00a9c4802e034960e5868522304402f7729e367949d5e26989e1007c002001802a9ca84663388b1200884729e9929a2c88316026868e2c28b020048a3a00b814600780420c5855e01c814e00d40430c5859e164855e01c87b600dc0b2040402f000800600aa72a3388b120c58a3a0088b22464402b008816a0088b22026868e001802a0d9883a00b80be2ee859a0c58a3a1698ebd00bc00600a841607780221a3800a0bf82f6252809a004819e44d859a23b80ba1488b9e1cd835d00ac59a16980220128b221a3802e00a8a06011402f008804a1a3a22e0cf402b0088b0a0008b1216685a6338804a2c8809a1a3801e13d833d) (ReplayFast.packedGroup 2 0x2b580f25a0805628a875a00596568539032445804a5834017001801e00890aa002400f001800e00b801d003c0220bf8009001c022004800e00980d200580060109939009c002003821600180122bb80520108b260159a520439939003c0060bd80425d54007007a602001a43a2978012)) (ReplayFast.packedGroup 1 0x1a02d80020038ed600192a200882f6004826e57a829a002801e87080fe5a18986))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z156:=zu 3 0 [1,11,35] (by decide)
  have Z158:=zu 3 0 [7,11,19] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z161:=zu 3 0 [11,19,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z188:=zl 3 1 [2,1,7,11,19] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z191:=zl 3 1 [2,1,11,19,35] (by decide)
  have Z192:=zl 3 1 [2,7,11,19,35] (by decide)
  have Z193:=zl 3 1 [1,7,11,19,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z302:=zu 6 0 [7,4,14] (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z491:=zu 9 1 [8,13,25] (by decide)
  have Z497:=zu 9 1 [11,13,25] (by decide)
  have Z498:=zu 9 1 [11,13,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z502:=zu 9 1 [13,1,25] (by decide)
  have Z504:=zu 9 1 [13,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z573:=zu 11 0 [10,3,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z596:=zu 11 1 [10,15,3] (by decide)
  have Z597:=zu 11 1 [10,15,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z602:=zu 11 1 [9,15,3] (by decide)
  have Z603:=zu 11 1 [9,15,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z608:=zu 11 1 [15,3,27] (by decide)
  have Z609:=zu 11 1 [15,3,43] (by decide)
  have Z610:=zu 11 1 [15,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z698:=zu 13 1 [12,15,9] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z755:=zu 14 1 [15,10,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z804:=zu 15 1 [14,13,11] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z810:=zu 15 1 [14,11,47] (by decide)
  have Z816:=zu 15 1 [13,11,47] (by decide)
  have Z828:=zl 15 1 [14,11,7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z908:=zl 17 0 [16,21,25,1,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z990:=zu 19 0 [18,17,23] (by decide)
  have Z991:=zu 19 0 [18,17,27] (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z994:=zu 19 0 [18,23,27] (by decide)
  have Z995:=zu 19 0 [18,23,3] (by decide)
  have Z996:=zu 19 0 [18,23,51] (by decide)
  have Z997:=zu 19 0 [18,27,3] (by decide)
  have Z998:=zu 19 0 [18,27,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1000:=zu 19 0 [17,23,27] (by decide)
  have Z1001:=zu 19 0 [17,23,3] (by decide)
  have Z1002:=zu 19 0 [17,23,51] (by decide)
  have Z1003:=zu 19 0 [17,27,3] (by decide)
  have Z1004:=zu 19 0 [17,27,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1006:=zu 19 0 [23,27,3] (by decide)
  have Z1007:=zu 19 0 [23,27,51] (by decide)
  have Z1008:=zu 19 0 [23,3,51] (by decide)
  have Z1009:=zu 19 0 [27,3,51] (by decide)
  have Z1010:=zl 19 0 [18,17,23,27,3] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1067:=zl 20 0 [21,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1077:=zu 20 1 [21,28,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1122:=zu 21 1 [20,23,17] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1134:=zu 21 1 [23,17,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1203:=zu 23 0 [22,21,31] (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1206:=zu 23 0 [22,19,31] (by decide)
  have Z1207:=zu 23 0 [22,19,7] (by decide)
  have Z1209:=zu 23 0 [22,31,7] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1212:=zu 23 0 [21,19,31] (by decide)
  have Z1213:=zu 23 0 [21,19,7] (by decide)
  have Z1214:=zu 23 0 [21,19,55] (by decide)
  have Z1215:=zu 23 0 [21,31,7] (by decide)
  have Z1216:=zu 23 0 [21,31,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1218:=zu 23 0 [19,31,7] (by decide)
  have Z1219:=zu 23 0 [19,31,55] (by decide)
  have Z1220:=zu 23 0 [19,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1225:=zl 23 0 [22,21,31,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1248:=zl 23 1 [22,21,19,31,7] (by decide)
  have Z1250:=zl 23 1 [22,21,19,7,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1252:=zl 23 1 [22,19,31,7,55] (by decide)
  have Z1253:=zl 23 1 [21,19,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1281:=zu 24 1 [25,26,28] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1286:=zu 24 1 [25,28,8] (by decide)
  have Z1287:=zu 24 1 [25,28,56] (by decide)
  have Z1293:=zu 24 1 [26,28,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1336:=zu 25 1 [24,27,9] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1389:=zu 26 1 [27,24,10] (by decide)
  have Z1390:=zu 26 1 [27,24,58] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1392:=zu 26 1 [27,30,10] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1403:=zu 26 1 [30,18,10] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1413:=m.sepC 27 (by decide)
  have Z1418:=zu 27 0 [26,31,19] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1421:=zu 27 0 [26,19,11] (by decide)
  have Z1422:=zu 27 0 [26,19,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1430:=zu 27 0 [31,19,11] (by decide)
  have Z1431:=zu 27 0 [31,19,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1433:=zu 27 0 [19,11,59] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1443:=zu 27 1 [26,25,59] (by decide)
  have Z1449:=zu 27 1 [26,11,59] (by decide)
  have Z1455:=zu 27 1 [25,11,59] (by decide)
  have Z1464:=zl 27 1 [26,31,19,11,59] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1505:=zu 28 1 [30,24,60] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1544:=zl 29 0 [28,25,21,13,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1610:=zu 30 1 [28,26,14] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1629:=zu 31 0 [30,29,63] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1634:=zu 31 0 [30,23,63] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1640:=zu 31 0 [29,23,63] (by decide)
  have Z1643:=zu 31 0 [27,23,63] (by decide)
  have Z1646:=zl 31 0 [30,29,27,23,15] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1745:=zu 33 0 [35,41,49] (by decide)
  have Z1746:=zu 33 0 [35,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2074:=zl 39 0 [38,35,47,55,7] (by decide)
  have Z2075:=zl 39 0 [37,35,47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2080:=zu 39 1 [38,35,47] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2102:=m.sepC 40 (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2172:=zu 41 0 [45,33,57] (by decide)
  have Z2174:=zu 41 0 [45,57,9] (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2365:=zu 45 1 [44,61,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2476:=zu 47 1 [45,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2647:=zu 51 0 [55,35,19] (by decide)
  have Z2648:=zu 51 0 [59,35,19] (by decide)
  have Z2649:=zl 51 0 [50,49,55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2676:=zl 51 1 [50,49,55,59,19] (by decide)
  have Z2677:=zl 51 1 [50,49,55,35,19] (by decide)
  have Z2678:=zl 51 1 [50,49,59,35,19] (by decide)
  have Z2679:=zl 51 1 [50,55,59,35,19] (by decide)
  have Z2680:=zl 51 1 [49,55,59,35,19] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2769:=zu 53 1 [52,61,21] (by decide)
  have Z2770:=zu 53 1 [52,37,21] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2775:=zu 53 1 [55,61,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2778:=zu 53 1 [49,61,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2780:=zu 53 1 [61,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2805:=zu 54 0 [50,62,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2850:=zu 55 0 [54,39,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2859:=zu 55 0 [51,39,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2952:=zu 57 0 [56,61,41] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2963:=zu 57 0 [61,49,41] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3080:=zu 59 1 [58,57,51] (by decide)
  have Z3087:=zu 59 1 [58,51,27] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3093:=zu 59 1 [57,51,27] (by decide)
  have Z3094:=zu 59 1 [57,43,27] (by decide)
  have Z3098:=zu 59 1 [51,43,27] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3213:=zu 62 0 [63,60,54] (by decide)
  have Z3215:=zu 62 0 [63,60,30] (by decide)
  have Z3216:=zu 62 0 [63,58,54] (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3274:=zu 63 0 [62,47,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3280:=zu 63 0 [61,47,31] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3283:=zu 63 0 [59,47,31] (by decide)
  have Z3284:=zu 63 0 [55,47,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3376:=zb 5 3 (by decide)
  have Z3378:=zb 5 4 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3384:=zb 6 1 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3393:=zb 7 1 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  intro h16 h63 h64 h70 h72 h78 h80 h84 h87 h90 h94 h96 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u26 := (R u90 (m.sepC 25 (by decide)) 90)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u47 := (R u63 (R u45 (R u43 (zu 46 0 [44,42,62] (by decide)) 43) 45) 63)
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28270 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 7 5 (by decide)),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),bk1.1.1.1.1.2.1⟩,⟨(R Z1094 u87 87),(R (zp true [31,55] [16] 1 0 (by decide)) u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1879,(R (zp true [19,28,61] [] 0 0 (by decide)) u84 84),Z1879,Z1879⟩,⟨bk113.2.1.1.2.2.1,(zp false [17,53] [46] 0 1 (by decide)),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨(R (R Z193 u72 72) u84 84),(zb 33 3 (by decide)),(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),(R (R Z193 u72 72) u84 84)⟩,⟨Z1213,(R (zp true [7,21,35] [] 0 0 (by decide)) u72 72),Z1213,Z1213⟩,⟨Z2056,(zp true [21,55,59] [] 0 0 (by decide)),Z2056,Z2056⟩,⟨Z2775,(zp false [33,51] [40] 1 0 (by decide)),Z2775,Z2775⟩⟩,⟨⟨(R u90 Z501 90),(m.conC 7 (by decide)),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1400,(R (zp true [11,19,21] [] 0 0 (by decide)) u84 84),Z1400,Z1400⟩,⟨bk107.1.2.2.1.2.1,(zp true [28,47,61] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨bk113.2.2.2.1.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R (R u80 (R Z828 u72 72) 80) u96 96),(zp true [14,41] [32] 0 1 (by decide)),(R (R u80 (R Z828 u72 72) 80) u96 96),(R (R u80 (R Z828 u72 72) 80) u96 96)⟩,⟨Z1610,(zp true [14,21,59] [] 0 0 (by decide)),Z1610,Z1610⟩,⟨(R u109 (R u78 Z2364 78) 109),(zp true [38,47,59] [] 0 0 (by decide)),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u64 Z3173 64),(zp false [6,20,23] [] 0 0 (by decide)),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 0 (by decide)),(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.1⟩,⟨Z1110,(zp true [37,55] [32] 0 1 (by decide)),Z1110,Z1110⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [19,37,41] [] 0 0 (by decide)) u84 84),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2659,(zp false [20,27] [40] 1 0 (by decide)),Z2659,Z2659⟩⟩,⟨⟨(R Z272 u14 14),(zb 38 3 (by decide)),(zp false [51,53,54] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (zp true [7,28,31] [] 0 0 (by decide)) u72 72) u96 96),(R (R (R Z1250 u72 72) u84 84) u87 87),(R (R (R Z1250 u72 72) u84 84) u87 87)⟩,⟨Z2075,(R (zp true [22,35,61] [] 0 0 (by decide)) u87 87),Z2075,Z2075⟩,⟨(R u63 Z2805 63),(zp false [3,6,27] [] 0 0 (by decide)),(R u63 Z2805 63),(R u63 Z2805 63)⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,28] [16] 1 0 (by decide)) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1432,(zp true [11,21,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [31,38,41] [] 0 0 (by decide)) u96 96),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨Z2983,(zp false [3,39,51] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨(R u90 Z927 90),(zp true [21,28] [32] 0 1 (by decide)),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1646 u16 16),(R (zp true [14,31,38] [] 0 0 (by decide)) u96 96),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨bk49.1.1.2.2.2.2,(zp false [3,18] [40] 1 0 (by decide)),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨(R u64 (R u63 Z3265 63) 64),(zp false [6,53,54] [] 0 0 (by decide)),(R u64 (R u63 Z3265 63) 64),(R u64 (R u63 Z3265 63) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 20 3 (by decide)),(R (zp false [23,29,53] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.1.1⟩,⟨Z1149,(zp true [47,61] [16] 1 0 (by decide)),Z1149,Z1149⟩,⟨Z1981,(R (zp true [21,22,59] [] 0 0 (by decide)) u87 87),Z1981,Z1981⟩,⟨bk49.2.2.1.2.1,(zp false [23,51] [40] 1 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(zb 47 0 (by decide)),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u90 Z1335 90),(R (zp true [7,35,41] [] 0 0 (by decide)) u72 72),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z2102,(R (zp true [26,31,37] [] 0 0 (by decide)) u96 96),Z2102,Z2102⟩,⟨(R u64 Z2845 64),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u80 Z608 80),(R (zp true [7,55] [32] 0 1 (by decide)) u72 72),(R u80 Z608 80),(R u80 Z608 80)⟩,⟨Z1505,(R (zp true [11,31,38] [] 0 0 (by decide)) u96 96),Z1505,Z1505⟩,⟨bk45.1.2.1.2.2.2,(zp true [35,37,41] [] 0 0 (by decide)),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk107.2.2.1.2.2.2,(R (zp false [5,17,39] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨Z992,(R (R (zp true [22,31] [32] 0 1 (by decide)) u87 87) u96 96),Z992,Z992⟩,⟨Z1779,(zp true [14,41,59] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨Z2522,(R (zp false [5,20] [40] 1 0 (by decide)) u70 70),Z2522,Z2522⟩,⟨(R u64 Z3281 64),(zp false [17,20,53] [] 0 0 (by decide)),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 26 2 (by decide)),(R (zp false [27,29,51] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.2⟩,⟨Z1165,(R (zp true [7,14,41] [] 0 0 (by decide)) u72 72),Z1165,Z1165⟩,⟨Z2026,(zp true [21,35,55] [] 0 0 (by decide)),Z2026,Z2026⟩,⟨Z2754,(zp false [27,54] [40] 1 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z406,(zb 53 2 (by decide)),Z406,Z406⟩,⟨Z1361,(R (zp true [7,41,59] [] 0 0 (by decide)) u72 72),Z1361,Z1361⟩,⟨Z2203,(R (zp true [28,31,37] [] 0 0 (by decide)) u96 96),Z2203,Z2203⟩,⟨Z2870,(zp false [3,23,33] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),(zp true [11,55] [16] 1 0 (by decide)),(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1572,(zp true [11,41,55] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk109.1.2.1.1.2,(zp true [37,38,41] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3102,(R (zp false [5,23,51] [] 0 0 (by decide)) u70 70),Z3102,Z3102⟩⟩,⟨⟨Z1008,(zp true [28,38] [32] 0 1 (by decide)),Z1008,Z1008⟩,⟨Z1843,(R (zp true [19,21,59] [] 0 0 (by decide)) u84 84),Z1843,Z1843⟩,⟨bk113.1.2.2.2.1,(zp false [6,24] [40] 1 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3352,(zp false [17,39,51] [] 0 0 (by decide)),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 9 4 (by decide)),(zp false [18,30,51] [] 0 0 (by decide)),bk1.1.1.2.2.2.1⟩,⟨Z1098,(R (zp true [31,61] [16] 1 0 (by decide)) u96 96),Z1098,Z1098⟩,⟨Z1885,(R (R (zp true [19,31,41] [] 0 0 (by decide)) u84 84) u96 96),Z1885,Z1885⟩,⟨Z2626,(zp false [18,24] [40] 1 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 35 1 (by decide)),(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.2.2⟩,⟨Z1217,(R (zp true [7,21,55] [] 0 0 (by decide)) u72 72),Z1217,Z1217⟩,⟨Z2060,(R (R (zp true [22,26,31] [] 0 0 (by decide)) u87 87) u96 96),Z2060,Z2060⟩,⟨Z2779,(zp false [51,53] [40] 1 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z512,(zb 62 3 (by decide)),Z512,Z512⟩,⟨Z1410,(R (zp true [11,19,35] [] 0 0 (by decide)) u84 84),Z1410,Z1410⟩,⟨bk107.2.1.1.1.2.1,(R (zp true [31,35,38] [] 0 0 (by decide)) u96 96),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2946,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),Z2946,Z2946⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [14,59] [32] 0 1 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (zp true [14,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R (R (R Z1622 u87 87) u96 96) u127 127),(R (R (R Z1622 u87 87) u96 96) u127 127)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp true [38,59,61] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3201,(zp false [6,23,54] [] 0 0 (by decide)),Z3201,Z3201⟩⟩⟩,⟨⟨⟨Z35,(zb 17 4 (by decide)),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),Z35⟩,⟨Z1114,(zp true [38,41] [32] 0 1 (by decide)),Z1114,Z1114⟩,⟨Z1955,(R (zp true [19,41,55] [] 0 0 (by decide)) u84 84),Z1955,Z1955⟩,⟨Z2666,(zp false [20,33] [40] 1 0 (by decide)),Z2666,Z2666⟩⟩,⟨⟨Z308,(zb 41 0 (by decide)),Z308,Z308⟩,⟨Z1254,(R (zp true [7,28,55] [] 0 0 (by decide)) u72 72),Z1254,Z1254⟩,⟨Z2080,(R (zp true [22,41,59] [] 0 0 (by decide)) u87 87),Z2080,Z2080⟩,⟨Z2819,(zp false [3,6,54] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R Z586 u16 16),(R (R (zp true [7,31] [32] 0 0 (by decide)) u72 72) u96 96),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u90 Z1443 90),(zp true [11,26,28] [] 0 0 (by decide)),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨bk107.2.1.2.2.1.1,(R (zp true [31,38,61] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨(R u90 Z2988 90),(zp false [3,51,57] [] 0 0 (by decide)),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩,⟨⟨Z958,(zp true [21,35] [32] 0 1 (by decide)),Z958,Z958⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [14,31,59] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [3,27] [40] 1 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨(R u64 (R u63 Z3269 63) 64),(R (zp false [9,23,29] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3269 63) 64),(R u64 (R u63 Z3269 63) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 22 5 (by decide)),(zp false [23,30,39] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1153,(zp true [59,61] [32] 0 1 (by decide)),Z1153,Z1153⟩,⟨(R Z1991 u70 70),(zp true [21,28,59] [] 0 0 (by decide)),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨bk113.2.2.1.1.2.2,(zp false [23,57] [40] 1 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z357,(m.conC 10 (by decide)),Z357,Z357⟩,⟨(R u90 Z1342 90),(R (zp true [7,35,61] [] 0 0 (by decide)) u72 72),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [26,31,59] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨(R u64 Z2849 64),(zp false [3,18,51] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨Z615,(zp true [11,14] [16] 1 0 (by decide)),Z615,Z615⟩,⟨(R Z1513 u94 94),(R (zp true [11,31,59] [] 0 0 (by decide)) u96 96),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨bk109.1.2.2.2.2.2,(zp true [35,37,61] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u64 Z3065 64),(R (R (zp false [5,18,29] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨Z996,(R (zp true [22,61] [16] 1 0 (by decide)) u87 87),Z996,Z996⟩,⟨Z1784,(zp true [14,55,59] [] 0 0 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.1.2.1,(R (zp false [5,24] [40] 1 0 (by decide)) u70 70),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨(R u64 Z3290 64),(zp false [17,23,53] [] 0 0 (by decide)),(R u64 Z3290 64),(R u64 Z3290 64)⟩⟩⟩,⟨⟨⟨Z159,(zb 27 3 (by decide)),(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z159⟩,⟨Z1172,(R (R (zp true [7,19,21] [] 0 0 (by decide)) u72 72) u84 84),Z1172,Z1172⟩,⟨Z2043,(zp true [21,37,47] [] 0 0 (by decide)),Z2043,Z2043⟩,⟨Z2759,(R (zp false [29,33] [46] 0 1 (by decide)) u94 94),Z2759,Z2759⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zb 54 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1383,(R (zp true [7,47,61] [] 0 0 (by decide)) u72 72),Z1383,Z1383⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [28,31,55] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2878,(zp false [3,23,54] [] 0 0 (by decide)),Z2878,Z2878⟩⟩,⟨⟨(R (R Z748 u16 16) u47 47),(zp true [11,61] [32] 0 1 (by decide)),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨(R u63 Z1581 63),(zp true [11,55,59] [] 0 0 (by decide)),(R u63 Z1581 63),(R u63 Z1581 63)⟩,⟨bk45.2.2.1.1.1,(zp true [37,38,61] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨bk45.2.2.2.1.1,(R (zp false [5,27,30] [] 0 0 (by decide)) u70 70),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨Z1042,(zp true [28,55] [32] 0 1 (by decide)),Z1042,Z1042⟩,⟨Z1853,(R (R (zp true [19,22,55] [] 0 0 (by decide)) u84 84) u87 87),Z1853,Z1853⟩,⟨bk113.1.2.1.2.1,(zp false [6,53] [40] 1 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3373,(zp false [18,23,39] [] 0 0 (by decide)),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 11 3 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨Z1102,(zp true [35,41] [32] 0 1 (by decide)),Z1102,Z1102⟩,⟨Z1889,(R (R (zp true [19,31,61] [] 0 0 (by decide)) u84 84) u96 96),Z1889,Z1889⟩,⟨Z2647,(zp false [18,30] [46] 0 1 (by decide)),Z2647,Z2647⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 37 0 (by decide)),(zp false [30,33,39] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1221,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u72 72) u87 87),Z1221,Z1221⟩,⟨Z2064,(R (R (zp true [22,31,37] [] 0 0 (by decide)) u87 87) u96 96),Z2064,Z2064⟩,⟨Z2783,(zp false [53,57] [40] 1 0 (by decide)),Z2783,Z2783⟩⟩,⟨⟨bk43.1.1.2.1.1,(zb 63 1 (by decide)),bk43.1.1.2.1.1,bk43.1.1.2.1.1⟩,⟨Z1418,(R (zp true [11,19,55] [] 0 0 (by decide)) u84 84),Z1418,Z1418⟩,⟨Z2242,(R (zp true [31,35,59] [] 0 0 (by decide)) u96 96),Z2242,Z2242⟩,⟨(R Z2968 u26 26),(zp false [3,30,39] [] 0 0 (by decide)),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (zp true [19,21] [32] 0 1 (by decide)) u84 84),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1627,(R (zp true [14,26,31] [] 0 0 (by decide)) u96 96),Z1627,Z1627⟩,⟨(R u80 Z2479 80),(zp true [41,55,59] [] 0 0 (by decide)),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨(R (R Z3208 u94 94) u128 128),(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),(R (R Z3208 u94 94) u128 128),(R (R Z3208 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 18 2 (by decide)),(R (zp false [23,27,29] [] 0 0 (by decide)) u94 94),bk1.1.2.2.1.2.1⟩,⟨Z1128,(zp true [41,47] [32] 0 1 (by decide)),Z1128,Z1128⟩,⟨Z1964,(R (zp true [19,47,61] [] 0 0 (by decide)) u84 84),Z1964,Z1964⟩,⟨(R Z2676 u84 84),(zp false [20,54] [40] 1 0 (by decide)),(R Z2676 u84 84),(R Z2676 u84 84)⟩⟩,⟨⟨Z321,(zb 42 0 (by decide)),Z321,Z321⟩,⟨(R Z1279 u26 26),(R (R (zp true [7,31,38] [] 0 0 (by decide)) u72 72) u96 96),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2087,(R (zp true [22,55,59] [] 0 0 (by decide)) u87 87),Z2087,Z2087⟩,⟨(R (R Z2837 u87 87) u127 127),(zp false [3,17,18] [] 0 0 (by decide)),(R (R Z2837 u87 87) u127 127),(R (R Z2837 u87 87) u127 127)⟩⟩,⟨⟨(R Z590 u16 16),(R (zp true [7,38] [16] 1 0 (by decide)) u72 72),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1466,(zp true [11,26,55] [] 0 0 (by decide)),Z1466,Z1466⟩,⟨bk107.2.1.2.2.1.2,(R (zp true [31,41,61] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.1.2,bk107.2.1.2.2.1.2⟩,⟨Z2993,(R (R (zp false [5,6,29] [] 0 0 (by decide)) u70 70) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z982,(zp true [21,38] [32] 0 1 (by decide)),Z982,Z982⟩,⟨Z1746,(zp true [14,35,61] [] 0 0 (by decide)),Z1746,Z1746⟩,⟨bk113.1.1.2.2.1,(zp false [3,39] [40] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R u64 (R u63 Z3273 63) 64),(zp false [17,18,23] [] 0 0 (by decide)),(R u64 (R u63 Z3273 63) 64),(R u64 (R u63 Z3273 63) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 23 4 (by decide)),(zp false [23,33,51] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1157,(R (zp true [7,11,41] [] 0 0 (by decide)) u72 72),Z1157,Z1157⟩,⟨(R Z1995 u70 70),(R (zp true [21,31,41] [] 0 0 (by decide)) u96 96),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨bk113.2.2.1.2.2.2,(zp false [24,51] [40] 1 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨Z365,(zb 48 5 (by decide)),Z365,Z365⟩,⟨(R u90 Z1349 90),(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2174,(zp true [26,37,61] [] 0 0 (by decide)),Z2174,Z2174⟩,⟨Z2853,(zp false [3,20,33] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (zp true [11,31] [16] 1 0 (by decide)) u96 96),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R Z1517 u94 94),(zp true [11,35,55] [] 0 0 (by decide)),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨bk109.1.2.2.1.2,(zp true [35,38,61] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3087,(R (zp false [5,20,33] [] 0 0 (by decide)) u70 70),Z3087,Z3087⟩⟩,⟨⟨Z1000,(zp true [26,37] [32] 0 1 (by decide)),Z1000,Z1000⟩,⟨bk107.1.1.2.1.2.2,(R (zp true [19,21,26] [] 0 0 (by decide)) u84 84),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [5,33] [40] 1 0 (by decide)) u70 70),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3320,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z164,(zb 29 3 (by decide)),(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z164⟩,⟨Z1204,(R (R (zp true [7,19,35] [] 0 0 (by decide)) u72 72) u84 84),Z1204,Z1204⟩,⟨Z2048,(zp true [21,38,55] [] 0 0 (by decide)),Z2048,Z2048⟩,⟨Z2764,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2764,Z2764⟩⟩,⟨⟨Z463,(zb 57 0 (by decide)),Z463,Z463⟩,⟨Z1389,(R (zp true [11,14,19] [] 0 0 (by decide)) u84 84),Z1389,Z1389⟩,⟨bk43.1.2.1.2.2.1,(zp true [28,35,55] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨(R Z2887 u128 128),(zp false [3,24,39] [] 0 0 (by decide)),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u80 Z755 80),(R (zp true [14,31] [16] 1 0 (by decide)) u96 96),(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R u63 Z1585 63),(R (R (zp true [14,19,31] [] 0 0 (by decide)) u84 84) u96 96),(R u63 Z1585 63),(R u63 Z1585 63)⟩,⟨bk109.2.2.1.1.1,(zp true [37,41,61] [] 0 0 (by decide)),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨bk109.2.2.1.2.2.2,(R (R (zp false [5,29,51] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.2.1.2.2.2,bk109.2.2.1.2.2.2⟩⟩,⟨⟨Z1065,(R (zp true [31,35] [32] 0 1 (by decide)) u96 96),Z1065,Z1065⟩,⟨Z1862,(R (R (zp true [19,26,31] [] 0 0 (by decide)) u84 84) u96 96),Z1862,Z1862⟩,⟨bk49.2.1.2.1.2.2,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩,⟨Z3380,(zp false [18,27,30] [] 0 0 (by decide)),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 2 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z1106,(zp true [35,59] [32] 0 1 (by decide)),Z1106,Z1106⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [19,35,47] [] 0 0 (by decide)) u84 84),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨Z2651,(zp false [18,57] [40] 1 0 (by decide)),Z2651,Z2651⟩⟩,⟨⟨(R Z268 u14 14),(zb 37 5 (by decide)),(zp false [30,51,53] [] 0 0 (by decide)),(R Z268 u14 14)⟩,⟨Z1225,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u72 72) u87 87),Z1225,Z1225⟩,⟨Z2068,(R (R (zp true [22,31,55] [] 0 0 (by decide)) u87 87) u96 96),Z2068,Z2068⟩,⟨Z2787,(R (zp false [3,5,30] [] 0 0 (by decide)) u70 70),Z2787,Z2787⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,21] [16] 1 0 (by decide)) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1422,(zp true [11,21,35] [] 0 0 (by decide)),Z1422,Z1422⟩,⟨bk43.2.1.2.1.1,(R (zp true [31,37,47] [] 0 0 (by decide)) u96 96),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨Z2975,(zp false [3,33,39] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨Z906,(R (zp true [19,47] [16] 1 0 (by decide)) u84 84),Z906,Z906⟩,⟨Z1636,(zp true [14,28,35] [] 0 0 (by decide)),Z1636,Z1636⟩,⟨bk49.1.1.1.2.2.1,(zp true [47,55,61] [] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨(R u64 (R u63 Z3215 63) 64),(zp false [6,33,39] [] 0 0 (by decide)),(R u64 (R u63 Z3215 63) 64),(R u64 (R u63 Z3215 63) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 19 3 (by decide)),(R (zp false [23,29,30] [] 0 0 (by decide)) u94 94),bk1.1.2.2.2.1.1⟩,⟨(R Z1144 u70 70),(zp true [47,55] [16] 1 0 (by decide)),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1969,(R (zp true [21,22,28] [] 0 0 (by decide)) u87 87),Z1969,Z1969⟩,⟨(R Z2680 u84 84),(R (zp false [23,29] [40] 1 0 (by decide)) u94 94),(R Z2680 u84 84),(R Z2680 u84 84)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(zb 44 1 (by decide)),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u90 Z1286 90),(R (R (zp true [7,31,59] [] 0 0 (by decide)) u72 72) u96 96),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2098 u72 72),(zp true [26,28,37] [] 0 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2841,(zp false [3,17,39] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨Z599,(R (zp true [7,47] [32] 0 0 (by decide)) u72 72),Z599,Z599⟩,⟨Z1474,(zp true [11,28,55] [] 0 0 (by decide)),Z1474,Z1474⟩,⟨Z2294,(R (zp true [31,55,59] [] 0 0 (by decide)) u96 96),Z2294,Z2294⟩,⟨(R u63 bk43.2.2.2.2.2.1 63),(R (R (zp false [5,9,29] [] 0 0 (by decide)) u70 70) u94 94),(R u63 bk43.2.2.2.2.2.1 63),(R u63 bk43.2.2.2.2.2.1 63)⟩⟩,⟨⟨(R Z986 u84 84),(zp true [21,55] [32] 0 1 (by decide)),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1768,(zp true [14,37,61] [] 0 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,57] [40] 1 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨(R u64 Z3277 64),(zp false [17,18,51] [] 0 0 (by decide)),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 24 3 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨Z1161,(R (zp true [7,11,61] [] 0 0 (by decide)) u72 72),Z1161,Z1161⟩,⟨(R Z2018 u47 47),(R (zp true [21,31,61] [] 0 0 (by decide)) u96 96),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2731,(R (zp false [27,29] [40] 1 0 (by decide)) u94 94),Z2731,Z2731⟩⟩,⟨⟨(R Z375 u16 16),(zb 51 4 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R u90 Z1356 90) u94 94),(R (zp true [7,38,59] [] 0 0 (by decide)) u72 72),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2178,(zp true [26,55,59] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2859,(zp false [3,20,54] [] 0 0 (by decide)),Z2859,Z2859⟩⟩,⟨⟨bk109.1.1.1.1.1,(zp true [11,38] [16] 1 0 (by decide)),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨(R (R Z1540 u14 14) u26 26),(zp true [11,37,59] [] 0 0 (by decide)),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.2.2,(zp true [35,47,61] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3098,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u70 70) u94 94),Z3098,Z3098⟩⟩,⟨⟨Z1004,(R (zp true [28,31] [32] 0 1 (by decide)) u96 96),Z1004,Z1004⟩,⟨bk107.1.1.2.2.2.1,(R (zp true [19,21,37] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,57] [40] 1 0 (by decide)) u70 70),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3326,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),(zb 31 4 (by decide)),(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),(R Z189 u72 72)⟩,⟨Z1209,(R (R (zp true [7,19,47] [] 0 0 (by decide)) u72 72) u84 84),Z1209,Z1209⟩,⟨Z2052,(zp true [21,41,59] [] 0 0 (by decide)),Z2052,Z2052⟩,⟨Z2771,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),Z2771,Z2771⟩⟩,⟨⟨(R u90 Z488 90),(m.conC 2 (by decide)),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1393,(zp true [11,14,38] [] 0 0 (by decide)),Z1393,Z1393⟩,⟨bk107.1.2.2.2.2.2,(zp true [28,41,55] [] 0 0 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨(R Z2891 u128 128),(zp false [3,27,33] [] 0 0 (by decide)),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),(zp true [14,37] [16] 1 0 (by decide)),(R u80 (R u78 Z804 78) 80),(R u80 (R u78 Z804 78) 80)⟩,⟨Z1589,(zp true [14,21,37] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.2.2.1,(zp true [37,55,59] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3158,(R (zp false [5,30,53] [] 0 0 (by decide)) u70 70),Z3158,Z3158⟩⟩,⟨⟨(R Z1089 u87 87),(R (zp true [31,38] [32] 0 1 (by decide)) u96 96),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1875,(R (R (zp true [19,28,31] [] 0 0 (by decide)) u84 84) u96 96),Z1875,Z1875⟩,⟨bk113.2.1.2.1.2.2,(zp false [17,23] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨Z3392,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3392,Z3392⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 9 0 (by decide)),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),bk1.1.1.1.2.1⟩,⟨Z1095,(R (zp true [31,55] [32] 0 1 (by decide)) u96 96),Z1095,Z1095⟩,⟨Z1882,(R (R (zp true [19,31,35] [] 0 0 (by decide)) u84 84) u96 96),Z1882,Z1882⟩,⟨bk113.2.1.1.1.2.2,(zp false [18,20] [40] 1 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z194,(zb 33 4 (by decide)),(R (zp false [29,39,57] [] 0 0 (by decide)) u94 94),Z194⟩,⟨Z1214,(R (zp true [7,21,37] [] 0 0 (by decide)) u72 72),Z1214,Z1214⟩,⟨Z2057,(zp true [21,55,61] [] 0 0 (by decide)),Z2057,Z2057⟩,⟨Z2776,(zp false [33,53] [40] 1 0 (by decide)),Z2776,Z2776⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(zb 62 0 (by decide)),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1403,(R (zp true [11,19,26] [] 0 0 (by decide)) u84 84),Z1403,Z1403⟩,⟨bk107.1.2.2.1.2.2,(zp true [28,55,59] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [14,47] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨(R (R Z1619 u87 87) u96 96),(zp true [14,21,61] [] 0 0 (by decide)),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u109 (R u78 Z2365 78) 109),(zp true [38,47,61] [] 0 0 (by decide)),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u64 Z3174 64),(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 1 (by decide)),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.1.2⟩,⟨Z1111,(zp true [37,59] [32] 0 1 (by decide)),Z1111,Z1111⟩,⟨bk109.1.1.2.2.2.1,(R (zp true [19,37,55] [] 0 0 (by decide)) u84 84),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2660,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2660,Z2660⟩⟩,⟨⟨(R Z273 u14 14),(zb 38 5 (by decide)),(R Z273 u14 14),(R Z273 u14 14)⟩,⟨(R (R (R Z1251 u72 72) u87 87) u96 96),(R (zp true [7,28,35] [] 0 0 (by decide)) u72 72),(R (R (R Z1251 u72 72) u87 87) u96 96),(R (R (R Z1251 u72 72) u87 87) u96 96)⟩,⟨Z2076,(R (zp true [22,37,59] [] 0 0 (by decide)) u87 87),Z2076,Z2076⟩,⟨(R u63 Z2807 63),(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),(R u63 Z2807 63),(R u63 Z2807 63)⟩⟩,⟨⟨Z565,(R (zp true [7,28] [32] 0 1 (by decide)) u72 72),Z565,Z565⟩,⟨Z1433,(zp true [11,21,61] [] 0 0 (by decide)),Z1433,Z1433⟩,⟨bk43.2.2.1.1.1,(R (zp true [31,38,47] [] 0 0 (by decide)) u96 96),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨Z2984,(zp false [3,39,53] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨(R Z932 u84 84),(R (zp true [21,31] [16] 1 0 (by decide)) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (zp true [14,31,41] [] 0 0 (by decide)) u96 96),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u49 Z2505 49),(zp false [3,20] [40] 1 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u63 Z3266 63) 64),(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3266 63) 64),(R u64 (R u63 Z3266 63) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 4 (by decide)),(R (zp false [23,29,54] [] 0 0 (by decide)) u94 94),bk65.1.2.2.1.2.2⟩,⟨Z1150,(zp true [47,61] [32] 0 1 (by decide)),Z1150,Z1150⟩,⟨Z1983,(R (zp true [21,22,61] [] 0 0 (by decide)) u87 87),Z1983,Z1983⟩,⟨bk49.2.1.2.2.2.1,(zp false [23,53] [40] 1 0 (by decide)),bk49.2.1.2.2.2.1,bk49.2.1.2.2.2.1⟩⟩,⟨⟨(R Z352 u87 87),(zb 47 1 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u90 Z1336 90),(R (zp true [7,35,47] [] 0 0 (by decide)) u72 72),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (zp true [26,31,41] [] 0 0 (by decide)) u96 96),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2846,(zp false [3,18,30] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R u80 Z609 80),(R (zp true [7,59] [16] 1 0 (by decide)) u72 72),(R u80 Z609 80),(R u80 Z609 80)⟩,⟨Z1506,(R (zp true [11,31,41] [] 0 0 (by decide)) u96 96),Z1506,Z1506⟩,⟨bk45.1.2.1.2.1,(zp true [35,37,47] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk107.2.2.1.2.2.1,(R (zp false [5,17,51] [] 0 0 (by decide)) u70 70),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨Z993,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),Z993,Z993⟩,⟨Z1780,(zp true [14,41,61] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨bk49.1.2.1.2.2.2,(R (zp false [5,20] [46] 0 1 (by decide)) u70 70),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨(R u64 Z3282 64),(R (zp false [17,23,29] [] 0 0 (by decide)) u94 94),(R u64 Z3282 64),(R u64 Z3282 64)⟩⟩⟩,⟨⟨⟨Z141,(zb 26 3 (by decide)),(R (zp false [27,29,53] [] 0 0 (by decide)) u94 94),Z141⟩,⟨Z1166,(R (zp true [7,14,55] [] 0 0 (by decide)) u72 72),Z1166,Z1166⟩,⟨Z2029,(zp true [21,35,59] [] 0 0 (by decide)),Z2029,Z2029⟩,⟨Z2755,(zp false [27,57] [40] 1 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(zb 53 3 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1362,(R (zp true [7,41,61] [] 0 0 (by decide)) u72 72),Z1362,Z1362⟩,⟨Z2204,(R (zp true [28,31,38] [] 0 0 (by decide)) u96 96),Z2204,Z2204⟩,⟨Z2872,(zp false [3,23,39] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨Z724,(zp true [11,55] [32] 0 1 (by decide)),Z724,Z724⟩,⟨Z1575,(zp true [11,41,59] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk109.2.1.2.1.1,(zp true [37,38,47] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3103 u128 128),(R (zp false [5,23,53] [] 0 0 (by decide)) u70 70),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z1009,(zp true [28,41] [32] 0 1 (by decide)),Z1009,Z1009⟩,⟨Z1844,(R (zp true [19,21,61] [] 0 0 (by decide)) u84 84),Z1844,Z1844⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3353,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 11 0 (by decide)),(zp false [18,30,53] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨Z1099,(R (zp true [31,61] [32] 0 1 (by decide)) u96 96),Z1099,Z1099⟩,⟨Z1886,(R (R (zp true [19,31,47] [] 0 0 (by decide)) u84 84) u96 96),Z1886,Z1886⟩,⟨Z2628,(zp false [18,27] [40] 1 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 35 2 (by decide)),(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.1⟩,⟨Z1218,(R (zp true [7,21,59] [] 0 0 (by decide)) u72 72),Z1218,Z1218⟩,⟨Z2061,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u96 96),Z2061,Z2061⟩,⟨Z2780,(zp false [51,53] [46] 0 1 (by decide)),Z2780,Z2780⟩⟩,⟨⟨bk43.1.1.1.1.1,(zb 62 4 (by decide)),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1411,(R (zp true [11,19,37] [] 0 0 (by decide)) u84 84),Z1411,Z1411⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [31,35,41] [] 0 0 (by decide)) u96 96),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2952,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),Z2952,Z2952⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [14,61] [16] 1 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨(R (R (R Z1623 u87 87) u96 96) u127 127),(R (zp true [14,22,59] [] 0 0 (by decide)) u87 87),(R (R (R Z1623 u87 87) u96 96) u127 127),(R (R (R Z1623 u87 87) u96 96) u127 127)⟩,⟨Z2435,(zp true [41,47,55] [] 0 0 (by decide)),Z2435,Z2435⟩,⟨(R Z3205 u128 128),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 17 5 (by decide)),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),bk1.1.2.1.2.1.2⟩,⟨Z1115,(zp true [38,47] [32] 0 1 (by decide)),Z1115,Z1115⟩,⟨Z1956,(R (zp true [19,41,61] [] 0 0 (by decide)) u84 84),Z1956,Z1956⟩,⟨Z2668,(zp false [20,39] [40] 1 0 (by decide)),Z2668,Z2668⟩⟩,⟨⟨Z309,(zb 41 1 (by decide)),Z309,Z309⟩,⟨(R Z1275 u26 26),(R (zp true [7,28,59] [] 0 0 (by decide)) u72 72),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2081,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),Z2081,Z2081⟩,⟨(R Z2834 u127 127),(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩,⟨⟨(R Z587 u16 16),(R (R (zp true [7,31] [32] 0 1 (by decide)) u72 72) u96 96),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1449,(R (zp true [11,26,31] [] 0 0 (by decide)) u96 96),Z1449,Z1449⟩,⟨bk107.2.1.2.1.1,(R (zp true [31,41,47] [] 0 0 (by decide)) u96 96),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨Z2989,(zp false [3,53,57] [] 0 0 (by decide)),Z2989,Z2989⟩⟩,⟨⟨Z959,(zp true [21,37] [16] 1 0 (by decide)),Z959,Z959⟩,⟨Z1731,(R (zp true [14,31,61] [] 0 0 (by decide)) u96 96),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨(R u64 (R u63 Z3270 63) 64),(zp false [9,23,51] [] 0 0 (by decide)),(R u64 (R u63 Z3270 63) 64),(R u64 (R u63 Z3270 63) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 0 (by decide)),(zp false [23,30,54] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1154,(R (zp true [7,11,21] [] 0 0 (by decide)) u72 72),Z1154,Z1154⟩,⟨(R Z1992 u70 70),(R (zp true [21,31,35] [] 0 0 (by decide)) u96 96),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨bk113.2.2.1.1.2.1,(zp false [24,27] [40] 1 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z359,(zb 47 5 (by decide)),Z359,Z359⟩,⟨(R u90 Z1343 90),(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp true [26,31,61] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2850,(zp false [3,20,23] [] 0 0 (by decide)),Z2850,Z2850⟩⟩,⟨⟨Z618,(zp true [11,14] [32] 0 1 (by decide)),Z618,Z618⟩,⟨(R Z1514 u94 94),(R (zp true [11,31,61] [] 0 0 (by decide)) u96 96),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨bk109.1.2.2.2.2.1,(zp true [35,38,47] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3067,(R (zp false [5,20,23] [] 0 0 (by decide)) u70 70),Z3067,Z3067⟩⟩,⟨⟨Z997,(R (zp true [22,61] [32] 0 1 (by decide)) u87 87),Z997,Z997⟩,⟨bk43.1.1.2.1.2.2,(zp true [14,55,61] [] 0 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,27] [40] 1 0 (by decide)) u70 70),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3317,(zp false [17,23,57] [] 0 0 (by decide)),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z160,(zb 29 0 (by decide)),(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z160⟩,⟨Z1173,(R (R (R (zp true [7,19,22] [] 0 0 (by decide)) u72 72) u84 84) u87 87),Z1173,Z1173⟩,⟨Z2044,(zp true [21,37,55] [] 0 0 (by decide)),Z2044,Z2044⟩,⟨Z2760,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2760,Z2760⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(m.conC 3 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1385,(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),Z1385,Z1385⟩,⟨bk43.1.2.2.2.1.1,(R (zp true [28,31,59] [] 0 0 (by decide)) u96 96),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2879,(zp false [3,23,57] [] 0 0 (by decide)),Z2879,Z2879⟩⟩,⟨⟨(R (R Z749 u16 16) u47 47),(zp true [14,21] [16] 1 0 (by decide)),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R u63 Z1582 63),(zp true [11,55,61] [] 0 0 (by decide)),(R u63 Z1582 63),(R u63 Z1582 63)⟩,⟨bk45.2.1.2.2.1,(zp true [37,41,47] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u63 bk45.2.2.2.2.1.2 63),(R (R (zp false [5,29,30] [] 0 0 (by decide)) u70 70) u94 94),(R u63 bk45.2.2.2.2.1.2 63),(R u63 bk45.2.2.2.2.1.2 63)⟩⟩,⟨⟨Z1044,(zp true [28,59] [32] 0 1 (by decide)),Z1044,Z1044⟩,⟨Z1856,(R (R (zp true [19,22,59] [] 0 0 (by decide)) u84 84) u87 87),Z1856,Z1856⟩,⟨Z2574,(zp false [6,54] [40] 1 0 (by decide)),Z2574,Z2574⟩,⟨Z3375,(zp false [18,23,51] [] 0 0 (by decide)),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 11 5 (by decide)),(zp false [20,23,33] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨Z1103,(zp true [35,47] [32] 0 1 (by decide)),Z1103,Z1103⟩,⟨Z1890,(R (zp true [19,35,37] [] 0 0 (by decide)) u84 84),Z1890,Z1890⟩,⟨Z2648,(zp false [18,33] [40] 1 0 (by decide)),Z2648,Z2648⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 37 1 (by decide)),(zp false [30,33,51] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1222,(R (R (zp true [7,22,47] [] 0 0 (by decide)) u72 72) u87 87),Z1222,Z1222⟩,⟨Z2065,(R (R (zp true [22,31,38] [] 0 0 (by decide)) u87 87) u96 96),Z2065,Z2065⟩,⟨Z2784,(R (zp false [3,5,20] [] 0 0 (by decide)) u70 70),Z2784,Z2784⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [7,11] [16] 1 0 (by decide)) u72 72),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1419,(R (zp true [11,19,59] [] 0 0 (by decide)) u84 84),Z1419,Z1419⟩,⟨bk43.2.1.2.1.2.2,(R (zp true [31,35,61] [] 0 0 (by decide)) u96 96),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R Z2971 u26 26),(zp false [3,30,51] [] 0 0 (by decide)),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z883,(R (R (zp true [19,31] [16] 1 0 (by decide)) u84 84) u96 96),Z883,Z883⟩,⟨(R u64 Z1629 64),(zp true [14,26,55] [] 0 0 (by decide)),(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2482 u128 128),(zp true [41,55,61] [] 0 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3209 u94 94),(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 18 3 (by decide)),(zp false [23,27,33] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨Z1134,(zp true [41,55] [16] 1 0 (by decide)),Z1134,Z1134⟩,⟨Z1965,(R (zp true [19,55,59] [] 0 0 (by decide)) u84 84),Z1965,Z1965⟩,⟨(R Z2677 u84 84),(zp false [20,57] [40] 1 0 (by decide)),(R Z2677 u84 84),(R Z2677 u84 84)⟩⟩,⟨⟨Z323,(zb 42 2 (by decide)),Z323,Z323⟩,⟨(R u90 Z1281 90),(R (R (zp true [7,31,41] [] 0 0 (by decide)) u72 72) u96 96),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2089,(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),Z2089,Z2089⟩,⟨(R (R Z2838 u87 87) u127 127),(zp false [3,17,23] [] 0 0 (by decide)),(R (R Z2838 u87 87) u127 127),(R (R Z2838 u87 87) u127 127)⟩⟩,⟨⟨(R Z591 u16 16),(R (zp true [7,38] [32] 0 1 (by decide)) u72 72),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1467,(zp true [11,26,59] [] 0 0 (by decide)),Z1467,Z1467⟩,⟨bk107.2.1.1.2.2.2,(R (zp true [31,47,55] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨Z2999,(R (zp false [5,6,30] [] 0 0 (by decide)) u70 70),Z2999,Z2999⟩⟩,⟨⟨(R (R Z983 u84 84) u87 87),(zp true [21,47] [16] 1 0 (by decide)),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨Z1754,(zp true [14,37,41] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,39] [40] 1 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R u64 (R u63 Z3274 63) 64),(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3274 63) 64),(R u64 (R u63 Z3274 63) 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 23 5 (by decide)),(zp false [23,39,51] [] 0 0 (by decide)),bk65.2.1.1.2.2.2⟩,⟨Z1158,(R (zp true [7,11,47] [] 0 0 (by decide)) u72 72),Z1158,Z1158⟩,⟨Z1996,(R (zp true [21,31,47] [] 0 0 (by decide)) u96 96),Z1996,Z1996⟩,⟨bk113.2.2.1.2.2.1,(zp false [24,53] [40] 1 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨Z366,(zb 51 0 (by decide)),Z366,Z366⟩,⟨(R u90 Z1353 90),(R (zp true [7,37,61] [] 0 0 (by decide)) u72 72),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2175,(zp true [26,41,55] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨(R u64 Z2855 64),(zp false [3,20,39] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (zp true [11,31] [32] 0 1 (by decide)) u96 96),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1521,(zp true [11,35,59] [] 0 0 (by decide)),Z1521,Z1521⟩,⟨bk109.2.1.1.2.1,(zp true [35,41,55] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3092,(R (zp false [5,20,51] [] 0 0 (by decide)) u70 70),Z3092,Z3092⟩⟩,⟨⟨Z1001,(zp true [26,55] [16] 1 0 (by decide)),Z1001,Z1001⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [19,21,28] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk49.1.2.2.2.2.1,(R (zp false [5,39] [40] 1 0 (by decide)) u70 70),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3322,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨Z166,(zb 29 5 (by decide)),(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z166⟩,⟨Z1205,(R (R (zp true [7,19,37] [] 0 0 (by decide)) u72 72) u84 84),Z1205,Z1205⟩,⟨Z2049,(zp true [21,38,59] [] 0 0 (by decide)),Z2049,Z2049⟩,⟨Z2768,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2768,Z2768⟩⟩,⟨⟨Z474,(zb 57 2 (by decide)),Z474,Z474⟩,⟨Z1390,(R (zp true [11,14,22] [] 0 0 (by decide)) u87 87),Z1390,Z1390⟩,⟨bk43.2.1.1.2.1.2,(zp true [28,35,61] [] 0 0 (by decide)),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨(R Z2888 u128 128),(zp false [3,24,51] [] 0 0 (by decide)),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u80 Z758 80),(R (zp true [14,31] [32] 0 1 (by decide)) u96 96),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1586,(R (zp true [14,19,35] [] 0 0 (by decide)) u84 84),Z1586,Z1586⟩,⟨bk109.2.1.2.2.2.2,(zp true [37,47,55] [] 0 0 (by decide)),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨bk109.2.2.1.2.2.1,(R (R (zp false [5,29,53] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩,⟨⟨Z1067,(R (zp true [31,37] [32] 0 1 (by decide)) u96 96),Z1067,Z1067⟩,⟨Z1863,(R (zp true [19,26,37] [] 0 0 (by decide)) u84 84),Z1863,Z1863⟩,⟨bk49.2.1.2.1.1,(R (zp false [9,29] [46] 0 1 (by decide)) u94 94),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩,⟨Z3382,(zp false [18,27,39] [] 0 0 (by decide)),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 3 (by decide)),(zp false [20,23,54] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z1107,(zp true [35,61] [32] 0 1 (by decide)),Z1107,Z1107⟩,⟨bk109.1.1.2.1.1,(R (zp true [19,35,55] [] 0 0 (by decide)) u84 84),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2652,(zp false [20,23] [40] 1 0 (by decide)),Z2652,Z2652⟩⟩,⟨⟨(R Z269 u14 14),(zb 38 0 (by decide)),(zp false [30,51,54] [] 0 0 (by decide)),(R Z269 u14 14)⟩,⟨Z1226,(R (R (zp true [7,26,31] [] 0 0 (by decide)) u72 72) u96 96),Z1226,Z1226⟩,⟨Z2069,(R (R (zp true [22,31,59] [] 0 0 (by decide)) u87 87) u96 96),Z2069,Z2069⟩,⟨(R u63 Z2795 63),(R (zp false [3,5,39] [] 0 0 (by decide)) u70 70),(R u63 Z2795 63),(R u63 Z2795 63)⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,21] [32] 0 1 (by decide)) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1423,(zp true [11,21,38] [] 0 0 (by decide)),Z1423,Z1423⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [31,37,55] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨(R u90 Z2976 90),(zp false [3,33,51] [] 0 0 (by decide)),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩,⟨⟨(R Z907 u26 26),(R (zp true [19,55] [16] 1 0 (by decide)) u84 84),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u64 Z1638 64),(zp true [14,28,55] [] 0 0 (by decide)),(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨bk49.1.1.1.1.1,(zp true [47,59,61] [] 0 0 (by decide)),bk49.1.1.1.1.1,bk49.1.1.1.1.1⟩,⟨(R u64 (R u63 Z3216 63) 64),(zp false [6,39,54] [] 0 0 (by decide)),(R u64 (R u63 Z3216 63) 64),(R u64 (R u63 Z3216 63) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 20 0 (by decide)),(R (zp false [23,29,33] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.1⟩,⟨(R (R Z1145 u70 70) u94 94),(zp true [47,55] [32] 0 1 (by decide)),(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1970,(R (R (zp true [21,22,31] [] 0 0 (by decide)) u87 87) u96 96),Z1970,Z1970⟩,⟨Z2681,(R (zp false [23,29] [46] 0 1 (by decide)) u94 94),Z2681,Z2681⟩⟩,⟨⟨(R Z348 u72 72),(zb 44 2 (by decide)),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u90 Z1287 90),(R (R (zp true [7,31,61] [] 0 0 (by decide)) u72 72) u96 96),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2099 u72 72),(zp true [26,28,55] [] 0 0 (by decide)),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u64 Z2842 64),(zp false [3,17,51] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R u80 Z602 80),(R (zp true [7,47] [32] 0 1 (by decide)) u72 72),(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1475,(zp true [11,28,59] [] 0 0 (by decide)),Z1475,Z1475⟩,⟨bk45.1.2.2.2.1,(R (zp true [31,55,61] [] 0 0 (by decide)) u96 96),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨bk107.2.2.2.2.1.1,(R (zp false [5,17,20] [] 0 0 (by decide)) u70 70),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨(R Z988 u87 87),(zp true [21,59] [16] 0 0 (by decide)),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1771,(zp true [14,38,59] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [5,17] [40] 1 0 (by decide)) u70 70),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨(R u64 Z3278 64),(zp false [17,20,23] [] 0 0 (by decide)),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 24 5 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1162,(R (zp true [7,14,21] [] 0 0 (by decide)) u72 72),Z1162,Z1162⟩,⟨(R Z2020 u47 47),(zp true [21,35,38] [] 0 0 (by decide)),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2734,(zp false [27,33] [40] 1 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨(R Z377 u16 16),(zb 51 5 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (zp true [7,38,61] [] 0 0 (by decide)) u72 72),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2197,(zp true [26,55,61] [] 0 0 (by decide)),Z2197,Z2197⟩,⟨(R u64 Z2860 64),(zp false [3,23,27] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(zp true [11,38] [32] 0 1 (by decide)),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨(R Z1541 u26 26),(zp true [11,37,61] [] 0 0 (by decide)),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨bk109.1.2.2.1.1,(zp true [35,55,59] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3099 u128 128),(R (zp false [5,23,30] [] 0 0 (by decide)) u70 70),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z1005,(zp true [28,35] [32] 0 1 (by decide)),Z1005,Z1005⟩,⟨Z1833,(R (zp true [19,21,38] [] 0 0 (by decide)) u84 84),Z1833,Z1833⟩,⟨bk113.1.2.1.2.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3328,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(m.conC 11 (by decide)),(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),(R (R Z190 u72 72) u84 84)⟩,⟨Z1210,(R (R (zp true [7,19,55] [] 0 0 (by decide)) u72 72) u84 84),Z1210,Z1210⟩,⟨Z2053,(zp true [21,47,55] [] 0 0 (by decide)),Z2053,Z2053⟩,⟨Z2772,(zp false [30,54] [46] 0 1 (by decide)),Z2772,Z2772⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(m.conC 8 (by decide)),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1394,(zp true [11,14,55] [] 0 0 (by decide)),Z1394,Z1394⟩,⟨bk107.1.2.2.2.1.2,(zp true [28,41,61] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨(R Z2892 u128 128),(zp false [3,27,39] [] 0 0 (by decide)),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(zp true [14,37] [32] 0 1 (by decide)),(R u80 (R u78 Z807 78) 80),(R u80 (R u78 Z807 78) 80)⟩,⟨(R u63 Z1590 63),(zp true [14,21,38] [] 0 0 (by decide)),(R u63 Z1590 63),(R u63 Z1590 63)⟩,⟨bk109.2.1.2.2.2.1,(zp true [37,55,61] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨(R u64 Z3162 64),(R (zp false [5,30,54] [] 0 0 (by decide)) u70 70),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩,⟨⟨(R Z1090 u87 87),(R (zp true [31,41] [32] 0 1 (by decide)) u96 96),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1876,(R (zp true [19,28,35] [] 0 0 (by decide)) u84 84),Z1876,Z1876⟩,⟨bk113.2.1.2.2.1,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3393,(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 9 2 (by decide)),(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),bk1.1.1.2.1.2.1⟩,⟨Z1096,(R (zp true [31,59] [16] 1 0 (by decide)) u96 96),Z1096,Z1096⟩,⟨Z1883,(R (R (zp true [19,31,37] [] 0 0 (by decide)) u84 84) u96 96),Z1883,Z1883⟩,⟨bk113.2.1.1.2.2.2,(zp false [18,23] [40] 1 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 33 5 (by decide)),(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),bk1.2.2.1.2.1.2⟩,⟨Z1215,(R (zp true [7,21,38] [] 0 0 (by decide)) u72 72),Z1215,Z1215⟩,⟨Z2058,(zp true [21,59,61] [] 0 0 (by decide)),Z2058,Z2058⟩,⟨Z2777,(zp false [33,57] [40] 1 0 (by decide)),Z2777,Z2777⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(m.conC 6 (by decide)),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1404,(R (zp true [11,19,28] [] 0 0 (by decide)) u84 84),Z1404,Z1404⟩,⟨bk107.1.2.2.1.1,(zp true [28,59,61] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [14,55] [16] 1 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨(R (R (R Z1620 u87 87) u96 96) u127 127),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R (R (R Z1620 u87 87) u96 96) u127 127),(R (R (R Z1620 u87 87) u96 96) u127 127)⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp true [38,55,59] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3176,(R (zp false [6,23,29] [] 0 0 (by decide)) u94 94),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 2 (by decide)),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.1⟩,⟨Z1112,(zp true [37,61] [32] 0 1 (by decide)),Z1112,Z1112⟩,⟨Z1939,(R (zp true [19,37,59] [] 0 0 (by decide)) u84 84),Z1939,Z1939⟩,⟨Z2662,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2662,Z2662⟩⟩,⟨⟨Z300,(zb 39 1 (by decide)),Z300,Z300⟩,⟨(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96),(R (zp true [7,28,41] [] 0 0 (by decide)) u72 72),(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1252 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2077,(R (zp true [22,38,59] [] 0 0 (by decide)) u87 87),Z2077,Z2077⟩,⟨Z2810,(zp false [3,6,30] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z573,(R (R (zp true [7,31] [16] 0 0 (by decide)) u72 72) u96 96),Z573,Z573⟩,⟨(R Z1435 u26 26),(R (R (zp true [11,22,31] [] 0 0 (by decide)) u87 87) u96 96),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨bk107.2.1.2.1.2.2,(R (zp true [31,38,55] [] 0 0 (by decide)) u96 96),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨(R u90 Z2985 90),(zp false [3,39,54] [] 0 0 (by decide)),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩,⟨⟨Z936,(R (zp true [21,31] [32] 0 1 (by decide)) u96 96),Z936,Z936⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [14,31,47] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.1,(zp false [3,23] [40] 1 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨(R u64 (R u63 Z3267 63) 64),(zp false [9,20,23] [] 0 0 (by decide)),(R u64 (R u63 Z3267 63) 64),(R u64 (R u63 Z3267 63) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 5 (by decide)),(R (zp false [23,29,57] [] 0 0 (by decide)) u94 94),bk65.1.2.2.2.1.1⟩,⟨Z1151,(zp true [55,59] [32] 0 1 (by decide)),Z1151,Z1151⟩,⟨Z1986,(R (zp true [21,26,31] [] 0 0 (by decide)) u96 96),Z1986,Z1986⟩,⟨bk49.2.1.2.2.1,(zp false [23,53] [46] 0 1 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z354,(zb 47 2 (by decide)),Z354,Z354⟩,⟨(R u90 Z1337 90),(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp true [26,31,47] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨Z2847,(zp false [3,18,33] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R u80 Z610 80),(R (zp true [7,59] [32] 0 1 (by decide)) u72 72),(R u80 Z610 80),(R u80 Z610 80)⟩,⟨Z1507,(R (zp true [11,31,47] [] 0 0 (by decide)) u96 96),Z1507,Z1507⟩,⟨bk45.2.1.1.2.2.2,(zp true [35,37,55] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3052,(R (zp false [5,17,53] [] 0 0 (by decide)) u70 70),Z3052,Z3052⟩⟩,⟨⟨Z994,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),Z994,Z994⟩,⟨Z1781,(zp true [14,47,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨bk49.1.2.2.1.1,(R (zp false [5,23] [40] 1 0 (by decide)) u70 70),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨(R u64 Z3283 64),(zp false [17,23,39] [] 0 0 (by decide)),(R u64 Z3283 64),(R u64 Z3283 64)⟩⟩⟩,⟨⟨⟨Z156,(zb 26 4 (by decide)),(zp false [27,30,33] [] 0 0 (by decide)),Z156⟩,⟨Z1167,(R (zp true [7,14,59] [] 0 0 (by decide)) u72 72),Z1167,Z1167⟩,⟨Z2032,(zp true [21,35,61] [] 0 0 (by decide)),Z2032,Z2032⟩,⟨Z2756,(R (zp false [29,30] [40] 1 0 (by decide)) u94 94),Z2756,Z2756⟩⟩,⟨⟨bk1.2.2.2.1.2.1,(zb 53 4 (by decide)),bk1.2.2.2.1.2.1,bk1.2.2.2.1.2.1⟩,⟨Z1365,(R (zp true [7,47,55] [] 0 0 (by decide)) u72 72),Z1365,Z1365⟩,⟨Z2205,(R (zp true [28,31,41] [] 0 0 (by decide)) u96 96),Z2205,Z2205⟩,⟨Z2873,(zp false [3,23,51] [] 0 0 (by decide)),Z2873,Z2873⟩⟩,⟨⟨(R (R Z746 u16 16) u47 47),(zp true [11,59] [16] 1 0 (by decide)),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u63 Z1576 63),(zp true [11,47,55] [] 0 0 (by decide)),(R u63 Z1576 63),(R u63 Z1576 63)⟩,⟨(R u109 Z2328 109),(zp true [37,38,55] [] 0 0 (by decide)),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3104 u128 128),(R (zp false [5,23,57] [] 0 0 (by decide)) u70 70),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z1010,(zp true [28,47] [32] 0 1 (by decide)),Z1010,Z1010⟩,⟨Z1849,(R (R (R (zp true [19,22,31] [] 0 0 (by decide)) u84 84) u87 87) u96 96),Z1849,Z1849⟩,⟨bk113.2.1.1.1.1,(zp false [6,30] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3357,(zp false [18,23,27] [] 0 0 (by decide)),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 11 1 (by decide)),(zp false [18,39,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨Z1100,(zp true [35,37] [32] 0 1 (by decide)),Z1100,Z1100⟩,⟨Z1887,(R (R (zp true [19,31,55] [] 0 0 (by decide)) u84 84) u96 96),Z1887,Z1887⟩,⟨Z2642,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2642,Z2642⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 35 3 (by decide)),(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),bk65.2.2.1.2.2.2⟩,⟨Z1219,(R (zp true [7,21,61] [] 0 0 (by decide)) u72 72),Z1219,Z1219⟩,⟨Z2062,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z2062,Z2062⟩,⟨Z2781,(zp false [51,57] [40] 1 0 (by decide)),Z2781,Z2781⟩⟩,⟨⟨bk43.1.1.1.1.2.1,(zb 62 5 (by decide)),bk43.1.1.1.1.2.1,bk43.1.1.1.1.2.1⟩,⟨Z1412,(R (zp true [11,19,41] [] 0 0 (by decide)) u84 84),Z1412,Z1412⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [31,35,47] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2958,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),Z2958,Z2958⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [14,61] [32] 0 1 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨(R (R Z1624 u87 87) u127 127),(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),(R (R Z1624 u87 87) u127 127),(R (R Z1624 u87 87) u127 127)⟩,⟨(R (R Z2457 u16 16) u47 47),(zp true [41,47,59] [] 0 0 (by decide)),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,⟨(R (R Z3206 u94 94) u128 128),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R (R Z3206 u94 94) u128 128),(R (R Z3206 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 0 (by decide)),(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),bk1.1.2.1.1.2.2⟩,⟨Z1122,(zp true [38,59] [32] 0 1 (by decide)),Z1122,Z1122⟩,⟨Z1959,(R (zp true [19,47,55] [] 0 0 (by decide)) u84 84),Z1959,Z1959⟩,⟨Z2671,(zp false [20,51] [40] 1 0 (by decide)),Z2671,Z2671⟩⟩,⟨⟨Z310,(zb 41 3 (by decide)),Z310,Z310⟩,⟨(R Z1276 u26 26),(R (R (zp true [7,31,35] [] 0 0 (by decide)) u72 72) u96 96),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2083,(R (zp true [22,47,59] [] 0 0 (by decide)) u87 87),Z2083,Z2083⟩,⟨(R (R Z2835 u87 87) u127 127),(zp false [3,9,39] [] 0 0 (by decide)),(R (R Z2835 u87 87) u127 127),(R (R Z2835 u87 87) u127 127)⟩⟩,⟨⟨(R Z588 u16 16),(R (zp true [7,37] [16] 1 0 (by decide)) u72 72),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u90 Z1455 90),(zp true [11,26,35] [] 0 0 (by decide)),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨bk107.2.1.2.2.2.1,(R (zp true [31,41,55] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u90 Z2990 90),(R (zp false [5,6,20] [] 0 0 (by decide)) u70 70),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨Z960,(zp true [21,37] [32] 0 1 (by decide)),Z960,Z960⟩,⟨Z1742,(zp true [14,35,55] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨(R u64 (R u63 Z3271 63) 64),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3271 63) 64),(R u64 (R u63 Z3271 63) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 23 1 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1155,(R (zp true [7,11,28] [] 0 0 (by decide)) u72 72),Z1155,Z1155⟩,⟨(R Z1993 u70 70),(R (zp true [21,31,37] [] 0 0 (by decide)) u96 96),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨bk113.2.2.1.1.1,(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z360,(zb 48 2 (by decide)),Z360,Z360⟩,⟨(R u90 Z1347 90),(R (zp true [7,37,47] [] 0 0 (by decide)) u72 72),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2155,(zp true [26,35,37] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨(R u64 Z2851 64),(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(zp true [11,26] [32] 0 1 (by decide)),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R Z1515 u94 94),(zp true [11,35,41] [] 0 0 (by decide)),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨bk109.1.2.2.2.1,(zp true [35,38,55] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u64 Z3070 64),(R (R (zp false [5,20,29] [] 0 0 (by decide)) u70 70) u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z998,(R (zp true [26,31] [32] 0 1 (by decide)) u96 96),Z998,Z998⟩,⟨bk43.1.1.2.2.1.2,(zp true [14,59,61] [] 0 0 (by decide)),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,⟨bk49.1.2.2.1.2.2,(R (R (zp false [5,29] [40] 1 0 (by decide)) u70 70) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3318,(R (zp false [17,27,29] [] 0 0 (by decide)) u94 94),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z161,(zb 29 1 (by decide)),(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z161⟩,⟨Z1201,(R (R (zp true [7,19,28] [] 0 0 (by decide)) u72 72) u84 84),Z1201,Z1201⟩,⟨Z2046,(zp true [21,37,59] [] 0 0 (by decide)),Z2046,Z2046⟩,⟨Z2762,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2762,Z2762⟩⟩,⟨⟨Z455,(zb 54 5 (by decide)),Z455,Z455⟩,⟨Z1387,(R (zp true [7,55,61] [] 0 0 (by decide)) u72 72),Z1387,Z1387⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [28,31,61] [] 0 0 (by decide)) u96 96),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2882,(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R Z750 u47 47),(zp true [14,21] [32] 0 1 (by decide)),(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1583,(zp true [11,59,61] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk45.2.1.2.2.2.1,(zp true [37,41,55] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨bk109.2.2.2.1.2.1,(R (R (zp false [5,29,33] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨Z1063,(zp true [28,61] [32] 0 1 (by decide)),Z1063,Z1063⟩,⟨Z1858,(R (R (zp true [19,22,61] [] 0 0 (by decide)) u84 84) u87 87),Z1858,Z1858⟩,⟨Z2575,(zp false [6,54] [46] 0 1 (by decide)),Z2575,Z2575⟩,⟨Z3376,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 0 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨Z1104,(zp true [35,55] [16] 1 0 (by decide)),Z1104,Z1104⟩,⟨bk45.1.1.2.2.1,(R (zp true [19,35,38] [] 0 0 (by decide)) u84 84),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2649,(zp false [18,39] [40] 1 0 (by decide)),Z2649,Z2649⟩⟩,⟨⟨(R Z244 u70 70),(zb 37 2 (by decide)),(zp false [30,39,51] [] 0 0 (by decide)),(R Z244 u70 70)⟩,⟨Z1223,(R (R (zp true [7,22,55] [] 0 0 (by decide)) u72 72) u87 87),Z1223,Z1223⟩,⟨Z2066,(R (R (zp true [22,31,41] [] 0 0 (by decide)) u87 87) u96 96),Z2066,Z2066⟩,⟨Z2785,(R (zp false [3,5,23] [] 0 0 (by decide)) u70 70),Z2785,Z2785⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [7,14] [16] 1 0 (by decide)) u72 72),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1420,(R (zp true [11,19,61] [] 0 0 (by decide)) u84 84),Z1420,Z1420⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [31,37,38] [] 0 0 (by decide)) u96 96),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R Z2972 u26 26),(zp false [3,30,53] [] 0 0 (by decide)),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨(R Z904 u26 26),(R (R (zp true [19,31] [32] 0 1 (by decide)) u84 84) u96 96),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1630,(zp true [14,26,61] [] 0 0 (by decide)),Z1630,Z1630⟩,⟨bk49.1.1.1.1.2.2,(zp true [41,59,61] [] 0 0 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨(R (R Z3210 u94 94) u128 128),(zp false [6,30,53] [] 0 0 (by decide)),(R (R Z3210 u94 94) u128 128),(R (R Z3210 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 18 4 (by decide)),(zp false [23,27,39] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R (R Z1142 u70 70) u94 94),(zp true [41,55] [32] 0 1 (by decide)),(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1966,(R (zp true [19,55,61] [] 0 0 (by decide)) u84 84),Z1966,Z1966⟩,⟨(R Z2678 u84 84),(zp false [23,24] [40] 1 0 (by decide)),(R Z2678 u84 84),(R Z2678 u84 84)⟩⟩,⟨⟨Z341,(zb 42 5 (by decide)),Z341,Z341⟩,⟨(R u90 Z1283 90),(R (R (zp true [7,31,47] [] 0 0 (by decide)) u72 72) u96 96),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2092,(R (zp true [22,59,61] [] 0 0 (by decide)) u87 87),Z2092,Z2092⟩,⟨(R (R Z2839 u87 87) u127 127),(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩,⟨⟨(R u80 Z596 80),(R (zp true [7,41] [16] 1 0 (by decide)) u72 72),(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1468,(R (zp true [11,28,31] [] 0 0 (by decide)) u96 96),Z1468,Z1468⟩,⟨bk107.2.1.1.2.2.1,(R (zp true [31,47,59] [] 0 0 (by decide)) u96 96),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨(R u63 bk43.2.2.2.2.1.2 63),(R (zp false [5,9,20] [] 0 0 (by decide)) u70 70),(R u63 bk43.2.2.2.2.1.2 63),(R u63 bk43.2.2.2.2.1.2 63)⟩⟩,⟨⟨(R (R Z984 u84 84) u87 87),(zp true [21,47] [32] 0 1 (by decide)),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨Z1755,(zp true [14,37,55] [] 0 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.2.1.1.1,(zp false [3,39] [46] 0 1 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R u64 Z3275 64),(zp false [17,18,30] [] 0 0 (by decide)),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 24 0 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨Z1159,(R (zp true [7,11,55] [] 0 0 (by decide)) u72 72),Z1159,Z1159⟩,⟨Z2006,(R (zp true [21,31,55] [] 0 0 (by decide)) u96 96),Z2006,Z2006⟩,⟨bk113.2.1.2.2.2.2,(zp false [24,54] [40] 1 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨Z369,(zb 51 1 (by decide)),Z369,Z369⟩,⟨(R (R u90 Z1354 90) u94 94),(R (zp true [7,38,47] [] 0 0 (by decide)) u72 72),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨Z2176,(zp true [26,47,55] [] 0 0 (by decide)),Z2176,Z2176⟩,⟨(R u64 Z2857 64),(zp false [3,20,51] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(zp true [11,37] [16] 1 0 (by decide)),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1523,(zp true [11,35,61] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk109.2.1.1.2.2.2,(zp true [35,47,55] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3093,(R (zp false [5,20,53] [] 0 0 (by decide)) u70 70),Z3093,Z3093⟩⟩,⟨⟨Z1002,(zp true [26,55] [32] 0 1 (by decide)),Z1002,Z1002⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp true [19,21,31] [] 0 0 (by decide)) u84 84) u96 96),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [5,51] [40] 1 0 (by decide)) u70 70),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3324,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z167,(m.conC 5 (by decide)),(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z167⟩,⟨Z1206,(R (R (zp true [7,19,38] [] 0 0 (by decide)) u72 72) u84 84),Z1206,Z1206⟩,⟨Z2050,(zp true [21,38,61] [] 0 0 (by decide)),Z2050,Z2050⟩,⟨Z2769,(R (zp false [29,54] [40] 1 0 (by decide)) u94 94),Z2769,Z2769⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),(zb 57 3 (by decide)),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨Z1391,(R (zp true [11,14,31] [] 0 0 (by decide)) u96 96),Z1391,Z1391⟩,⟨(R (R u43 Z2225 43) u47 47),(zp true [28,37,55] [] 0 0 (by decide)),(R (R u43 Z2225 43) u47 47),(R (R u43 Z2225 43) u47 47)⟩,⟨Z2889,(R (zp false [3,27,29] [] 0 0 (by decide)) u94 94),Z2889,Z2889⟩⟩,⟨⟨Z764,(zp true [14,35] [16] 1 0 (by decide)),Z764,Z764⟩,⟨(R u63 Z1587 63),(R (zp true [14,21,31] [] 0 0 (by decide)) u96 96),(R u63 Z1587 63),(R u63 Z1587 63)⟩,⟨bk109.2.2.1.1.2,(zp true [37,47,59] [] 0 0 (by decide)),bk109.2.2.1.1.2,bk109.2.2.1.1.2⟩,⟨bk109.2.2.1.2.1,(R (R (zp false [5,29,54] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩,⟨⟨Z1076,(R (zp true [31,38] [16] 0 0 (by decide)) u96 96),Z1076,Z1076⟩,⟨Z1866,(R (zp true [19,26,55] [] 0 0 (by decide)) u84 84),Z1866,Z1866⟩,⟨bk49.2.1.1.2.2.2,(zp false [17,20] [40] 1 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3384,(zp false [18,27,51] [] 0 0 (by decide)),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 14 4 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z1108,(zp true [37,38] [16] 1 0 (by decide)),Z1108,Z1108⟩,⟨bk109.1.1.2.2.1,(R (zp true [19,35,59] [] 0 0 (by decide)) u84 84),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2653,(zp false [20,23] [46] 0 1 (by decide)),Z2653,Z2653⟩⟩,⟨⟨Z270,(zb 38 1 (by decide)),(zp false [30,53,54] [] 0 0 (by decide)),Z270⟩,⟨Z1227,(R (zp true [7,26,41] [] 0 0 (by decide)) u72 72),Z1227,Z1227⟩,⟨Z2072,(R (R (zp true [22,31,61] [] 0 0 (by decide)) u87 87) u96 96),Z2072,Z2072⟩,⟨(R u63 Z2796 63),(zp false [3,6,20] [] 0 0 (by decide)),(R u63 Z2796 63),(R u63 Z2796 63)⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [7,22] [32] 0 1 (by decide)) u72 72) u87 87),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1430,(zp true [11,21,47] [] 0 0 (by decide)),Z1430,Z1430⟩,⟨bk43.2.1.2.2.1.2,(R (zp true [31,37,59] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨Z2978,(zp false [3,33,53] [] 0 0 (by decide)),Z2978,Z2978⟩⟩,⟨⟨(R Z908 u26 26),(R (zp true [21,22] [16] 1 0 (by decide)) u87 87),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u64 Z1640 64),(R (zp true [14,31,35] [] 0 0 (by decide)) u96 96),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨bk49.1.1.2.1.2.1,(zp true [55,59,61] [] 0 0 (by decide)),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨(R u64 (R u63 Z3220 63) 64),(zp false [6,51,53] [] 0 0 (by decide)),(R u64 (R u63 Z3220 63) 64),(R u64 (R u63 Z3220 63) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 20 1 (by decide)),(R (zp false [23,29,39] [] 0 0 (by decide)) u94 94),bk65.1.2.1.2.2.1⟩,⟨(R (R Z1146 u70 70) u94 94),(zp true [47,59] [16] 1 0 (by decide)),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1972,(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),Z1972,Z1972⟩,⟨bk49.2.2.1.1.2.2,(zp false [23,30] [46] 0 1 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(zb 44 3 (by decide)),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1293,(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),Z1293,Z1293⟩,⟨(R Z2100 u72 72),(zp true [26,28,61] [] 0 0 (by decide)),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2843,(zp false [3,18,23] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨(R u80 Z603 80),(R (zp true [7,55] [16] 1 0 (by decide)) u72 72),(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1477,(R (zp true [11,31,35] [] 0 0 (by decide)) u96 96),Z1477,Z1477⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [31,59,61] [] 0 0 (by decide)) u96 96),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk107.2.2.2.1.2.2,(R (zp false [5,17,23] [] 0 0 (by decide)) u70 70),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z990,(zp true [21,59] [32] 0 0 (by decide)),Z990,Z990⟩,⟨Z1774,(zp true [14,38,61] [] 0 0 (by decide)),Z1774,Z1774⟩,⟨bk113.1.1.1.1.1,(R (zp false [5,17] [46] 0 1 (by decide)) u70 70),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨(R u64 Z3279 64),(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 26 0 (by decide)),(R (zp false [27,29,33] [] 0 0 (by decide)) u94 94),bk65.2.1.1.2.2.1⟩,⟨Z1163,(R (zp true [7,14,28] [] 0 0 (by decide)) u72 72),Z1163,Z1163⟩,⟨(R Z2021 u47 47),(zp true [21,35,41] [] 0 0 (by decide)),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2749,(zp false [27,51] [40] 1 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨(R Z378 u16 16),(zb 53 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (zp true [7,41,47] [] 0 0 (by decide)) u72 72),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2201,(zp true [26,59,61] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨Z2867,(R (zp false [3,23,29] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(zp true [11,41] [32] 0 1 (by decide)),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨(R (R Z1544 u14 14) u26 26),(zp true [11,38,59] [] 0 0 (by decide)),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.2.1,(zp true [35,55,61] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3100 u128 128),(R (zp false [5,23,33] [] 0 0 (by decide)) u70 70),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z1006,(zp true [28,37] [32] 0 1 (by decide)),Z1006,Z1006⟩,⟨Z1837,(R (zp true [19,21,47] [] 0 0 (by decide)) u84 84),Z1837,Z1837⟩,⟨bk113.1.2.1.2.2.1,(zp false [6,23] [40] 1 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3339,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z191 u84 84),(zb 33 1 (by decide)),(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),(R Z191 u84 84)⟩,⟨Z1211,(R (R (zp true [7,19,61] [] 0 0 (by decide)) u72 72) u84 84),Z1211,Z1211⟩,⟨Z2054,(zp true [21,47,59] [] 0 0 (by decide)),Z2054,Z2054⟩,⟨Z2773,(zp false [33,39] [40] 1 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),(m.conC 0 (by decide)),(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1395,(zp true [11,14,59] [] 0 0 (by decide)),Z1395,Z1395⟩,⟨bk107.2.1.1.1.1,(zp true [28,47,55] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2893,(zp false [3,27,51] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u80 Z810 80),(zp true [14,38] [32] 0 1 (by decide)),(R u80 Z810 80),(R u80 Z810 80)⟩,⟨(R u63 Z1591 63),(zp true [14,21,41] [] 0 0 (by decide)),(R u63 Z1591 63),(R u63 Z1591 63)⟩,⟨(R u109 (R u78 Z2362 78) 109),(zp true [37,59,61] [] 0 0 (by decide)),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u64 Z3169 64),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R Z1091 u87 87),(R (zp true [31,47] [16] 1 0 (by decide)) u96 96),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1877,(R (zp true [19,28,41] [] 0 0 (by decide)) u84 84),Z1877,Z1877⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3394,(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 9 3 (by decide)),(zp false [18,30,39] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z1097,(R (zp true [31,59] [32] 0 1 (by decide)) u96 96),Z1097,Z1097⟩,⟨Z1884,(R (R (zp true [19,31,38] [] 0 0 (by decide)) u84 84) u96 96),Z1884,Z1884⟩,⟨bk113.2.1.1.1.2.1,(zp false [18,23] [46] 0 1 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 35 0 (by decide)),(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),bk1.2.2.1.1.2.2⟩,⟨Z1216,(R (zp true [7,21,47] [] 0 0 (by decide)) u72 72),Z1216,Z1216⟩,⟨Z2059,(R (zp true [22,26,28] [] 0 0 (by decide)) u87 87),Z2059,Z2059⟩,⟨Z2778,(zp false [39,53] [40] 1 0 (by decide)),Z2778,Z2778⟩⟩,⟨⟨(R u90 Z505 90),(zb 62 2 (by decide)),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1409,(R (R (zp true [11,19,31] [] 0 0 (by decide)) u84 84) u96 96),Z1409,Z1409⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [31,35,37] [] 0 0 (by decide)) u96 96),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2942,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),Z2942,Z2942⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(zp true [14,55] [32] 0 1 (by decide)),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨(R (R Z1621 u96 96) u127 127),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R (R Z1621 u96 96) u127 127),(R (R Z1621 u96 96) u127 127)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp true [38,55,61] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3189,(zp false [6,23,30] [] 0 0 (by decide)),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 17 3 (by decide)),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R u65 Z34 65)⟩,⟨Z1113,(zp true [38,41] [16] 1 0 (by decide)),Z1113,Z1113⟩,⟨Z1943,(R (zp true [19,37,61] [] 0 0 (by decide)) u84 84),Z1943,Z1943⟩,⟨Z2665,(zp false [20,30] [40] 1 0 (by decide)),Z2665,Z2665⟩⟩,⟨⟨Z302,(zb 39 4 (by decide)),Z302,Z302⟩,⟨(R (R (R Z1253 u72 72) u84 84) u96 96),(R (zp true [7,28,47] [] 0 0 (by decide)) u72 72),(R (R (R Z1253 u72 72) u84 84) u96 96),(R (R (R Z1253 u72 72) u84 84) u96 96)⟩,⟨Z2078,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z2078,Z2078⟩,⟨Z2816,(zp false [3,6,39] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z579,(R (R (zp true [7,31] [16] 1 0 (by decide)) u72 72) u96 96),Z579,Z579⟩,⟨(R u90 Z1442 90),(R (zp true [11,22,38] [] 0 0 (by decide)) u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨bk107.2.1.2.1.2.1,(R (zp true [31,38,59] [] 0 0 (by decide)) u96 96),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R u90 Z2987 90),(zp false [3,39,57] [] 0 0 (by decide)),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩,⟨⟨Z941,(zp true [21,35] [16] 1 0 (by decide)),Z941,Z941⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [14,31,55] [] 0 0 (by decide)) u96 96),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.1,(zp false [3,24] [40] 1 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨(R u64 (R u63 Z3268 63) 64),(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3268 63) 64),(R u64 (R u63 Z3268 63) 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 22 3 (by decide)),(zp false [23,30,33] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1152,(zp true [55,61] [32] 0 1 (by decide)),Z1152,Z1152⟩,⟨Z1990,(zp true [21,28,55] [] 0 0 (by decide)),Z1990,Z1990⟩,⟨bk113.2.2.1.2.1,(zp false [23,54] [46] 0 1 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z356,(zb 47 3 (by decide)),Z356,Z356⟩,⟨(R u90 Z1341 90),(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [26,31,55] [] 0 0 (by decide)) u96 96),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 Z2848 64),(zp false [3,18,39] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨Z611,(R (zp true [7,61] [32] 0 1 (by decide)) u72 72),Z611,Z611⟩,⟨Z1510,(R (zp true [11,31,55] [] 0 0 (by decide)) u96 96),Z1510,Z1510⟩,⟨(R (R u45 Z2312 45) u47 47),(zp true [35,37,59] [] 0 0 (by decide)),(R (R u45 Z2312 45) u47 47),(R (R u45 Z2312 45) u47 47)⟩,⟨(R u64 Z3063 64),(R (zp false [5,17,57] [] 0 0 (by decide)) u70 70),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨Z995,(R (zp true [22,59] [32] 0 1 (by decide)) u87 87),Z995,Z995⟩,⟨Z1782,(zp true [14,47,61] [] 0 0 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [5,23] [46] 0 1 (by decide)) u70 70),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨(R u64 Z3284 64),(zp false [17,23,51] [] 0 0 (by decide)),(R u64 Z3284 64),(R u64 Z3284 64)⟩⟩⟩,⟨⟨⟨Z158,(zb 27 1 (by decide)),(zp false [27,30,39] [] 0 0 (by decide)),Z158⟩,⟨Z1168,(R (zp true [7,14,61] [] 0 0 (by decide)) u72 72),Z1168,Z1168⟩,⟨Z2038,(zp true [21,37,41] [] 0 0 (by decide)),Z2038,Z2038⟩,⟨Z2757,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2757,Z2757⟩⟩,⟨⟨bk1.2.2.2.2.1.1,(zb 53 5 (by decide)),bk1.2.2.2.2.1.1,bk1.2.2.2.2.1.1⟩,⟨Z1371,(R (zp true [7,47,59] [] 0 0 (by decide)) u72 72),Z1371,Z1371⟩,⟨Z2206,(R (zp true [28,31,47] [] 0 0 (by decide)) u96 96),Z2206,Z2206⟩,⟨Z2876,(zp false [3,23,53] [] 0 0 (by decide)),Z2876,Z2876⟩⟩,⟨⟨(R (R Z747 u16 16) u47 47),(zp true [11,59] [32] 0 1 (by decide)),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R u63 Z1579 63),(zp true [11,47,61] [] 0 0 (by decide)),(R u63 Z1579 63),(R u63 Z1579 63)⟩,⟨bk45.2.2.1.1.2.1,(zp true [37,38,59] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨Z3105,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u70 70) u94 94),Z3105,Z3105⟩⟩,⟨⟨Z1014,(zp true [28,55] [16] 1 0 (by decide)),Z1014,Z1014⟩,⟨Z1850,(R (R (zp true [19,22,47] [] 0 0 (by decide)) u84 84) u87 87),Z1850,Z1850⟩,⟨bk113.1.2.2.2.2.2,(zp false [6,39] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3372,(R (zp false [18,23,29] [] 0 0 (by decide)) u94 94),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 11 2 (by decide)),(R (zp false [20,23,29] [] 0 0 (by decide)) u94 94),bk65.1.1.1.2.1⟩,⟨Z1101,(zp true [35,38] [16] 1 0 (by decide)),Z1101,Z1101⟩,⟨Z1888,(R (R (zp true [19,31,59] [] 0 0 (by decide)) u84 84) u96 96),Z1888,Z1888⟩,⟨Z2645,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2645,Z2645⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 35 5 (by decide)),(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),bk65.2.2.2.1.1⟩,⟨Z1220,(R (R (R (zp true [7,22,31] [] 0 0 (by decide)) u72 72) u87 87) u96 96),Z1220,Z1220⟩,⟨Z2063,(R (R (zp true [22,31,35] [] 0 0 (by decide)) u87 87) u96 96),Z2063,Z2063⟩,⟨Z2782,(zp false [53,54] [40] 1 0 (by decide)),Z2782,Z2782⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(zb 63 0 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1413,(R (zp true [11,19,47] [] 0 0 (by decide)) u84 84),Z1413,Z1413⟩,⟨(R u107 Z2241 107),(R (zp true [31,35,55] [] 0 0 (by decide)) u96 96),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2963,(zp false [3,30,33] [] 0 0 (by decide)),Z2963,Z2963⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (zp true [19,21] [16] 1 0 (by decide)) u84 84),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1626,(zp true [14,26,28] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨(R u80 Z2476 80),(zp true [41,47,61] [] 0 0 (by decide)),(R u80 Z2476 80),(R u80 Z2476 80)⟩,⟨(R (R Z3207 u94 94) u128 128),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R (R Z3207 u94 94) u128 128),(R (R Z3207 u94 94) u128 128)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 18 1 (by decide)),(zp false [20,33,39] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨Z1125,(zp true [38,61] [32] 0 1 (by decide)),Z1125,Z1125⟩,⟨Z1962,(R (zp true [19,47,59] [] 0 0 (by decide)) u84 84),Z1962,Z1962⟩,⟨Z2675,(zp false [20,53] [40] 1 0 (by decide)),Z2675,Z2675⟩⟩,⟨⟨Z320,(zb 41 5 (by decide)),Z320,Z320⟩,⟨(R Z1278 u26 26),(R (R (zp true [7,31,37] [] 0 0 (by decide)) u72 72) u96 96),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2086,(R (zp true [22,47,61] [] 0 0 (by decide)) u87 87),Z2086,Z2086⟩,⟨(R Z2836 u87 87),(zp false [3,9,51] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨Z589,(R (zp true [7,37] [32] 0 1 (by decide)) u72 72),Z589,Z589⟩,⟨(R (R Z1464 u84 84) u96 96),(zp true [11,26,37] [] 0 0 (by decide)),(R (R Z1464 u84 84) u96 96),(R (R Z1464 u84 84) u96 96)⟩,⟨bk107.2.1.2.2.2.2,(R (zp true [31,41,59] [] 0 0 (by decide)) u96 96),bk107.2.1.2.2.2.2,bk107.2.1.2.2.2.2⟩,⟨(R u90 Z2991 90),(R (zp false [5,6,23] [] 0 0 (by decide)) u70 70),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨Z962,(zp true [21,38] [16] 1 0 (by decide)),Z962,Z962⟩,⟨Z1745,(zp true [14,35,59] [] 0 0 (by decide)),Z1745,Z1745⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,33] [40] 1 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R u64 (R u63 Z3272 63) 64),(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),(R u64 (R u63 Z3272 63) 64),(R u64 (R u63 Z3272 63) 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.1,(zb 23 2 (by decide)),(zp false [23,33,39] [] 0 0 (by decide)),bk1.2.1.1.1.2.1⟩,⟨Z1156,(R (R (zp true [7,11,31] [] 0 0 (by decide)) u72 72) u96 96),Z1156,Z1156⟩,⟨(R Z1994 u70 70),(R (zp true [21,31,38] [] 0 0 (by decide)) u96 96),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨bk113.2.2.2.1.1,(zp false [24,33] [40] 1 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z363,(zb 48 4 (by decide)),Z363,Z363⟩,⟨(R u90 Z1348 90),(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2172,(zp true [26,35,61] [] 0 0 (by decide)),Z2172,Z2172⟩,⟨Z2852,(zp false [3,20,30] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(zp true [11,28] [32] 0 1 (by decide)),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R Z1516 u94 94),(zp true [11,35,47] [] 0 0 (by decide)),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨bk109.2.1.1.1.1,(zp true [35,38,59] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3080,(R (zp false [5,20,30] [] 0 0 (by decide)) u70 70),Z3080,Z3080⟩⟩,⟨⟨Z999,(zp true [26,35] [32] 0 1 (by decide)),Z999,Z999⟩,⟨bk43.1.1.2.2.1.1,(R (R (zp true [19,21,22] [] 0 0 (by decide)) u84 84) u87 87),bk43.1.1.2.2.1.1,bk43.1.1.2.2.1.1⟩,⟨bk49.1.2.2.1.2.1,(R (R (zp false [5,29] [46] 0 1 (by decide)) u70 70) u94 94),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3319,(zp false [17,27,39] [] 0 0 (by decide)),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z162,(zb 29 2 (by decide)),(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z162⟩,⟨Z1203,(R (R (R (zp true [7,19,31] [] 0 0 (by decide)) u72 72) u84 84) u96 96),Z1203,Z1203⟩,⟨Z2047,(zp true [21,37,61] [] 0 0 (by decide)),Z2047,Z2047⟩,⟨Z2763,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2763,Z2763⟩⟩,⟨⟨Z459,(m.conC 9 (by decide)),Z459,Z459⟩,⟨Z1388,(R (zp true [7,59,61] [] 0 0 (by decide)) u72 72),Z1388,Z1388⟩,⟨bk43.1.2.1.2.2.2,(zp true [28,35,47] [] 0 0 (by decide)),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2885,(zp false [3,24,33] [] 0 0 (by decide)),Z2885,Z2885⟩⟩,⟨⟨(R u80 Z752 80),(zp true [14,28] [32] 0 1 (by decide)),(R u80 Z752 80),(R u80 Z752 80)⟩,⟨Z1584,(R (zp true [14,19,21] [] 0 0 (by decide)) u84 84),Z1584,Z1584⟩,⟨bk45.2.1.2.1.2.1,(zp true [37,41,59] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.1,(R (R (zp false [5,29,39] [] 0 0 (by decide)) u70 70) u94 94),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨Z1064,(R (zp true [31,35] [16] 1 0 (by decide)) u96 96),Z1064,Z1064⟩,⟨Z1859,(R (zp true [19,26,28] [] 0 0 (by decide)) u84 84),Z1859,Z1859⟩,⟨bk49.2.1.2.1.2.1,(zp false [9,20] [40] 1 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3378,(R (zp false [18,27,29] [] 0 0 (by decide)) u94 94),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 1 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨Z1105,(zp true [35,55] [32] 0 1 (by decide)),Z1105,Z1105⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [19,35,41] [] 0 0 (by decide)) u84 84),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2650,(zp false [18,53] [40] 1 0 (by decide)),Z2650,Z2650⟩⟩,⟨⟨Z263,(zb 37 3 (by decide)),(zp false [30,39,54] [] 0 0 (by decide)),Z263⟩,⟨Z1224,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u72 72) u87 87),Z1224,Z1224⟩,⟨Z2067,(R (R (zp true [22,31,47] [] 0 0 (by decide)) u87 87) u96 96),Z2067,Z2067⟩,⟨Z2786,(R (R (zp false [3,5,29] [] 0 0 (by decide)) u70 70) u94 94),Z2786,Z2786⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (zp true [7,14] [32] 0 1 (by decide)) u72 72),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1421,(R (zp true [11,21,31] [] 0 0 (by decide)) u96 96),Z1421,Z1421⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [31,37,41] [] 0 0 (by decide)) u96 96),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2973,(zp false [3,30,54] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨(R Z905 u26 26),(R (zp true [19,38] [32] 0 1 (by decide)) u84 84),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u64 Z1634 64),(R (zp true [14,28,31] [] 0 0 (by decide)) u96 96),(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨bk49.1.1.1.2.1,(zp true [47,55,59] [] 0 0 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨(R u64 (R u63 Z3213 63) 64),(zp false [6,30,54] [] 0 0 (by decide)),(R u64 (R u63 Z3213 63) 64),(R u64 (R u63 Z3213 63) 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 18 5 (by decide)),(zp false [23,27,51] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R Z1143 u94 94),(zp true [41,59] [32] 0 1 (by decide)),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1967,(R (zp true [19,59,61] [] 0 0 (by decide)) u84 84),Z1967,Z1967⟩,⟨(R Z2679 u84 84),(zp false [23,27] [40] 1 0 (by decide)),(R Z2679 u84 84),(R Z2679 u84 84)⟩⟩,⟨⟨Z344,(zb 44 0 (by decide)),Z344,Z344⟩,⟨(R u90 Z1284 90),(R (R (zp true [7,31,55] [] 0 0 (by decide)) u72 72) u96 96),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2097 u72 72),(R (zp true [26,28,31] [] 0 0 (by decide)) u96 96),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2840,(zp false [3,17,30] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨(R u80 Z597 80),(R (zp true [7,41] [32] 0 1 (by decide)) u72 72),(R u80 Z597 80),(R u80 Z597 80)⟩,⟨Z1471,(zp true [11,28,35] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.2.2.1.1.1,(R (zp true [31,47,61] [] 0 0 (by decide)) u96 96),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [5,9,23] [] 0 0 (by decide)) u70 70),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z985 u84 84) u87 87),(zp true [21,55] [16] 1 0 (by decide)),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨Z1756,(zp true [14,37,59] [] 0 0 (by decide)),Z1756,Z1756⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,53] [40] 1 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨(R u64 Z3276 64),(zp false [17,18,39] [] 0 0 (by decide)),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 24 2 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨Z1160,(R (zp true [7,11,59] [] 0 0 (by decide)) u72 72),Z1160,Z1160⟩,⟨(R Z2017 u47 47),(R (zp true [21,31,59] [] 0 0 (by decide)) u96 96),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨bk113.2.1.2.2.2.1,(zp false [24,57] [40] 1 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨Z372,(zb 51 2 (by decide)),Z372,Z372⟩,⟨(R (R u90 Z1355 90) u94 94),(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z2177,(zp true [26,47,61] [] 0 0 (by decide)),Z2177,Z2177⟩,⟨(R u64 Z2858 64),(zp false [3,20,53] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨bk109.1.1.1.1.2,(zp true [11,37] [32] 0 1 (by decide)),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1534,(zp true [11,37,55] [] 0 0 (by decide)),Z1534,Z1534⟩,⟨bk109.2.1.1.1.2,(zp true [35,47,59] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3094,(R (zp false [5,20,57] [] 0 0 (by decide)) u70 70),Z3094,Z3094⟩⟩,⟨⟨Z1003,(R (zp true [28,31] [16] 1 0 (by decide)) u96 96),Z1003,Z1003⟩,⟨bk107.1.1.2.2.2.2,(R (zp true [19,21,35] [] 0 0 (by decide)) u84 84),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.1,(R (zp false [5,53] [40] 1 0 (by decide)) u70 70),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3325,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R (R Z188 u72 72) u84 84),(zb 31 0 (by decide)),(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),(R (R Z188 u72 72) u84 84)⟩,⟨Z1207,(R (R (zp true [7,19,41] [] 0 0 (by decide)) u72 72) u84 84),Z1207,Z1207⟩,⟨Z2051,(zp true [21,41,47] [] 0 0 (by decide)),Z2051,Z2051⟩,⟨Z2770,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),Z2770,Z2770⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(zb 57 4 (by decide)),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨Z1392,(zp true [11,14,35] [] 0 0 (by decide)),Z1392,Z1392⟩,⟨bk107.1.2.2.2.2.1,(zp true [28,37,61] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨(R Z2890 u128 128),(zp false [3,27,30] [] 0 0 (by decide)),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z776,(zp true [14,35] [32] 0 1 (by decide)),Z776,Z776⟩,⟨(R u63 Z1588 63),(zp true [14,21,35] [] 0 0 (by decide)),(R u63 Z1588 63),(R u63 Z1588 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),(zp true [37,47,61] [] 0 0 (by decide)),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3153 u127 127),(R (R (zp false [5,29,57] [] 0 0 (by decide)) u70 70) u94 94),(R Z3153 u127 127),(R Z3153 u127 127)⟩⟩,⟨⟨Z1077,(R (zp true [31,38] [32] 0 0 (by decide)) u96 96),Z1077,Z1077⟩,⟨Z1867,(R (zp true [19,26,59] [] 0 0 (by decide)) u84 84),Z1867,Z1867⟩,⟨bk49.2.1.1.1.2.1,(zp false [17,23] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3388,(zp false [18,27,57] [] 0 0 (by decide)),Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 14 5 (by decide)),(R (zp false [20,27,29] [] 0 0 (by decide)) u94 94),bk65.1.1.2.2.2.1⟩,⟨Z1109,(zp true [37,47] [32] 0 1 (by decide)),Z1109,Z1109⟩,⟨bk109.1.1.2.1.2,(R (zp true [19,35,61] [] 0 0 (by decide)) u84 84),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2654,(zp false [20,24] [40] 1 0 (by decide)),Z2654,Z2654⟩⟩,⟨⟨(R Z271 u14 14),(zb 38 2 (by decide)),(zp false [33,39,53] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96),(R (zp true [7,26,55] [] 0 0 (by decide)) u72 72),(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96),(R (R (R (R Z1248 u72 72) u84 84) u87 87) u96 96)⟩,⟨Z2074,(R (zp true [22,35,59] [] 0 0 (by decide)) u87 87),Z2074,Z2074⟩,⟨Z2797,(zp false [3,6,23] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (zp true [7,26] [32] 0 1 (by decide)) u72 72),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1431,(zp true [11,21,55] [] 0 0 (by decide)),Z1431,Z1431⟩,⟨bk43.2.1.1.2.2.2,(R (zp true [31,37,61] [] 0 0 (by decide)) u96 96),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨(R u90 Z2979 90),(zp false [3,33,54] [] 0 0 (by decide)),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u90 Z926 90),(R (zp true [21,22] [32] 0 1 (by decide)) u87 87),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u64 Z1643 64),(R (zp true [14,31,37] [] 0 0 (by decide)) u96 96),(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,5] [40] 1 0 (by decide)) u70 70),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨(R u63 (R Z3237 u47 47) 63),(zp false [6,51,54] [] 0 0 (by decide)),(R u63 (R Z3237 u47 47) 63),(R u63 (R Z3237 u47 47) 63)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 20 2 (by decide)),(R (zp false [23,29,51] [] 0 0 (by decide)) u94 94),bk65.1.2.1.1.2.2⟩,⟨(R (R Z1147 u70 70) u94 94),(zp true [47,59] [32] 0 1 (by decide)),(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1975,(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),Z1975,Z1975⟩,⟨bk49.2.1.2.2.2.2,(zp false [23,33] [40] 1 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(m.conC 4 (by decide)),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1306,(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),Z1306,Z1306⟩,⟨(R Z2101 u72 72),(R (zp true [26,31,35] [] 0 0 (by decide)) u96 96),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2844,(zp false [3,18,27] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨Z605,(R (zp true [7,55] [32] 0 0 (by decide)) u72 72),Z605,Z605⟩,⟨Z1503,(R (zp true [11,31,37] [] 0 0 (by decide)) u96 96),Z1503,Z1503⟩,⟨bk45.1.2.2.1.1,(zp true [35,37,38] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk107.2.2.2.1.2.1,(R (R (zp false [5,17,29] [] 0 0 (by decide)) u70 70) u94 94),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z991,(R (zp true [22,28] [32] 0 1 (by decide)) u87 87),Z991,Z991⟩,⟨Z1778,(zp true [14,41,55] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨(R u113 Z2521 113),(R (zp false [5,18] [40] 1 0 (by decide)) u70 70),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u64 Z3280 64),(zp false [17,20,51] [] 0 0 (by decide)),(R u64 Z3280 64),(R u64 Z3280 64)⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 26 1 (by decide)),(R (zp false [27,29,39] [] 0 0 (by decide)) u94 94),bk65.2.1.1.1.2.1⟩,⟨Z1164,(R (R (zp true [7,14,31] [] 0 0 (by decide)) u72 72) u96 96),Z1164,Z1164⟩,⟨(R Z2022 u47 47),(zp true [21,35,47] [] 0 0 (by decide)),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2750,(zp false [27,53] [40] 1 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨(R Z379 u16 16),(zb 53 1 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1360,(R (zp true [7,41,55] [] 0 0 (by decide)) u72 72),Z1360,Z1360⟩,⟨Z2202,(R (zp true [28,31,35] [] 0 0 (by decide)) u96 96),Z2202,Z2202⟩,⟨Z2869,(zp false [3,23,30] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),(zp true [11,47] [32] 0 1 (by decide)),(R u80 (R u78 Z698 78) 80),(R u80 (R u78 Z698 78) 80)⟩,⟨(R (R Z1545 u14 14) u26 26),(zp true [11,38,61] [] 0 0 (by decide)),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨bk109.1.2.1.2.1,(zp true [35,59,61] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3101 u128 128),(R (zp false [5,23,39] [] 0 0 (by decide)) u70 70),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z1007,(zp true [28,38] [16] 1 0 (by decide)),Z1007,Z1007⟩,⟨Z1838,(R (zp true [19,21,55] [] 0 0 (by decide)) u84 84),Z1838,Z1838⟩,⟨bk113.1.2.2.2.2.1,(zp false [6,23] [46] 0 1 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3351,(zp false [17,30,51] [] 0 0 (by decide)),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R (R Z192 u72 72) u84 84),(zb 33 2 (by decide)),(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),(R (R Z192 u72 72) u84 84)⟩,⟨Z1212,(R (R (zp true [7,21,31] [] 0 0 (by decide)) u72 72) u96 96),Z1212,Z1212⟩,⟨Z2055,(zp true [21,47,61] [] 0 0 (by decide)),Z2055,Z2055⟩,⟨Z2774,(zp false [33,39] [46] 0 1 (by decide)),Z2774,Z2774⟩⟩,⟨⟨(R u78 Z498 78),(m.conC 1 (by decide)),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1397,(zp true [11,14,61] [] 0 0 (by decide)),Z1397,Z1397⟩,⟨bk107.1.2.2.2.1.1,(zp true [28,47,59] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨bk49.2.2.2.1.1,(zp false [3,27,57] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(zp true [14,41] [16] 1 0 (by decide)),(R u80 (R u78 Z816 78) 80),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u63 Z1592 63),(zp true [14,21,55] [] 0 0 (by decide)),(R u63 Z1592 63),(R u63 Z1592 63)⟩,⟨bk109.2.1.2.1.2,(zp true [38,47,55] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨(R u64 Z3171 64),(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z1093,(R (zp true [31,47] [32] 0 1 (by decide)) u96 96),Z1093,Z1093⟩,⟨Z1878,(R (zp true [19,28,59] [] 0 0 (by decide)) u84 84),Z1878,Z1878⟩,⟨bk113.2.1.2.1.1,(zp false [17,53] [40] 1 0 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩,⟨Z3395,(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),Z3395,Z3395⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
