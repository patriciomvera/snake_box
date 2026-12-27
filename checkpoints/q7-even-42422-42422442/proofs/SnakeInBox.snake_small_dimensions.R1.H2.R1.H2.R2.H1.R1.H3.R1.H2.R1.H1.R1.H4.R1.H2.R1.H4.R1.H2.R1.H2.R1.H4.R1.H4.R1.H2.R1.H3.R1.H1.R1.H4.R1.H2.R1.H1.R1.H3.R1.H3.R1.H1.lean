import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s37705 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1157564758318907584) (lf 9002803831672416895012) (lf 57349)) (node (lf 22542605918217) (lf 1144019869408149568) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893181639) (lf 900806794946347038) (lf 13893181639) (lf 13893181639)) (node (lf 1990885) (lf 116009885728810) (lf 1990885) (lf 1990885))) (node (node (lf 110512261111943) (lf 3293509) (lf 6567833617236861780010) (lf 110512261111943)) (node (lf 11879637135) (lf 864777999537930270) (lf 11879637135) (lf 11879637135)) (node (lf 130306960629957) (lf 8265006136212335362102) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388489) (lf 7674593206973476683784) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 11879456909) (lf 3219847) (lf 8707908134668730171440) (lf 11879456909)) (node (lf 105015777091763) (lf 112159850725452) (lf 105015777091763) (lf 105015777091763)) (node (lf 8855446076609906933904) (lf 900825486912454720) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 9372026984762366017742) (lf 6494001588452941152268) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 12550660251) (lf 107212585238552) (lf 1099008059235991612) (lf 12550660251)) (node (lf 12953575611) (lf 8855337958876459368472) (lf 12953575611) (lf 12953575611)) (node (lf 14564270233) (lf 9372026966613175435342) (lf 14564270233) (lf 14564270233)) (node (lf 2023543) (lf 1062950676659535886) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3195149) (lf 1062939679261163556) (lf 1335443)) (node (lf 101716168335497) (lf 112158239719459) (lf 101716168335497) (lf 101716168335497)) (node (lf 99135164195684672269221896) (lf 8855446048566051340318) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047258181) (lf 129756533555308) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403029131) (lf 3539285) (lf 1062950678538584106) (lf 10403029131)) (node (lf 1071961176731369614) (lf 954855489643642920) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929432590) (lf 8855392018564662329398) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906726091) (lf 8560081958509419560968) (lf 15906726091) (lf 15906726091))) (node (node (lf 46730922074117) (lf 13087211555) (lf 8707718984583891894322) (lf 46730922074117)) (node (lf 864792845495894168) (lf 1144037460319125600) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 134705007206549) (lf 8855446067257749012544) (lf 134705007206549) (lf 134705007206549)) (node (lf 132507192107217) (lf 6567833600744187363340) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12819095695) (lf 1008895937332641822) (lf 1153049061915164752) (lf 12819095695)) (node (lf 1581121) (lf 9371900836136794882072) (lf 1581121) (lf 1581121)) (node (lf 1810587) (lf 1144037459111149664) (lf 1810587) (lf 1810587)) (node (lf 1693419988264583256) (lf 828759098391920660) (lf 1693419988264583256) (lf 1693419988264583256)))) (node (node (node (lf 13221568645) (lf 3162407) (lf 9003074047650059616292) (lf 13221568645)) (node (lf 8560118009301034123400) (lf 1080987063388209219) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 8560262138234951729288) (lf 864783495753891880) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15369543845) (lf 1062965524495695952) (lf 15369543845) (lf 15369543845))) (node (node (lf 43432789794827) (lf 3539297) (lf 8707908131370195288106) (lf 43432789794827)) (node (lf 132503030800529) (lf 864793392700719162) (lf 132503030800529) (lf 132503030800529)) (node (lf 62128917192783) (lf 8855301948771138011194) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507057823949) (lf 140746615652360) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 12282159251) (lf 105564056191040) (lf 1062957276547874884) (lf 12282159251)) (node (lf 102816351084699) (lf 711652312329994264) (lf 102816351084699) (lf 102816351084699)) (node (lf 974871) (lf 8265069196502723313736) (lf 974871) (lf 974871)) (node (lf 141303419117745) (lf 1062950676525318156) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 319523) (lf 1008913531129298998) (lf 319523) (lf 319523)) (node (lf 17248559289) (lf 8264898036627138740254) (lf 17248559289) (lf 17248559289)) (node (lf 8389369941) (lf 76971384471564) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 1153035863748902932) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 11208302727) (lf 3506487) (lf 1062950678270148646) (lf 11208302727)) (node (lf 7315218445) (lf 756688309945958424) (lf 7315218445) (lf 7315218445)) (node (lf 59928820162629) (lf 1008898683830009896) (lf 59928820162629) (lf 59928820162629)) (node (lf 66528037642341) (lf 1152999579059339272) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 113810124955783) (lf 3285391) (lf 882802288551755824) (lf 113810124955783)) (node (lf 7852236851) (lf 105562780926016) (lf 7852236851) (lf 7852236851)) (node (lf 132506252353743) (lf 954865383906115642) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503521126143666995278) (lf 6493920523659648335884) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 101715094446217) (lf 13087408248) (lf 140750239547452) (lf 101715094446217)) (node (lf 8389140541) (lf 8264979098121896673304) (lf 8389140541) (lf 8389140541)) (node (lf 1777753) (lf 8855365009061525962828) (lf 1777753) (lf 1777753)) (node (lf 2007157) (lf 8707908114877520871436) (lf 2007157) (lf 2007157))) (node (node (lf 1368103) (lf 107214866939962) (lf 1368103) (lf 1368103)) (node (lf 97926681115943859833552900) (lf 8264979101420431556638) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1843297) (lf 950357388916310052) (lf 1843297) (lf 1843297)) (node (lf 141304358953199) (lf 765702100633337892) (lf 141304358953199) (lf 141304358953199))))) (node (node (node (node (lf 1106053) (lf 3195139) (lf 9002812838871671652388) (lf 1106053)) (node (lf 57727112241161) (lf 954873085252239432) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165191) (lf 7822338308443889827870) (lf 13893165191) (lf 13893165191)) (node (lf 1990887) (lf 140751649718314) (lf 1990887) (lf 1990887))) (node (node (lf 110512261243017) (lf 3391821) (lf 7231916403891613597738) (lf 110512261243017)) (node (lf 16040468623) (lf 954849992085504030) (lf 16040468623) (lf 16040468623)) (node (lf 8707854109071898132676) (lf 9371810780636921724982) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110461640) (lf 6494019600652427411464) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 14026940553) (lf 3441021) (lf 8781713125362212110384) (lf 14026940553)) (node (lf 101717107859607) (lf 1080977169931173966) (lf 101717107859607) (lf 101717107859607)) (node (lf 942163) (lf 8855355995265201438784) (lf 942163) (lf 942163)) (node (lf 62129856946225) (lf 6494019602851450667020) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1269901) (lf 819744752982736926) (lf 1153035866567475262) (lf 1269901)) (node (lf 17114341567) (lf 8265060162915189489688) (lf 17114341567) (lf 17114341567)) (node (lf 1007709) (lf 1008922872817385556) (lf 1007709) (lf 1007709)) (node (lf 8121147447) (lf 1153029266276384782) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 872488965) (lf 3293455) (lf 8707718976887310499876) (lf 872488965)) (node (lf 97318121808009) (lf 954876383787122766) (lf 97318121808009) (lf 97318121808009)) (node (lf 128107132035271) (lf 1080950780041494558) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315693605) (lf 116012436029500) (lf 7315693605) (lf 7315693605))) (node (node (lf 11476885643) (lf 3490135) (lf 882798990016872490) (lf 11476885643)) (node (lf 4362477609) (lf 92368641425448) (lf 4362477609) (lf 4362477609)) (node (lf 113813078204559) (lf 1008906380142968886) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943787) (lf 101164197052424) (lf 16040943787) (lf 16040943787))) (node (node (lf 10268876933) (lf 107212585435160) (lf 104465953177660) (lf 10268876933)) (node (lf 864792845495894168) (lf 9664692344) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 9003002018649834406036) (lf 1080969471739166784) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 141303419363537) (lf 7231916387398939181068) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 1581215) (lf 107212987891742) (lf 1153055658985029712) (lf 1581215)) (node (lf 175926223028284) (lf 9371954879332323426328) (lf 175926223028284) (lf 175926223028284)) (node (lf 1728715) (lf 139646433460344) (lf 1728715) (lf 1728715)) (node (lf 8523849851) (lf 801722101559345172) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 11074183301) (lf 3309863) (lf 828755801064947750) (lf 11074183301)) (node (lf 15772115115) (lf 123156242071648) (lf 15772115115) (lf 15772115115)) (node (lf 5302231115) (lf 8855337967672552390696) (lf 5302231115) (lf 5302231115)) (node (lf 7047274535) (lf 140753327775852) (lf 7047274535) (lf 7047274535))) (node (node (lf 1216014782356905994) (lf 3309923) (lf 1153051258388316202) (lf 1216014782356905994)) (node (lf 3959873587) (lf 954865385248292922) (lf 3959873587) (lf 3959873587)) (node (lf 62128917192777) (lf 8265042167208377647162) (lf 62128917192777) (lf 62128917192777)) (node (lf 131957302051020) (lf 8781587002582412951560) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 6715326495144419672198) (lf 109964250185800) (lf 1098992670636671056) (lf 6715326495144419672198)) (node (lf 1126004372998078618) (lf 6863008534118911098904) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1777863) (lf 8265096218100487585864) (lf 1777863) (lf 1777863)) (node (lf 9445818464107209818288) (lf 855760899175579660) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 1368227) (lf 864793393975787578) (lf 1368227) (lf 1368227)) (node (lf 565315) (lf 6863008537417445982238) (lf 565315) (lf 565315)) (node (lf 1843421) (lf 950373879980359692) (lf 1843421) (lf 1843421)) (node (lf 14020088513050138345532) (lf 6494001601647080685604) (lf 14020088513050138345532) (lf 14020088513050138345532)))) (node (node (node (lf 11208417415) (lf 3244351) (lf 936839987327369254) (lf 11208417415)) (node (lf 4094042125) (lf 900803498022076440) (lf 4094042125) (lf 4094042125)) (node (lf 100344827939109294114947140) (lf 1144006672785571880) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642281) (lf 6272631650169745866760) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 79724190736521) (lf 3457393) (lf 1071953475719888944) (lf 79724190736521)) (node (lf 4093943829) (lf 927851484065415240) (lf 4093943829) (lf 4093943829)) (node (lf 132505178579145) (lf 1008908579434659898) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192090831) (lf 6272631652368769122316) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 119309428007049) (lf 139647641436195) (lf 1098986069003108412) (lf 119309428007049)) (node (lf 35738356244511) (lf 9371783742546483036184) (lf 35738356244511) (lf 35738356244511)) (node (lf 5973385241) (lf 954875279242330188) (lf 5973385241) (lf 5973385241)) (node (lf 7852679253) (lf 1153051256375050252) (lf 7852679253) (lf 7852679253))) (node (node (lf 88859811120682653817520134) (lf 900827140743299136) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377215173) (lf 9371783745845017919518) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457348688) (lf 1062965521542905892) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9445881521099733975230) (lf 8707628904894762926116) (lf 9445881521099733975230) (lf 9445881521099733975230))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1044936279626416164) (lf 1597573)) (node (lf 57727649128457) (lf 109964249989192) (lf 57727649128457) (lf 57727649128457)) (node (lf 57729259987013) (lf 9371864810638310735902) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925283) (lf 950373882396278832) (lf 1925283) (lf 1925283))) (node (node (lf 7379454317793297612932) (lf 3457359) (lf 8781442906086034505770) (lf 7379454317793297612932)) (node (lf 12819193999) (lf 86871083286558) (lf 12819193999) (lf 12819193999)) (node (lf 8707854107422429315212) (lf 900819989085880374) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1080992019110232232) (lf 7674611221371986198536) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 3422724115) (lf 3359103) (lf 101167015624754) (lf 3422724115)) (node (lf 9076653869361651925158) (lf 1008922874427998292) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990867) (lf 8855365002464456196160) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 7010528436916257636364) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 14832279693) (lf 837756396606275614) (lf 1153035866970128452) (lf 14832279693)) (node (lf 12819325087) (lf 8265069170114444247064) (lf 12819325087) (lf 12819325087)) (node (lf 679963) (lf 1080980467123880020) (lf 679963) (lf 679963)) (node (lf 17114783987) (lf 828752501322055700) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 2483134469) (lf 3424537) (lf 1153029267752779812) (lf 2483134469)) (node (lf 128104447385737) (lf 1144027568137027662) (lf 128104447385737) (lf 128104447385737)) (node (lf 128106595131529) (lf 1144001175227432990) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443580645) (lf 134154579509308) (lf 16443580645) (lf 16443580645))) (node (node (lf 1207006482449645572) (lf 3490139) (lf 1071950177185005610) (lf 1207006482449645572)) (node (lf 1369155863667154984) (lf 900819990696493110) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8781650092566125265038) (lf 1080963974449463350) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 1098979473275912200) (lf 1941613) (lf 1941613))) (node (node (lf 1237015) (lf 107212988088350) (lf 129754720993340) (lf 1237015)) (node (lf 34638710399019) (lf 7084261376612771282968) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 1144019866925072448) (lf 974937) (lf 974937)) (node (lf 132507057856721) (lf 9002803818478277361676) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1581209) (lf 1144021518340046878) (lf 1153052362060709992) (lf 1581209)) (node (lf 106115691389105) (lf 83571206193176) (lf 106115691389105) (lf 106115691389105)) (node (lf 1663131) (lf 1044957718224109576) (lf 1663131) (lf 1663131)) (node (lf 8523833459) (lf 1062950677062189076) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 1105927) (lf 3178801) (lf 7674638259462424887334) (lf 1105927)) (node (lf 4094042155) (lf 131954482544752) (lf 4094042155) (lf 4094042155)) (node (lf 15772262603) (lf 8265060171711282511912) (lf 15772262603) (lf 15772262603)) (node (lf 15638257863) (lf 6493884492663606050824) (lf 15638257863) (lf 15638257863))) (node (node (lf 113809185431687) (lf 3228009) (lf 101166881407024) (lf 113809185431687)) (node (lf 133602945163411) (lf 102264246075450) (lf 133602945163411) (lf 133602945163411)) (node (lf 12396716473473078771784) (lf 9371846811632964010042) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 69826572574827) (lf 1153051256106614792) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 1261056275853262868) (lf 123156242235488) (lf 140753059119208) (lf 1261056275853262868)) (node (lf 4362575931) (lf 8264961083723387158552) (lf 4362575931) (lf 4362575931)) (node (lf 2023635) (lf 1008916276016054344) (lf 2023635) (lf 2023635)) (node (lf 7986913395) (lf 1062926485121630220) (lf 7986913395) (lf 7986913395))) (node (node (lf 335909) (lf 954865386523361338) (lf 335909) (lf 335909)) (node (lf 1630403) (lf 8264961087021922041886) (lf 1630403) (lf 1630403)) (node (lf 794719) (lf 950357387842568212) (lf 794719) (lf 794719)) (node (lf 69827243663423) (lf 7231871364596804927524) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 40133852209159) (lf 3408193) (lf 140748628918310) (lf 40133852209159)) (node (lf 7315365925) (lf 1008889889079164952) (lf 7315365925) (lf 7315365925)) (node (lf 114912724082829) (lf 8855274924974350483510) (lf 114912724082829) (lf 114912724082829)) (node (lf 108807751488355205487820840) (lf 7231862342004387381256) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 9731956873) (lf 3252619) (lf 7674728336952530599984) (lf 9731956873)) (node (lf 1387172460931465236) (lf 109960827437128) (lf 1387172460931465236) (lf 1387172460931465236)) (node (lf 132505178579089) (lf 9372026955618059157562) (lf 132505178579089) (lf 132505178579089)) (node (lf 16175194343) (lf 7010501415318493364236) (lf 16175194343) (lf 16175194343))) (node (node (lf 2080595979) (lf 734173610880778264) (lf 1071971067906097212) (lf 2080595979)) (node (lf 69823350956063) (lf 7822284261949826400280) (lf 69823350956063) (lf 69823350956063)) (node (lf 8120901705) (lf 1008918475039309900) (lf 8120901705) (lf 8120901705)) (node (lf 8389566565) (lf 1153011674090078222) (lf 8389566565) (lf 8389566565))) (node (node (lf 15503532199) (lf 954870336271843392) (lf 15503532199) (lf 15503532199)) (node (lf 125907840311429) (lf 8855301933377975222302) (lf 125907840311429) (lf 125907840311429)) (node (lf 17248821465) (lf 140752454975524) (lf 17248821465) (lf 17248821465)) (node (lf 141304358904033) (lf 828759099465662500) (lf 141304358904033) (lf 141304358904033))))) (node (node (node (node (lf 1597575) (lf 3227913) (lf 855774093315112996) (lf 1597575)) (node (lf 128104447402149) (lf 954875282128011340) (lf 128104447402149) (lf 128104447402149)) (node (lf 44535120437257) (lf 8855392005370522796062) (lf 44535120437257) (lf 44535120437257)) (node (lf 8929278100447367282850) (lf 140751649767472) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1006739467) (lf 3342673) (lf 8707664936990316838954) (lf 1006739467)) (node (lf 16040386703) (lf 864783497096069160) (lf 16040386703) (lf 16040386703)) (node (lf 61028331806735) (lf 918834387863830582) (lf 61028331806735) (lf 61028331806735)) (node (lf 7315742763) (lf 828759097586614280) (lf 7315742763) (lf 7315742763))) (node (node (lf 1220629) (lf 3473791) (lf 140749837844530) (lf 1220629)) (node (lf 9076653868811560468630) (lf 1144030863249358932) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 102762974726248130400632900) (lf 8855392024062220468288) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510992464) (lf 8707628891700623392780) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10551960982613777399830) (lf 900827138461597726) (lf 1153055658179723332) (lf 10551960982613777399830)) (node (lf 17114325175) (lf 8265096191712208519192) (lf 17114325175) (lf 17114325175)) (node (lf 104576584825608356753915930) (lf 1080987064193646688) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16577781943) (lf 6494001592850987663380) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 4630814725) (lf 3408159) (lf 8707908128071660404772) (lf 4630814725)) (node (lf 128105521160329) (lf 116561319788628) (lf 128105521160329) (lf 128105521160329)) (node (lf 128107668906121) (lf 837761897989619752) (lf 128107668906121) (lf 128107668906121)) (node (lf 15906676933) (lf 17181696060) (lf 15906676933) (lf 15906676933))) (node (node (lf 13758505101) (lf 3440993) (lf 7674728333653995716650) (lf 13758505101)) (node (lf 12953460881) (lf 1080963975791640630) (lf 12953460881) (lf 12953460881)) (node (lf 53331750412365) (lf 7379562422871689527354) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584194637) (lf 1044909887320457224) (lf 7584194637) (lf 7584194637))) (node (node (lf 10268893331) (lf 107214598701110) (lf 1062953978012991550) (lf 10268893331)) (node (lf 94905178124558541550600218) (lf 7822131139562495524888) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 679959) (lf 8855355999663247949896) (lf 679959) (lf 679959)) (node (lf 132507057660081) (lf 101164465487884) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1843393) (lf 900819985864613942) (lf 1843393) (lf 1843393)) (node (lf 141300197744817) (lf 7084306415907579953182) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321749) (lf 1004396184787566604) (lf 6510321749) (lf 6510321749)) (node (lf 17114816699) (lf 1098959680723976212) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 4764803079) (lf 3424565) (lf 1153018272770555942) (lf 4764803079)) (node (lf 2885984269) (lf 139651063988344) (lf 2885984269) (lf 2885984269)) (node (lf 8634004080183119200394) (lf 927833890537193512) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577781927) (lf 8707493781512778776584) (lf 16577781927) (lf 16577781927))) (node (node (lf 10671480971) (lf 3309933) (lf 1071957878195994672) (lf 10671480971)) (node (lf 1089973376418857106) (lf 927847086018904128) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858316945) (lf 918836586887086138) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826438324303) (lf 828740406157099020) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12416393367) (lf 131954482741360) (lf 140753461772398) (lf 12416393367)) (node (lf 8389107771) (lf 9371765728147973521432) (lf 8389107771) (lf 8389107771)) (node (lf 2023623) (lf 9372026963314640552008) (lf 2023623) (lf 2023623)) (node (lf 16846332147) (lf 8707718963693170966540) (lf 16846332147) (lf 16846332147))) (node (node (lf 125355601207458) (lf 1080971125435793466) (lf 125355601207458) (lf 125355601207458)) (node (lf 55530505183301) (lf 9371765731446508404766) (lf 55530505183301) (lf 55530505183301)) (node (lf 1843423) (lf 950352990869733412) (lf 1843423) (lf 1843423)) (node (lf 14093884494345342271550) (lf 8781397866791225835556) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9740205152082650513412) (lf 3547567) (lf 1153049059096592422) (lf 9740205152082650513412)) (node (lf 12819243179) (lf 1143997877900525592) (lf 12819243179) (lf 12819243179)) (node (lf 130306155323589) (lf 7379562420672666271798) (lf 130306155323589) (lf 130306155323589)) (node (lf 108807751488355205353373736) (lf 8781388844198808289288) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 114910844559503) (lf 3449251) (lf 8707800048277673082928) (lf 114910844559503)) (node (lf 34638307581975) (lf 954875280852942924) (lf 34638307581975) (lf 34638307581975)) (node (lf 8855446076609906966728) (lf 7600959383852160712768) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 17114718443) (lf 8707601870102859120652) (lf 17114718443) (lf 17114718443))) (node (node (lf 1269899) (lf 900827138058944536) (lf 1071984262045827132) (lf 1269899)) (node (lf 69823216672799) (lf 864774699660869656) (lf 69823216672799) (lf 69823216672799)) (node (lf 14564368585) (lf 1144026463994839116) (lf 14564368585) (lf 14564368585)) (node (lf 16443654356) (lf 828759097989267470) (lf 16443654356) (lf 16443654356))) (node (node (lf 127005875298439) (lf 105564055994432) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412670170696942895236) (lf 7600959365160463040542) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 950356289807319082) (lf 876647) (lf 876647)) (node (lf 141304291786976) (lf 7674638258362913259556) (lf 141304291786976) (lf 141304291786976)))))) (node (node (node (node (node (lf 90117) (lf 141303352131776) (lf 1153018272636338212) (lf 90117)) (node (lf 57727112241189) (lf 1144021520621748288) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503794375) (lf 900806795214782494) (lf 15503794375) (lf 15503794375)) (node (lf 1876163) (lf 122606955495466) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111941) (lf 3342661) (lf 828759099868315690) (lf 110512261111941)) (node (lf 16040468647) (lf 900806796556959774) (lf 16040468647) (lf 16040468647)) (node (lf 121509793800333) (lf 8855301946572114755638) (lf 121509793800333) (lf 121509793800333)) (node (lf 132506789388457) (lf 8560036922513145774088) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 14026940557) (lf 3375485) (lf 8781695110963702595632) (lf 14026940557)) (node (lf 101717107957927) (lf 1144026465202847820) (lf 101717107957927) (lf 101717107957927)) (node (lf 8855446076609772716176) (lf 9371846814931498893376) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1974385) (lf 828753600296828940) (lf 1974385) (lf 1974385))) (node (node (lf 12550627475) (lf 89620399226904) (lf 140753326932028) (lf 12550627475)) (node (lf 140200686117051) (lf 900803496411463704) (lf 140200686117051) (lf 140200686117051)) (node (lf 1008925627771322520) (lf 1144027563506466894) (lf 1008925627771322520) (lf 1008925627771322520)) (node (lf 8121147507) (lf 140749837549582) (lf 8121147507) (lf 8121147507)))) (node (node (node (lf 1597587) (lf 3244301) (lf 1071946878650122276) (lf 1597587)) (node (lf 128105521160359) (lf 112158239719491) (lf 128105521160359) (lf 128105521160359)) (node (lf 99135754527527676485877768) (lf 1008893186003435550) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258149) (lf 134152767570003) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476770955) (lf 3359063) (lf 1098979475557613610) (lf 11476770955)) (node (lf 1071961176731336846) (lf 1008898685172187176) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644899552838074382) (lf 954863184882860086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15906726059) (lf 8707655911099364409352) (lf 15906726059) (lf 15906726059))) (node (node (lf 5704458261) (lf 83572547674136) (lf 1153035865762168882) (lf 5704458261)) (node (lf 105565532897448) (lf 131951059992688) (lf 105565532897448) (lf 105565532897448)) (node (lf 134704470204565) (lf 1008911877701107776) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107185) (lf 828759097855049740) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 8191210140077751713934) (lf 1008913529518686238) (lf 8781713142954398154832) (lf 8191210140077751713934)) (node (lf 35738356260913) (lf 8855446045267516456984) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827019) (lf 131949717815408) (lf 1827019) (lf 1827019)) (node (lf 1693419988264484952) (lf 792714902304587796) (lf 1693419988264484952) (lf 1693419988264484952)))) (node (node (node (lf 10000375941) (lf 3211559) (lf 1153051257985663012) (lf 10000375941)) (node (lf 8560118009301034107016) (lf 1080987068958376032) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 8560262142083443769480) (lf 9371810772940340330536) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9003074085041038983332) (lf 140751447679056) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 43432789794823) (lf 3162467) (lf 1153049059365027882) (lf 43432789794823)) (node (lf 132504104607889) (lf 900822189719748666) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750395977) (lf 864793391090106426) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080994218402152652) (lf 7674728314962298044424) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10671546503) (lf 105562780491840) (lf 140750643200068) (lf 10671546503)) (node (lf 138001260109995) (lf 9371657641756916432920) (lf 138001260109995) (lf 138001260109995)) (node (lf 103367511432038938879508502) (lf 8855365006862502707272) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9445818464107210014928) (lf 1071957875780075532) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 352291) (lf 107214598504502) (lf 352291) (lf 352291)) (node (lf 17248559281) (lf 8855193846986918133790) (lf 17248559281) (lf 17248559281)) (node (lf 8389369933) (lf 116007872462860) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 1153051256911921172) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 1098979475289178150) (lf 13355786375)) (node (lf 4094042149) (lf 819738704729260056) (lf 4094042149) (lf 4094042149)) (node (lf 44535388872717) (lf 9371954888128416448552) (lf 44535388872717) (lf 44535388872717)) (node (lf 66527500738633) (lf 666607515668217864) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 13892706439) (lf 3309935) (lf 936845484885508144) (lf 13892706439)) (node (lf 3422855189) (lf 105562780958784) (lf 3422855189) (lf 3422855189)) (node (lf 123709085573265) (lf 9371900854828492554298) (lf 123709085573265) (lf 123709085573265)) (node (lf 13503584177088541573198) (lf 828743704692031500) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 12416393353) (lf 10939924604) (lf 936856480001851452) (lf 12416393353)) (node (lf 1024061) (lf 8855274908481676066840) (lf 1024061) (lf 1024061)) (node (lf 6510288981) (lf 927853681746493516) (lf 6510288981) (lf 6510288981)) (node (lf 68727597867123) (lf 1153049057351761932) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10846928731713944436742) (lf 102265521143866) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111747322053) (lf 8855274911780210950174) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 116009483075620) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304358887615) (lf 7010528450110397169700) (lf 141304358887615) (lf 141304358887615))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1153019372147982372) (lf 1138821)) (node (lf 26940786647049) (lf 1008916280780783688) (lf 26940786647049) (lf 26940786647049)) (node (lf 8486430125394151096454) (lf 8265060166213724373022) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1892547) (lf 140752455024682) (lf 1892547) (lf 1892547))) (node (node (lf 6198790635083801870468) (lf 3490125) (lf 7674638261661448142890) (lf 6198790635083801870468)) (node (lf 12819194023) (lf 1008893187614048286) (lf 12819194023) (lf 12819194023)) (node (lf 8117504253868195217548) (lf 7822320307239519846454) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110461608) (lf 828755799051681800) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 114910844559497) (lf 3473789) (lf 9003074054247129382960) (lf 114910844559497)) (node (lf 135802102669479) (lf 113259362320462) (lf 135802102669479) (lf 135802102669479)) (node (lf 679955) (lf 918839885153534016) (lf 679955) (lf 679955)) (node (lf 62129856913489) (lf 6567806579146423091212) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10403094669) (lf 878301993499017246) (lf 1153051259730493502) (lf 10403094669)) (node (lf 12819325111) (lf 8855355973274968883224) (lf 12819325111) (lf 12819325111)) (node (lf 761883) (lf 1008922873085821012) (lf 761883) (lf 761883)) (node (lf 8523800691) (lf 1153049057485979662) (lf 8523800691) (lf 8523800691)))) (node (node (node (lf 1409359877) (lf 3326223) (lf 1153025969217847332) (lf 1409359877)) (node (lf 128104984289445) (lf 1008919579315667022) (lf 128104984289445) (lf 128104984289445)) (node (lf 114912455614601) (lf 1080950780309930014) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564549) (lf 122609505796156) (lf 7852564549) (lf 7852564549))) (node (node (lf 13624500363) (lf 3539287) (lf 936842186350624810) (lf 13624500363)) (node (lf 7583703081) (lf 1144006673993547816) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 1008906380411404342) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16846250155) (lf 936849886690279432) (lf 16846250155) (lf 16846250155))) (node (node (lf 14295441557) (lf 86871082557470) (lf 107764488110140) (lf 14295441557)) (node (lf 105565532782744) (lf 139647641436280) (lf 105565532782744) (lf 105565532782744)) (node (lf 9003002017000365523092) (lf 1080969472007602240) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 141303419363505) (lf 7674638245168773726220) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1843359) (lf 89620801880094) (lf 8781713156148537688168) (lf 1843359)) (node (lf 1441187619047702576) (lf 1080947481506611224) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056403) (lf 1004392885984198664) (lf 2056403) (lf 2056403)) (node (lf 8389615731) (lf 9002812830075578630164) (lf 8389615731) (lf 8389615731)))) (node (node (node (lf 13221666949) (lf 3326247) (lf 828759099599880230) (lf 13221666949)) (node (lf 15771984011) (lf 123158389555296) (lf 15771984011) (lf 15771984011)) (node (lf 7181279307) (lf 900812292504485928) (lf 7181279307) (lf 7181279307)) (node (lf 7449927719) (lf 140753327874156) (lf 7449927719) (lf 7449927719))) (node (node (lf 1216014782356905990) (lf 3342691) (lf 1153055656434892842) (lf 1216014782356905990)) (node (lf 7717969971) (lf 1008908580776837178) (lf 7717969971) (lf 7717969971)) (node (lf 101553901350691461298487368) (lf 8855337977568157040698) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 130307833233612) (lf 9002947931467330224136) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 1253401) (lf 112159850332227) (lf 140751448506448) (lf 1253401)) (node (lf 1126004372998013082) (lf 7084369463003828371480) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023641) (lf 954873080219074632) (lf 2023641) (lf 2023641)) (node (lf 9445818464106941382832) (lf 882782497342455820) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 1400995) (lf 900827140340645946) (lf 1400995) (lf 1400995)) (node (lf 581699) (lf 7084369466302363254814) (lf 581699) (lf 581699)) (node (lf 14832804045) (lf 1062965519932293132) (lf 14832804045) (lf 14832804045)) (node (lf 14020088509751603462204) (lf 828753601907441700) (lf 14020088509751603462204) (lf 14020088509751603462204)))) (node (node (node (lf 13356032135) (lf 3277119) (lf 1044926379994873894) (lf 13356032135)) (node (lf 7315365937) (lf 918817896531591192) (lf 7315365937) (lf 7315365937)) (node (lf 100344237589254090412032012) (lf 7084387493895012302902) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 62129453998121) (lf 6493992579054663139336) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9731956877) (lf 3482023) (lf 1098975073886765104) (lf 9731956877)) (node (lf 7852236837) (lf 954873081829687368) (lf 7852236837) (lf 7852236837)) (node (lf 114912724066449) (lf 9371954898024021098554) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194347) (lf 6493992581253686394892) (lf 16175194347) (lf 16175194347))) (node (node (lf 7969822186296669536392) (lf 139648916652158) (lf 140750642249788) (lf 7969822186296669536392)) (node (lf 69823350956091) (lf 7379562404179991855128) (lf 69823350956091) (lf 69823350956091)) (node (lf 6510288969) (lf 954875279510765644) (lf 6510288969) (lf 6510288969)) (node (lf 68727597867093) (lf 6272631653468280750094) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10847144912192639614982) (lf 918841539252813888) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 117111478853765) (lf 7379562407478526738462) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457315920) (lf 1062972118612672548) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 9445881521099197104318) (lf 8781415881189735350308) (lf 9445881521099197104318) (lf 9445881521099197104318))))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1062950678135930916) (lf 1138823)) (node (lf 97318121824421) (lf 109964250021960) (lf 97318121824421) (lf 97318121824421)) (node (lf 57729796874311) (lf 8265069173412979130398) (lf 57729796874311) (lf 57729796874311)) (node (lf 1990851) (lf 1062965522348212272) (lf 1990851) (lf 1990851))) (node (node (lf 7379454317793767399558) (lf 3211601) (lf 9002803834970951778346) (lf 7379454317793767399558)) (node (lf 16040583339) (lf 1144001176435408926) (lf 16040583339) (lf 16040583339)) (node (lf 8707854109071898083468) (lf 900819989354315830) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1080992018976014504) (lf 8560054936911655288840) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 12013707411) (lf 3383707) (lf 882806693980307506) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 1080980468466057300) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1728659) (lf 927847084408291392) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 7231889365801174908940) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 120956615032972) (lf 878304192522305566) (lf 1153049061109858372) (lf 120956615032972)) (node (lf 17114325179) (lf 927825094175735832) (lf 17114325179) (lf 17114325179)) (node (lf 1007691) (lf 1144030862041350228) (lf 1007691) (lf 1007691)) (node (lf 16577880247) (lf 738671706776043540) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 4630618117) (lf 3490073) (lf 8560226089090658467876) (lf 4630618117)) (node (lf 101716705222793) (lf 1008922877850550356) (lf 101716705222793) (lf 101716705222793)) (node (lf 128107668971721) (lf 7084369471799921393704) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638241477) (lf 17180549180) (lf 15638241477) (lf 15638241477))) (node (node (lf 9731940491) (lf 3318163) (lf 1098971775351881770) (lf 9731940491)) (node (lf 12953460905) (lf 918834389206007862) (lf 12953460905) (lf 12953460905)) (node (lf 8781650092016033906830) (lf 9372026953419035902006) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792478797) (lf 140749837500424) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080579607) (lf 92369916657704) (lf 130854232637500) (lf 2080579607)) (node (lf 33539064487979) (lf 7379409281792660979736) (lf 33539064487979) (lf 33539064487979)) (node (lf 729111) (lf 1144019866925105216) (lf 729111) (lf 729111)) (node (lf 132507057856689) (lf 1153018271025725452) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1843353) (lf 107213658980392) (lf 1153055660595642472) (lf 1843353)) (node (lf 12953575609) (lf 1143997876692516888) (lf 12953575609) (lf 12953575609)) (node (lf 2056347) (lf 140752454746120) (lf 2056347) (lf 2056347)) (node (lf 8523833403) (lf 1098979474081218580) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1006706695) (lf 3244337) (lf 8560081975002093977638) (lf 1006706695)) (node (lf 3288686605) (lf 131954482577520) (lf 3288686605) (lf 3288686605)) (node (lf 13758980235) (lf 8855355982071061905448) (lf 13758980235) (lf 13758980235)) (node (lf 15638257831) (lf 828739306377019400) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671497359) (lf 3309929) (lf 936849889374634032) (lf 10671497359)) (node (lf 837769598262853778) (lf 1144016569598197818) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 114912858317001) (lf 8265060181606887161914) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856929871) (lf 1153052355618258952) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 10330573011789929414664) (lf 123154966773827) (lf 1071986466035187820) (lf 10330573011789929414664)) (node (lf 4362575931) (lf 8855256894083166552088) (lf 4362575931) (lf 4362575931)) (node (lf 1728663) (lf 9371954905720602493000) (lf 1728663) (lf 1728663)) (node (lf 7852679219) (lf 1071933684510588940) (lf 7852679219) (lf 7852679219))) (node (node (lf 2751766533) (lf 954870335869190202) (lf 2751766533) (lf 2751766533)) (node (lf 1663171) (lf 8855256897381701435422) (lf 1663171) (lf 1663171)) (node (lf 778319) (lf 116008409333780) (lf 778319) (lf 778319)) (node (lf 14093884496544902529118) (lf 7674593222366639472676) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 40134926082057) (lf 3440961) (lf 1153029267886997542) (lf 40134926082057)) (node (lf 7315169293) (lf 1080947483117223960) (lf 7315169293) (lf 7315169293)) (node (lf 130305886871749) (lf 837769594302578742) (lf 130305886871749) (lf 130305886871749)) (node (lf 108807456308923179341512744) (lf 7674584199774221926408) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 97316511015049) (lf 3375481) (lf 8560172052492199690288) (lf 97316511015049)) (node (lf 1387172460931350548) (lf 109960827469896) (lf 1387172460931350548) (lf 1387172460931350548)) (node (lf 132506252353737) (lf 102262903865402) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735759) (lf 7231862344203410636812) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3959676955) (lf 878288798956634136) (lf 1098992666072973372) (lf 3959676955)) (node (lf 34638576148511) (lf 8265006119719660945432) (lf 34638576148511) (lf 34638576148511)) (node (lf 5973286937) (lf 9371954907919625748556) (lf 5973286937) (lf 5973286937)) (node (lf 8389566549) (lf 828755799454334990) (lf 8389566549) (lf 8389566549))) (node (node (lf 100616656707719) (lf 1008911880586788928) (lf 100616656707719) (lf 100616656707719)) (node (lf 8412670172896167502018) (lf 864777998195752990) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 17248821457) (lf 1004399485067329574) (lf 17248821457) (lf 17248821457)) (node (lf 141304358904001) (lf 792723698397610020) (lf 141304358904001) (lf 141304358904001))))) (node (node (node (node (lf 1204363) (lf 3293449) (lf 882795691481989156) (lf 1204363)) (node (lf 101716705222823) (lf 954875284275494988) (lf 101716705222823) (lf 101716705222823)) (node (lf 57729259970569) (lf 954849990474891294) (lf 57729259970569) (lf 57729259970569)) (node (lf 1876069) (lf 140752455073840) (lf 1876069) (lf 1876069))) (node (node (lf 2885787659) (lf 3391829) (lf 101166478753834) (lf 2885787659)) (node (lf 855780697633505422) (lf 900812294115098664) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 100949364644900102929465414) (lf 7822347328837284118582) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 7449960491) (lf 792708305234821128) (lf 7449960491) (lf 7449960491))) (node (node (lf 1677893651) (lf 3506559) (lf 1062947375842558002) (lf 1677893651)) (node (lf 106115288719529) (lf 1080987065535823968) (lf 106115288719529) (lf 106115288719529)) (node (lf 102762089264516544363790356) (lf 954868682172563520) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510795824) (lf 8781415867995595816972) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10551960982613777399822) (lf 918841536971112478) (lf 8707908152260916215888) (lf 10551960982613777399822)) (node (lf 140200551833759) (lf 8855392002071987912728) (lf 140200551833759) (lf 140200551833759)) (node (lf 1810643) (lf 9372026976508780085344) (lf 1810643) (lf 1810643)) (node (lf 1144050111280365750) (lf 6494019607249497178132) (lf 1144050111280365750) (lf 1144050111280365750)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 8781695104366632828964) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 1144030864524427348) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 8560262142083443769540) (lf 9371783751342576058408) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906676901) (lf 950373883738456132) (lf 15906676901) (lf 15906676901))) (node (node (lf 13758472325) (lf 3473761) (lf 8560172049193664806954) (lf 13758472325)) (node (lf 16174817457) (lf 100065222787126) (lf 16174817457) (lf 16174817457)) (node (lf 62127843434573) (lf 7527136375461634375738) (lf 62127843434573) (lf 62127843434573)) (node (lf 8389501005) (lf 1062924286098374664) (lf 8389501005) (lf 8389501005))) (node (node (lf 10268893319) (lf 102265521307706) (lf 1098982775032021054) (lf 10268893319)) (node (lf 105015911276715) (lf 8264852997332330070040) (lf 105015911276715) (lf 105015911276715)) (node (lf 778263) (lf 918844283200045128) (lf 778263) (lf 778263)) (node (lf 141303419314385) (lf 882806691430170636) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 15101075609) (lf 900827140072210486) (lf 15101075609) (lf 15101075609)) (node (lf 17248559295) (lf 7379454321087469649950) (lf 17248559295) (lf 17248559295)) (node (lf 6510321741) (lf 950356287794053132) (lf 6510321741) (lf 6510321741)) (node (lf 16846315707) (lf 140747420958740) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 101166210318374) (lf 2617368583)) (node (lf 7315218469) (lf 139648916504700) (lf 7315218469) (lf 7315218469)) (node (lf 1679437) (lf 954855488301465640) (lf 1679437) (lf 1679437)) (node (lf 15503777959) (lf 1152998479547695112) (lf 15503777959) (lf 15503777959))) (node (node (lf 113810124955787) (lf 3162479) (lf 1098979475960266800) (lf 113810124955787)) (node (lf 8929061901273685835922) (lf 954868683783176256) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 9371864826031473524794) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438291535) (lf 639588116927201292) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 101715094462601) (lf 9664659491) (lf 140753864425588) (lf 101715094462601)) (node (lf 8389107771) (lf 7084387477402337886232) (lf 8389107771) (lf 8389107771)) (node (lf 1630359) (lf 109959485259848) (lf 1630359) (lf 1630359)) (node (lf 16443662515) (lf 8707745985290935238668) (lf 16443662515) (lf 16443662515))) (node (node (lf 1026913085091496068) (lf 102262634922019) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 42336097181701) (lf 7084387480700872769566) (lf 42336097181701) (lf 42336097181701)) (node (lf 1827023) (lf 1004396186398179364) (lf 1827023) (lf 1827023)) (node (lf 141304358985975) (lf 1153012775078117412) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 79791760605869319544422404) (lf 3178821) (lf 9003074048749571244070) (lf 79791760605869319544422404)) (node (lf 11879669903) (lf 756691608480841758) (lf 11879669903) (lf 11879669903)) (node (lf 114912724033677) (lf 7527136373262611120182) (lf 114912724033677) (lf 114912724033677)) (node (lf 132506789404873) (lf 1153011673687425032) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 9731940489) (lf 3506553) (lf 8781587024572645507120) (lf 9731940489)) (node (lf 65425170161703) (lf 1008918476381487180) (lf 65425170161703) (lf 65425170161703)) (node (lf 8265082710607389065360) (lf 8265042170506912530496) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718439) (lf 8781388846397831544844) (lf 17114718439) (lf 17114718439))) (node (node (lf 1532059) (lf 927848735823216664) (lf 1099005860212703292) (lf 1532059)) (node (lf 11732696719620923932726) (lf 9371810764144247308312) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 14564368537) (lf 1144026463994871884) (lf 14564368537) (lf 14564368537)) (node (lf 134706416615636) (lf 792711603769704462) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 8486322021408760414342) (lf 107215269593152) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8412670172895966150788) (lf 7822320294045380313118) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 1004399485335765034) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304291786944) (lf 8560081973902582349860) (lf 141304291786944) (lf 141304291786944)))))) (node (node (node (node (node (lf 90119) (lf 3162371) (lf 828760198977306660) (lf 90119)) (node (lf 26940786663433) (lf 918844280247222307) (lf 26940786663433) (lf 26940786663433)) (node (lf 13490512007) (lf 9371846796239801221150) (lf 13490512007) (lf 13490512007)) (node (lf 1876131) (lf 1062965521945559082) (lf 1876131) (lf 1876131))) (node (node (lf 110511187435657) (lf 3424585) (lf 792726996932493354) (lf 110511187435657)) (node (lf 12819243151) (lf 918821195066474526) (lf 12819243151) (lf 12819243151)) (node (lf 130305886822541) (lf 864791192066850870) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108474212521) (lf 8781397851398063046664) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 114910844559501) (lf 3391869) (lf 9003056039848619868208) (lf 114910844559501)) (node (lf 101717107957911) (lf 954876380364570702) (lf 101717107957911) (lf 101717107957911)) (node (lf 696403) (lf 7822338327135587500096) (lf 696403) (lf 696403)) (node (lf 62129856946281) (lf 747674507984289804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 12550627467) (lf 107212585271320) (lf 140753461166140) (lf 12550627467)) (node (lf 12953575607) (lf 900803496679899160) (lf 12953575607) (lf 12953575607)) (node (lf 761939) (lf 1144027563506499662) (lf 761939) (lf 761939)) (node (lf 8523817079) (lf 1062927584633257998) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 7158066364012550996100) (lf 3162383) (lf 1098968476816998436) (lf 7158066364012550996100)) (node (lf 128104447402121) (lf 112163273244748) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595147973) (lf 1008893186271871006) (lf 128106595147973) (lf 128106595147973)) (node (lf 7852630117) (lf 134154580066420) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624254603) (lf 3408215) (lf 140749837778986) (lf 13624254603)) (node (lf 1071961176328683662) (lf 1080956279210246184) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 131405666967755) (lf 9371900852629469298742) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846282987) (lf 1153018270757289992) (lf 16846282987) (lf 16846282987))) (node (node (lf 10268876947) (lf 89620399390744) (lf 1153051258925187122) (lf 10268876947)) (node (lf 105565532897432) (lf 131951060025456) (lf 105565532897432) (lf 105565532897432)) (node (lf 9003002018649834406084) (lf 1008911877969543232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 141303419363561) (lf 792710504258076684) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1302681) (lf 1080971123556745246) (lf 9003074071839315427408) (lf 1302681)) (node (lf 1441187619047702576) (lf 1008889887468552216) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 2056415) (lf 1144046255204139120) (lf 2056415) (lf 2056415)) (node (lf 1693419988130267224) (lf 8707655917696434176020) (lf 1693419988130267224) (lf 1693419988130267224)))) (node (node (node (lf 11074117765) (lf 3227943) (lf 1153052357497307172) (lf 11074117765)) (node (lf 10994736881380117200906) (lf 123156242038880) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262142083443753096) (lf 7527172394363048755240) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449944167) (lf 140752455336016) (lf 7449944167) (lf 7449944167))) (node (node (lf 1215988393071165446) (lf 3195235) (lf 8781713122063677227050) (lf 1215988393071165446)) (node (lf 1080969475564830864) (lf 918836588229263418) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62127843418185) (lf 864793391358541882) (lf 62127843418185) (lf 62127843418185)) (node (lf 131957302051044) (lf 8560226073697495678984) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 12282224791) (lf 107215269789760) (lf 1044949475108126800) (lf 12282224791)) (node (lf 855786745484361882) (lf 8264898033328603856920) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777875) (lf 927851482454802504) (lf 1777875) (lf 1777875)) (node (lf 9445818464107210014896) (lf 1098979473544347660) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 417827) (lf 100066497888310) (lf 417827) (lf 417827)) (node (lf 1153027620231119024) (lf 756691607138664478) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305045) (lf 122604942229516) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347516) (lf 1153055654958497812) (lf 14020088513050675347516) (lf 14020088513050675347516)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 140749837746214) (lf 10134610055)) (node (lf 3288637453) (lf 837753103238774808) (lf 3288637453) (lf 3288637453)) (node (lf 59928820162573) (lf 1080956277868068904) (lf 59928820162573) (lf 59928820162573)) (node (lf 66527500738601) (lf 7674512142180183867400) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 13892837519) (lf 3342703) (lf 1044931877553012784) (lf 13892837519)) (node (lf 7852154917) (lf 1144019868133081152) (lf 7852154917) (lf 7852154917)) (node (lf 132505178595473) (lf 8855446063959214129210) (lf 132505178595473) (lf 132505178595473)) (node (lf 13503584177088541540430) (lf 666609714691473420) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 14563877001) (lf 9664692291) (lf 1044942872669356092) (lf 14563877001)) (node (lf 1564735) (lf 837753101628162072) (lf 1564735) (lf 1564735)) (node (lf 5973385289) (lf 9371873843126332932172) (lf 5973385289) (lf 5973385289)) (node (lf 68727329415253) (lf 8781713105571002810380) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10847144912192706764834) (lf 107214866972730) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125907840344261) (lf 837756400163045406) (lf 125907840344261) (lf 125907840344261)) (node (lf 12986944728738600517712) (lf 122606552842276) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 140204578824383) (lf 7674611236765148987428) (lf 140204578824383) (lf 140204578824383))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 101166076100644) (lf 1204357)) (node (lf 57727649128485) (lf 1080973874818842696) (lf 57727649128485) (lf 57727649128485)) (node (lf 1646665) (lf 918821193455861790) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 116010288382000) (lf 1990891) (lf 1990891))) (node (node (lf 7379382255801213173892) (lf 3359055) (lf 8560081977201117233194) (lf 7379382255801213173892)) (node (lf 11476983951) (lf 1080950781652107294) (lf 11476983951) (lf 11476983951)) (node (lf 8707800064226900869260) (lf 8265042165009354391606) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8855486620552901755048) (lf 765686707470549000) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 14027202705) (lf 3506557) (lf 1153051258790969392) (lf 14027202705)) (node (lf 105015642841255) (lf 113259362353230) (lf 105015642841255) (lf 105015642841255)) (node (lf 1745107) (lf 918839885421969472) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 828755799320117260) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220749) (lf 837756396002107422) (lf 8560226106682844512324) (lf 1220749)) (node (lf 105015911309471) (lf 918817894920978456) (lf 105015911309471) (lf 105015911309471)) (node (lf 680011) (lf 9371954912317672259668) (lf 680011) (lf 680011)) (node (lf 8523800679) (lf 1153051256509267982) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 2483101701) (lf 3375385) (lf 7674728330355460833316) (lf 2483101701)) (node (lf 101716168319113) (lf 113262784872526) (lf 101716168319113) (lf 101716168319113)) (node (lf 114912455598217) (lf 9372026940224896368670) (lf 114912455598217) (lf 114912455598217)) (node (lf 6778560549) (lf 129756532932668) (lf 6778560549) (lf 6778560549))) (node (node (lf 7453250302387237781643) (lf 3359067) (lf 1044928579018129450) (lf 7453250302387237781643)) (node (lf 7583834161) (lf 837769595913191478) (lf 7583834161) (lf 7583834161)) (node (lf 8191291231262545068174) (lf 9371954895824997842998) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 1044936277747367944) (lf 15772246187) (lf 15772246187))) (node (node (lf 14295408773) (lf 89620802043934) (lf 114361557975100) (lf 14295408773)) (node (lf 1531963) (lf 139647641436284) (lf 1531963) (lf 1531963)) (node (lf 729171) (lf 9372026958916594040896) (lf 729171) (lf 729171)) (node (lf 132507191877809) (lf 8560081960708442816524) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 12953313425) (lf 107212987924510) (lf 9003074085033454960744) (lf 12953313425)) (node (lf 175926223028272) (lf 1080947481775046680) (lf 175926223028272) (lf 175926223028272)) (node (lf 1728667) (lf 1004393985495842824) (lf 1728667) (lf 1728667)) (node (lf 8389615723) (lf 1153019371074240532) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 13221798021) (lf 3162411) (lf 792724797909237798) (lf 13221798021)) (node (lf 1053944578863022218) (lf 1144037461594194016) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5167996939) (lf 900812292772921384) (lf 5167996939) (lf 5167996939)) (node (lf 16040927463) (lf 6051162634893771505672) (lf 16040927463) (lf 16040927463))) (node (node (lf 9731956875) (lf 3178857) (lf 828760199782613040) (lf 9731956875)) (node (lf 102816619585683) (lf 1080966174814896186) (lf 102816619585683) (lf 102816619585683)) (node (lf 12396716465226540220488) (lf 900822188109135930) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 131957302001868) (lf 1153035862943596552) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 13745439023113) (lf 112163273441356) (lf 1062977067757174888) (lf 13745439023113)) (node (lf 1126002723126591642) (lf 7379517368183718068248) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777815) (lf 9371900862525073948744) (lf 1777815) (lf 1777815)) (node (lf 9445818463007429755056) (lf 936825693676208140) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 1466531) (lf 918841538850160698) (lf 1466531) (lf 1466531)) (node (lf 614467) (lf 7379517371482252951582) (lf 614467) (lf 614467)) (node (lf 1810645) (lf 140751649472524) (lf 1810645) (lf 1810645)) (node (lf 2089087) (lf 747687702123823140) (lf 2089087) (lf 2089087)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 1062940778772791334) (lf 7305658333200028598407)) (node (lf 7315267597) (lf 927825095786348568) (lf 7315267597) (lf 7315267597)) (node (lf 100344827939109294114947084) (lf 7822257256844736544822) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500509225) (lf 828752500516749320) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 97316511015053) (lf 3506545) (lf 140749300006960) (lf 97316511015053)) (node (lf 7852236821) (lf 1008916277358231624) (lf 7852236821) (lf 7852236821)) (node (lf 132506252353741) (lf 1080966173204283450) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203907735783) (lf 828752500785184780) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1269787) (lf 139647641436227) (lf 1044949469739221052) (lf 1269787)) (node (lf 35738356211743) (lf 7527136356769936703512) (lf 35738356211743) (lf 35738356211743)) (node (lf 8120967257) (lf 8855446073854818779212) (lf 8120967257) (lf 8120967257)) (node (lf 8389599349) (lf 738668408241160206) (lf 8389599349) (lf 8389599349))) (node (node (lf 12282306727) (lf 927848738507571264) (lf 12282306727) (lf 12282306727)) (node (lf 125908377247941) (lf 7527136360068471586846) (lf 125908377247941) (lf 125908377247941)) (node (lf 17248821469) (lf 140748494888996) (lf 17248821469) (lf 17248821469)) (node (lf 9445881518900173848766) (lf 1153014974101405732) (lf 9445881518900173848766) (lf 9445881518900173848766))))) (node (node (node (node (lf 1204359) (lf 3178761) (lf 1098979475154960420) (lf 1204359)) (node (lf 101716168335525) (lf 1144024264971190307) (lf 101716168335525) (lf 101716168335525)) (node (lf 57729259986953) (lf 927828392979054622) (lf 57729259986953) (lf 57729259986953)) (node (lf 1990819) (lf 1062972119417978928) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399556) (lf 3244369) (lf 1153018273038991402) (lf 7379454317793767399556)) (node (lf 16040419471) (lf 819747500822282280) (lf 16040419471) (lf 16040419471)) (node (lf 1695823) (lf 9371846809433940754486) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 8707628889501600137224) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 3408255) (lf 1062950679075455026) (lf 12013756563)) (node (lf 9076626847213796245654) (lf 116557897203796) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1744981) (lf 927847084676726848) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 7674611223571009454092) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1302559) (lf 864780749256523806) (lf 1153051260133146692) (lf 1302559)) (node (lf 140200551866527) (lf 927825094444171288) (lf 140200551866527) (lf 140200551866527)) (node (lf 614427) (lf 1144030862041382996) (lf 614427) (lf 614427)) (node (lf 17114783975) (lf 9002749779680795328532) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 2483200005) (lf 3522841) (lf 8707800041680603316260) (lf 2483200005)) (node (lf 128105521225897) (lf 1080980471888609364) (lf 128105521225897) (lf 128105521225897)) (node (lf 119311039013001) (lf 7084387486198430908456) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638241445) (lf 17181597756) (lf 15638241445) (lf 15638241445))) (node (node (lf 13758472331) (lf 3375457) (lf 140748897353770) (lf 13758472331)) (node (lf 11879653521) (lf 954863186225037366) (lf 11879653521) (lf 11879653521)) (node (lf 1712209) (lf 100063880609846) (lf 1712209) (lf 1712209)) (node (lf 68727060930637) (lf 882780298319200264) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 3691192343) (lf 92368640958504) (lf 134152767569980) (lf 3691192343)) (node (lf 34638576115755) (lf 7526983234382605828120) (lf 34638576115755) (lf 34638576115755)) (node (lf 680007) (lf 7600977402648716738632) (lf 680007) (lf 680007)) (node (lf 141303419347153) (lf 828760197366693900) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1581201) (lf 107213659013160) (lf 1153052362329145452) (lf 1581201)) (node (lf 141300197744825) (lf 1143997876692549656) (lf 141300197744825) (lf 141300197744825)) (node (lf 9224371956932425629850) (lf 950349690724188172) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816755) (lf 140749837598740) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1543577607) (lf 3309873) (lf 8707655927592038826022) (lf 1543577607)) (node (lf 7315267627) (lf 13087244408) (lf 7315267627) (lf 7315267627)) (node (lf 15772278987) (lf 918826691282436136) (lf 15772278987) (lf 15772278987)) (node (lf 16040911047) (lf 630578718649188360) (lf 16040911047) (lf 16040911047))) (node (node (lf 113810124972175) (lf 3342697) (lf 1044936280431722544) (lf 113810124972175)) (node (lf 1089973376620322978) (lf 900825488254632000) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 123709085573325) (lf 8855355991966666555450) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856897103) (lf 1153055654153191432) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1261056275853262856) (lf 123158389719136) (lf 1099008063799459948) (lf 1261056275853262856)) (node (lf 68723839311931) (lf 819738703118647320) (lf 68723839311931) (lf 68723839311931)) (node (lf 1827015) (lf 1080973869785677896) (lf 1827015) (lf 1827015)) (node (lf 111830139851395719213236274) (lf 1098955282677465100) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 303109) (lf 1008908582051905594) (lf 303109) (lf 303109)) (node (lf 1613893) (lf 819742001653530654) (lf 1613893) (lf 1613893)) (node (lf 1040479) (lf 1062965520469164052) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902398014) (lf 8560036937906308562980) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 9740061028098481635332) (lf 3506497) (lf 8560226090190170095654) (lf 9740061028098481635332)) (node (lf 7315365901) (lf 83572548370456) (lf 7315365901) (lf 7315365901)) (node (lf 112713566560397) (lf 837769594571014198) (lf 112713566560397) (lf 112713566560397)) (node (lf 108807751456828358694338600) (lf 8560027915313891016712) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456911) (lf 3408249) (lf 8707746005082144538672) (lf 11879456911)) (node (lf 1499191) (lf 1144024266179592264) (lf 1499191) (lf 1499191)) (node (lf 123709085524113) (lf 1144016568390189114) (lf 123709085524113) (lf 123709085524113)) (node (lf 17114734831) (lf 7674584201973245181964) (lf 17114734831) (lf 17114734831))) (node (node (lf 1302683) (lf 837759151089598488) (lf 140751447654460) (lf 1302683)) (node (lf 69823216705591) (lf 8855301930079440338968) (lf 69823216705591) (lf 69823216705591)) (node (lf 8120901657) (lf 9372026965513663807564) (lf 8120901657) (lf 8120901657)) (node (lf 134706416615636) (lf 765690006005432334) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 12282290311) (lf 1008913531800387648) (lf 12282290311) (lf 12282290311)) (node (lf 7822338331541218279556) (lf 9371810767442782191646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746397716005191888) (lf 1044957720237375526) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 141304358772929) (lf 7010555471708161441828) (lf 141304358772929) (lf 141304358772929))))) (node (node (node (node (lf 1335435) (lf 3326217) (lf 936838887815741476) (lf 1335435)) (node (lf 97318121824393) (lf 1008918479804039244) (lf 97318121824393) (lf 97318121824393)) (node (lf 57729796874249) (lf 954849990743326750) (lf 57729796874249) (lf 57729796874249)) (node (lf 7315726437) (lf 116010422599730) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885804043) (lf 3424597) (lf 882806693443436586) (lf 2885804043)) (node (lf 1071961176731369638) (lf 918826692624613416) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100948774286038799349235726) (lf 8855364996966898057270) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960235) (lf 7231916385199915925512) (lf 16040960235) (lf 16040960235))) (node (node (lf 46730922074131) (lf 3539327) (lf 1098976173398392882) (lf 46730922074131)) (node (lf 101717107875993) (lf 123154966970464) (lf 101717107875993) (lf 101717107875993)) (node (lf 102762974726248130400632852) (lf 954868682440998976) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 9002776796880513089548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10551960982613777367054) (lf 927848736225869854) (lf 8781695128555888640080) (lf 10551960982613777367054)) (node (lf 17114325151) (lf 954846691940007960) (lf 17114325151) (lf 17114325151)) (node (lf 1810635) (lf 123153624793184) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466164312) (lf 828755799856988180) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 10000343173) (lf 3490079) (lf 1153049058962374692) (lf 10000343173)) (node (lf 8560118009301034123428) (lf 1144030866671910996) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7969930299079227113608) (lf 8265006128515753967656) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443547845) (lf 1062965523690389572) (lf 16443547845) (lf 16443547845))) (node (node (lf 918813498284261508) (lf 3490145) (lf 8560226092389193351210) (lf 918813498284261508)) (node (lf 16174686353) (lf 100065222819894) (lf 16174686353) (lf 16174686353)) (node (lf 53331750412361) (lf 7822284280641524072506) (lf 53331750412361) (lf 53331750412361)) (node (lf 110016824881924623630630988) (lf 1071931485487333384) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 12282175639) (lf 102264245608506) (lf 140750240546878) (lf 12282175639)) (node (lf 105015911211163) (lf 8855148807692109463576) (lf 105015911211163) (lf 105015911211163)) (node (lf 974919) (lf 918844283468480584) (lf 974919) (lf 974919)) (node (lf 141303419314353) (lf 936849886958714892) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 1008911880251703440) (lf 954870335600754742) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 12953526449) (lf 7527028273677414498334) (lf 12953526449) (lf 12953526449)) (node (lf 8389402717) (lf 1004399483322499084) (lf 8389402717) (lf 8389402717)) (node (lf 16846250171) (lf 1153025968144105492) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 9597689991) (lf 3408183) (lf 936849888703545382) (lf 9597689991)) (node (lf 4093992973) (lf 139651063988348) (lf 4093992973) (lf 4093992973)) (node (lf 44535388921925) (lf 8855446054063609479208) (lf 44535388921925) (lf 44535388921925)) (node (lf 9076870068535266164902) (lf 639585917903945736) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13892706443) (lf 3211631) (lf 140749837828144) (lf 13892706443)) (node (lf 4094058533) (lf 1008911879311720512) (lf 4094058533) (lf 4094058533)) (node (lf 132505178595529) (lf 9371873833230728282170) (lf 132505178595529) (lf 132505178595529)) (node (lf 110621361578709332567834702) (lf 8707502790911056789516) (lf 110621361578709332567834702) (lf 110621361578709332567834702))) (node (node (lf 10268876937) (lf 10939924600) (lf 1062953972912341052) (lf 10268876937)) (node (lf 532541) (lf 7379535382582227583000) (lf 532541) (lf 532541)) (node (lf 2023575) (lf 1144024264971583560) (lf 2023575) (lf 2023575)) (node (lf 16577880243) (lf 1153029266142167052) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026913085091496068) (lf 102265521111098) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 97926681079912863791333380) (lf 7379535385880762466334) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2089183) (lf 950356289404665892) (lf 2089183) (lf 2089183)) (node (lf 141304358985967) (lf 6494019616045590200356) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 92918464454791) (lf 3195205) (lf 1153051258119880742) (lf 92918464454791)) (node (lf 16040468651) (lf 819742003264143390) (lf 16040468651) (lf 16040468651)) (node (lf 121510062301325) (lf 7600923349557583544374) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789404841) (lf 6494001586253917896712) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 97316510998665) (lf 3539321) (lf 9002947953457562779696) (lf 97316510998665)) (node (lf 11437512784544503578646) (lf 1080976070419546188) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8855378520966094717072) (lf 8855337980866691924032) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16040911055) (lf 9002749775282748817420) (lf 16040911055) (lf 16040911055))) (node (node (lf 10671579283) (lf 1008913529116033048) (lf 140753058463804) (lf 10671579283)) (node (lf 11732696719070832541726) (lf 7822320290746845429784) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 15101272265) (lf 1008919574282502222) (lf 15101272265) (lf 15101272265)) (node (lf 134706416615636) (lf 8707655914397899292686) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 1384489) (lf 105564056027200) (lf 1384489) (lf 1384489)) (node (lf 1630279) (lf 8265042151815214858270) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 950357389318963242) (lf 1892581) (lf 1892581)) (node (lf 141304291655872) (lf 8707655926492527198244) (lf 141304291655872) (lf 141304291655872)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 801730897652367396) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 918844288233209928) (lf 57727649128487) (lf 57727649128487)) (node (lf 15503843527) (lf 7600977379558972555294) (lf 15503843527) (lf 15503843527)) (node (lf 1925351) (lf 1098994318964588586) (lf 1925351) (lf 1925351))) (node (node (lf 110512261177481) (lf 3490121) (lf 7010555475006696325162) (lf 110512261177481)) (node (lf 16040583345) (lf 927828394321231902) (lf 16040583345) (lf 16040583345)) (node (lf 130306960629901) (lf 864791192335286326) (lf 130306960629901) (lf 130306960629901)) (node (lf 132506789159081) (lf 1153012773199069192) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 11879456905) (lf 3416479) (lf 1153049059767681072) (lf 11879456905)) (node (lf 135802102669491) (lf 1008919575893114958) (lf 135802102669491) (lf 135802102669491)) (node (lf 680003) (lf 8265060184905422045248) (lf 680003) (lf 680003)) (node (lf 62129856946257) (lf 1153012773467504652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1269909) (lf 1144003925751349272) (lf 140753863868476) (lf 1269909)) (node (lf 140200686117047) (lf 9371846792941266337816) (lf 140200686117047) (lf 140200686117047)) (node (lf 761931) (lf 8855446078252865290324) (lf 761931) (lf 761931)) (node (lf 8121147495) (lf 140747018305550) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1089541) (lf 3211535) (lf 140748494700580) (lf 1089541)) (node (lf 101716705222821) (lf 112163273277516) (lf 101716705222821) (lf 101716705222821)) (node (lf 110514274869385) (lf 9371954882630858309662) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693637) (lf 116011630624828) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476787339) (lf 3424599) (lf 855777391849996330) (lf 11476787339)) (node (lf 1450033) (lf 92368641392680) (lf 1450033) (lf 1450033)) (node (lf 114912858300559) (lf 8855446061760190873654) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 7674647250169005228040) (lf 16040943819) (lf 16040943819))) (node (node (lf 14295408787) (lf 83572547936280) (lf 1153055656971763762) (lf 14295408787)) (node (lf 101717040758936) (lf 1144046256412147824) (lf 101717040758936) (lf 101717040758936)) (node (lf 8117540287063797563540) (lf 9371954901322555981888) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 7010555458514021908492) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 1302673) (lf 89620801847326) (lf 1153051260938453072) (lf 1302673)) (node (lf 1441187619047702576) (lf 1008889887736987672) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826971) (lf 1144046255204171888) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 828760197903564820) (lf 2056315) (lf 2056315)))) (node (node (node (lf 13221601413) (lf 3260711) (lf 1153055656032239652) (lf 13221601413)) (node (lf 12550758539) (lf 123158389522528) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 8265042157312772997160) (lf 1663051) (lf 1663051)) (node (lf 7986815079) (lf 1099008065611399276) (lf 7986815079) (lf 7986815079))) (node (node (lf 1216014781350232070) (lf 3228003) (lf 9003074050948594499626) (lf 1216014781350232070)) (node (lf 1466419) (lf 927843787484020794) (lf 1466419) (lf 1466419)) (node (lf 62128917192781) (lf 9371810782835944980538) (lf 62128917192781) (lf 62128917192781)) (node (lf 1080994218402152652) (lf 8707800026287440527368) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 12282159239) (lf 109960827043907) (lf 1062963873617641552) (lf 12282159239)) (node (lf 1126004372998078634) (lf 756688308603781144) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1827033) (lf 927851482723237960) (lf 1827033) (lf 1827033)) (node (lf 8892402629997261095088) (lf 140749837533196) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 1351843) (lf 107214598537270) (lf 1351843) (lf 1351843)) (node (lf 1597507) (lf 9371702681051725103134) (lf 1597507) (lf 1597507)) (node (lf 15101305037) (lf 950367282910494732) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675216444) (lf 6272640672762163413028) (lf 14020088513050675216444) (lf 14020088513050675216444)))) (node (node (node (lf 13355835527) (lf 3440955) (lf 882796790993616934) (lf 13355835527)) (node (lf 7315267621) (lf 864774701003046936) (lf 7315267621) (lf 7315267621)) (node (lf 59928551661581) (lf 92367299215400) (lf 59928551661581) (lf 59928551661581)) (node (lf 66528037642313) (lf 6125057697579801018376) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 7600770206283894702214) (lf 3375473) (lf 1062946276330930224) (lf 7600770206283894702214)) (node (lf 7852154901) (lf 918844284810657864) (lf 7852154901) (lf 7852154901)) (node (lf 123709085556937) (lf 1008908579166224442) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735787) (lf 8707529812508821061644) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14564139161) (lf 13087408252) (lf 1062957271447273532) (lf 14564139161)) (node (lf 35738356244535) (lf 837753101896597528) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901717) (lf 8265096220299510841420) (lf 8120901717) (lf 8120901717)) (node (lf 8389566579) (lf 9003074034455920082956) (lf 8389566579) (lf 8389566579))) (node (node (lf 10847144904496058220550) (lf 1144016570873266234) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 112713432342661) (lf 837756400431480862) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348696) (lf 1044957720103157796) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 9445881521099734106334) (lf 8560054952304818077732) (lf 9445881521099734106334) (lf 9445881521099734106334))))) (node (node (node (node (lf 1335429) (lf 3326211) (lf 936849888569327652) (lf 1335429)) (node (lf 57727112224777) (lf 109962102505544) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535120453701) (lf 918821193724297246) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925315) (lf 122607358148656) (lf 1925315) (lf 1925315))) (node (node (lf 7379454313395251101828) (lf 3440975) (lf 8707655929791062081578) (lf 7379454313395251101828)) (node (lf 16040419495) (lf 86871083253790) (lf 16040419495) (lf 16040419495)) (node (lf 8707854109071898132620) (lf 8855337975369133785142) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1049465172316979368) (lf 7231889363602151653384) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 7674638247921714299016) (lf 3539325) (lf 1153055656837546032) (lf 7674638247921714299016)) (node (lf 7010591510958326464662) (lf 1144027564714475598) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1728707) (lf 9371864829330008408128) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 765688906493804556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1810573) (lf 837759151492251678) (lf 8707800059272789360708) (lf 1810573)) (node (lf 140200551866551) (lf 918817895189413912) (lf 140200551866551) (lf 140200551866551)) (node (lf 1007699) (lf 1080980466855444564) (lf 1007699) (lf 1007699)) (node (lf 8523800631) (lf 6567779561946705330196) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 4630585349) (lf 3408153) (lf 8560172045895129923620) (lf 4630585349)) (node (lf 128105521160357) (lf 113262784905294) (lf 128105521160357) (lf 128105521160357)) (node (lf 128107668906181) (lf 86869741076510) (lf 128107668906181) (lf 128107668906181)) (node (lf 15906709733) (lf 129757338239036) (lf 15906709733) (lf 15906709733))) (node (node (lf 1155085) (lf 3391835) (lf 1062942977796046890) (lf 1155085)) (node (lf 62126769446953) (lf 864791193677463606) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297806) (lf 1080963974181027894) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 1062950676256882696) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 954846693886673028) (lf 86871082819614) (lf 127555697705020) (lf 954846693886673028)) (node (lf 34638710399027) (lf 6862900447727854010392) (lf 34638710399027) (lf 34638710399027)) (node (lf 729159) (lf 105561438748736) (lf 729159) (lf 729159)) (node (lf 141303419347177) (lf 8707655913298387664908) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1253521) (lf 1144003926154002462) (lf 1153051262549065832) (lf 1253521)) (node (lf 175926223011888) (lf 9372026936926361485336) (lf 175926223011888) (lf 175926223011888)) (node (lf 2056395) (lf 1004399483054063624) (lf 2056395) (lf 2056395)) (node (lf 8389615675) (lf 101165002358804) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 7231862348606289805445) (lf 3195179) (lf 7231916401692590342182) (lf 7231862348606289805445)) (node (lf 3288686629) (lf 1144037463741677664) (lf 3288686629) (lf 3288686629)) (node (lf 13893214411) (lf 9371846801737359360040) (lf 13893214411) (lf 13893214411)) (node (lf 16577798375) (lf 6272523563778688778248) (lf 16577798375) (lf 16577798375))) (node (node (lf 9731956871) (lf 3211625) (lf 8707664940288851722288) (lf 9731956871)) (node (lf 133603213631667) (lf 102264246042682) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396716473473078771788) (lf 900822188377571386) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 1957999) (lf 8781695088973470040072) (lf 1957999) (lf 1957999))) (node (node (lf 10330573011789929414664) (lf 113259361976387) (lf 1099005864776204392) (lf 10330573011789929414664)) (node (lf 9224227823600260169882) (lf 7822239225953552613400) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1728711) (lf 1008916275747618888) (lf 1728711) (lf 1728711)) (node (lf 1990771) (lf 1044912086343712780) (lf 1990771) (lf 1990771))) (node (node (lf 1351717) (lf 927848738104918074) (lf 1351717) (lf 1351717)) (node (lf 1614019) (lf 7822239229252087496734) (lf 1614019) (lf 1614019)) (node (lf 1810637) (lf 950349691261059092) (lf 1810637) (lf 1810637)) (node (lf 69827243729007) (lf 7010510435711887654948) (lf 69827243729007) (lf 69827243729007)))) (node (node (node (lf 1122313) (lf 3375425) (lf 1098969576328626214) (lf 1122313)) (node (lf 4093943821) (lf 954846693550620696) (lf 4093943821) (lf 4093943821)) (node (lf 100344827939109294114897932) (lf 8264979114614571089974) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 108807751488355205487820872) (lf 738665109706276872) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 114908697059469) (lf 3391859) (lf 8707718983484380266544) (lf 114908697059469)) (node (lf 7852040213) (lf 1080973871396290632) (lf 7852040213) (lf 7852040213)) (node (lf 123709085556881) (lf 1080966173472718906) (lf 123709085556881) (lf 123709085556881)) (node (lf 132507192058063) (lf 738667308729532428) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 2080595987) (lf 139651064135806) (lf 1062963868517138492) (lf 2080595987)) (node (lf 69823350956087) (lf 7600923333064909127704) (lf 69823350956087) (lf 69823350956087)) (node (lf 6510288921) (lf 1008918474770874444) (lf 6510288921) (lf 6510288921)) (node (lf 8121131093) (lf 8707601871202370748430) (lf 8121131093) (lf 8121131093))) (node (node (lf 11342766215) (lf 954868685058244672) (lf 11342766215) (lf 11342766215)) (node (lf 117111747289221) (lf 8265006123018195828766) (lf 117111747289221) (lf 117111747289221)) (node (lf 15101272273) (lf 140751649669156) (lf 15101272273) (lf 15101272273)) (node (lf 9408965512754617893054) (lf 6567833613938326896676) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1335431) (lf 3211529) (lf 140749837729828) (lf 1335431)) (node (lf 92919941079177) (lf 1144024264971190339) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874309) (lf 8265096195010743402526) (lf 57729796874309) (lf 57729796874309)) (node (lf 1597603) (lf 1098994319367241776) (lf 1597603) (lf 1597603))) (node (node (lf 1138699) (lf 3293521) (lf 828760199379959850) (lf 1138699)) (node (lf 16040583335) (lf 837761899331797032) (lf 16040583335) (lf 16040583335)) (node (lf 44535523106831) (lf 8265060179407863906358) (lf 44535523106831) (lf 44535523106831)) (node (lf 7449976939) (lf 1153014972222357512) (lf 7449976939) (lf 7449976939))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 1098979476094484530) (lf 7748434236364146507923)) (node (lf 9076653869361651826838) (lf 116557897236564) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 64327135043605) (lf 8265096213702441074752) (lf 64327135043605) (lf 64327135043605)) (node (lf 62129454063665) (lf 8560054939110678544396) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10551960965571011592206) (lf 878307491057238046) (lf 1153052359644790852) (lf 10551960965571011592206)) (node (lf 12819292319) (lf 9371873814539030609944) (lf 12819292319) (lf 12819292319)) (node (lf 1007643) (lf 1080987063925211232) (lf 1007643) (lf 1007643)) (node (lf 17114783927) (lf 1153011674492731412) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 1153035864822644772) (lf 4630683653)) (node (lf 128104984289417) (lf 116561319755860) (lf 128104984289417) (lf 128104984289417)) (node (lf 128107132035209) (lf 8264979106917989695528) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443613413) (lf 17180647484) (lf 16443613413) (lf 16443613413))) (node (node (lf 9731940485) (lf 3408225) (lf 8707718980185845383210) (lf 9731940485)) (node (lf 16174686377) (lf 1008906381753581622) (lf 16174686377) (lf 16174686377)) (node (lf 44535523156041) (lf 1144014369366966326) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389533805) (lf 936823494652952584) (lf 8389533805) (lf 8389533805))) (node (node (lf 3691241495) (lf 100065222352950) (lf 17181376572) (lf 3691241495)) (node (lf 94905178124558541550665754) (lf 7600770210677578252312) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974931) (lf 8265060189303468556360) (lf 974931) (lf 974931)) (node (lf 141303419347121) (lf 801717703512834060) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1843345) (lf 900819985864507427) (lf 1153055660864077932) (lf 1843345)) (node (lf 12953575601) (lf 6862945487022662680606) (lf 12953575601) (lf 12953575601)) (node (lf 1810525) (lf 1004392886252634124) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 1062930883168141332) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 2617319431) (lf 3391797) (lf 9002803832771928522790) (lf 2617319431)) (node (lf 4093992997) (lf 139648916504696) (lf 4093992997) (lf 4093992997)) (node (lf 13893197963) (lf 8855364989270316662824) (lf 13893197963) (lf 13893197963)) (node (lf 16040911015) (lf 7674476113383164837896) (lf 16040911015) (lf 16040911015))) (node (node (lf 13892722831) (lf 3195245) (lf 1062950678941237296) (lf 13892722831)) (node (lf 1089971177395601554) (lf 918839886764146752) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 132505178595533) (lf 918836586618650682) (lf 132505178595533) (lf 132505178595533)) (node (lf 69826572574799) (lf 6051171644292049518604) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268893321) (lf 131951059927107) (lf 140753327554668) (lf 10268893321)) (node (lf 499771) (lf 819738703387082776) (lf 499771) (lf 499771)) (node (lf 1826967) (lf 1080973870054113352) (lf 1826967) (lf 1826967)) (node (lf 16577896691) (lf 140746884087820) (lf 16577896691) (lf 16577896691))) (node (node (lf 92370051022980) (lf 1008913531397734458) (lf 92370051022980) (lf 92370051022980)) (node (lf 46734412161093) (lf 819742001921966110) (lf 46734412161093) (lf 46734412161093)) (node (lf 778271) (lf 1004393987374891044) (lf 778271) (lf 778271)) (node (lf 14093884496544365527102) (lf 8707610890496253411364) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9740205143286557491204) (lf 3522881) (lf 8781695105466144456742) (lf 9740205143286557491204)) (node (lf 11879669927) (lf 83572548403224) (lf 11879669927) (lf 11879669927)) (node (lf 130305886871693) (lf 9371783759039157452854) (lf 130305886871693) (lf 130305886871693)) (node (lf 108807751488355205487591464) (lf 8707601867903835865096) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 14026940559) (lf 3424633) (lf 8560226095687728234544) (lf 14026940559)) (node (lf 34638307680295) (lf 927853683088670796) (lf 34638307680295) (lf 34638307680295)) (node (lf 132505178546321) (lf 1144016568390221882) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194319) (lf 8560027917512914272268) (lf 16175194319) (lf 16175194319))) (node (node (lf 1269907) (lf 864780748853870616) (lf 1062977062656868412) (lf 1269907)) (node (lf 69823216705567) (lf 864774699392434200) (lf 69823216705567) (lf 69823216705567)) (node (lf 15101272277) (lf 112158508515404) (lf 15101272277) (lf 15101272277)) (node (lf 16443654372) (lf 8707628892800135020558) (lf 16443654372) (lf 16443654372))) (node (node (lf 15503646887) (lf 1080971125838446656) (lf 15503646887) (lf 15503646887)) (node (lf 8412634141899923931268) (lf 7527172388865490616350) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 843877) (lf 140752454991910) (lf 843877) (lf 843877)) (node (lf 141303419248833) (lf 7231916400593078714404) (lf 141303419248833) (lf 141303419248833))))) (node (node (node (node (lf 1597579) (lf 3178765) (lf 1044925280483246116) (lf 1597579)) (node (lf 128104984289447) (lf 1080976073842098252) (lf 128104984289447) (lf 128104984289447)) (node (lf 99135754527527676485877828) (lf 9371900839435329765406) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7852597349) (lf 14161477692) (lf 7852597349) (lf 7852597349))) (node (node (lf 9597722763) (lf 3490133) (lf 1044936280029069354) (lf 9597722763)) (node (lf 1071953479747289230) (lf 927833891879370792) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100949364644900102929465358) (lf 927841587118587958) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846266603) (lf 7674638242969750470664) (lf 16846266603) (lf 16846266603))) (node (node (lf 1677893637) (lf 10939924547) (lf 140749434224690) (lf 1677893637)) (node (lf 106115288604825) (lf 123154967003232) (lf 106115288604825) (lf 106115288604825)) (node (lf 134704738771093) (lf 9371900858127027437632) (lf 134704738771093) (lf 134704738771093)) (node (lf 141303419363565) (lf 1153014972490792972) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10671546511) (lf 954870333990141982) (lf 9003056057440805912656) (lf 10671546511)) (node (lf 9371810785588751548574) (lf 954846692208443416) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 2056413) (lf 1144037459111116896) (lf 2056413) (lf 2056413)) (node (lf 1693419988264583272) (lf 765693304540315668) (lf 1693419988264583272) (lf 1693419988264583272)))) (node (node (node (lf 11074084997) (lf 3522847) (lf 8781713118765142343716) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 1080987063388209187) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8560226109437932765320) (lf 8855301938875533361192) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443547813) (lf 140751649931332) (lf 16443547813) (lf 16443547813))) (node (node (lf 1171471) (lf 3514795) (lf 8707800044979138199594) (lf 1171471)) (node (lf 132504104607913) (lf 1144014370574942262) (lf 132504104607913) (lf 132504104607913)) (node (lf 62127843434569) (lf 8265006138411358617658) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057873101) (lf 1098953083654209544) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10671546515) (lf 107214867136570) (lf 936856486981271620) (lf 10671546515)) (node (lf 138001528610987) (lf 711652312061558808) (lf 138001528610987) (lf 138001528610987)) (node (lf 581655) (lf 9371864833728054919240) (lf 581655) (lf 581655)) (node (lf 132506789224625) (lf 1044936278015803404) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 303139) (lf 1008906383028650038) (lf 303139) (lf 303139)) (node (lf 141300197695665) (lf 7600815249972386922526) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820749) (lf 116010825908236) (lf 6241820749) (lf 6241820749)) (node (lf 1144052310303654074) (lf 8707800032884510294036) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 10134560903) (lf 3424567) (lf 1044936279760633894) (lf 10134560903)) (node (lf 7315365931) (lf 711652313672171544) (lf 7315365931) (lf 7315365931)) (node (lf 59928551710789) (lf 1008898683561574440) (lf 59928551710789) (lf 59928551710789)) (node (lf 1908841) (lf 7674485120582419595272) (lf 1908841) (lf 1908841))) (node (node (lf 10671480967) (lf 3244399) (lf 855780690384879664) (lf 10671480967)) (node (lf 4094058517) (lf 1080969473349779520) (lf 4094058517) (lf 4094058517)) (node (lf 114912858284177) (lf 8265096210403906191418) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503584177088541573222) (lf 6272559594774731063308) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12416393365) (lf 9664659523) (lf 1098982770468175932) (lf 12416393365)) (node (lf 8389140541) (lf 7822257240352062128152) (lf 8389140541) (lf 8389140541)) (node (lf 9076798002143725928598) (lf 1144024264971616328) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 16846315699) (lf 8707800028486463782924) (lf 16846315699) (lf 16846315699))) (node (node (lf 125355399856260) (lf 102262634995770) (lf 125355399856260) (lf 125355399856260)) (node (lf 97926681115941660810297348) (lf 7527109338470707314718) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1826975) (lf 1004399484933111844) (lf 1826975) (lf 1826975)) (node (lf 141304358985919) (lf 828755800930730020) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 110511187370119) (lf 3227973) (lf 1153055656166457382) (lf 110511187370119)) (node (lf 12819243175) (lf 837756401773658142) (lf 12819243175) (lf 12819243175)) (node (lf 130306155323533) (lf 7822284278442500816950) (lf 130306155323533) (lf 130306155323533)) (node (lf 128108608430249) (lf 747672308961034248) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 114908697043081) (lf 3187075) (lf 1153035865627951152) (lf 114908697043081)) (node (lf 11437512780695877238806) (lf 112159850692684) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8855446076609906966672) (lf 900825486644019264) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 17114718415) (lf 1153011673955860492) (lf 17114718415) (lf 17114718415))) (node (node (lf 10671579275) (lf 89620399194136) (lf 1071986461069115452) (lf 10671579275)) (node (lf 106115691405495) (lf 8265042148516679974936) (lf 106115691405495) (lf 106115691405495)) (node (lf 15101272217) (lf 1080977168320561230) (lf 15101272217) (lf 15101272217)) (node (lf 16443539668) (lf 101164599705614) (lf 16443539668) (lf 16443539668))) (node (node (lf 26940786663461) (lf 107215269625920) (lf 26940786663461) (lf 26940786663461)) (node (lf 5302198343) (lf 8855337962174994251806) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 116010826154026) (lf 1925349) (lf 1925349)) (node (lf 1157564758318907584) (lf 8781442902787499622436) (lf 1157564758318907584) (lf 1157564758318907584)))))))
set_option maxRecDepth 524288 in
private def p37705 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ecc0b9886f12264a0a93ad27503314ba648389050f914b9e1638348a5cb21bc43a8913117e20dc45e81990b16179a951c36f25464aba971c6f309554b069608836a56b1edc3da8618907b20f495a83aaa5c317743dc83950fdd4b7e06a84ac8a5314342e58528a5bb1dcc94552db8a1a14a2292c3e30a494b6605c85cf09b2113c24552d7826e4a4a96ac62f0d894b4e2238490a5a3143429252cf917e22f2169c11305a54b368ea8150a59704cc94940958bba0e7437a87ec8127024c0048094a59314cc2f352c78df21bec30c52c58dea1f9a961c7af06aa1f1a376c6e70dda1862947c35f251d4af62ea92bca583244c45a52838baa4a0a95fc3590f8d4af62f388b512264a0e41b891125054a162b4850525094aee8df92b987524ade45e92b5917e21d2943c35f24dd226e943889aa56722d4958c91312214abe2ea878f06de1f52956c5d50f1e0de43ea52ab84921862954c1f706314a9e2b785e6a54b1f54951c9112543244c43783a8a53f0dc42eb85bd24de4a244828531120e22dc2f3529d82e61ebc2eb813705920dcc19b8865120e20e40cc412982520494012529b8802110a94cd1ef0f8d4a5e4838904a51715a428285b925154a5633c851ca527175c1b4817303314a2e091928aa523227c45f890d0f8d4a3e3e391ef237d227647c889ca51b14142b1928b8a3a19e48df52898baa1ea493787d5120a4a1e4838914a50b14740a8889b120e20ba941c1990a821f52940c3930fd149fe3e385e723df47bc482527d86da0ea42eb886f10e2244c4838837120a470c2cb87c6a4f722fc41e52798f4249de45e88bf11f549d61d49273906e244c4375271827a1e5c189526f8f521f1a936c5790b9a149a935c5cb07c6149a934c57502a9210603c865b908223fc40a46598cb619642af52678f7249963cb87e8a4c7495c3ad80230c3149160e4865b248904563068611022a0b62930c8fb106722fc41952478c7a491a92fc62f0d154976318868aa4b718bc3635211815216d2761c69f24a539ce30686c4843f1ccc3178653043e1a2a2f7c5490a9617ba0efc1df242239cc761525982be0c8292bc1cd0eb60b5a440c8b3110139ce0ef8e7304de3ada92ac1cd0c020b5a929c477090e16d2928c6370eed493e23a85b49d93028c764524d880a0092925c3c90a2e0f7a924c5790abd491e291877ea48b01ac0fd51f5809647d2468c8f111a1490e34e86c4a48306140c18024a47f0e041a248219202208291ec91311e52016402800690132024003523b8c761b12919d23305610fee1e7848507f546ee1e4862b0a2e0f8241ac1c72375120624084730b69204e4098834a47316bc24741dd838e18d40ee52198c763b1e0e381dc80cf019c2af4e9f879e0fea72bc06b0abd075e0e3804503ad232e31f81d9838e0762422c1c72431204647f88409017202c42247538bf6204446541df8ea63a7c0e38e5703be18ec763826b1d6d48de36192358d3e1a842da5233908223fc42841f98c3200940fc8619004a1e64918c147062d395e0228e570ea63a7c1348eb6a45f071c31f875b03be003416b522d8eb61dda3a9c7531d55213e480884ea4571cdc362522982f60d22913c63f2447071c9115225838e077a911c04503bd48861e7804d0c820fda90fc7e310013b2e1e7804d0c820fe2764c6a3049907960e081e49d8b071c31a81d8909b23fc4264ec3831a395a249c54d062d1236249859d09193a9e8f881929d0315e4732c5cd0a51397e411887f91e221fa403c75b05b11d4e11381c703b63b0c90f81d9009239940228e57004e00341e481c70c02186c31a863b0c7e3b147638ecb08ce145c1f0887b100e2104461875304c23a423a9c27d04f609dc7648e5f1d021a5c322805b038217ec0f5875305ea0b5c753521f844e48760e381d683b7071c026864103b5486e35680ab0499486631f875b05b200340ef48c78d461b2a366c80b118e17ea364c6c90bfe1b3290bc1c300b6079a90ac913106d484e3ad877aa42339cc75b82e91cc9482e908920b098a12dc5845211a4162bbc25d8ae8a41f07340bb817b05b1483658a87731651482e57b8afd097e2b9a904c0570c92079a903c179240b02ac2da52038eb6480631887748d2723dc47c88728bdf17642f885ef0fce16bc25546918d2617f434851ff8bb214342bb855ea3fb081c0ff8e74a3f7176426a844f0959478e2ed91e2a3f347e438b8715229947e686a871121ad47de3528700888b1ef43dd861882ff473c0d1817f004910fe2228549087d47d61e785230c7a0fea8f9c1c70c82077a352c6a70d4a16d28f8c17702f2009233cc8b70cef241c44d45f78cf217dc33b51ef920e22da8f6c44908d547ae22b84b2a3d317742af87db0b6914ee2a0853b0fa9479e2ed8401089e134c25651e58bb2136c8f1c4010961478620085d909b612b28efc7b90fd547762ec84e70b8e17d28edc44f091147662ee87970f721fbc14a834aa3af1ee43af82d8a3ab20dc489882ca3a71f5441e88bf1235224e3cc8618868f21f44808892868b0d1c2d98344a3a3191434d86e0a39f04fc0be81a2a39b0d441d451cb85920bf28e4c0890881471e1e484c9098e0f728e2c5750f41470e1b680a4a3831c2c3839176a37f17442b185b90bcd029609b81988143028405285b4a37b18442ff91bb8092077a8dcc11305ad) (ReplayFast.packedGroup 6 0x199c20f853d0f454d46224849aa5f31dbc28e52e580960fda964c0d307194a3e0f6830ea51b18cc1f95263880210ea904c03d0082149a8fec0630abd47662e285f49d0b050401249138ba64e62483c5bd251d24062e892e491ff1744964417f8bbe05fa47cc17326a123de0b9936691e316e494648ef839a498a472c04523e523861c591d891b70bb49c448d789ba3a1246ac5db25f1232610291fc917f0824904419b8bae066a0f1c1c103c517ae2e885ea83cf07040f341eb838207aa122c1c304890f761e483dc87bf0f241ef43e187920f8224ec5d309391476282851c8a33141428c45e98ba217a23eac5d50fa9065e2eb8196833b175c0ce47d78baa1f5a3e9c5d50fa5128e2e984a28943174c250449b8ba6126a24fc5d3093d166645f8598914b22fc4524887917e221a40cc8f1103122b648088ac90132404404487d920221f2462c90111ad229e47c88a6918723e447b485991f221623aac9070ea922a648388a89113241c4444857920e215a455c9131155218e489886290db21b447248b390da235244cc86d1131220e4368882912f22cc44b4829916620a240dc8b3103521ae470886a8bf723fc2fd480591fe2012458c8ff11b5209647f88248eab23bc3aa45fb918617ea457c8c90bf522b646285fa8b3322c42cc48ab915a1662454c8af0b31150e4558542914f229c2a148a59152150a407c8a50a85001e4078006a7531e149a3c7b302e64d1a0f4c1c103d1178e2e885e2a74f18c43bb53a5826e06662eb81988bcb17442f253a380360b62292c5790b9614923ecc5d50fb14e863c491c4a387175c8e142d3839a0b4a936c50d24d946ee01b91baa68318fc9094807839a201a8efc5dd23bd47ae2ed91eaa3af07348eb43f3879e0fca1fcc3cf07f1045e289811683f707240fd45f58bb217d2295c50d0a55149e286852688b30f4c22c43f5879e0fd21fbc3cf07ed12b62ed84ac88170f44205424d83960932257c5db095d12ae2ed84aa8963176c25844b38bb612ca3f7c5dd0fdd1f9e2ee87e68fd717743f542d9839a0b6216dc1cd05b50b5e0e682d685ab073416a51b9839a46e23f4c5dd0fd11fb62ee87ec871b0e349a04ec983963b2290dc1cb243547762be91dca39f177c8e7539f828a0e5c0d1c5df03454e76099812302a14e6e26386b5234d4e660cb859509394e5e00a812ea72b113c2475393a6221e829c8c03b01154e3e31887750c121a2a9bec5bd0f521e149be536182464d829c6c6b522614e2e2ed84010abd4e26177900ca70f08247e652f590ca20e2445c8bf11154a9e2ec92f4a50318d434648bd8bba1ee494048318ba24a9c45e88b9117e23e447d883126bf15d4039866d26bd179e2e885e6a6fb15b49be53858f121e829c1c3110f8d4d460999350a70315d4039866d02aa49843d1537f8b8e1354244537d920a1f1a9bdc5d7026606629bcc693074d4dde08c92daa6eb21bc1d5488591f222129b9c321226d4dc62b98154a6bf4d7c0aa53238baa1ecc991536f8f4623cc488c9130baa24443ea53638bba1bd49b152c58bba4b129b6d2770f454dae3d985d506ea1e3c3ea52bda57a14cc29891d2a6d31e5c2ee86cf07321fba969c6b125a54d9e2b687b306ee4af296fc5df0802137c96f53658f121e8a932c5df073649929b1c39d0fd5146e282851aa6bb4d741d753618ede4a12990c5d726414d7e2a087a2901b001c459880ca5e7175c979532582660542052c5d706f20292971c5dd26493a1620092e2913f22fc44f4e799d9e39e41018e84911b244c446535d82a24d6e97688728a4b1434292526b8a1a49aa9acc8c111d721dc1d748e991d623a29abc6690f454d5626e91e2a6a704d417f820902a94d463d78785268d49d62eb9274920b1e84188c31112094d3e1b48133075249cc949534da39a4cb49a5d29710e14d261c7818123b24d029a3c37723a717548e953458eda4cc62ba9330a6874c743d052a58baa4a929a0c5df028a06040d152678f2e1774933533f889e16d2933c38f24cd4cee3d4933aa67b0d543d7933b8eda49fa99cc29906560c5a933d2670f721fbc99bc6f510054c3e98787a0a66b02ec0c953338ada46fc3b79278a60b17442de87a926094cc60a892610f410c4648388f4861f0c3c2ae8310a65f22dc4838905265b1ebc3b692bea3a7474c0cc532b8b3e16841a453298a0a1dac28e532786aa0ea2992c38f24cd4c8e3c2836b25494c860cc927307594c7e38287c2a63b19dc47a531b8ede1e8293fc5d10ada16f493f4e818a1a3a0298cc2fd10bb0cdc42e8865920e219298bc03b017948f691e82fc90b7244c42d531591ea1e82989c6f925ad4a5628285b9237e1dbc94a523da47a216a988d2b111e5228e48988a30a854b5e3c887950c3120de1b6883725ad4c3e17681509ccb1434732530d8b2e4ab2950c7610f4121e62ec84f30afa17d241bc83706aa4a8243bc87910ed22464758890a617156422053098eda1e82983c78923954c163ea92b30bcd4c0e33386b522ed4c062b892ff8cce1e8a97dc44525f5178e2b584c90bc54bf628885b4a5f70e2c1a4834b059e4aaa97cc4e509614bde3d492aca5eb171c27685f4a59321bc43a8913117e20dc45e92c903314bce95381331182066441fc879107d4bc6175900a90bf23e442f52ef91724bb647c8830a5d7172496d52838752)) (q (ReplayFast.packedGroup 6 0x204c47e87892a21555693c85e6aaa719cc03c95519036234aaa7c761266154fea1a953f28714a160919284aa9b16bc3f5413f828604fa42ec2c906e62174a1a554b8d9246da452c8a50f454d0e3b59342aa931bd43a255478d6a1ebc3e4554580de10f2aa1c3ff11494d0e9a18518a86b04dca1a54f3824653caaa0c17708b216d2a9fd27b10c154f62e194e4aa771db4a9cc7af06b249faa9bc59912194a162e09284a59b04dc96693a4a5234a4428e5535849a0a54a99c7b70fdd54c62b485c10ee6505c44ec89d12125212a97c6bb0f9154b634384f7087d54ae3c48785196d53963b694e4aa4b5494a96952b210a09bc784552d849e09941318f0eaa57095c12c8f24aa4b54947f98eeb04ba3f72a92d5251dd209a47f05529849e099c13190aeaa4f095c12d90e6aa4b094c1288eeeaa4743ac798825d21254e5e0049396aa430124a8fc63f24492e662b68b98aa3b04cc966937aaa3716242f35519a56617925ccc5670aea2e62219c5bf0a3910a621984290abd193e328864f0abd545e2dc851caa2b2e742b78d88aa2718fc3bd55118f424e842b38b98a9df095c1319094a5e353bca8892f1223d544617082e5204d53be82394ef230d53763c794dd0bc9543e31d9224aa1b01bca85c65f047d54263c28789157d4c1e09a9306aa0f04d40a85505994630741bc8d94aa07054497785e6aa031dbc2df942ea9ff1db43d494fda7261f52a7dc7850f123292a7cc7a124ee1792a7bc7850f122d62a7ac57511864bb43d1854102a1536655a94878aea521a8dcc7b929c21fa43ae91b897ab17043b994d9250a04cc5ea54f38b825362a78c58b0b12474aa77c2dd224d53b62b3876b0b8250baa75d2ed02a153a609a9330a9cf4e84988936aa9cb241499654e386da04dc48083a8a9c305eca3f54878b7a1db4a4385e6a9bf0fac096926ca97b52f421d54dd922222d2a6dc76b0f41536609a8773250951de18d9476a9af4a5c41c54d5a52e1f1a9d9c2b32765534e07284b2a9a31db4a0454cf8d4648eaa66c4e10dee1d2aa65c38729931e5ca5854c78b3a17d2986d30d1169531617e885b1059530e26b84aea98346e416b8193297f006c00680bca97b010474f54bb87a616d2a5cd279237d52de45c88c3261152d618d82bf078952ce3f994b18dea1fb2a57c7f3295b0e0ca55c6f523bd52a69d89277237d529e15d94a587020f12a51c5b90bc9528637984aaa93f1dcca42549d87121bfc3f6549b8aba068aa4cc1ed24620c3c1668024a92f0dcc0b988b5242a4e92a4ac76d28f9524e3b5947ca923218442f927b014b245c052548f82e60ddc3d992bca91b1e143d0468583da08f2041c0810106009233fc67f0d0a1862a45c1ef0475522631b869d0c31521e93b93a0a90b1ebc95f54838dfe0a8aa40c8af11020f72753c00b1d4d51fe3dc83489d4f173c05a8ea6a8fb1ea43c287c30f3a1c143e9547b84920d2aa3cc5cf0b6951de15983c4a8eb0e1c95a87e8a85b05cca164ec388a2173c245848903123b0aa39c63907ed51c6205855ea8df240c3e1546d8f5e22aa452c8a511f547ee20480e323f551ae3b69186a8d320fc47e546791f6519696785e6a8c71d643bb546191861e82a2fc7b90fdd5176a158192a8b715642215459880212aaa2bc6690f494eb62e585290a4e1d841ea93aca8ab230c44293aca83f1ad4a0f8468a8a71124455544789e2511aa28c5b1091d513e023863d07f151361ff9350a8970fe431c848ea893068c06c80df0049511e05c848ea88b135c22793d8a3b7135c8ed5443871e1fbaa20c6f711a94b0696085e4a87f190474f543d912222eaa1dc4b926a150e61b98173274950de958888d0f521b5c3e9853d094150d61b99306a8671a7436354318ab212caa17d3430a3950b61bb937aa857011c1fb54298dee12aaa13c6f50fdd509604f80bca8472214210542188da507e2c987c2a82f17040919416a83b05143cb839b06254fa62b987610a560f549f48420a83716bc248541980820232a0bc7730a3950563cb839b0fdd504e29e87a0a8234a8496d540f80ba0232a02c7a90f0a5012a06c7b90fd1502e48b8135114d4f062b793c0a8130544a03c5410f41501636b87d2a807010401d848ca803122402383f8a7ff114430c53fd8b261f4a9fdc5970fa94fe6123834aa7ef028405e530da42a4ac4052d30d014947662bb91d8a7eb115437484aaa7e71ea43c287d2a7e30e2c8c453ef8302068a9f6c03d01194fae3048774a7c302d49f05261a7be49849d053e98a7e05529f3c7b327cb1e143ea53778ec24dda9e0c12327814f8e1eb93d6a7c3114c24553df826a05529eec6370d894f6e22885b49d0b051c74253d98dee12ba9ebc5b90ed646fc33cc6790a314f5642d9306a78316e49e0451b8a3619dc45b85e4a7a718243bb413f827e00929e8c365279f1e149e6c7a90fa94f2e2b785eaa79318f41fb531da63a14623bfc44f09551de63bf86010ef14f1e2b4876b0b824c5628e92850cee150498a53c5889212729e1c0bf032d4f062f288b70cee4be29dfc13f022d4ef640688aea777105445153b983da0c5a918c1f324614eb69d6879ca6cf230c9b393ab07aa4ede3b0852aa76b200c97153b383da09029d8c76b274147ce02691f2a75f49dc2f553ad8a7a107a9d5c6670f494e6690a9389916a17aa9b3c8851186) (q (ReplayFast.packedGroup 6 0x9446f24ddf9c1e377c12b8dfa9c370e047644e158c621a3a6fbc009002602f26f5ce4b1bd6098c1388e149bd7377c1358dea87f7011c31c83fa9beb18c41214de79be238e41318e1a9baf1bc437586189b6711e49104db183da0c5245fc1cd03960d320e0c1c1117d36b61b08c4c9b5736ac39e8df71be208046d94dab9b5a375c6f382091b5536b66fa8dad040636c26fac201041e37d2b14c1cb049a183c0124de5849e3792725ce2f1c1e099c6f24e0b9c72382c12f8e4aa433011490c562784461d1ab12c6352c4701147634db7ac4636f46e282631b6d588eb118ddf04d23792b11c26504de383ab10c17326f5587e2ee85d90ff9587631a82312c0f00fc7634225844a581ab0dc8b1119958661b58bdeac2f181c36356158bba176439b87feac271ccc16256118cae07ea92fc72f24bd583e21b808eac1b194c0fd560b952657e61b48ad297eb57e45fa560986ee31aab03c6531be701840fd4dafac0e37cc6d782011bbd581eb0381ff040a36aab03cdad0416375ab02c49923a1580e206845b09f158062de948eabff0dc41b7836b17912f1e2ee85d90ffd2ee62ee85df176e17742ef8bc717720ddc6214bc78bba177c1b4836b178d57f61bc837517b557ee02b95f2abf30dcc66355f78e1a57d632286729877016caf9480f80c200923aac755101d2ede61a8bb706e230eaaf9c64b03cd57c604f80e6abdf016c32481e6a947158ca5152c18b764b02429c81910a557b60f395eb8ce657a6459884aabcf01740734e5f80660f7472f80b0abcb18ec36555e380f2220c40e4fa7abc63e9c1749004abc70b7c16e8f9094370ffc25e849c9433286c50c8024abc303941c64d618ada15ac6aa4d439a8634e425e8d609a6b131c26084c91a69350e25c84c31a85577e3778407095557762e5844f09ae1b04aedc3ed09115766218863300820fe2aebc56b097a1792aeac56b2b0d24662b585ea912315c433394548fa7130436b88910fa614c429e85e5287a126a448c91912362244967849b0a5e1792ae9d2b90bcd57467928ff304e6439a1fbc0410c6610c41fb5145a28e434c3899144ab9f1a8c31d86c6ab9b04ac2934eada0223ab4100905eab9723a445d55c98ab2152c220843b021213faacec4171a7139f673e820d040e08447334e7dab3a083c1018e7cab8b5714ae490ecab3b567473555c9a00609bc79955c7a00209bc79855c5ab8a409c1328f56ab8b098c1348efeab87570c80f8f4f04ca4392ae1d5c31e5a098c77b55c384de09a47fd55a7ab4e3fb478f826f2169569ead3825d04ae3bfaad3d5a7204d5706ae0901d04b23d32ae0c25d04ae3bd2adfd0ab1e2a09bc7f255a3ab7e568c787825b1ddd568e13095a2ab7f3d448108259215d56f6ade825d04de3fa2adecf1904ae3be2addc26122dd56e62b684c729f156de8be90c304ae40f2adac71d24bd3d66ada95b7216e09747ac55b784be09d478855b5a2ba429c1308f48ab67291c3338a0aab63057404550efa1de56c4814826b203156c6131826722b943be7fa90ef04e2437aad7d4f9135156b618f83c4ab5716ec9b655a989aa17d2ad3cf5704b242d2ad2d01d1e9a099487155a384e63f82ad0c31f064d567e127825504a6401488a95671e6956761048fc8a6db15b4334936d0bcd566e114921cab3318ec0ec5597823255c2070c5bb0bc9036e07080db00495656146823eab2707240e3823eab230124295558f80920134293558d8b9a4b42ac5c3e32a5953c609b87890ada0de4a78930da61a179aa74c17b03254dde46192ed26ed4ebe2b684c9275e4bfa935c5790a4a49ac3b0811929d107160e081c505fd562633e86f10e95561e2de85e4ab0b1bfc8ef55838aea05429bbc57527424ddc0a854e98f1253a2ac0c75b24a155fe3bb863d0a4d50463c48575287205cc41d92cd11860464a08557d8d0e110aabdc7a90f424c443e955798dea1fb43f5854b0f2a167c29392db0c7a4ad2abbc5012ae213faabac457004955ce25884af0ab616c40d155718af249aaab7c6a108b155b62bc8442aad7010c0238526aad318bc11f40cfa5ae1fb2066c0cd019e0092ab3c0452a1d55963d787c6aa234ad4989c7e926261faaa7bd1f3047d4c562b785e698db16bc2444bd58a9a156c22040d188120344256431f97aa544418f81b9173231b4a7b876f0b72048c98a54f7878253dca888c6d17aa1dbc18f831b0ef206a4ab29333230e1e241ac8b48aacb2d5c5b3953f168153de1e083b318da0c7c5ea951106364ccc3c0940d29ed1dee306877aaa5b021ca964c6d876631b2ab1c295034555863c494e498db1de418f81b917aa2e64a88831b078206d46368b16a9f7179c45c88c325da4c3a636c76d0b7a179c8c388b906b2230c3d087810f1253ec3f487b918d92f565ea81b51629540e3c79304a53b0d6494e4bd5863e2f540da8a7491e31dcc4784bd5aa2216e42b1831b02462f5465a81352a052f560d4812317a954460dc831f063654445d281a91b12048c5ea8d9caabf0d8c9dfc6bb2ab505f60be93beaabb05cc1ac87af10b9556e3d083110f9554460dc831f2a2255660da8a70aa2306e418d95112aba1dbcaac955b250955760d48c16aab704d40d48bd0aab306a4612551183720c6c18f95110ef2362c3b683c12aaf0d8c8c3551182661dbc9428cab024604cc3b78b9902a2) (ReplayFast.packedGroup 6 0x5394481890d121214dc3c38783242a20cc4618599032e05440aa879f08961134029811f023601bc32f800727661d4c3328c5caabf1db42ba85c30f12557ab79c6ff0fde16bc25784b30802140ab6ec6372a6750cca9986c296c75b645b196dcadc7240c1bb92b1279d2d8e2b685c30bce22dc45c8677252e230c97696e302324ca4b798b9b0eda4cb45b196f7291a2ebab7bc37f02f61734286845b0bba1e5c3dc920528be5bd62da86a52dcd5bce08c9324a40b17743dc920506955b8eb7181b50b8615b42f388b911861db42b687a10f0a2c9ab78c76d29195bbe35d96ed86c6460ab75c6bb0f895b8e0da85c30ada179c45b9297265a5b8c1c3845b159a5ba62e6850d0f2e17740bd87b928be064c1a585b50d52028cb73c6ff08b15b969af8aeeadc71db422d86c90d761de41b19180adc3170c2b685e70a0a4f5c3b588b7252e22d42eb85c302e61ebc455845f88be1f0ab6ed6d90b8615b42f388b911865b74b6fc78926115b760da8ab8adb7011cb3956d9836a2c92b6bd4630eee0b3c1a4548383da0acca4156d5a44214aab69c4c315dd5b463b096cf8af659c29d9c31b27655b36b3980450076090ab65c57502aa1e8c037865f048107e60e58249048e07e2237c41b08dd5b266ef87d4ad8f16ec98a56c5a64a5b0e9779314a823152c2a69410ad830d7c3b696ad06221e7ab5fc35126455af615683aca68f04cc9a355ff86da0da463b4dafabfe36bc5f456bb86be0ea493a88710b2e5ae694b96b4ad6f0d549a756b586be1db43e356b3aa0215049b056b18f4e1fba94dc57d09b64a6ab57d34b075d4c3e099878506e24c3cb55d21525625aaa966c37124ea165c95252ad826a0544966882d0b2e4ac4956518f86a64d3a7dfd1a51f7e145c8c7530f90de4c3c1d453618b7e4d82990c127025a0092987c57511e620b498749118f0a0dc41d6932110de165c48856ad8eda1ad43e256ab86e25aa69f2859726f55a9e8c185f322dd47561b481332c42475493456a5a2ae17cc8a356a3a42a4ac40cd859727c95a8635d8ceead3f15d43d1569d86221f0ab4dc67d0d064ad2b4cc6f507320a8a890cffd2a4e423a84cc7890f0a32227bbc76d0ede3472199cf851ede095c7bb4331866242dc890833322b90cc619890af065e4262198c3350662446ab4bc24d0bfe4892b4ac3d10a1e157aaa0c01b0a265502b49c6b90e354c762b3931ca20f5a4c883873122195a4e39d873522015a46141827f0fdd5a3eae6857b279259c286cc27904ee0c5a798cf310a2e3b827bcd0d31ef2126486c568d8bfe181c347568b8272045ab44d0e11fee09c487a5687827601b2b42c1cd03920c527d1d0e121d6145c7d15683880a01b26d7c3691b5d5a0602e803b011d22f61c988bd266e517a98dc567263559fe26384bb160d59f628285bf11511e7e3cf85310f4959ee37b9458a5131e142e1876d06be4a22b3cc5bf0ace199c1eb931da63a1e92a36c17328d94ee61cc8797027a0c749dc498b81ba47aa4c4c98913160092b3bc36906da2ab2b3ac9ab135a0092b39c247017959c60958e648ef717fc3bd566f8f0a0dc4944566d8dee478ab35c5c307ae4d0aa80c57502465402b34c0d70dfe12c29b6cabd279e2afa6d7c36706d62f626d5cdab1b5d47e63c4936ca28b47e48a2557b8f0a55ea942c7732509551e2e1954690bb05cc42e5535814e54d2930c57524c14f8e2b593e2accf15d4a2b52ff8ad64bfa9d5c56b2755241e3b98906abfb1a8c3634d4386de57f269acd351a8556c601e95b0accb1a8caf25527849e549aa8acb992a294f5e2b193d6acc715d49b254478b9e511a9efc57527bd1f2e31e87caa55f1ea495755b58c9a56d2ad4c5c72b51566e01f959aa7c3173c9f054178ad2505a46bc5dd11ad146e2b185b90a3558ae2bb962aacc31ecc1b593e4acbf1ea41b892bcaaeb12c425784092ae91bb63ca8791256a1bb43f552498a1a4922b2ec4bd07fe126ab2dd2150bae1ebc94981730a7222aa482c785120a49baadcc3cf0c26180c2e695b8acb30d54aa35657a2623ce4233912a9fb30f3c1e8860b0c0615e47ec5655a2aa44c41759012aca7593451386b914a559463b7876d147146763078603233a1b14b27c3cf07a6173c05c84f109154a463b99290913b16e42b18773113a1472b26c6bb0d6e287a8cec5cf2339592e0bd838328fd59263b591b6ac8f245494b87c2ab9b1734ae6537f879e0f4c9bf56458aee171496844e387a60f4427180d7095958de1e783d10c16180c2be84f51fb310ec21e80870d153b3e3b591b29cf33b3c73c8209041e3f62ae0c3cf0c26180c2bd95b98eee4b42ad9c7bf0b694cbe2de932f2ba946761e783d3017212428cdd19b21ee1c248ce507789d6122a81dc2291d8d3b3e7679077040240ea741c5bb2b7139f6ad98a42810b13dc04248c99cfa58dc4648fd504163a0aadfd5c12b7d590e1bb96418faa58fe2a08198ac7b073cad182712b790cf619e85b4ab9b15ecae64085879e0f440428581087958ee7918f4104aa3c32b1cc3d307a25282b1bce7d1d423fec1009052ac6b08acb1256338b9a149ab18c145062d58be051824cac5b1374931562b8b8a149aa08c1ed07160c5a3e5c52307f11f163e285890f95392e35b871a9bcb0dcca084ddf8b12165c979491d923a1f5a6edcddf1bca380c1318dda9bcb)))) (q (q (ReplayFast.packedGroup 6 0x16345afc1b5163d25a63c293468b1b16340da8968967333243368c3694832c8447c8aca92d353242e18575164223de3b6890490131734331d57f1cc91646740926d07d25bfa2c6c1b5156d113633685bf07ae4c720f9c1f300490b0e05382a2838b038c01240078b7615b40038789038a0b0c2268b330986179445c88c30f421db45a0444d8ada16eca3387a126361d8422642c3836a521c54841c5800e16640e2856d0b7611ac2f382c3116a216ca1a8b6688d715b42dd876d0bce22e446187890ada1e820e2c6630ada5b1c45c92ed264a4f7c01588c32742598c3c48137116a216c0e288b7111248542dd930d0ba2521c47b84c300e2105420d88a30b221634283850b032e11ac04c82e710120bfc42181c091ef357ca1c87f3295a333a331d6c71172230c9d0876105ea3a04ad0856d2d8e22e4976932511864e842dd930d290e59ec3f982ed226d18262618a68889b3a0459c42c38ada16eca57930d1769001e00385990c1215b42dd845b089a2a441618bd71806130c08d85e5116a22e444688c30cc6307461885cd0f0a1e843d187610cbe19b42958bc524420c6c3424663870e1fcc3cb87ed0d9e1bcca268c14889b001c2cc8609089a198c0da856d0b761db4a648a832a72130c3c294f88ea70ba481b4663a7a206d42b685bb1506130c2f288b911861db43d08785152511362b685bb08b62f343b684c3023617945e788b7117214342e6929711864cb43d08bc90f0a05ecb7b8bd8800f16643048007023e113433181b50b762e14b80856d0b76130c2f288b71112173422d817b032602bc3a987611cca14ac2a483d5008e47b45ca86f7131602f23a9d3d10ada179445c88c3291a2ed2331c1b50b321824003811f0ada16ec53484c30bca22dc94b932d14ca15b42dd859914d2130c2f288b7252e1db433186b386c649ba331d3d114f111360da844d170a046c5cf444d8ada16ec2f388b7252e4cb422693d10cc6046c5374663970e361c5be444d96be4f8c5ae411f836a298a08dc56d0b762902003c1b50b3223dcb6388b5242a1824b7485cd000e532408d8b2d285a2b4208dc5cd2d8e22e497681330ada055446188b7111222d42dd85d102f6064c0578af309862cb43c287a3082a106c451858d08d5001e2b696c711724bb4992811b023e04cc0aa88c3116e4a5c2dd876d290a1e843cf87810f0a1e1c3c194b315a65b1c45b88890b7605ec0c980af15ea130c038846f0cc6106c4b4896d0d661d4c235844d000d52ce1c394b2add35accb748b1691ef23dc0da85cd0a1a5b1c45c88c3116e4a5c2b685bb08b62af43b694850f422ab40bd96f72a1123de0da96f88c1323dc3048c5d836a297a304c8f72e0606d4b828e8124da0f3c1f486090ec215b42dd8c5d152518263048776aa7354e45f45705836a2a44a64876d0ada16ec2f396b31172307c461948cae0706d453e48f7836a23dab71ce8527155b863b696e3290959eeb598d94a8eb1db43cf536d86ee5b8247bc5bb26da59ec740926d079e0fa4b7f94752e062d9c3bb88f70c122ed2b81c7610eee18242b685e7116e22e494b88c3291a52145b454758ec215b4b6388b9118651d43d087850eee18245965475ad8e22dc94b87610b761ddc3049475290a2b4aa3ad6fb2d8d18263c986150c121fcca3a56ff82f60dfcb6b567ba6da5bfcb3d8a76ae032d9c47b9700acdb1374b365701a9922ed2b3dd7010ada16ec2f388b7252e4cb45af8d87299259eab80d3d10eda15b42dd85e71172230ca468a78adff4db4b74813326c22c5ab74c76d2d8e5324b7d96e8adfb100c32e56e9ad8e22dc33b96e8adf722e446196faadd3505c58c53d18fe64b8a9b6c5bb08b65be4740926d07d24db42e6850d0ada179c45b9297116a4ac45ab932d0eee518c5a4875b02f65bdc1a493d116b14db628685cd1d0249b41f496fd079e16ec2b685e7116a4ac490a936d155a50b4b108365138a5ba465b46ed8dda52c29b6c5cd0a1a1ddca31875b26d95bf63b085bb0ada179c45b9297116a4ac43bb94630eb65214556936d88b605ecb7b834906ca4db2b7cca632df22af2b7dc56d29195be62dd856d0bce1db445c88c3116e19dc2b6948d0ef25684a0b915b0fe63292b3ec7af2cf9124e0f6854b09255ba63f986ed2dd15bde2ee87f307061ee48ef92050b6a1b9c3798458add31fcc1c494b0adc31e149f293cf2d921ecc5b353e786ee4f9ab3ec35b2a5d59ee5b496e11769557e5b388f7176953261c387f32991361e3b58d86aaab0e0ca0654b989ba59ea2ccc5990352069c56f4a418ede19e251fc56d0bce22e446192ed2811166651f85991481361e3c2856d297129060d78ade947f16645ba8a3f1a5511be2dd84c308dd28fe2cc8d212d8e22e446188b7252e15b42dd8803290e320c3b6932d0f4233043c292e31a5916660d8859888bf4a5c33b85c30ace1dac28c845f2cf919e626183d70cf217922ccd6d90b86166459e8c210aea28fc5e9876d148230b462ec7852aa929065208b3c96c718fc3bb4a41870e1db42ba85c308b6179cb5988b71172306494b88c325da4cb4a048be302325ba251fcc21167a521cb6c4599adb2170c5b18ba30aea1db42cc8d9b120b0d8c4824665868a0c0c14e4599adb22e8caaf8ca702664d846c385992dee33922ccc76d026615d451f8a410bae170c0b987af265a) (ReplayFast.packedGroup 6 0xd7c5a24493ae661db4249879f11ea23ec94b8833290a2d846648575026601cc0aa4493967219b41b48cfa83e707cc2498e6483e70b042e6845b03e6152c3c9957e83e75c9c2e681f31bea064a0f9c5cd02ee05e440381f31f4e0c4c2a6958e9beb173407d80b32e560504189875b108a37d43bb57338eda5ccc5b98cbf2c42535ca4253d38bfa4f4ab99d731269a2d82b98c1332d752d1661e8b45269e30dab97ce852e195b8eb718458ae0732fcb8188f71a4d5cb689a901585d24052b95d727100e07cc0228fa79f4e403488882e31f5d5ca65d38ce9231e34920f9d3c903e6149ab93c6030c261dda6c8c76d0ede3642b92c65903f5585e2fe9616ab67184c30783d32b655c8e301860b0d115c863278688a85f159ca174fc384523f0a22fc5d702e61ebc22f523d85be48f2003c1b1000d5c7e95887d8a87f0134a1f571d8f0a1ecc1bb936eae371e84479921525624fec9bd4437886e1a42b8cc0492a1d5c5e0238192ae2b044c16c545d8b9a14ac74093d128b95c4e80b90a504ae44da003c1b9000d5c46a3185b4ae1f15dc97593c92c55453e8aa90db0e26453ab86c40524915c2e1319042ae131a8c126570785ba4052b82d70506ee0dcc656570599d60de46375703974e33a46d085750f0a1ecc1bb94fcaddb559c0c95469a7422d7ea349438800f001c5af51f5a4da140a8d6d0d105be4332003c76d000d352638b91ac800f35240c691f5000e1ad43bc96ed236e3d9c8c083c304d2442ab76c0070e06116c364554b82f61ee41a551f58372001c35a870308b647d4aa587032dd947d61e080070d6a1c0c22d91f52a96116c00387030d6a47d4b76d6e92dd948b68ab96e922b547d66a480070e061fe40da818d030e0f0c2ee85cd0a1a1ad4381845b23ea4554916857925a20fa491b522d8e06116c281922ca3eb1ad4381845b23ea5ba4b2b8f412d0b09a486b522da45a452218ac63127a61a2a0f9c54d0a960c54b4281f2ae031d643df40078742065400356ff880a020422056f982664cc20f7c1ef047d5bde2ff860d0eed5ba68dc9250adc31d643df85ff28c555e602e808aa68b1ea4abc4d49837235227e1c63f2c4535266a483a1032a116c08f86b51f865b841e09344adc33f0c1d08195023e352422d86c90d6a1db48aa56d58f2e07b4187831702820b62aafc1f5062d556637f84fea68b1db4aa54fc39f861de2916c4c515d93f0e0dc8fc2a24b1ebc3d48cf09f870e840ca811f0d6a4d1422d8d49036a557caac9183077a443435a8fc308b60b7c892922d0eda46da916d22d0c7a18c493691af0a061c5c8d3569d8f2e1fb2b23d43916a151be3d78c5d28dd55e6b2393ceaabf4d141d08195023e1ad46a4845b2ab2455aaaec5470b6955662e6850d23724f4436187770d421a7c7328e810a56151c91085b5241e4bc29a2c3c11a921fe41d08195023e0eec9a254b38bba486c05185b50f6e09329a2c45b268a1ad48988fb10eda0b7c1749155222a404ca36c75b16c54d162e693d10d861edc9a253d18c6e18e42955345a3721ddca198e650a961fba8dcc6010c1a1b0a6a4c3a1032a1c0c003c1b9000d31762eb946c83f3159c2b88d48800f001c08f8bc503f211ae0da8a9083f3317408c85bb0eda28fa08fc0070b32047c0fc846b268a046463082f5237253c45da5345800e047c0fc811918c211ac97bd53f16cd4ab625c80e098c304dcb6392ef2b0507e608f80070b3207e45d38599000e047c0fc81190aea4ab4a578c611b4146e63f9838323714ab608f8599000e07e408c81372b0620b490a943919d107e60fc92ad295e4bdc5d452adaaba2d82630c379255907e608c81370f124d1208fc00703f24f44630811ea7a3166400381f918c252cc9e881b514ed5556341867d25f554f6b4e87a0a7a34f442cc5539814602f29e8c76d27a254063d494ff86c649fa9e8d3d1299706d453c54b398c252cca6485bb2abd52ce2b685bb2922519448654918eda2902630c56d02325b1c45c92ed264907e60fc955891ef170cb7041f9800e166447b94af0b32001c47b94911b4232ac3c281330aea04640a8933110261d8447e87a30cbe07e4a808d8a83f3292452582bb06fe05ec2e6812d024e52cc6a8938118c20c6c0fc54b38af24b441f492fb0f32100c0fb86f10cb907e6a0881ed25a20c3c11e82cf0c8207e46eb829ca92304cc08c85750eda054441791eda52e290635d83630f8923de47b8a410fe6532c6554a4191ee33a447b8a4097af18fc7634a4182664ea46d048f78266046447b87f3071252c43c0934491ef06d4520458d921a20cc99240078b32001c2c68bd7184a2cec8f688f7295e309a47bc5c30aea23da8f6cc2517c215d43c4953c97af1634003859923da2f5aa1ac4e5095d50b62e68e812da94c7631b8774a3db47b4a578ba9174e4bde3b685c325ee1ea448a92970d761f0a8f6d4af23da15d409b87891b420de49569491014a0bf446182e7274147b60bd82f508b647b43f995550aa25bdc2e695a10ef21db48ad51ed8aea1e248f6837929fd47b60da8b20814b20ec0524c31a16a42541318fec982b0e248b04bd9881212ca5ebcbd717b254fc6744bd98f125574a80876d19be4e8447992b125ee33ac3f9838913aa275cabc4bd796c255745d34bcf8b9a16d25e2c1b515152df6acd90268b1b001caac80070b32)) (q (ReplayFast.packedGroup 6 0x1db41b1955aad5f172464196af1a555b8e2e4817b0f72176428685b507a6537c45f857d0f2e0e3c0a387ef240a0d2c3548458ad5f1db409993771212290268ccd192a7b5acc0db8ada9a332d4442e813308b6346484c953d0232560c99892ed0eda34cc0528c86aa7b537c0db817b0b92064cb158e8107d2518c3bb875b2ce60d3268cc575036e04cc22d8d190232560c40988fd15ca5bc45714d198afa56e4a6f850d02f617242ec81932c563a041f496f728c61ddc45f80a10b6a1d5cb714b519a3221740bd81b716a23ddcb574b518266116cb98811915c62b543b6866716a21e7a68cd53d10ba5ccc42e953d0ef23ddc68c87f125c60c948ad5733836e05ec22d973102322b8c56f876d0fe24b8c55787892df12d465a888faae6317240c9970f8aee55acb87572b8eda2b8ab94c7611d023ddaa9ec1b70aea2b8c57285c30d761ea43c2876d2a795c6e3c292cca97b136c200857d297a4a6ab81c6390c5e10eab57cadb2cf22b528f2c821102d217642e91e5231e06dc56856ad8f2e0e643f756a98f2e0e64a5851ff8aea1e141b8971aa3cb21748f291fea98b0d7ca6251ffad6e47faa13c7f1296147feb5981b71591479642e850d0aee56e4a1394df23fe4792b3bd6b911e95316b5796aca3ff172447b81b72d6e170c2ba893b159a1db41af97310d6a5b04b5696772ab6240c48781470a7a223443b8ac7075e112425d870d093547960db94c510b9262ea6f85772b72100437b898b23ca3a1407191ff26421e4cb158e8107d21ddaa13c85d2d6e06dca1396a915865ac633396c0ad535adc566542790ba06dca62835f0d76509aa62d6b7298959f637b8746a98b4c3c56945ef8fe21bcc27085ef0be933e60f682b72d31217642e94c4828f1e5c2e485d92716100426d81471d0a17d48f884570b6a1f7425548f78fe221e242ec1b710ba5acc56d485d91ee59f442e86b515bd2176560876d0b9259f42bb95b90a1a170c09985750bb205ccab08359265a5394481890d0f0214dc90a8c5d10664dec0cb8447089205441b280bf023258ac975863d28c61ddc3f785b50c2a33e4a6f91e123e2217463e4cf98aea1bfc67c567d8fe247642708ac10b8615d499694e5120614dc62e844915b13466b598d1891ef06dc47b8ac0aa171a1c3a348f791ee2b9267cc5c32ab61f1429b890911861e9467c844928de33043338cb899f334443338cf8a523048c94854c5836e2b8aa13c7f123b244dc8c18721064a4f463cb83990fd94efe1279026a5d318bc344523d8b8659f2916c1c100ae21028f6c59f1be9449e15483ae9b1b1dac3e34d178b860d8435d83a924ea337e438859725d132ae2d8819296a320ccac14b398fd24cdc3f7485d828e5c320a9c85d02a62d4409b800716e60db44828ba682a7217459c815298c70db4099858d07521e240998c6305da0b84a62958298c71e2409993a1247a5be259cc1330aea001c59c930f18c622f43c08cab06da16341ae83a8995732ac2e1876d195b0d7c9df4c639b4232b41b68904967315d40038c811a4a1e243b687a123da23d242ec153000e21745b98ba70b861db41af966f24ce2ea242ec85d261e001c0a98b3910064b8c6d08d9b187b1db435a835f0f8a243c43b8b45855a0eba59cc85d261e001c0998153032a499c1c596b30ffa36846c685cd167236841af876d2d6636342ba845b14822434484890f1066230c43b81510f3e0ebc08c865f054e0aa43a28c6327a207b436586a305392ce61af876d149a293c0bd86f1226e461c97d81bd065618fc3188637057a07b43a68109047d24162e196ba90bb21740a948ab87160a8a44fd21525625aa242ec00724ce34943b685c30aea2414693458d8f1215d4437887310b6230c97682fd27420b9c0a8449389be478a189c449111a22ac29a935083e707cc65f837119d507ce1b483771a4d054e00397290b865c0c0a981f3245a1ebc42e8c812e622d420f9d1270aea07cc65f836d18dd07ce1b495611901054e0038b39000e0c4c3cb97292e061db42e1836502a652143e396ad0f4e509c6724153800e449c09985752e525c0c2498b450eda24344848833113e216446194170f3e337c0f9811902a6083c1794493800e5ca42e184931a2e046400383130f2e5ca4b81876d0b8630f489381ed0aea04cca8588030fd21e9c2c687c6aa170adc37a96b12a1550d637994349a2f001cb9485c32e6607cc00391272d66337e68b836919bd5c0e1af8359197d542e2ba876d0f8e2434484883310b2230c0a982f30f3e01bc0e7950aaa1b181430a8776a45b32fcb988b6083e7001c18987972e521db42e1819508b607cc195922d100606f4b9983650fd20ad40f687a7224e04ccabf950d290a5ad465f550d8aea2434484883311860554a86879eaaff50b431f9462a24f2dcc1b48b609f8b411c7e282e3224d48b600381f30656173418987972e52170c0ca81bd2e660b041b286f503da5a643f780eb1beb16cc0c94c3d800e2ce6b9485c32e650c4eb94876d2e060d7c189449386ca5cca189d7290eda170cb81966f17525adc67541f3800e5ca43b6845b03e6200c91686b51a422e8cb5b8ce483e7001c2e697290b8606540de973306ca07cc2bc926d29be3a041f495b90eee18543ab875b0626051c74291f10166064a0f9c0072e52170cb998365032a06f40f98493187a) (q (ReplayFast.packedGroup 6 0x537cb97932085fb1e2409b82fc90c3114412486ae85fb0bf443092cf24f65ceab9fcc9919461494649573da70a23cc47d9215259e5cee8e197398b16179ab9bc7792e6316bc2cf946307da5cc2b99c7810f2e31bc2b692792e2d5cc631b8488ae3b164c2c396b4ae2f16f42f356e38b7a53e62b694f8ad831bd4b5656bb90e6230c3cf56b3846a1a42b58c6f92d5f0abcb52c8eb11f94f1e09193c6ace304cc942566f86be1db41d488731186501cb5d858b24e9501e29994069c970ab4725566ba4ea21cc9a2c533268958b62f09266ac130e843b6835f265a5ad41d487a119c61e9caadc3650f022ce2aa0c365167154be15783aea98b1e141b887a9254951be1b491cca78b12e49e254618e3e517a938c56d29c532b62b886672e3930f68eb927092a30de4b04415387ae2542003c0070366054a4a8c5670b7e1462482c78128bd14d629a85b491af1dbc189485dab9a5a3c2e6812b2e2d1e961c581ed056e0a8a052c8c30149113696b88bc81131e5c1c7945e800f001c61e8add163e170c3d28b110ace1dac0448ab70f1232b2044c007187a022455187a5089a21743cb8b1f16222b7446b88bd1595235e3b585670a0a170c22f92c311ea240ca2b8c5d1636111c22488d7160d022661e8b1f0f4a2c443b585670a0a170c0a9844d0b02001c56e885d0bae02249dc8ab70f1204dc3d0934311e60f5445183fd0882197c34396c116351e960038c3d15ba054c2268b1f10ba116c3d28905156d1e962c096712b9a18f43bb875b12aa2544b7b92d728c61d84a6f85cd0a1a177409e970d271647c4aa083130b6a009456580ab071e0d3a1f9c63907e5113661e8aed000e2b740a98b1f28de2a8c33687a516221dac22647a595da15c422d85cd0af604acb38968f0ec255aca3087a4a8df30f458f8aed0ae221740a9946f16224ee4b358ab6a8df30f45768571000e2b740a9845b0b9a15ec09596712d1e1d84ab5920926d22adc3c487a128c323d494b892329d22b2a9b4c13d063a05aa8b4c7892ab544e63c088bc9b170f5c8b4490586da04dc4824c3d835e054a5a8c3710f0a4b341d4853328c221ca5a4c5c306c254ba491c5c3258521760a98923035e2c7c42e8b20924b1db43b78d8a9247001c0a981af15b90c4e0b9836906a20c4c299927486270da40b98351239a49d49a2887282a7001c1898152915f202c411488b90ee4732189c305062606dc53b48598afa136c2fa480d8f2e0e64a1346f98cd21e7a36ac789169114d63dc92050a5b0d2c285c6ad08b114265b4835f2cdd11b622285b4862730f40db86f9060a11b453785670ed614245368b5114e6170c35a913914f2249c491831314ca1ee425d835f0f8a556c481853d0f1222349a8936914c514261828c3d036e11b4537876b0afa170c37c85c909b617d428485ef14e61ad426d84010afa116ca6296c10ef2197c38b91a5297a18e421d45098ed6159c3fd8a790f0a4d3448a89170cee230c28c879d07aa197cb16446d987a06dc37c83052d4a29b43b685c90a1a06dc493892308922d44539831314ca05ec2ec86b510ba29e43dc85b5097624a4492857d0b860d7cb6087c50cbe19a4486890914c2222c42c846907aa0e4cb1596ff02324c8417880ab058e0d3a189c4bb0d6a11242e185d702e61ebc961946f12062434484852d0a6a14dc284850b111a0c4c44588c30f3a127436a86d308d211b433080c1018622bc019880c96a306dc2e488f716a15a9661e94df0a1a0c140db8929124a15f437c84db23b25a943fd814714c60db409b8d16ad4b17240db85ef16a159ae3c4966aa69b0dc49e753459186501a89cc371268930f661e86f9060a06dc89c528986be1f1289cd6b114d130f661e83051c2f06dc5394c3d8b861be41828c3d036e385ca9e8a649c2f0da49a64c3d8df20c140db8b5194f221761b892888df30c141f4c1b714cd0c1642e8b5107d20c1437c85c911ee06dc22d8e17064a0e4c35c86c922720db461e8abc9c2f1be40db845b2dc630f4b598b168df3172447b81b708b65abcb5996e31625102e3339662860b2d4470b8305064a1c0c22d86c90d725a9426281b718c62ac2182ce1710ba0fa43dc838f0f2e1fbc971870302f617242ec845b0d9206dc37c86ff0df613f490586b92d4a39042f885b508b2004c055840b069e0c142af4e1790ba0fa45a88e172a7a06dcb57cc63157154f63f894ab872652aa975c57725d5385e42e83e90f7205ec2e485d908b61e5c1c792e30fde1fc41a586a90dfe091c13e86c908b216d428687791b2238c470b826b1c8d50862be840109b610f21f4cb5107d24c3cb9843e996a221741f4953ca49b0f44926498ba52e1f121f4d30f07d125ae550876b15510fa60db8b27036e25ac4b78b2d02f604cc22d876d28425abc482836513160fa408c973287d314340bd85c90bb23a04b1596f727a60fa430c94630eb616d41a7824708b15cd6156835d075d5cc661e81b716595bae6318cb6aa7b2174a9e8b50acf70d84b75553dae6254f4987876d2cf554f68ff953cae6305ec22d81b72e620464b99876d261e2cb2b99c1332b0620bc94b885723fe2cb42e1835f0f8e241417892e78f4e0d9497356af98c62afaa9ec1b728435acc58c4d1991124a5ca104b51aa7a21745a8857d1a32172447b845b2dc65abc0db857515c62abc2e186b50f12) (ReplayFast.packedGroup 6 0xbfcb3193df1542078432f806f056609021c4c56d06f65c5c45b8677117205041c181b1036a0e842f0819525c60f041e18389117615b41c19717117222dc33b838925da230c0bd87b9069617843b694090f3e046432f8c612dae5ba43bc863d23ea4512630d14f226a599480a43898f721e5c97688c30eda31844ac941728122c4c08c95710a520e22630c5cf0f72510c3cb817b069622fc2ee94090f3e046432f819318c20a3c05d80b52e4e3a1418b4c619c4a16d423b914e8e37143490293208a53173c0bd88bf032602ec05a949886f705041c194e1058e06c40da8a77164a04cc1bd8abd0f124ebc5798529160216ecbcf8c611d0647e445a88b902321d84554885b11864bb4740831f05fe078415996ca8a5306d40d88a770f124ebc579926b070f5eac58b437b836206d453b817b0f720e0c1a585dd28861b3c35497ab162e14342e692050b6a5b9c22397ab162e17342b68529089e22d445c8b0d111a230c83184c109361d84a094141836206d42b6814114ca5f4c53b4141836a0dec5928141070e2b442b68abd160250e426392c0870f0dec0da8b25028204cc2b685e10f2e0e1c5688b0102e6131c07088b51172485444688c3032e02fcb798b0d0e36599c55482b303da0a8c367941328751c6e9768b01026615b43b09361264a2c5c08c85cd1d0234620a0c1b50e3605042b68529292e2af20a0c5cf036a15b429488b902821d84831d2ed0ada5eac9928b170232149468cd75115e514a68df85eb2f2e2c5c25a84c115e62c3422797c082830e1c45c88c325da599c554831b03da5ce4187854d028215b4a0497ab100e04642948b168e3706d4568437b836206d41d085e1032a0dec38d88bb823e2bf238dc37b0ada5c5c45b92970b7a06c40da932d0ada5c5c45c88c3158a1c6c55693b12742598c6308ac90ec2199c08c8e8115851c6e562876d070e1e5c35a84c70ada5c5c45d88e9116e4a5c2de83a10bc234643e187c50f4e1fbc36782690e350e26b728aa486f716f42b69717116e4a5c996856d2e2e22e497688c3116e06d4566931f017e0dec56391e71586199c9af9663152e520c556437b81861db4b33837b27422ab21bdca97071216f43e683a105ea0c6c0f69739061e0504b6a92f306f621a440581e3100e0c6c0f69062adab4a5c2cb86b70f854c7e2b69717117204cc0da931f158e4bb446186ff2f9a2b0c333935f2cc62a5cb6a8aaca63f15b4b8b88b5242a065c2cb85951172230c45b9297111a16f426089131436127c29e8ac3263e1d843b5852515915f4ebe79716a9070e1ca4156d586360e24b5687b52da95f462f597cf916e4a5cbe4531fa63e1e72be6c44f09a65162be5d53505395f262de932ca8ef0e14a3b57c78bb6577c97e57c58dfe5a72236d5dd08d95f0e26b844f2bbe176c20093f525fa1b041f291daa5fb186422292fcaf83173c1f19571031a122abdfd53f15a15ef6acb9324a9431394a5057bb820604043a657b9880e235228ec5cf0a3214741ea81192f6f32ac24557b588025102bd9c67b087d5ec61668116a84712f4a1195d6912704f42bd83ed0abe1e4c44957af8ec24e129fcd24127f200929b2c66926c94aa61c592a8af5b32f41b98c7eaf5716e4091876f147d5ea60f6823aaf4f593c4fb57a58b323422bd1c17b117d5e8690e81db025a14aa455c1ed1155510e3cb94428f97012c3e5579fad8e001abced73d16d153d6a7a8872af370ab41d5579991fe0eaabcbc4c90bd55d86479976111f55b0ea8e93250b165b0aa33c86d10954f2629393c925b531460038c50a8cb519443a536f8f0a4dbc3d1858928cd4dbe3c2936eaf2b012490e5793918a2372bc7c56d2f1d5e46b9a92b7237d5e3e43788752ec34ac49679760af1b07340e48318abff0dc4aff5789af1222d29c9c78527265982bc5c2052bf55d1e15786692e8d5e2690a9292af0f4c84740573d918221dca3742fd8ada0db4a71973d05c20bf2bc2c4012cd15e0e0e681cb06895e0615383aea883035ca2052bf8f5e170494b92beaeff18e431b92d0aefb5b7c5a5577b8c721b12bbcc5750f122292bbbd4d70f9130fe333866d187d5dd630386c4aee74cb46354d198b7a15b40ca811f0d6a131c2f28d19116d5dc630886c4aedf1ac4b1d826104da420a41ec36310795db61ad87c8a5231704948576b89d60f8c24546d58eda4cb436a87a0aed30464b6252f38b7a4bcab62c5bd2d895d9e65d93a91a1d4bd697a8338aecb48f465c54db8ace536ab3cc76b2cf1507e2e1941eaec724243e25761aa364f92bafcb1f29e22af2baec4991729512ea25848a98cb0ab41548c64aeb707b4b4c57598b825d5e3b592c2ae6713c4246566bacd60ea2aa0c56d2e2e22dc94b85bd0f8e1e9c460887707420ea4b99954096731e5c1cc8b38aeab0fb429557538f725b02ba8c4c926cd55ae08c94f49317262c45b535b85520ab45525209a6b60eba050c0a108b120f635b87c4809f0fac904956b2b1e013a379c83d033117be2f786f309c216742cf84ab0ab21f9aa26c4b728995ce60f6879707320c5ab55c56d06e21e1409996ab1bbe22d4b9c91d2ae9f15b4b8b574d8cda1e7aba5c3e32b9953161af966f298a57faba4c54f0b6911361f6844cae8f4de43cf574587c655c49f0972eae871704961574187265382b9dc3ed2c89508ea1188b8ae5f))))) (q (q (q (ReplayFast.packedGroup 6 0x34024c5c537023e15b4a4181af131604640c38c7f16a631c464588b7117219dc97694ad169e16e497c4c718a6e520c0d7898b030e047c08c8c7f16a6049c28a83250b9e116c2b685e1100644dc63896ab1d064d9cb618c7d2e7e32dc1b2925729c131c61af8b5696a704642e7856d16a63284638930f295a5b0c286812719664bb41b285dd0f7222e4a7085b50bd6495c2278525193a12f46474c7f96964d9c643498b823e520c0d78537131531c65a9918f18e1262e2e78c7f064a02e42f0898b1906200c3bc935922b5320e2b695711936230443b973493170c942b685e106ba200c65892bf1e8e5c5c3b6826d131531fe6418b4b2f5631fcab88e8318f1326eb8b97971925322e2b691bf0bd65e5c5a784b50982322cb558c9b2f0a3292a56c1332b0552663d792958b7a5c5c8f787c8994315b494a8ca0a92f0da4b3754838a6e15b455c8abd2e2e1db48f7883ca6b31db43b78ca29c8b173c28695cd2d9e0fb423d847528c639142da52bf8ada32c41ae93592e2d2d662dc85188b231ebc35b976c8a6f047c29b8591035e2d645ab82fd16f12d662b685e12e2e22d445c92b111864afc17e934d16b21b543dc966f2ab64c2295fc56d2e2e22e4461977c8b23047c2c88ae318ef0bf455e4591a57e0bf495f856d2e2e22dc94b85bd0bc216441af94c50eda4cb4aa045918ada5c5c45a92b1257e4d342f0811f0b221e0463b5477adbe5dca95fc56d2e2e22e446181950bc2047c0de92bf286b4fa4bd796cea7d33ddc9c252bf823e2aba63bc8bd157d318e2e7850d249e5732416c36124fd14de08f85e1032a052c0de882d18c61e2429b8c7d186514de63187890f0a20b42f09367023214dcb5b8c7711fb0d7c3b695408a6f15b4b8b88b70f1214dc47e4c63905a16446198c6318fb463c63a4c33990e54fc66248fd98fe31ac3b592be8a6f55c42b6971711724bb444288c3116e4a5c45a92150b7a1e2429b84f1017204cc2e7909918f231ac9af81730f5e31746198197088e0b0405f9447021e50d4358806f18fa1f0c25e93e8905b593c05c85e1105a1e0447e88bd2a55351ea3e96c291fb02e40bd85cf28fa4d9a416c17b0b9e20b42c8947d28ed20b62b685912906179c2f5858b0b0a104a24bc9fd1a0211b425e8d14882704cc80a817b0b9e175c0c98119264a5474416881306ca485445188fd2f06065c3d1846d092e104c6a3548382f6173c2b688b925da4c94a3ec119032516462b68590a8ef15b499292ed117246fc68e8c63194548c60fb829c823f06d40d89231023e29dc15fc7a90eda53fa0a0c5790875047e91881b1028206d415f85e107420654381811f02662c041c3c7850ada16f43b694fb26f90afe91881b5057e0e1aa1dc4d708da0f443bf53818d0e10ea38dd7ab19450e1e3c2856d0bc21644baf42bfa4621e142b68591036a0504918871b02f6173c09987850ada258c4b3838708da2c3480a8af3270212f455485eb057e0c6c0f688b911864bb4b65533f889e530a38dc1330f0a1f342b685910e3511b628685db089e135caef846ca63f15b4b8b88b911861dac9c25231a63e06c491894caa5ef176c99f5231828206c43f99231295a1b562b692f70b7a5c5c45b88b9252e230c36a52f7a5ee2d5aa09d13722ae097c852536d84da1f129b3c56d2d894d862ed844f09ae577c8ed86c10d7e4bf298fc1b50bc206c41d0819502821c0c08f931f160615b4596971711724bb446185bd0266521cbd5876d147e2afc0aa8b190f3e046403795710cbe4ecc57a935f15554c7e9188141036a1fcca56856d25825c5c45b92972f92521c55652c1af7e2af2918d4c902811646a5b9716828316440a081b50ada48c4b8b88b911865bc459352318b225b628fcc1b5164d418e22784d32f8116462c88141036206d42b68a7914ee16f4b8b876d116a22dc45c92b1252e230ca3e4591828206d4831856d2e2e22e446188b7252e22d495885bd0b22521c3b6947d157d16462b697171172230c45b92970cee22d495885bd0eda505ca428a3f28fa4eac56981191632164457a5063828206d48318e24a29f55c46af4e258bc238928a2c63d2dad418e0da8141070e173483187851d0645148a751f5a2ea0f04896514f8bc21fe4a3b8aa92b562c028a2c133036a40545795063836a2cb280ad5710a4a0464aa74e838ada199cbcb84c9117255ac9b34387836a0e1a712d75f165907163b0852b090a11ec8ba87c1234d037606e81c49a332ed49b68b6698c344dc8ab8ab384e2405a45dc5cf0b620624248471b95a24ea459646f9abc60f72294c1f705450e2633983dd06f721f446741e1ab2e50220a0c1b1036a0dec0f0814114c60bfe2b697171172230cb6f4141836a06c40f08a730ada0decb8b88b9118622dc94b86770b7a05041c192e307821db437c8a6105fe290453542ff8f2e48c43dc892902f622fc2e7852902324ca438d8a6e83c30dec0a081b1036a0e842f0819507120bfc45d81b502820dec1c482ff0ada5c5c45c92ed118622dc94b8677111222d442d85bd070653841638c6127422acc263941f07aa505ca0481e1275604649368ab098c31db41bd42ff85fe521c55c42ff8ada5c5c45c92ed118622dc33b88b510b616f41c194e1058e1db49d09417281207849d581192ae22ac20f0cab503c247e418f8aa083c304cc55a878923f2) (ReplayFast.packedGroup 6 0x2e406884110ada16f49a6850902da12f45a7979d25da230c5ba4b4fa5da230c2e7817b169e2dd60999269083a51d25a7c98708da2e5a284c8b925da230c45b92972c9e13c4ab885252f8204640c387612e62168ca5692c30f42142445f87812e8905b645a92b1269a16f42f087fd11724bb445b9297242a05b45c3813324d23d1c037832b2d6a0b042cb93c3021d104e2f0811f0ffa22e445a8195037a13c405c80d10822173c2b684130e3205ec3c9498b86e20ea23c9d2ed118645d40c98119295a2ed43c283710f4246248a582e10602448a38cd2b1242a346409996ab252633da209c1950bc2047c0de841301a1161628686b109024edc3e2441389e20d7c8ba416d82da0c766af96ab170905b64608877116e4a5c1ae876d26da0eba068c11f0ada05b4b8b8413063a15b40b691bf2e2e104408f80d11a3a1e5c2ee85eb096a5c5c4ff89fd1a565d145a740d1832a178408f81bd08220c742b6816d0bd646fcb8b8d1d2c9e1e5c2ee84b50a1a27f4ba28d01097a345496c844f2bbe577406883ef288e4ad48f88480863b15b40b69717023e0c74209c1af15c50c760b6811f063a15b4b8b8d331a561e14bcb898a863b06542f0811f037a0c742b6816d0bce16142c585eb237e5c5cb27856d16f2347469981330f0a4ea42098cc4863b15b40b685eb237e5c5c08f85e1032a02e40c68189037a0c7424b957115b5125e65e8ad4863b173c2f089ff1a3a1ff46599571092d0786333871883334604859825521d505b661f81e1035e22e446188b7252e22d490a84110b9e047c64d831d02da3ddc0cc84159a3a16f4641419995822dd4571416d8f2e177409e85cf0a1a5b3c2bd95cd025657041f683ef0ec220242af94630c2a1d6c20a816d23e201ac0cc44158f2e177409e85b52d16114c0128ac100d605cc0ccc31906ca501c0cc431d987e10540f088b9118622dc33b88b52562104408f856d0bc21ff418e87791eee32945ac879f22b6106c0b18ed4863b5b3c2bd812b0ec22024ba687930eb60c7461a93e718850c7609e831d1b61326e61f81e1035e047c0c48d1f0bba318c7bb8c9b15c5318eb6795cd07da518c6314d1f823e062461f81e10bc21ff465987791eee461c64d8cb786ae3312659c0b52d9e5734b7b96e1090a09347058c62987f104408f85e124ce05ec20a81e11172230c208811f0bc21ff46598e43196e1de47bb8d1f187e1e7a721c1af197a05ec72287791eee555c9d58d2a997b132456f4cb3823e05ec20a81e11172230c45b86770b9e32cc65e8e430325347e18e8d1e9c87047c7bb81af0ada0464a8b8ada9a3f17843fe915a997b05ec65bc5cf0256064a659c5e10ffa06bc2b6818d19661de47bb9557291a34ca659c17b0b9e5b3c2bd95cd2b823914b7b880907da11d423d84bd0c2a5f1c56c4c9d993a3302652cd1f27ce32f2650c2cd2d1510560f081af023e10545714c9da8ae30d2641d4851979105608f841103c206bc20a8f77190658b464dc1e1035e047c1b1927f0f5e2b02641c11f116e4a5c0f081af082a3ddc1b185bd24de2b9220ad5cd07c62b520f0c411023e17840ca81bd03c2105464187cd017222e497688c3116a223490a85cf0ada27fc5bc89fd2f5604cc9af8d1d02aa3a0c620806f1a560b042788b53021e331405f817b0f72510c0cb846d0d9e1654b2e8d149907078408f88b925da15b46808b792f565ef468e441583c2047c69981e1032a178408f81bd0f0a10546414c8b96b63a0c660441591724bb446188b50ada17842eb8b790ffa04cc9d781550f4634ac20a841d09e2390c4514c838f0a262e6808b792f5604cc80a8d1c83c322dc94b85bd265a320c0ca85e1023e06f420885cf03c2322c4c5870310064b8c63e8e8316b5262e0ca85e1023e06f42088c831916262c9da8cc0931716f445b92970bc22ce43d385af1316511a645c0b911724bb446185cf0ada2dec663876d28122dc60bd947c93171ac41b187c883c306542f0811f037a22e445b84110ada320c4c58703100607845b88c7d25c6322a0f0d2ed1186326c9718b5b03c232e264dd2ed11862dec68181e18eda07824c5c11f032a17840de8c83116e10442b6898b16e231f49338c8a991f1e9c59c4c8b91724bb446194d10246347a4c5c195037a5e9c05c898b09d655c429283e32f824f8424685a30c6e1ddc30a87932e5d262e05c88b91186262c98491391a05320e45c88c30ada5bc263fc885118615ec9d64c718ec21dacb678cbc96eb1ebc2de88b7252e22d4282876b27ae31743e183d525a52dc605c8b6b16e213ac28e44d981ae13645b7c44f095d14762dc86770ada1dac28e4b5382e62de4099935f032e02fc6998c41057a5d6a4c5c8b925da22d490a8cfd19722dac27881730266065c05f82bd021e01bc0aa441193160bf44c5811f0ada10445a981af16ea5c5c8df8d1d082215b408f898b16a606bc5ba85eb09825e5cb8b8d0120c649ac5b74b758ada22e446192ed18e22dd49f44c7d997a5eac5ad4b758ada2dd408c93252efa2de25bad57116e931c63c493ae96eb2daca438d0096a7104408f856d16a646fc2f5979709822b5456d906315b12d4e0ca85e1023e06f44c5856d1172230ca1a45378ede4e12208c98b0a6e047c56f81af16ea521c69543fd87fa15b43b593d70f3a0f54208865f197216048e44b4faf2e)) (q (ReplayFast.packedGroup 6 0x14249dc8c7119391ace57185e108265e942b6816d1172230c45b9297116a4ac42de949515c9104e2b6816d1172230c2f086b30826331445e87970f22321c5c293e888271acc20996c10f722b02209c5bd0ada05b445c88c3116e4a5c2f09477117a1e445c284131eee2902359c56d02da22e4461867b1a661e1435993331a391ace95096ce8cf715b40b688b7252e52446868d0f0b7a1db4359458f8cf618621fec56d02da22e446188b7252e222445a92150bc25e9440185d70b7a2b5c26386b50a1231c463587c3283e04dc3c493650b2e163c1ea8c35274a228cae683fd2f5914262f087b907261b243f595592735104e63d931f1a09104669994f1190d05b6b8b85e70b763432068c413035e10440b680d1023e2c1408c83990f2e15b42f088bd16722e7c0b983692a7654744c183510a12200c8b04b9f8b5e1e9c05c85cf0ada2e5cb8b8b6713c646fc670850919de3a0cbb58cce8a1316bc1cc87972c9e0af4a2386c1256a14240fb95352d312e5e45b88b9252e4bb4a568b9f16cd2c16209816d0822047c05c85cf0bc237d459c488b89822c12209c0d1082654ec1b48411032a178408f81bd02da2ce43da8b95170a0fbc44588c0882706542f0811f037a05b4208856d08265c5c8df85eb096a1e5c45e8b3919c25cc4b674413882205b408f85e1082622dc94b8195037a03445ca8b96973f16f4b5a4b978bc22ce43da8b850ef2200c3d393b925c60b1456485b90ede5ad4632910e882710440ca85e1023e06f40b68413172b04940af8399187a2ce2209c8b70cee06542f0811f037a1044209816c970b15ec40444138bc22ce42d985af0b5604f43cb83992f1a1bd4b5488bd0bba173c0ca8193016a318ca598ac908260f545c287350e6e142415080192c72039a5c2c48923b61d0414e82a103ea039a209c56d0825142637a96a907321b0439b850896e3143ca5d4b0f84ba4252284d23125690c762de87c882f31dbc670416d82f203440b681af063a14243b6876f1b29224eb8b91bf1b291426068816d035e05e42f0811f0ffa0c743bc81af165a10861af9186863b15b43c28371260a0fbc18e876f162d0fbe8df8b1682f310440b681af01a205e4b6787612e9615b41f7850908425c5cbcb8da6884304acba596cf0ec257341ea83ef0c7a14342e788b90842224c6d38d812a76176c2278cf102f65c42449c4c911211426ba596cf0ec22bd41f7c56d0f0a0dc498296fb15e65e5c592417982da06bc068856d0a1205e4b8b8b2c82f303440b681af02565d2cb6795cd079e10442848af507de15ec28685cf118221dc5878b71170a2e542ed844f09ae123c35f97010b6a05e40bb88090c2a00942048892970b57341ea812b17092dc658788c110ee03440b681af2e96142457a85e1023e1ff40c48b71172a176c6314b95a8de3372587c0d102da06bc095974b2b9a0f3c208850915ea0f542bd85cf02f6202430a846d161e2e1645c8421910a15ec2b684bd07fe31fc210866d00de4da4555451d871614725b8c4bd1c8914760bd95cd228a5b3a284d6cf0ec213662b6878506e25bec2f3858929f90c763c2927882db034408f85e1032a06f40b6831d017213645b888b5116e22e495888c30a3a2ebc5da8ba10a121dac27593ab170d14765b888b925da230c45a921509b202e42e781330a3a4a4ca56811929d21c646718cf10ed64eaa5b8c56d2e2e46fc5c2451d8266136405c88b5116e48549498b710a3a13ac6684b7191724bb4a5681190f2702e42e794e889b315b4b55878506e24c145c28bad237e1364b8f88b4863b05b40ca85e1023e06f4068856d0f260c745d78bb52e2e22dc45c929711862dc45c3866728e92dc605c84eb07c6149424687610d624a2218ec79302da03442e7856d16e25c5c2f58da709823a0c6c2906306392dc606881330f2605b40ca85e1023e06f405c85cf116a22e490a92ed252652b408c957116e233c47418cd096e34bb45b894ac8f2705b40ca85e1023e06f4068856d2d561e141b89305175a13643ec891b259e17acbcb84c1063a418c5ca44d98d9e1b5c26c8b9482db03442b6816d2e2e46fc3c98b85973e5aac6ca47938ada05b4b8b80d10f262e145da918f19ed2e1638c886f2d562dd6a378b668f2715b40b685eb2e2e06542f0811f037a593c27880d10822173c0bd879314b62ed423681331b0a12f418e83e32ae2537cbe0901527c24c8474285a30f025c323c9c5cf032a178408f81bd02f61ff42b6816d0bd65c5cb2780d12d562e1425e8b750639104e3b78b5882db104c45c92ed116a4ac445b81950bc2047c0de84f10172034420887fd0a3a2e5c0b68c4325625aac3c283712d461f6405f86cf267e2e5425e93f08a3b4ac438c934d0a3a1424b5b8ce282db047c2e780d1032a17840de80b909e205b420988b925da22d495888b72c9e05ec3c98b97187e310e6ca97ab176930fe95896ab0f0a0dc4b5189830fb25f0cbae4b9782f6173c284947d29591e4e0bd85e1023e1ff40ca81bd0172034420885cf0ada1de48d4876d0f2514269a6851d174105b60b6831c882722d40ca85e1023e06f4b2780d10b9e1ff420985090e3205ec5ba831d097a2e14b558a5b08da36125c2c98308da2e525bac0b92b161494a6f832b17ae2d3e89b8f4704de405a284c413116a4ac445c81950bc2047c0de964f09e2) (q (ReplayFast.packedGroup 6 0x19dca0b92970b7a163c06881c506c6363c6c986b70dfb1ea43e441c5832a17840de83812f0603443a9850d02f6173c0c9856f2e2e22dc94b85bd0bc21fe437e84b52aee11c40e285db0b6a0d8c3d387c68dfb14342e7817b1616176c22785b50f765cc4404852b0a920fb43bf86fd079e11123a9c5cf02f617840c980bb0ade5c5c45b8677282e034424a95770bc21fe45bc87528b1f163c5ab8b95836a2dd60688d2e96af163c2b79717116e19dca0b856f2e2e22e4976964f09e202e40da81330b9e03446988d1b06f232141c58b568ea73f048ba875305da547c8d4458f81a22ca42e7817b0ade163c33dd7690325163e0ca85e1037a173c0bd83812f060aec2c780d1161602ec0c681950bc206f433d856f2e2e22dc33b941711724bb415d8381026603445bc815506c647d423f8b75296a43b48c1921d170b099c8134b7585760f045ba873b225e08448684b79897a2c54ab88af096eb01bc39d93b3154d19ee068867a96d3144c28882d68ea71d4c8ba48bf86c25e6a407d47d0ade0db4b61471b8f7222fc1c982bd0dea1c6c066834b0546091c4074b67a59e5c5a5adc56f29c52d5e0bd81932f0604640968127029e01bc38dc2bd0e352d4e2278bd8960b4b3c93d93150b164dea1bcc56f02660de43c7930d1bbe162c8e94a418f1e474a47ec56f2d89235e8df97171a391c6e066810e87df5c5c1f746d58266067233dca7516522cac33d8aba8b1f1bdc36a858e8e3315bcb8b46d58b5e135c3bf95df07a2111436084890d6718cc3a3467b8b7a15bc986458f8bb6113c26b97490efd14a695b85ea8a1315b4bb0445f871614a497d443384c640da209c55b062d10468a1841b22a10ff62ac84b082f31a042c7416d808a54e2068c0d1023e17841fe81190822104c0b68433035e04ac0af8c77172a15b435988c110ee1de42f087fd28de05e48ad44338ada10cc3e6845f0bce16ec38d8b8e88bf5cf422f44338e3219ec4378b7482db10441fe811901a2047c0b6441388220ff408c80d1023e17842098433035e04ac0af8c77172a17843fe838b0a111ace2f391bf0b7635aa284c77922b644f43b783711b2910ce2b685e105fa10cc5c78b570b76179c46088770a12499c5da450986ba262a219c5e102665aacac192ed11725b1c64c92671af5104e08c816d8ada05b468688b7117219dc976841316f204ac28484331a39104e2b6932488230ff408c811f0ada17842de9717116a22dc45c88c1256219dc94b88c310ee4ca420984112a764d3422f812b2c11117e45c92ed295a178436a8b97191e2da2209c5bd0ada0ff408c9717116e4a5c42b8187082259bcb5a92e70eda0d7c17844118ada0ff4b8b88b7252e034408f8411082606bca488b6c8827047c1fe85bd0ada0464b8b88b70cee4ca42f08195037a04ac56d44118ada5da21fec0d1023e15b41fe81af0822104c22f86b3171e2d9c2dd973d0bcd1ace17e81330cf61acc38d979f11725cf446192ed24d201bcbd58ce113ca278c2f08b390b3e1ed4abf88090af2333c741935f19de30e415e81ed2d3608fa38dd18f19b11ace0998c9918ea5e24bcf467bad5635ec38c88b52f3d117e1fe841105fa104c0d780d10ada117c5c78b570b76179c460887706ba5cd44c58bad2ea62ed222fc41105fa104c08f85e108be1ee445e8b390a961e44404871a88bf1044b55841307fa034408f85e10ffa35ecb75979f2f5623046ca88770b9a0d74b9a83af1b4e0a9c154845f18d114762a6831888bf05ec0c9810301d645d445584b90dee3612209c41101a2104c2b697172a76117ca9d82fd0bc223f222fc8b525624d3445b92972922336a209c56d2e2e22e4461841101a2047c2f08413082b22f43c09308882715b4b8b88b525624d3446088771172230c45b9297111a17843fe94910eda4c241af971d0f3e14f41d787c50cbe0a9c38986b11aea1d143a686cf0dee12d424d8d64882315b408f80d102da22e497688c3116a48541fe81af0bc2175c2098b7902665eac0aa93251a3a173420a87cd082233146198b390f6a20242bc8d0116a63a0cbd244118bc2499c20844158ffa34cc3c287a10f461d84b9482ef285a34046f693ba882304cc2f08411190e22f42a59376882715b408f80d102da22e446188b7252e0ff40d785bd0a3a19ec35984131eee31f422f84148827047c068856d02da22dc94b85bd07fa06bc45a88b91186147433d86b32562104c2f08b390f6a16cc2d5859f073220242bc8193035e03ac08094b32eca0a8491e86f519151ace9968cba8827104c6638b5b02660e1a33dc5e124ce19ea28ec5bd0ada1784a3b851d117a152c3c0879110123ddc3d0451d8ada426498445098ec25b3c7bb43fd832a178408f81bd01a215b41fe85090a3a31dc3cb8b39117a1ed45c286b30b76179c460887728de2b42359ccd911ae35aa28ec50907fa15b4b8b88b9118654ec17e85e10eda4c241af8781117a5502284c3fd0ada17843fe85091c4a14742dd85e711722304461887728de1acc67b878526661e84b688ce08d6715b42dd85e7118221dc45c88c307162cb43c283710f420ea41768fbc8a3b35ec3c296bf2666336428e8d6a8a1315b4b8b88b525624d3445b929729222c0a1fec3fd15c615b4be7816c88274f9cbe48d3287fb15b40b688b91186178420988032f4a1acc5718ad707fa) (ReplayFast.packedGroup 6 0x4a8a7dec5bd0ade51946324fb981a22c52480c86f120223fc9588fb58a624fea6b2c3971ac93ebe3c292a49f5b460c8138fab84b642d2294c56f0a520ea27d4c1a515113e5ea4d87ee9f2b135c8ed93f52bbe3e4e36086189f2315ac1ff94229f1f0f24a404e4b87020932550ca6f154201cc5754e4588c210641ee4e438e0e12642664e258a9a0c24705d24503f601a42af4df58862360a6f6c0130016023a6d8cdf51b6237b417582dd1f5537d66fa8e0b204a0b9c8034e0b85be0bb48044df59f1e3e4c1708f949bdb36c47d482e51f7136c617782e905c644726d7c0130016022a6cad5a32b7a09d412f8ee8887355e402e81a501cd05a60b484390125364e0a284a11b0b16cc0d14d838c661a3a6c0c581249a009403f843c9ad71bdc3a44d65828a03946a3c175034511362c5844c9a633ed417191189a3f080410590589a3b347468f8f9705be402a68fc2e905ba3eb268ed0271f760b8c88f4d199d82106c8b54d15803e004405e4d05803a003c05e4ce38f721fe2670c76d2dc533761ca8181281a477c2ae95628f3b15b433385e324ee1e7265ec90d259e528a65ac053196700a403c4cb18c3a192420e87110ce5329631081c118ff0f7463bc87d1085239e316887d18ed14fe63f88e68a6b1ee42ee8534884714cc29f842285870b0c126404f8af2013a651c6ab0499328688b9707226932762ef817516e1326e64792b32cc1323e2b685ea893f2234958849e99171dac8ff4c878d461a7c1a5409180c2085c0484c839fe240441038fca98ff2e8463f826304ca3d4263fcba11e5e09bcae84ba184e209cc1338f2491cf239c4768eeb04ea5742476c26b1741239e7fe8ef904d2408232cc65928e114be47388ed111a4b3c2f485eb0b0e14bc24d4c7d8a1a14443be44a18f2e1fba24fc4a1093e14f49fe4c7b8c624f4c3474c7782460f7a63ac24d0c1a0b62638c0290c3a119c635c41b07b931a67d78fb305d63e42632c367264d318e1af898a988704d42c683a8987f4c44957419b86e2066a5a9c0e316a5066e9589215033530f62de85e8987316f42c84c35a7325882619d5a106492f66aff8dae8307060c6504b598ac62d620fcc56d03f12ed60749680976713249974b9fa41e53025cec57528112e4e2de965e96eb15c4a2a4a418b86596246bd77b0915222ea1887ec829f0f8ca6f95710af24f8408c8127249a55140a7480f82e64ac490a87b32c851d4e1b886d70fb1165609b8a40838b17a48df888a833b1bfc5aa4197833a03440cb81af0362165459485e110064b8c2de8abb038a2b822cac197035e03445948753033a1ee40cb81af01a25b042de8abb038b16540e28b148b2b5b3c3b085948ea703440cb81b1035e2b820cec197036206bc068819c838b46fc45a92152386165c483419d96562ca43d48ae1033a5b3c3b081c4833b241c58a419b833606742cb853a8e371cec397848c838b0d7c94f419781a207145d88b750e3607142e781970ea606d405c880f25c61784401480f826605ec46b880f19465e4465848d78ade347446b812329d622e25bac0d1038a2ec40cb85cf02f61c6c0e280d10bc204cc3a981b501722dd440793b50ade2e4c08c815125da21ccb9a8cae972755c46498cb12e6a4adcbcb4b758ea606d40e28b7496ab0e4ca2f4753838a2e5a38dc1c5032e173c06885e1032a52bc0de80b9176234bc3dc817b101e5b0465a467b8982392a2cac35f24f911362cb94d510e107162268595036a07140cb80d10bc22ddc401835f25c616161929136889b16540da81c5032e034422687b916ee2e748df8907116a165c90a91c32d822d52226c1970f72173c0bd85dd0b2a13c405c81b5038a2dc40688b7706be113409681270e3511363dc85dd0a1a16d42278b9312fe11442de8b710bc255c45c195d7116e4a5c2c2844d091916565ca81c58ea616f498a88b70cee505c0cb80d10bc206540de94af162a15bc0bd85cf01a22c8c33d87b90b9e05ec2ee850d0b6a16f498a88b7252e063423a852b0ec220f20cbc5e1038a0e840ca81bd032e16545d947d9a42a4ac43eb87d90b2e58fa2cacb9f038a0d7c2f0859507421ffc4498371032a06f40cb80d122c20e2c5aa4595838a06542f083a1037a065c2ca8bb381a22eca2cac595173f07140ca85e1074206f40cb80d1176124061b8886f10ea240495892cf2a3614ea2cac1c5032a17841d081bd032e03443d489070b2a2e72449c7a906be4a8a2cac1c506be4a7c3b081950bc20e840de964f09e2065c0bd85cf01a214942f0897f0ffa2e0c2369175097a2e4a0cbc0b902f6173c06881330ade16541b88197173e224c08c815125da21ccb9a8da69127369cb9a8875259e5e5c8a78892973f173c0bd80b90b2a0dc42b7835f2e2e230443b83af055a36920cbc5cf02f602e42ca837101a2065c6d445958ade351a0cbc4f1017215bc09985bd06be5c5cb629285116a22dc45c88c102324854446929725da21dc0aa83af075201bc1538371021e02fc0cb85950b2e1f243589447089e364cab88d5d1436360a0e2c1c5173e03445bb4ba184da3bba5cfc1c5036a2e560688a74838b07145ca81c5172f03445944b7996f20ef41e0900296f3405c1e18ff096af0f048c14793aa3e5d5491241c5838a1d4e2b797690f2507162b797690389163e1e983cf092107162b79717116e)))) (q (q (ReplayFast.packedGroup 6 0x14ac0c6858e91770cb43fe83530c1e007c12685cf079e143c71c90b522ea56cc0c488bb1eae1ce412990eca77742d4876825523054cb625e964f144e16f4aea88b7252e4cb451253b5a76a2874b278954a76f172cae053b592aa291c9d6c007034e268a9d5c08b08794e669cc8944a74b15e4adc539993f6069c4cb80d1036e27d29c0d62b2a4259126c9c39b1b2541de2bb95b89b2b0f3c1e8857d09e64e0233cc5630cf12b6e1e783d30b9e41da518d63d1b2928be6508adb05c928ae0fd82a49453130457749ed855e0e9a4cec36b1339273e47f83a8933b1ecc36b87d692f70f3c1e985cf09111b9651586e503562672433c36710cd1b969cc897b0dca27b45148a31145628bcb5b89cf16e31ee4516c5d90b9205ec5b84a29945e1b944f6939912f61ea45168a29252315a41af9290945b0f3c51597272c8928ae9d28a31145e1b944f6939912f628ac2b79717116e4a5c3d485bd2d6a28b29d2d3a5273225ec5168a2b0ade28bc2de9717116e4a5c9d5932d139d4eae9cc897b0f724dc42e697ab14514e965168a2b01a226729cdd2972e854e669cc81b314554e6651680d1034a26729bbc7a9120d4dd62bd8526a6e3177c0c08b708dcb06e451586e514594db62ef81452d291b9608f81a913391b8e7768f0d04b63d022fcc6e30bf21b929b5c36919e120ae34b882aa6d3187c20d924a87eb11ec1fa4cbd8b7a32f4a4f4c3da59e30f29b3d7170a624f328e5d36b122e217c1ba878f23950f9e221843f07ce49329add7a327f14d662da847127ed4d1608c94ac8bdf1fc42f751cb826a472a299c53325254cce4079374a65f54dcaa3532986aa4c8a8b4c5670ed645a2869c39b2d39395eac7951e8cb3395c32c505d8b3e1aba807d0d320ba07fc80753278e9a52243a552aba5560a82635c02f18d5417e37386aea097417c106904aa63f13ac247531b80e64dc2236c5cb08d94c6626e9458a3ab01bc8ea531591965e82988c1192a0d4bbe97795068e3b18bc38e86c4a61b016c90b80c510522122982c69d0e461b1a97cc6332855493e2af830b2e4921b6322867324d62332415c7070c96126406386e110da20aa7f0c047249e4fda402c053005e189c20c8fe11c89070e0e1809d00a62012973c57b25a14b4e10492d2976b00ec07e809f176a0a2421c97cd01794b4e324841b005e189c65281c10d7257aa925c037249507a602b8649041207a295fc5cb17a54ade31a9222a54300fc90e415b80be056c04552898406192402d95eca4fb576411b84312d9e024a93dd5cd0ef1496e399925a91cf233c46988e7103601ea85cc649217140ee01f903aa4f30104a3952738052118c635526b90220702934c46315cd48c6b7b86caa41b18ec41a942ca3eb1834365458d826a16328e9d1d31ae6034460881a71605474e0db8b02995f159c3b58c650d264e12653c13526ed1f661b887d887eb5a3c1fa49158afa136ca6394588a77245441c87b30a764a4a5e9c04d2b212ae6095857b02d5222eaa6888a874b0e9493992ca922304cc48846a795721a9c0db8ca68d4f069c6578bd288b31a9c22c51c9a90a240c4869215259e4a4c2999716a36305cc9794caf81a232ba635c62118d5465e0c087b9072a0d2a85cc1e72bd219c2769ced32362106c8cb4e91a172106c748518981a2001a8bcc39d01ca1fbc2d785b30966156c0d1515b83da5d6c37a97caa29f1dbca175145a4361a8c908824c973b1db45ce513986a20d7c5f35123839a072c1a751198a220b62433c7af0eda0d7c164878910ce162cb5a94e5120614cc9ea48678f120cdc98c934510cd44469ad8a99200b0aac56f4c2f9502001c56b4b45aca22d1260ecc1d185e1dcc60d4c1d8eda1dbc60e4fe19106207403b4fb98836397a633c77318cd3ea61308fdc9eef17f4bba4d918ef64f7268dd20d18d31dbc0e24b679eee34bc3b98d1a968b28dc3b98a54963307240e5829e962f36446d187731b1d2c562ee87dd2de92c4e35284a508b12c463c2931a95f32be48e0916d0e0a45ba57cd17122f21c448bf4aeb95d654a4a93908495d73fcc81082551fc1236e63488db2e592b6e175900495930b8465042e5a01a0b948884ab584563b12374c6e928b12a26111960c82b3059c0ac855e94df058401e823301e655e21f7c7850f39071658a81c515b606a454480d107dd1fd626385e88bc72d9c48643ef83722c42070c56b098648f48f780e08377178c5448ac9162a06eca9d8b1683772c5458881bb14de04cc1f793a916310fbe0e28adb0fea0fba0ddcb11038a06ec56d45e3838a06a456d43ef962a2c5c3bc835928d5071658b835f07de2a240e28b19162e446458885bd06e224041d443ef962e071458c9119162216f40d28a6f0ade179c45c88c32de22c520e2cfb9162644645888b170b7a0fbc56481c5116e4a5c9968b14838b17a42f181c5098e2bac37f97cd15f10fbe7dc8b1322322c4458b8ab514de15bc1f788c110ee0d845a24ab58f7244641d08fa916722ad27d4cfa922322c4417e8b149f732c5488c8b11162e3ee499e8ac89f733ee45448b15162e446458881a514de5d4ca6c4fb9a2323ee45885119962e44640d58a892d6e06cc537511983562a2458b911916320dc4b378b14a2332b24a9e8b13162e2c5488bc2ad06be1db41d7909990e2418e94b883ca02b4f6c30c50098f66) (q (ReplayFast.packedGroup 6 0x22e495888c3280a26c42ee92e313121e249d8966327424c044cf865f0ec226640a085252b91030e08e86e50242268c4d284c100e215b40428993018626c44d685bd2a325012061c9a5079e183c30986032b9a03044cf86c3018626b43ba9648823b02144c986e50242268c4d284c100e204743fc80110046007c00c8089131226b43c481ba823b1b9409089a3134a13043078071010a264c30586cf0e0203044cd89ad023a06ea0a0c01100460f4400f8019131205243c4924926022662090c9ad20ee06e44cb8071010a264c4cf876b0b8228b43dc89b10f0a536c47a9297250d047625c85bb0a6214f42f2943d26a1030e4cd86b5135901c64b088bb00e2258404289e1036e065c52340c18f7217741e9850f02f651e2038c961035e2894372808513c225840db8a47130215bc0388a11255a22dc33b8981079e2954060926d282e28da060c3cf0022184c01186030eee2864097407180e228dc2e683ff081a28940db8a47097216ec4c0856f12420f1c0da81a7255a27ec4d488b5117204cc90a888d25624bb4489944d017e030c06086cf023a0f6c1ec81211386022452c86d90db60dc4b64878b0f9e4af40b793bc824328942dd856f00220db4a8391c30232165c9e494dd0a962d5452c411d930215bc95688b5111a513436788b9110a22dc44483ff097216ec2248921079e0f1c30980231f2211a420f80730c3a1c1434b86451366294433887a5064a0b5c46689c322260b2c2fd407187fe28940db8a47097216ec4c0856f089224842e983c70a0a0f5c0d3851b255a3e444d48121023a22d445b88b900e2053490a888d111219dc44288a7122651342348b59083e1d4432380c10d2e18949de4085833e05047678591033e163c5238a5502821b940b985bd010a2604a4792f314b20dcc73e4085879e57340428cbd146d1646372819f0b1e291c528859114a93b3e0d489a88b2313042de85910bd139f6a6489c2810b12f44b080851421067e0cf81410b1e36560da8954833f03440cf4979946a1dac52949298ed6284a2c7c1b90281067e0a086e50b1e067c49481b9134625e456dc4b91262593c4cd4979879e57344cf81b9134632f44d64929833e163c37289730aea24c40db964f1346266c4d697cf2559163e0a081b90dca067c4d189a5098215b4be889ac837726942b685bd0bca22e446183cf2b5e4bfca6d8761133228644cf419f835205060dd81410b1e067c9cc892912f2268c0d3895492f358dc0d5893092530f3c1e8800712f215f4b1b894d09ce06cc21e91d5125125e64aa8979143906ee56d81bb12cd2b6e0dd858f01a2069c4d6497981722b6a0ddc58f2732067c06883550f5e0cb41e7927f0ec21dac50c899f034e06ea0a0c6e52732067c2c7814112f20cb41e789670f5e0d5493f87610ed628640dd4979ac9e069c068899b0ada16ec95688b7252e26b4bab93a5133d05062c7819f12f224e40a0964f275a28720a0c58f273225e40cf893902825afc5274141833e25e449c81411b2a15e4519939912fa5b0452587a7252136569cc858f2d7e293c3cb936d037925e66ca819e8283163c0cf9399028225e46cac1b3010a25524bcc939138225f42ba8a4b0f120f3c632887311864e14a6d8761143228ca49cc1b712f105062c7819f27321b9449c8141267a271a0a0c14112523ef44b34a198af256320a0c7890ada0f3c008802307a2007c00c964f09ee3654439887511864b3c3d191bf255a197c0a08a189b2b0d9c8e64939833e4e641e795cd010a24e41968d9510ea4b3c8df81ba9b2b31944b34979879e00441e880190afa365427993aa8b1f163c52386e512f2130425c896114a2593c51249798b1e291c0cf93a5146e32f452a458f836e25820fcc9a3000e28720cfc58f033e4e64372880312f2456c0fc8a4714aa28dc2608cbc83f3184c301858f2732067c40189790eea5c8c0fc8e7d14963b3c51941f98c26180c2c786e52732067c401897922b61dd4b9181f91426199c5a291b283f31b949cc819f0b1e200c4bc915b098207e42de85e5116e4a5c5a292c2a2b728345288a4314a628d425e94a30ed64e6c45b49798dca25e45068a511486294c25e87af0b7a5754b5c88b692f31b944bc8a471422295426095d5176716f42c8c8b7252e16424bcc5cd22b657044be8979176626128adc5cd22b61ebc1aa97230eda5c9c8d9927f1cf9456e5258e8314251f2609a97788b271ebc2e98449265d163e2c79398833f4e640cf858f836e06ac0d9892912ce5adc498419fa732067c5058a11267a284a0cfd3b5033e1b942b592ad116a16ec22493990b1e164c3e488bb834e26a23e4d65b14a9164e0d3856b255a22dc94b91892f9226b22c7d3b5033e1b942b592ad116e4a5c4b097c912cd161e0a28d46833f1b949da932d129a1b949cc93b5265a12f40cf88ba8b070e643cb82b722b5067e1a9832d0c1e007c12686e5097a15ac2f588c110ee163c0cf82a70b060eacb5483671271067e37284bd0ad617ac45b9297116a223437a801f00320a8405f80e71436067c2c9858712ce52c43e3854b2b722d122c7c35306ca0ea22c1c7410e6e25ea0cfc6f50c1600640d2839d033e364c15082a5056e07ea0cfc5cf193a1e9c0ba84bd0ad617ac45b9297116a22341e783d30a1e0f4405f819f143647a42c3858312ce1f1c3e487610d62) (ReplayFast.packedGroup 6 0x1a2a37dc6fb0f2a2d52954c7b50eae1fba943c0492e2a180476352698b5e1f9425950d5a1aa082c808508f8f720d3a797ca2d1ffa423c12c8f2ea49717043d487850ed64e0ca6d43ab875621bc43a922da5624b3c9b352098dc609841398fde939f05cc1b489cea40b05141cb9448a3df48240aa4951872a25428f4c62700660f723f4c7ef0e561fa232dc0750cb657ea641cc83102d475612c825d1bc5474e10491cd805248b28bcc5cb25ed456e2e59394a23f18d4115868ca23301c4a8887009733015c0e0841d005621022b0c5610cc654545cc85630ad22e92889c5af0b3e576a067c7b50f6e4b1c06742f18eda0bc2842c8db2e2a0b9283ad16120ea447a83fc1c903960a7283ac33521693a9e7538e7ea0bf04f432c8318a097412c17250518ef2461a825c15f1b61401608c93309fa70c6cb9c47c3a3de1f0a7d9c1230ede3eca7e5c6330c624b427c8c00d011d3a9e753906a9e6315dc3314ef98af6198a774c63b2ad13b3e31d863711b5235e46b86c89d4f083c7e640d3828a034c0d14e7d8a264462723c4d5089e50049ca4a1987225122504ca0914323902722c163012538f617a83289c7709b47164dd59baa391c28b8e3c9c4b081caf74a0988c62822711c64b03c9381e1818a889c0308bc7624dff86f619ca6fec8112f1532f62d685ab0a22144c65e834b069a0b5c1808dfe9af31434289803f1af137660248192997b3804288851305b237f465e8dd90a1a0b84a898e069c0b188c10186490ce537e63858672997b32f41758e009227106c4894cbd997a37e47028e07197a14346c84cbd997a3802704c5ad0b36064a6fccdf904c63802702c7371c11361e02980789af305740974ce1997a37a412f8dd8997b09c412b8e04994b1514aae4ca1840230fa266c3dd068e1332641c821016122562308894987f192c61d8bcfa8ce1b825a8c05b09322c6661d88491052031a56dc41908c62a743438ae6959309447a84a5994b22b24784825f1e492b2613a826121092966797908f04ba439a527d76f2c76094c8504a2faede435a516ca2d04ca09b41298fe8945b28b477c824f1e3128b612a82671dd128662338e3a9413119471e49f581a22fda4ebc50d179d270e83f91b304123b524e0d1891a0d26ce2618b1c9363173ca2549ad883249a2254c5db0a9e12a42da4997a3a635e24c9c8c325da4d7a4c4cf3d13123d024becdb111b60c0419142e592fa0b94650498988c23cea4becac9145d0cf619f833c9057016c41548959146106443f88951c8520ae04c882a92df3cc47944951830251fa0a9c76b02a524e620d83de92531ccc364490186e22402490c55d1c49244e0178ca491db15b49b746e58b821b9245dc7b720bd229e15490049147189c722482d84ce23b233cc5bb0cf119ee00f867a87c318b41f047db836624e238ec69d0e391ba622a86e882d308e40b4462b8c56492a048c03f01211f3e3ab93a689c7138c03840ab8156142a3c9d37f00e1117e58c845e828f15f40a347518b9650ea332c38b0cc91b962b393428db7172c3c946d98aea4c220c2c185240919ee00e8ea68ad715acbcb46718ade4c92323c799255118962e2970e8c130dc44a843e180720f822dbc23d02c608fa2c8c1730b7a0d54bcc458f83ee0c5a2a3c5cf0b9a3a7a29bc04707f61214ab694728a5f074473690110a3708247e5450f8a1e146c7fc82072065146e10181ff21ed143e83a9051041a3f4a282c50f0a0a320a287d04b1f9514160ff820321a911a67598201202d112625c8b08833f076490e85ff0016093208fc60914e1047637f917881870e7437f80e5111645e43ed8f96810b1304297867a80e302140618071037206d408f8954810b047404289f5036e2512042c11d010a030c038819f1496001c50e80c1149e0f1e1b8966e833f06dc0428a2d0f7241dc061807112ce067c4b7836116a10216042811d13ae06dc49f411d80e20344061c085018604741e389d6829b143cad940c3818606a41e3811d0186292c038814d12fa15d437289f5089227043c484690a0a28cc3b594db11e623d49589297255e293c060967b1439141652583cf0b9a14ac9b887610f724e1461f8a4e88d325f44e081350f12292c2ba85d3079e184c30181190eee53b45198a19064a1db450593091c46550a224c071023a0f1c4fa80c3149606043098603071a1ddc3b688e10ffa10821edc76b2af50f1e0d580c2823b030c0d4811c83771e2409a88a2833f07143b58966823b030c042811d034e24fa0a6c1a5018504760a6811d00e21b94adc8579034e25bc3c28967129212f4670414d833e05340dd82cb834e07120ddcd8700e1067e08e81a712dd05360d3896682831ea43b5882c824324a4504411d8f724dc42e680710f724dc42db856d0bce178445c88c3034e22f43c0896729b60712061c6e500e20484061811d0046004400c801f028226244d1856d079e573456d899f294622e44618536828304740618121134601c4372814113621e141e795cd15b6267c2dc876f29f1047609086e500e202144c9811d0185050604289932ea6030a08ec9a312e626b42de856d15b6179445c88c3023a05ec4d683d30a1e56e42e685470b6a1ee4b7889b0823b4f044cf40c3818625cc08e86e50242268c4d284c100e215b40428993079e0044011801f003226b42de85e5116a))) (q (ReplayFast.packedGroup 6 0x1c2638491850526095485a5333a666507e3649182a82f29fc1b58a9298235864608536b86e257e25f1cbe3282e4dac69654078d6a2a4266dd4071a1e0da466d5333a666507c8b08279216a096c16290272847089c89b541f97c6505c5934be397e230b41b58be2a82f0dc41bb8cc0a6670a9c35b93b50d72265c66c9333181d50361bb83711989501e1b88377197550060dc883ea753535caa34d6f800e312a41fc83f1ade06d435893a915962c8458f8a8b28022bea9d4cd9b1ada33946108d990d5f170c40786ae9adf460c9d49409280e35cc6698b8911f235baa04cc210d6a302a9d4cba7184a3684674813327523672a03c6b5000e365a9fdd3fb1b321ae46b8483f8d92460c9fd883ea80b2e2459d891d800e2e9241fcba7184a36646928da119d207cc96593330f6620fc384891c9ce7180473946ab8d561efaa00d547101e240a725c4512436392c99753ff9e72403412c909aa7fb3ce4806827322614fee35b86bb1ad94fe6bbf9394a7e308147ed51f58c0247d22c7c7990b1d4f9e9f38bad0d762e2a9f3c6b70d722e3a9dad3b50d6e1ae468653b59a561aec6844f53a0463d4c12c90b087674fc41d993e6a5b715ec9da92daa7e344dc1dd9128a7d72a640398ad4a7d35cec9ff53e7878245829edc3b5077243429c3cbd1270e310a9ead0d104ca40329e1c2ad26b94d961d493c310e6150497695829f431d143534a19820659a2434cc2510ce2f823d6c18114311b7e32581e728ce1b7a366c7ad0f560df43c3879f0f8a21a430e86cc93db13947d0449f8dae127a349d3650d2627b21f3d6bb075d020e33f84e701060f9a9e6c7892d4a1e829e4ca7f2eb22a429e1c3a90d2647122c8c3690b210fd602383f4a783192c3704b138b522c4a9dfcf0f2ae921863de88609f4303947d04895805e225249cc62112714e0e38596049243154c4904cb1841232c28f4c3d127050d3e3dc834ea2d3119c8f440d3872e034a451c02f114519ee009867a8dd313743744f95889e3e52473c5c122d100d601a88e690db08244364b138b3a2c4a182c14b060906ee2ba81baa61b027498652898c464a22918c637246114ee1bb853aa29f048c8a753bda49a110a9dac75b1df14ec624c8c3ea75b47cc9c053ab83da0ad411f53a58cd253d4a9753a3873a033a891c13f22454a4e7e586888ba74b8c58a8088823b1e5c08e4539a42a174c29c9292a707180c3099382a6270f441e987d8819f033c98951fba3f6490491f52ab9bae4aaa9cdc13324e9448e0c083912246512280ac445202948de286977f246d4e660e481cb05354e5691a86c4819b01c406645d38ba6514a999c37126654e1e1b7837117a14e0e6eb83d329a601c2723c5c71c8d135626a877ea6ff09ec85a53718ee636729b7c7f1254d4db62e384d527294d9e3cb87b9071e1fa28e7d1cf05ad4d463cb839b2c614b869a892e0a6bf36e487647ed90061fb26c2c7ed0fd615746c25351872a15749f7434f872a06041a7534388e211f42da5299a5325c5a963c6ff00e24b1a99ec1332599434e40190d28d5f240c37e445588aa1aba998cf3907823d5a997c5af0b620d227c9d13104ce40320f0c4bf03c135a63cb949c982b0dcc60a4d67900e461a66ec59f0b5e122a51ec295021d28ee51e8a3b004930f635f8f92981349dc9c247d9896601c23b8c4e92a151d9e61e890c893f130424f46d58966156c9f74531878243b20b8c36f0ade0ea40b892a2859733748cb41718b1251920b7c16f059630220b7c16f1ace03446b4416f836e0712015c13306e21ea463187670ee221bc4388873254a49d490a87d9252e4bb4298878d02de05c436a86fd02aa4c9434b805300564ef295cc56f25725c5a996c87707514b4635c8c5483df07bc968901f04ea3bda968c27104e63d3a0f7cf61207209bc8bb407d80fa07ba91fc5c725ed48260e581cd247d24ce0e381c92b26232449951d385ae36c2377c6ef2f7146b69c38e6ea24307340e38db09233130c48c50a39dca3edc1308f9ea12f3b04813820f22f93fa67ab91831fbb098485a4fa984c23aba7d0c3910dee55ca371d20921421b8c12c90129dfb3bf47d0826304ca3d527d0d5c721d53bf6812900104d23bf27cec0570c92554a587cdb921da2c3c79944ad87a612b2797d08d1e5a09748724f1fa1c23ca412e90889e3b094c13490ac9e33106c8e94db99b7242d41348f1e986330c478c93bf21d93c66a77825120053c3e1e883d3095601c2575caeb1e1e3c64128826b1fd13c667fe825f1fb93c3e575952904e24482778c22f2c49383e7078ef11e4609ac7a04ef184ea5a12707d0d11e7209b48984e0387a20f4c03884e528510dd6b828bd117c20dd46134dfb9e923c9c1318ef0895b0f4425680708a131424a464dd78dee01c46eb4dc5aa4637147aa82532165371613482511e3936f68d68fa09b73094c1288f5695932b247078dbd04ba37ea564cac91c0609a46dc4ac984a609446e24a5994b23c3c78c825315913c6678790af04d23c62787c26b04da095478744ad89ca12b2775c03f2a1d28b65168eea9e13094c7d04a4f9f3a428c1739096945f293c5174e579cae4b42775cf2f1dd609cc7d44eeb9dd6096c7844d319a62405a980c64f0d1d4bfe2ff86012746093297ac17325ea50e2979c2191d894af62fe93ea8f2b05ec1a5468b8c6a) (q (ReplayFast.packedGroup 6 0x21a25c5c46122d52deebca819290d30aec4344b73953a0f5c54d4b6d83720b1488890ec9677194c940493184ce09b48138f57008a59ca2c2c0950a76161415b85c902f638d471c8931246a2cec365863b18612cee2e4817b1c6a38e491a95e50b9205ec71a8e39246a0adc36586830c6e533405585b506864bc2498c53b0b0a172443c9183226e24c48139221045a085411789a3a2d63b0483892d322f924c615b91830f1b099c87645858a7602540dc85850d924ed48c14585835606cc3c690ed0b0a4b8c3649183055a4f9c591893115191e3636491830b0a44dc0f69071046a089c119917d204e3b04969825b04e645ac85a96db1ead16160d985848b2b18cc97c92e5032516161d085848a7714ec0d3878d0a7602542ca81a5035221a4af082f50e0607f40f6907113461034343917d0c92079442588b31c0a19cc8138621160747cc8b549a389f62c0c8ba4869865644da2cac5950a751abe1468c308b2b06940d485848a7702543c68b730a7515a62b4939c8a770ce415e94ab02f614ec1c591612f0644dc43489a3035e0cac0f6859517fa55548be86af23e64eac07d95c48d5f45ac68c8417021245d22cac0872a5a1a1ca7b453b8a7652ac59d86af16da165259dc3392956309c61181af270e2cea29dc53b17dd00ae015926f2696318a1ecc46508c60f625b9c1b506712db609b878f25992d2e01d819290d314ec1b886ae86730ce454540cf873a1bd46c24095819e06ac06781a7019e02540d48869072e458456e8acb06d62c82434c095019e2d2c4348acb156e40245904869835221a25a5c1a5019d0e1601d9578812b0e14b5480cf02ea0e1404a86f5034a0e749b180c30a9615646c28071035203649b982b720fe44dc9d1969b0e8a1d2c31c84fb19461104110829c96072bec58384b715d925a668c917c870b033c0d58969070a069c067496992d2033a4e0c4c515f525a60d481a51aca1612434ccbf19022dcc8e58d26876705d40614385963613fc8ba967f15f5033e067838507652196099971a8cc72b0c0398a9687670ecc331886510d206dc0d9891d12d24d3c56749318266001cb8d899690d306dc0d98931026627045704865836e2a040db8a8f14fe4c8c54946638cc620341d946638cc60eca41fc36d1885198e0d98584876721a40d783b30cc6219441f486986720eca3d9cc5118bd1abe6b980071b3d0ece1d98bef184e308cb5f8be087670ecc33181732d5214ec1b48595026e49d22cacc97000e32a21d9cc232d522fbc4348bd0870b06e41d98bc50cc605cc0d886af1b3e0ddc3d9859507090ece0dc80cf1606198ca6483b3182a32a21d9c00707652c0e0d88b3b184a2f846058c230b8615d4a64956117a129060038afa9383001cbb34969a69e4624562493196da001c5bb491d94ea001c535488795062a3c3338a8c90cb21949a78d2290cb4d3c4e0483f923a2e223eac28320e11abe8c48d7319a625a45c44115822a16d21c2d161070a32a2067c0cf0faa06cc35747d5819e06cc0d783388b271dcc8c3433995f6001c58e40cf8672033c0dc8bc48673033c2c983388f1b1b249fd91828b2706e42c98d71000e36722c9c3a10b2635b42cc8d968b27164c331ccd3000e339a2c9c1b51c6605cc57d80070b86551c2c98903242a50e46be8d6919510ece64b83730765033e33180cf036e1abe6129409283d198e33180cf067206dc3c686af16c22e9c5d183691482458448192150732591a357c6af231e3392357c6af269e33a2357c0070d5e339a3c6ccd3269e2e22357ca4129ae4b2a331c0cf0cc606dc5f74663819e06dc29dcd07000e348a067c3390a76198c54681bd150a1abc54883650d6a460c4988a7f125a0d9c53e8797019e5b7431c91870da3591468d46af950a2a441d48871252e290453f46638cc6001c36886af175a4d3c67746af8d5e0da467646af99da458494e86ae8da3198c65d86d106d22b3a368cacf14824cb448746af87321a9a331cac5269e29aa29dca81037a2b5c0038d290b9214ec69783651c66198c3578cc306e65f1464246afa41613f48ba466390b2330c2e181730b26344a29dcd2f22c2330caa38903242a5884a1c839916950ce641f81b706710f668c183f322d50ce6a00883f06720f649b59416883f0dac53f43d986722a0466d800715ca0ddc661433986720f6420f853b0cc635d45d78da719e2588489285c32eed198e331800719da203c4818c11231e2eb2331cb8b231e335220fcd091a5a33045f886af1a550f668b0839f05ea0ce48c1933321da219454082af0cc62a145488a93125e24ac5418a5f14f630443d484c50ae607b4481890d20e24ac444387d50fae14f43c5878d0e1a1b44711841f10860f64456486590ca2dec5818b2d15a629e452094d72c412dee5bd800717c632ee53b918f15a12f8e6088903101e2b3a5bdca6b231e2b12331c5c90afa46e471c96e9230e198c68d486590ca343c6638b7b1a664ea4b10486590ca001c5f189031a5e30462e186fc97c7203c56048659a1a32ec5b688f91a151c269f58a668cc748dc0c3866286730ce45f1870910ca501c608486597da1ad45f9470999b61ad4a068cf706d234ca19cd33321da4584384833917e214ee6168c2b224a3ebc6144339a1da2b7c19c8d75000e369219cc3392d42335219cc1730f6614ec43282550671) (ReplayFast.packedGroup 6 0x361ca198c27103913ee81386231d8243b4105802d1a32361c40a881d186220444598e252bee41c4147918480b33b048769027041600b471a8e3900b245d4183917d0e2e10743118f9d20e2072427d843f079e011c1fd86390a6e173420291f1246a1b2a27dd17d1d8245d420e83d915ce1d2c25c86f715d10c1e31788c71861016681385e1086a45f402c8c311a0a54e468a80a30d465c24006804302f63eec68e82ef226e461c92b86370eb60c0c18386c725f6375cb7e4059a04e188c76090ed041600b42818721230a2dcc68c95f7119a234c408881b1b0e30c402c8f86886b18bc3988868806b03cc01a84352b3613ec813430b8616157a27dd183007603f4a9c8faa886b03cc01a803b03ba112427d442b82b6023c2158435249d13ee87691830a7645d438a84fb2c3a45f43a685fb010e076c5c58c528bf748848b584612b3913ee01d84fa8a7700ec07f84fbaa724eea1fbc03b01fe583a0eed183170a43b201ac0f3006a0fdc0ee444983fa48721fbcec1230658d48be83f720e24b4c472916a87ef0114109921c83bb03cc01a80451d8243b41fb81fd042207748be43f7808a4eeca9c92b707ee040c8f9843e87ef460c8be861d21da1c4c9dd8ec1244245ac68c802f1f3a41c414787451a721aec6ab43df88922bf2082d78b28ce4f0201ad18301e6025481380350f190166bc58055851a41c201ad0271d82460c12d90b5006a080402a4035a306409c12d90b51d8200d4206825b216a09f48c2802d04f63e1c0298079102a204461d805584ee41c201ad18304fa461434b8629005a06fc2f08e331c6e14ec8ba81052a72140c27d8043008e1c0c39f84951f7645ac8be83c907ee106c32288cd119e00d42fd88b110fa015402c86dd05de0f7c3c587b105c6158c3aa453b84fa14ec8b58047020254e229dcb6d230a460c38384b508c2311469c853b0e8519be38295f48a7708d489b43f78e061cfc396917d230a106cafa40f38cde45ac29d8bf70082543c337916b17ee0fdc8be80f3085a45d429d8639081a3d5c81395c504b24c1485a918504f61c2c7c38277251241c25fbc66f22d647cc337916b0a7603ccae28f570c7210348138ec104b24c1485a91850d4609ecafe925b1f0e1c0c8be90970c46191465a95510ce514ee8c1866f22d63d5c8f9853a8cdf3d5c3378bf7007e3144876826d2a1e460a62fc63b207531465fb959b0cdd308e04c8bc497ef57147ab853b2306409c04d8259216a1a8c92d917d178a310c8ba466f87aa03cc7ab8ec10cde43b4ae2826d23064d7cae7870318462fdc21f4c27916657dc8c24bf78d0e5662337c0f30cde309c5fb8c438e721b22613c66f1d823d5c079840d2306189c8b488811106234c40e8261216a09dc8388ab522fa08243248cb50ce63e1c382829523092fde1ea8ab5087d19be7608f5701e61034813862d0a76460c04d866f22ea1ce412c90b52bfa09dc317907122fa425c8e6466f88c6397a07cc2811f0d03ce33780f91dd603ca498c41707b903ce07995c48cdf03cc498866f22ea3b0407990ed1eae09b48c18bf70e06308e398872122fa2f8c8c24bf79eae03cc876826d23065714ae78db8975f014c063466f975e3d5c7608095034e2fdc8b5922118460fcc31c94730b9a4b94006819302f63eec33790269847409c60acf5704e6460a5fbc41908c62fdc0688d3a975f03cc8768f571d8202542f080f9175e45d428187310e421c0c8be918512622f8e1088253216a00a420d86212bee3e744699071103632d45e8c28d1f0d2ebe7ab89ad126345ac91095c48cdf0bbc6b38d1c87b32ebc26396d281f33d5c07990ed04da460a079cf5701f20f6407987330e72026c8be917524f22f148b540f387b203e47ab80950bc2460c079917502161cb427d853b045200fc049808f00c60174259859d0b6205740c940f3a30624c40798f87013219bc8be8be3178b105c5e249319262460c337917d15ce105c5f1466f84e6587481343d981f23d5c04a85e10cde45d449883d88cdf042c28143d9820e2eba07ccf5707b203e48c182bd0cdd2f162318a058c42397a337cec10e7245d4399917d083a2b9c231916b2442425c2c2c2b7153503e63818ec1012a17842c291750e7e1cb48be91850cde125427d80f91f0e02645f188d98c3a119c7dc466fa2fa3b0404a8be30d2e191430e802908ce106c6388a0510f622047c788b111b2234c36e86bd0cde1e142de876329f116162328c15057a2b9a1ecc0950bc20f648ba810d0a050f667ab8bc501362f448be8ec1012a12d469a841d0b0a131c23183d915de45ac2e6863925ca064c2d880f5286612ba2c2c41d005234e4058870b1046461443f927322d618e4a19409b813602642c24bd18c5e57f485a82592c2e447c8134bc59d823d5c04a9183178a2f44086917497a3460c2328bd1182b10645f1d16b04e648848134bd19a721adc69e4bc58bc2140c8ba8465175f2bf42648ae696e718e4a154b6d883a10648be92f922d524c62328463230649e48b548698d8e1a8c6184585a6fe3e1a29dc273204d025629d81b70a76172404a817b0b0a2db443c886921da24c45d7921916e630c25d7c5c903262deeb8c95c496e705ec2e481b301263b045bd96730086011c312916b16e62a825bdc20b0422409c89b917d1de22dea498d18321da24c49dd48698366)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x9f402c40f9a30658d481380f384fa3eaa02cc055006a116c8c280f300b2317c76081d322fa07748388209043e3d5c04d802901f257ea0e0c0290381087e3228ec108b611fc242917522d6346438586211bfe31aa0eec1d322fa0154079805918be00d422d82132432076c7ab916b1a32026c50241d380aa2ad402cc0f3230a015401a902703a645f402c907103ba3e1c13d90b504b23d5c23f848501da45d48b588810e16105c4698e0483bb409c0e9917d00b241c410180f3230a015401a845b1876210c410887d01da3d5c04d8031016103b6311845b08fe12148ba916b007224c202cd18503a645f4813862301e6015401a845b00b242d412c8f5708fe12148ba916b0072105c1ee887b116203b20e9d02701e6461402a803508b6087c83881d3216a09647ab847f090a45d48b581dd1d8208dc07e9613176a0edc15241dd8c5a00e41008057083231fcaf941d380aa03cc39986a325a903ce8c28055006a460c07981d3216a096c5be41d3ab36460c34b845b204e06fc31482731eae09ec13b8f8720e2016c32581d322fa1c1410190b909f657cc8b588430792231443e88ad0d7a0f843b1851520a1074e81382731eae00ec07e8e351c7209dc838864b04f63e1c02d827922c218a434b845b1c6638dc11b81dd03a644dc04a816902b645d4327870709321b8446f88dd101621fc46281eb0d7a0be417d82f7081e37d48b5440f837e0f241f083dd115a15943b2840f0f561d520eec05b0c521a5c22d95f3108607748b584fb08f61c1c8ba41dd90fa192c0df843881e746148c18055006a116c76081dd086e42d41308f57008a58d48be861d0e0a161422480f28b0b58d48be81db08f6084c8ba90710a77107443644379d82460c34b8055006a116c13b90710a7645f430e8705041203cc27d8f57005210dc7c38099038114ee55a805483bb3b048c291830d2e015401a845b204e18a4139825b1eae42d40ee9071040214ec8be870501e613ee23d827b09f645d229dd1850c9608048c1825b216a09cc7ab8697006a10dc7c38c3b108614ec8b5847b22ea1c1c9d8453b90fa460c31481bf0d2e116c21cc3c907c222b428a87690e9e48048c3443784f601520eed183204e096c02c90b481e73b04079916a812b08dc39f843680b309dc02ac05500b2025401f863b1d8e08b489b40018c9219cc46688cf102221f40f3800107b902560ee809522ea01648768035204e10e48be87172b8a30c41478295090a41c47c3916b08bf105c944443980b21c740eec09522ea016402a80351e1e3bac8c290ed08b638d471c90272b8a30c4242916b007218b40ee917d041a105c1ee837b2bed077624384771d920cf435181cb014600ec242862f03ba0a8c02e80e92482494c97e87bb0ca24b547ca867d0871077631781cb00c20894146803b1d92490422f41c1987603e645780b0812b015404a8eeb00b1025602c803508fe571202cc1dd00aa00fc89b822d24390156876803508b63b0402a8059012a45d407c8f571b7207048be8211083a08747c3828d239a41c210ec0290132320c65a41c19d8243b402a8059012a45d4979907103821c748c241c1840a015c01a80f91eae5e2c424881b196610648b581db045e44da07cc485243245ac0fe802f083214ec8be87170c423e748388215226d025631d81c7006a116c23c847f22d63d5c6dc802f0d4602548c28721052a3e1c02980990162208c40f887f104a31ac8be864d018e12541499118812b1a8c01a847f1eae11e48b5809522fa1cc496a4059a1da460c02c826d1ead01668c180551d8243b49dd821d22ea01641479071256e45f40e095e919610166760821d22ea00d422d918501f2076c0fe853b22fa187420e866f119a234c40888972f16390c02c453b9de244da10ecec1006a116c23d916b01f24614147907112264adc8be40f9a2d6189c760803508b64adc8be821101e73464635837b0cdd0156760803503ba57148769027041600b422d847f090a45d48b5862d08320f746188883103a361c03c8f8700ae0152076d38301f102563868be280b32f448384035812a03cc01a805901da08748138229243108760768059007603f405e892922fa027ca9c90b50a76087439186c8843b188c8ba8f87230a1c2c24c869b23a2237c468821d03fa36bc0b19136843b191461f867320e2103410e8dec8a77310c076d56700b203ec02c803b2a7230c202cc05901da4864b1a863b03fa084c8be9305230a310c8ba870b0202461483880452a7202f485a809f0d3613ee9d88f8681db01647609027005a13ec8ba853b22fa425c20e86230b0a03b47c3805300f2205c40e887d116617dc8b58639260a46143228df88bef107449c91c70ce617dc322876f230a461c31b93048b0b14ec8be909709f645d476080591c6a38e42c2843f008e18e42a393f70d3e1b2a2c2c41d0b0a0f6229dc92900b113ee6218059aace016221ac02f0c420c1e6c395512bed01668768ec11c6a38e4813802d0416016405b80b3086a45d4183917d0e2e10743118f9d20e2072427d843f079e0fec31c85370a8e156c2018405249a47c49909787246a045c3ad861889f70c1c8be80591d82409c01680b7086a45d420e90ed0416188c38b8f9d20e22dcc27d86af1f0d10d676090ed204e082c01680ef1f0e10d48be862309f618e4a39840d09ee) (ReplayFast.packedGroup 6 0x440438391028e0b1c14388870b22111c1638290f89afb466c3878715235535d638687172345342e5f680d11a1535b612f8f6a9ad335a476b82751edd35a6138826f1db9359e1288edf0a2e3c4a6a1c26904ba3e6c28b90889a7b15b4260849f271134e612e90a49a6b09d48864d3384ba421a5e5cf9321a112862ee8bcb2efe16cc25086c49a4f47cc72b4d1f84fa09ec9894c678ede319a066c0d70199346626f8fd89383185c0e943d987b22bb44e08b1a97af15ec0ed958f17ae4b9a59fc1a9167d344e2ba935699b7336c5914d0f86fe1e525ced2ed11862e72678c1a914bd2e96a798ba499df5f34a074925924a4dc46c442d385ca0b4c46d4cdf99be156c204817e99bf47ac25985b1086d336e2cc8afc948329045454cd5aa762a2a669cb6501a22cba663cce717c2001c6694cbb963e03445484cb3aa620712658d50d2241164e1ac85928acf32cc6588d1f27e10f6e2b383da996732c473d81ff1d0d32c67528d1f20051ece3d98bc096fb0b5c17241d380e2035c0e947678ece2df25bac66716ea22e2653c26d21c5325e00a8f9083a7180c0e94b13a7b644da382c70521f526ce28691788ecf131c3b3492184de3c022d1c28f051a364a298c3bd0a61107e20f89b28a771c2c29d445388a6392a143c221050d03e610880f88b075d4c2c143858b462c4a074c0e90709155e2ab892096e712145b94c898c2e47a2642d399255514e60b98538990708247ce4b9984122e622e2c5c51e6132063de947a98ef5494b84853e92030dc44804c718d5616d2635c0d119e93196481922d121924064378901242a4ac42c585892c81317e0728b0c98a33e9487a85172215310e0e681cb069e27221b9c37325e930fe2de92988bc716f42f19564985f1dac0e245878736161a3b8c2b70ee1128634e84a091170e7437f80e511150e961b483a4984f0e4cac24bf797ee0712608c38d239d0fce94683f30e99119e71f8e4908ce3732188c76b0b82536c188956497b316bc962460997b218225d8c5d918212c0e5818bb09823139cba24bf78aee22fa5fac5c1229d2f8e6178ae097a32a040e28a672ce22b8a304c60917ea32225e7c9b315c92f2e28693f8936726cc54046098c122f2a46ed29711b92f2e6a18bca917f329c4398c648de71adc15688bf0de6162c66f4b8b8ed605ba20fc371083d2e1684c973480570dc40154b7d8d6a3042015c02b0b164e6a5b6c393211d2c0e5c780071681281638f8f0e93670ddc56045d58baa1e3ca0592ae92731ea43c29677261124c61e38a5e92531e149e7891711861b6248ece531f523a2a472c7850db123762e08d8c91b315d409991ee91a32bc40398a74919f247452f48cd898e2b5a462ca9b26aa2a7a43fc00d0086474a185c6dd10fd0c26184830a87bf0f7c58d48af95e226cc57f4883805e24e2440c0b90d9121fe8b68eb70836458a436c2531e9921a62e797b68f6318bc3d8484f894e02aa415c33d0545208e0519316903f378c70682651b851f667728f4b0a2e3d523d8d2d70f611f5665e91d51b85096680f8f4f04b242b2045c03d01151f2e0c98175037908de11b8ff31d36083c87246df8d2e1b7a3ddd2332f151ec6b4d87e68c9f42acadd8f4c82d3017c8fe415b82d2056c32747ab90563dfa3c6c05719651e2e2cf92388ed3167ca0d47658b4251420e9c61307a64b1c0e94763a13644c412d900c8eab416c754820120191d3e337912e8e3b408c12d90b08dbb1b748b2841d1d691b7620b84191d7118a631491768d5f39bc75d825b1d1919be337905a8acb15948b746a582be04ba34cd0a72032096c8ae466f840640322fdc5fb1d4d09ce7c28edb04e63db2314d01f04b642b22fdc5fb04060824737461d9eda096c7ba45fba03e3ae4100906a8bef52ac65187ea8b0b45bc80e82731e991596855825b203913ee20d928889ab062435280a08893026446c415782ca055c2af4439a442456c7654437827e068a050c18f0142016221ac2e71e6d10ae1a1875f05b5070604c81c0881f13542a495a880cf4c7c3e5406581ce019403343dd8aa20162045d39701150dee34b93b080cb019407342fb9c62389c28b8dd285f3099c8bb428780c200ec07f842a846f08dc7378211203d08de106820b1d71087e316803907ba0dec70241dd8c8a192c83541d387a21f6207cc41b086903ce206841925f2459a076c0ab00b1026e3258bcf2bf501660c781890b6901560e58445194500d602a805901e603b462f8ec1156a45f401a82090fa900d602a805901e603b455a917d18be3b0401a845b01f23d5c04d8029050641c402b81d308f245d420e80b123ca01e20e9c03508b6015402c80f301da317c7608ab522fa0a0c11b907081f3508c90c40ed80b20154079902701da07f41419071040656d48be40eda04e03cc02c8055006a074c85a80f9050641c481382891f0e1c748be864901da31dc90b40f984b23d5a079c03500aa01648c180f922fa03cc0ee8f5681e703cc8138045089203cc813827d216a1a6422d821f1d820a0c83886490452076c8b58fc3230e0a0c838827d216a2ed41438f87013a485c421884f10fa09148dd832d20ea4a1c7dd421f81e6409c22d828320e20be410f917485f3116c23d8237922645aa10fccb1119e21f46358b0281f3460c02c805501f23d5c02a805903bb09f47ee41d380aa)) (q (ReplayFast.packedGroup 6 0x72c0e3952515d6181430886cb08ee1b146ed81cd029a0d1430a872f0fe649443df9121210a02e40c5893313ae058418f808a829b18540e581c7039a054c575814d076a4944172414d829a0d8c1ab920913c5054e0dc83b9029a0d8c1ab8a4913c606c40d4838306fe260c4d58a5b06f227120a6c1cb038e409c85a8c31049e0ec4589411b839607341a282b9127503560608357066a44a41df916081830d5c0e581cd21360efc83a407190e64bb443792b1242a4dec7da93248047167c636401fab3248740228a58803309bc7f340118022322400c80c1079e573483b801f0379006670180118022006401180d501820f3cae685cd20ee069c0fc80d112e6266474189a48033030468c8070802303041e795cd018241dc011801f0182200cadc80c1079e00443058603003215e404683d90d12140c8d0919102363b32011c01f018201c41e793b720ee4b640de80e50182172c1e7807125b2007c9db9077037a32740ba95b90a9a176c1e881a324d20e440a6401f803e030483b8d94803f035406083cf2b9a06a400f80d112e5007e00f80c10b9a03541e7802311725c9c295812182322e72011c01f2e9e035200fc0c12b7215e4509801f1232289c8ce8966803f0304adc857914260f3cae689850a9a03540088023003e006445a88b9118604844e381a92cea264c4da831b02a63f4c52e4153901e50444f24121818256e42bc8a13079e57344c280d500e200441e9802307a2007c00c840b14a6259c0d394a12cea0de452e40d5818217341e797270a56046452a9077148e57344c088fd1352069c4b040c1968a01c406080d5036e06cc00880190b92216404686030c1606b434486130eea0f3c8d98ed52332046e20d894881ab030403880d502361384502411b81aa180c307811b0d8503560608793035a03540a9972281ab03541d081ad0ff603043c986130c061dd403894bd03a60cdc5068a1114261ad40908b7123020d544e5433781821e4c0d680d507421fec0e983cf16e20cdc52a8a3914a6199c1eb84c51c4e463219bc0d5079e0cdc1aa84ad0d6a4c0c8b383d7146d12b630986030eea0f3c51a88dd1b150cde4ec89e12cf2274a0e9c603018201c4a5e80d50c261dd451384ad144a287c503866722f60d545b889cc81ab030406a84e312cd035606a81ad0182183c30186c50f2612b42718961018217843b580070356267a0d6ce230181035606080711bfe035406084e3129a046e060860f0c061b143c940d588b6030430986030eea004430780d50d86054c08d964d2302138c68a8f67128a09a476382b32215054e301860f0d860304038801107a6007cb1b84db23c23c3c1448295017a296208dc9fb13e227a4b3c89f681ab030403885ef09c23c3c36780d502361fdc4fd89f1140627a49f9889b02a5046e03880c109c2116c30986030eea0f3c30791992352118436591b681ab1f6c060c07107a6030406a81ad023627fc4fd89f113d61dac33c89e929720cda08dcb4501aa06b419b8c8902362894068899a82370cdc06a80c100e21bdc1e994b90236184c301877508421ff40e98a370cf22842256cb8b14490cde06088030c0606b430786c30236184c3ba964d09b9046e08d80d483a703540e9856d1e1e12d42f288b9118622dc94b8923270a0cdc33c89d3011226f219bc9cb011226ea0d6c4d70c1e180c36281ac83a716e42de8a38835b2d1406088030c26180c3ba91b700e20f3c008860325b2218c8878d1f2196096c912904681ab28cc5258955148e01c41e9919d03f2287406a92df095a282cb3c8a42818303040e9919d035a07e20e9c9550183046c19b80c103a64674b2641d38182183c30183370d8a185c4e081d30ff1030619b811b01821fe430786030d8a184c3ba87c309b923764bc8a508f871adc4ac40c18c1e180c19b86c5023636144bd80c1096a1f0c35b8a51146a2764a5187af06b6237445b47c38b7a24fc5288a3513b225e4a5187af0f8524fe4b085bd0ada179445b9297187224fa6c2c337003e004405e860f0c061b143098071004600646e68d852c521bfcb25808905ad373619b860f0c061b1400f8011017a37324e0c6130c061dd426ecb45236d0cde08d8e0300e20f4ca5c84d7129225840e293e31299046e4e08a3914aa01c426b8a27066e137408d8a12866f0cdc03849c1938228e43fc896714a6183c30186c500e20f3c8ce9653144e465426383d7234e137c50949c19382259a713c5f32325388e0388dff89c20cda6fcc7071beb0f0c5754dcd9b9a25120fcc1f9148d23ae460835f11d537b66b281bc9baf09c48014dcd85663b1a6c2c0110c06489451649459462347c29f486392b20ab44a246d99b0a4eec84a825f2219135e03884d7066f1bdc78742c986ce0b241d4886f10ea218c96783370bcd054609881508d9b15bcb8b88c110ee0ea445c88c3116e4a5c2de86d90eda5ad417f86cc9b73573409585cd0a1a17740bd87b9032606bc7f04da78b7a4722604c56d18125d3a4e7c045244e1b6ca16498b9202262a2c7c38b0b1e4bea2c5c8b9118622dc94b88b52562524a2c4c5bd06aa273a19bc58b0b120cda0d0cf87034245826c9d34d23fe245c3b092ed268a4baa6bac2a71aea35f26c6c26b1b13095484d4d85a776094413590c88e0f3eb4383904304be3fb2383c25704e24322382c70521ee) (q (ReplayFast.packedGroup 6 0x94c85343898c42105c322838892df188420d8c8292cf16143a24961aefe1b2a4aac955167a069c53949559c2e24cc0688baa8b331f344a68599173625540d28c1892ab03446c745998b3225524accda301a230aa2ccd6cf0ec206c42cc8d2b1b4613640d28c2a8b3306940d889592d9e1d842f089610b32053494f8c2892c35b3c3b087a92e96358461f49598bc20d641af81a5198216640cb8bf092ab2eb41b1933b1755166668485991a5125364a28933129a06dc592494d836e2b7c5938b23036629cc0d58a8d1293322c6c981c4928b06e4499c933163524fe1b18034926706d4499493b85860a72499c93b1842348449f8ba3231e33944998d97261e499c6cd493f835e2c6a49dc93302ea034c58d4933926630840d38b1a92671a9c690836d1b3259bc6cb49238716184c1c5955e92330d8c925491783561ffa488cb811ab233f46aa891117fd093e65e891704a2093c6f149179c1a095c6ee48ff887e13a440148f1910649ac43d4875863e0f0443a48d184d63d8243ac03506ae0d8c468887491bb21bc16f8f9b04ba3b82468d3ad19d206a40688be691370b7c76f487586ae0d8c679487181a229ea345c6530d1521be4378f2104a23c2a437c26904ba420242cc85904d2094472748639cb63d7478389131ec52166728825d1d11203e4688aa68f8f1f1c42c826904d63d6c7b385171dcd1f666e2880f1f461f641298f9f0a2e42a242ccc5104ea25ba407cd431ace25ba3edd0d72106097c86847c79f461f641368fb722ce145c8c047c3a2de407413390e28b1f1aa423440118022163a3dfc0112245037600880dc8f63004466f40db8022036a3d6c01117611e4e00887b080ab004402a4437802210da3bec01127d11bf600890148ddb004464240838022020a361c01123f51a360088c3c8d130044902467f8022512233cc0110f59186600886ec8c2f0044993413f802204fa30ac0112f0d184e008935a8c1f00446c04179802205e2305c01126c1180e00897c28bb7004497e45cb80225f1a236c01108d916e6008972e828f00440a3458580225a6a2bcc0112641138e0088e8489bb004492044db802219fa094c0110251135e00892fa898b004496b44ad80224ad224bc01123e11116008844482ff00440bf446980221862012c01100490f7e12890a087b31814bb843d384e23abc100906087a30f4481c825721810f46138825f1fcd06b62c281ad04e209d477a43cfa2a2405c1078eb285f30f3c80f82f921c90f3e1e7826304e244021e7d03904d63fea1dfd10121ca09d479643b9a04a41041359000876b067c00f43b184e209d477643ab94620e9e13e853e874b063446d4383881a1a321bbc36306ba31021a7c63724250cde24b8adc8637200c8ef40d5949e035418d43358b96494429540d585ce035218dcf091dc5045673e8114857311a483241f99fd609bc78d41d383a6409c77f82752085074e60a827104de3da20d6d03504de3d7a0a9cfb1222a0b9c8aa40d5ab3e4332045c3df2cfe022c2608afa811759fc57b400f801e022c4fc808b001e06b44bb80d52a1a27f43b685bd0bc20344a9d8a3f132a310c08c87fd02a506b60d2808b001e265406880d482a7071c0e68fc4829b16f42b68938823715bcae9401d839607340bd908e801f18540e38605039a003c658801d13c6046c4d5918f130604ac3be904a8237054c00eccb1001e03540a6801d034a03540078cb1023206b4a9d897f06be15bcb8b88c110ee5e0408d41ad92ea15bcb8b88b9173a27720a6c1190b1223c44e888fd025625d200ec14d131d003e06a800f2f461e9cbc183650396071c00e835d25460e2c4e2401d86be0072007c1612f060d9452d800f135e0d7c1d48875034a4b3c38c8986801f0d7c0074021ad9e071200ecc650b7a1bf41d586b1054e2baa007c5bd0042003c00e801707524aec438887511fe28ec94b8b050b2e1f1cb68898682a7069c4b1414daa76269a06ac153039a072c06a814d03a626841a789d5149206b44df88671489074e0e581cd03a627540bd8b6c83a729241b4966f148906b63cb81c9039a0e6c0a2831882a703540b081b3029a543489081ad12ea278c4ee835f02a615d408c813326ba0a9c08d41ad83660d440d68369269e074a0d6c351224204640d981cb039a06ac4b889ab134e1db49b290b3066a44720b0c7b92f4505360458941011606dc4f940d5811603540a68161035a06ac0fc97a313f2022c4fe87a70c0a4f944949463122e25dcb6788c3162227ba0fcc995139227e43c29347036625da06ac14d02c206b40d580d503f206cc4b841f9934e24a44d540d5835a058406a82a7038e18140e681f905725e8c1d680710232518c6d842b985724c3c4ee42b986a20e920fcc161029a06cc0e9c97f2cde260a0d6c161029a06ac4d7808b1402296cb378a5682c3053404581cb039a0d941a281611402279c1b481ab135d05860e581cd029a0d941a2808b02c227241bb81ab132905860e581cd06ca0d141b8836b02a706ac4c7414d811627cc526814d06ca0dacbc189d4829b293406a82a7011627cc524835f0f520e9c43792b127ca291208dc18d01810356060818d196103060e581c72a49022e0e581cd029a0d140a98611038e1814045811b0182035483a900704b648ac198408b8396071c0458c3082a70d8c1ab89e28117) (ReplayFast.packedGroup 6 0x37a41358de28a1f143c13182711c25143e71682671c19096e6708cbd1c5a096c6f144d7887e10ec9c8855902d1132e90d80588957478c64b93be868f2a4c1828b2a809b138437b804d139a1fdc25785b10b3a12c4204933f2cda17bc2f081b3035606dc1a384a917c6233c15b85b10b3a486c455832509560d84265897102da133e41a81928997090c3978bca89572cb4594930f1521026e04d90f889534fb45a5808c868f0d1c37b84e1009a06dc0d581b3139a1fdc2f781ea868f0134b3684e103661bdc0db81fd012627343fb84af0d5a16c42ce84b1080e10242a7855b0a924cfc2ec81cb24360d1c34784d70d965c94194843902da3764763434789c21bdc02684af243606cc0db81fd139a1fdc2ce84b10ab2156c99f8601068e09e4997832b21b22e7a21ccead0cde10e41e9851a88730f4c736434789c21bdc02684af243659b40d981b703fa024c4e685b10b3a12c4204854f0ab6152499f85d912e20d1c464823705165c949978303135e0f5e73682631d310d1e27086f712e206cc0db81fd01261fdc24a85d90e06165439789c51f9614fc0c683d7068e0fce1f984390ea239aa21cc26704d639ba1f9cea31cee098c75d434783fa2a841a38c5105521c221a3c5e1068e5a24133826b20350d1e265834711450f5e04981df0f862a847df826b013709c47fc404d89c20a3413d804d0366026c0dc83d703fa0cac80743d78dee035c13d804d0b920f5c07186e907e613840d980e5051a029c0e584390cfa1a0c11d8055099e12a4255921b09ae0c92267c5d90b5a16c40bd805918ed10e62e484e103965a34126817b099e1dfc21c860a899f178454e8a7b000e2a9a1f9c5d9263221e4a1085a90b5e16c43978fe10a7d0f5e04d84e103661bdc13d804d01ca0a3406b80e3014e17bc3a394cd0a1e5c243fb89d3047e07aa04dc4e103661bdc13d804d01ca0a3406b80e3014e17bc04d8747299a5c243fb89d3047e23240f5caa91532298453d8aa71556364c4b591fe81370f5c2e4804d04f6035c07180a70dee12542f087030dd207ac04d826304ce07fc1f98ebb22fe015cbc58105005a212434a881b112e093403c84cf02f6103420c845b0b2a459a04dc1eb0dee0f5c1f986f701c6035c13d804d0dd2029c27084950e921fdc207809b1d461d461388e9a881f43a413891088137080438181cb01361a5434b824d21ce05ec1bb82eb05ba19f4341910b219e135c47741eb8dee038c06b827b009a1ba41eb81b3092a1c0c2078e6b1ffe015c32590030fee1cbc7fe86970dc2026c46f81fd10163fc471e81ea881f1bdc07180d704f6013437483d701ca0a4424a8703081e39bc811820501361a5c810872f204d1ba62e481b3014e1ba463b853f02f61cbc0c9891527d91ba601d8cef1045103e13584e10bde17840e583f30e9243bc73b87f70746081454c8bcf17c61a0c343817b0ea2391a1f9c6a30e5e18bc20786ca87af013413d828d0522035c37b84e10dd21f1c4908fcd1f923f3c13583a31fae1cbc8ec8915081e0fcc7e881b907ad2486490904d04e2415439790589243098c133906d0e5e41c23e3d0531faa098c83546e98b92138437b827b009a039414680d701c6029c2f081cb0cbe1d1ca66970902f6274c11f88c9253624843e386e9082e35bc5dd49d38d4606cc4e994190c725f3436549d382f6172427081b30396182c411819327da17c493149218cbe08fc464929b0f8e1ba41ea84170c1631123e3c65f119208fc733841d15351ba6374904f209a2dcc49046e984c609948338b731e091b0e131902e8c07098c73845ed84c640b22e5c6a308db18bc3654439880e360a026c4e104f61bdc053846d051a0a4406b893b19461ba49fa854f009a05b40c4923e809b029cb84843927021dec2e480a72e120134b4b446d89c21bdc13d897101ae038c053824908da180c36584e10dee09ec3a485ed0dee09ec27080e301ae11b412489710522072c2e5932f28da1b0c026c049009a2f4c3e381c493a33d7c1358f2a8b9713840bd85ca92e318ec4b846c3a44a543c4b8460383961dfc2e3936d089e153c203863b0916015402686c288db072c022816d09ba171c23686031d96182a4e6c4b1095e1524a6344cb88c2106426542458d36027412249cb80ae2104bc5421d8832087228ec54b0a390e163a683850e89163e326858e85930d4416443e793961f14388871507cd272e484890f118621dc3cf8717075d27261b09126894b330c65f80d117b511662528458938f016c58c49c58c624c024e0d4610c31133620b80330c42118c26643d7838a2b541eb8ad6937f106c20b8eaa936b26d43bc451f8a3e1de24dec0d115c126be86a89af041e3fc24ddd3e10af126d6095832a935f084486a49aba06e46a41778fc0934f26ac4d3833693572b742638ade934f269c4d497cd119a34224d4c99b15bd269e4998d072f9a266a4d2c4bd180d26862b79498933f13145aa415982b206f24cdcadd09822b624ccc7791df257343ac8fe0932b427c8a682611e7d264e1568a8c931f463c5d3498782563be24c2c76d2009260e91a86390d9526060688cf292ff0da4941478f8f1e4cf24bdc56f186925e6354824c830309340c0843692ef442c87e8711220925d631d924292e71234245863b08a21b12382c7051aea1c4c6be49718c6a1d1a322d0df1e92)))) (q (q (ReplayFast.packedGroup 6 0x36ec1318db493ff27fc9ea826f04d23fc24ffcf231e72098c77649fda1c609bc7fc49fb91b6044c17249f988c60e224f9c2631de521b6855886d21c507e67a981f904ba095c77d49f19cea095c7494327864e27be15d86c8864f06344f88ec902f61a8c4f795670d9618bc31b945d13e636c41e081b9006a06a40d8831f064e0d8c18188c90f662d1c62d8c67251527de6f782631c3127ce4f881b5104527c6ab389ef078230c24f7d56724620e92209c799082619724f5c26904a23c424f4c3c31bea27a412795251bb627ac31b925128c6494c8fa49eb87860624a9249e593ca4e524f4c3c32a4a279e1e083a493cb121c36449e3816a0092045c4ff0115245648a8f3893771c4438589ba88cb01bc13a84650dba2b9a4f0d13104c23ce24dfc41d137e44fa4eeca8709822a2a4eac6a30d8925162f0894490f3328c2da43d78aa6153c28983d68d3305ec67185b48c3b21e434c43338666187413889d48117022c2b2c56513ba097c1388fe493bb42fc12b903493b339a412f8e7693ab35b419949d393a63c5c13a90c093a7097c12e8f608c53427c897825d04ae3cfc90c901084b30ec49fe401984b2006412e8628939b3f7c786826f21352716862917f04ae40fa4ddcf6522fe09bc81f496f89fa25ba4d8c7792dae18042e2496fa41606b2314c2571ded0f461e8862892d72bcc35d8ae692733c3479182511e7124c61288f2c912b3d047a18ed91e76394c44a8f3c87630ec47a0826f2025248612f8f40922b3c3412b8eec91f31adc96848ef9eee4ba200cc0191e2d09ce6b48272914748740ec800d24a9225e12f8fc68db31b64618487f808e573243cc87904be095c81448799fc609c485b4835a1da34d4799401f803e549236cc6d92ace2c3a416c56f25de1c62405c28f15d51fd6055956f15d51f9e13d93ee8d1b093cab3868c8fcb16ec3fa47c7927a24bc49b95e1129d1e4e0d58c008eff37dc9c843898e160e223afc04510fd1bce017896e8d571d7c355458f8396163a222c38b2f0611141a48c81059e11a2308c1cd0eb611a226ac18f09a9020e2be80828bef0d84379415b8472056a2e3c6f50bed150631d86350e8513b62768b00888706ac54843e9836e06ac1f484430bc213b654880071651110e221835f07d20dc43d492a50a82345a221c3e90b8606dc0d5804b0bc206cc03189390aea233a213c605038e18443658aea87d3012c0d581b307d206cc0d5804b0bc2109c607930f1605109e0db81ab00960f1c54243e99aee288c5108b8d181a00ae1af802a80c706ac547404b8356012c0dc8063036e2b94570878515c60fa42768a81084e071447c8ac102f6110c3b681192df1109e0dc8063036e012c5728ae10f0a2b8c5fa83e880c706dc0d5877f00c62ca41b0895f12b60fa40158a8e80c71dfc1f4814b00c6171c276878503560d7499e8a910f52492c0e2857726463ebc9518a7f06ca29f415b817b1a4e110c3b684268eff06ac02583e909da2cac549918f15a605ec596813306c215d42e3876d250a07142bb8d27088604640c6935d173a20b4bb1407186e201c21f4c1b3036e012c0dc83e914f206ac53b8763926229d21f4c1b307d11a3665e868d04a2097c709468d9c1a09547164619859a0c92301d5250e6e28c2247c6031d39110e2e381930bb214342bb963325d65cdc7f04427831a14fc77e86c12dad0fb61f189bb2ae101c60388c6280ff01fca018024865f2964b8c952480974dbc2bf854b09da1fc48ec85c711ee018c1978427009602ec1f685ff07f1012e22189b1009647b496244438b5e11cc1d587e6884f13b43f8936f0afe018c2a285d91d860fb600786f5056e1d243c9874a87af01b4012432f89da171c47b87f123b24dbc2bf80630a9615142ec8ecb065e062415b81c707ae1bd43a443d78d82494c30c85850fca1d2a197cbd9091508de0eb866e80c706e419581b900c606dc2be8577046e1de41ae8d1b226908de3bc809316ce1c2475841eb891e486c5184187882e107474782571ce1018e1f681ab254e4dbc27681b703721c0c337823700c628c429f873d04f609dc0f7832b0872024c20683b11f024184944901280c708dc27685c7254e0fb43378751030e06ac0db81b90e6e018c049832b07ae0d743844063a54e1cdca9280c10e5e1c7c35f86c10b8e13b42ec97cd00c611cc0f58daf2b62109c03095e718ee0a8c2ed833d0aa219720f5c473254e1cdca9280c10e5e1afc360936f0b8e13b42ec84430a9e100c240868d0bb61d7c0f588c905160cbc6fd841f179e0d84596432f84de09a47fa8fef065e107c569423789da171c95383ed0cde1d440c381ab26de06dc0dc87630efe1b0435f871f0e6e1cbcbe680c12a4a207c03184730f8e31dc6d782368f8f17642ed8403088656c4030833d1b5e579c1514063887e10ec03195b08eff0cac9fe476389da0fb433792a703564dbc0db81b901261d8c518853f0e7a09dc1958439887207aa3b1c4ed036e024c95383ed0cde06ac9b781b90e6e1cbc11bc23703d51d4633d819302f61d9439b8c768cdf076cacc848c87db075c0c4818d036e171c2ec866f0a1a58ac1f692eb28c63f82374c7630dd23f7c13890a08dd3095c12f90128d570d0c355466f831a06e4337468f8d1e2b8c1a98ad08d1f0d841ad8ac08cdf0cac305c77911b516562878ddd0a37) (q (ReplayFast.packedGroup 6 0x221c1e6c79f20c623d21e5ca9106aa0e84549836b07d21fec8b0430da31e0bee53b83cb14ce29d40428a65079a29c40d5949714bd02161e58a6705f629e41c980850356552c52f841504fa0224531813706da0c3220ac3cb14ce29dc04285e105f629e40d588cf02f60e4c640841512aa0ab435b83610f7217748738e0d27ba120436890ea810b0f2c53382fb14f20e4c20a895514ee29c440181bd0636222c042441594ea119c2b685e105f629e41e58a772e9e0f3445c8a6511861052233ca71009606ac46743cd94ee54ec53a40858d9e021453643cb99e206e45ca8a7085f729dc1b182fb14ce29dc1e586bb0d6e29ac4aa804b14e20f340d4819714bd0f3617d8a6719e229dc1e586b712aa1aec535804b14e2580453243cb87960bec5338a75079a06e453843cd921a4b3cba78a76879729dc3e2876d14e90bee53b82fb0ec50c361d08a5f14ee29d40de80d10bee233c025895485f70bec0d58a7085f704c453b41bb80ba00920a7c7790b2504c60a7813106be0534010929f151d053e0d28131829a29d2085c1a5152100863b08773004102b608580ad01a2257a097c1730ba216f462e87af116a22a4b8b88390a65042e056850707960f34497810b129e04bc4a189650b7a04c44b687a90fa6255c0dd893d029e249c2b787190baa22d445b88c1126e223494b8877071a02fc9e28a1b0946252c4a386cf06c2272418e89350d621dc20ddc12f128625941aa813112da0dac3d48faf12bd053e0d2892e826324bc09881a5124d04c6097894312ca02b438c88b925da22dc94b8677116a22342b785bd0216253c497891f07920f2c1e681bb017e4f1424e8a1b129612d44a382fb0ec22d6496181c5127a053cab894df0262049c33c42fb815a0f24292895f27ae07120ddc12f128625940568719116a24bc0dd893d1f7a161c49b41bb815a174428383cb071a257c0dd8936825f06a4497410b925e042c0d48942821724bc1d9896512da125449780ad0a0e0f2c0d289270ade042c2ea836b0f8d042e05681a5124e15bc4b695031aca24da056c95f12a602b44ab804b0356252c003892e815b042c493857512ca254c1e480ad038a17043b585191142204c0d58569125d02b60978789126e1e0417d896d0216249c056894312ca254c2e4891f07920f2c1e6850d035624bcb5b8007127a252c0bd87b901124bdc3d686cf129e251c3b684bf09362244447412f92a604bc18689650216249c1e486e5038a15d44a9891f0a0e0f2c2eb8133000e17cc2a188a51296204c333814f128d0c364a989650216249c1e486e5038a15d428383cb23b206ac49785d70266001c452894b0cce139c4a342fb815a250c085892712ca254c4a4812f835624ba085c1b312a502b60dc89528093566c0248045038e02b4085825f197a09dc051827b07ad042e17d85451c4102b62a28e1e809316b42cd81930a1a10ec765812f05f616a42cd849102de0c3402482290216057404940498092143421d8ecb025e0bec23385a90b3612440b7830d038e144c08684fd01ba16a417d859b0a1a10ec7658491025e05bc186846709fa071c2a784b3050609f405644678a1a16a42cd849102de0c343a08466861b28246e38dcb08c2372217dc5ad0b365c64b76412f85f604bc2d6859b2dd90beeb8c812e815b16b42d480ac825f15140e385110a1a144c2a8855305f61a34024812f2e2a0b5c0c6815d061a09dc19d8316861b16b42d585a90f2a0c3414280ad815a0f5a346c2fb0a8a16ac28885130aa2154c73e82d71c12011449142fb8a8a38842a282fb1b7e09d470f42fb838e16b42d5804505f6566c1a6834904ee028c14283d685f706343468cbd008a143421d8ecb05f6547c6ea42fb84be0bea346c045038e09dc051962f04f617fc81d83d685f70114286843b1d96547c17d4545844e075c2a241c3879200dc44181c310f5151628685131c120124352444188821c4c38b8e40888338443888e12887747cc21d443d887a370c6e5826b1b7510f621e8e3b1c1910f613482751c2510ee21e843b1c1110f62a78545009235e42208635244910ee2a78545087658d4acd84408877153c2a2843b256e110221dc43d0a9e1514b0e843b01fe05b4346443d838e144c2a2843d008a075c91186352dfe278a21ec43d09d216a42a7859b0a8a1244a87803f08822ad443794cf1979226e65e886f90de370c1288dba90df09741298e0c887b153c2a2843d2c3a10ea422c91504ba27323ecc2571b690c9e36482bb064d14c6500881e864f1f6429883270d461b2c31d89fe8fb31f6419383c12b891f66b328531864e27bca9287d92a4247b4422893910de14c444d893913de1f6419395252a4247b4422826911b924e629890b50782426a298c3270a6224e41289330927314c44f783272a4a1f64a9091ed108a23747924845908a343c9174531864e27bca9287d92a4247b412e82530a6243b41dd8795108a36f2019c0330e6a1cbc38f8939142209a443690ad13f242c2508c033211642344fc9090927300cc12e825310da43a44fc90e48fb327bc193832f064e27bca92920d287e1f640da81c4803f007c18f893881ab03545278a1104a6436a508c0d51e8928361e1803494173c7c1298269215127ae4f58d32940f3c7c1288f1292633c5c4988f4e940b19144f58f26940737bc6f885b49403) (ReplayFast.packedGroup 6 0x1cac22f807f07260074304407f801e141c0d985250bba117c03f84510f6e22ec13c83dd0fd104965838b0b01cf0344543407f8b9e02d428381a505ee0af43a081b30a4a1cf439582b72c46117cb1784c50aca01fc00a81250046476cb4880e70666175c0b18139887e189a092c50708be0bdc15e81b30a4a01fc0bb81250272045c15b96232c5e096c2e785dd1fc21ed416a407f856e588cb17825b098a02d405d81a50bba0af43a0873d0e56009409d8b5302ca01fc1fc858127790fe623a80b5017617741fc857b00ca196402c87df054901fe012807f02d215ec1fc4165804a2d4c2b2825b0bba008c30787e92d220a14199862702ca05a2313c2bd05760adc31386290b522b6424c8e788c530d4c1b08ad08c4f17ec36e8a9a8c1321844cf452585ee0aec3fe42f788be0adcb11870704fa126c13b827b04f2072c28382bd05761c0c0d981a50b3618240bd82490c521cfc31380472a72151ca22847505ee460c71a9175230a409c7c390711c721a5c24c85db194244dc0ad8ec085ef18242928271208a40dc7ed8f711406126429e900b15b20bdc34e4525a36a3e348d3849915b2149434ec361193d189e383814b0c4e208c346c6770cf2410c76891b51f1a41f48ca91a70832126410088c48cf309c481890371ee2201473d4677a30645d48b58f87100a3b02313d5cd02f6116c011834924060bac191913685d71c0c1758271208a40c481b8fdb1ee2411c34b86270c9612643e086e12f261af2175d04305d646da314c45f056e588c383827d0a0e0aec15e87430cde57341918779226e2accb2a44fb8c5219841388ed11f1a41f48d784fb232919be23d80472a7119864d191828c5340f48188fdb1cf64b4c821459ba0564584138918a88bf0aec15b832308be1cdc89b859b0d961a8c33c459b88be0aec15b8737226e1ce4337859b202d117e3998737056e588c22f97128a630d7416e450785760adc19485070e6e44dc15b82bb065214c4b1186610a0e117c39b90a504ae405a22fc2b72c461ce439b870304f609dc35186cb090a450c8a58f8320ca454422f90168a63141c39c87230e6e198415e82bb056e44dc298827b0d461b2ca22914b22b23e0c24c8ad906c22c32298c5310c52076cb03843f0cee26fc384836115e519e669c8f468cef394c12e8e8a8a0f198415b87030bae09dc283825903b6581c331c6770cc6416c89796571d52244c8954677a0c2453475786f32281198e13a8e531e063cfc9698f3a8c4b44dc28cd15704ea3d1a283c2b70bae09ec13c827d0cc20af415d96230a0e1d0463045078bae072cb1180a30cc61d0c283843f0a32012ca9c80430c4a182a28cc1bd0ffa351c970855d19461fa2283c5190a0d198e3bf851980961462330c2b70e7a1ccc393873f0bae09ec330962318c1198612c81db2c0e22548ab8275226d175e37496230bab17542eb90a104ea3c322ebc25d124117564f0909a8ba3430c1078e96848b09ec14083d1048a082444b446584f209ec6a3416f82de45ac75a87370e7a11948b3416f935a118c75f8e630a2e05ba2e0c27b146116a615e82bb056e2a622cdc1d106ed164e38e89c48ad318247ac45458b3a41722a1d21b18e114f63dc83430ffa1c1a299c7fd03a514c642293fe8a4b0dbc1b68a928a331ba405181bd1a8e02ec09f450783b6011ca9c86e889cf1c2475944bba07a3f6c1048e7a8967173498a44a3976a0a92224c8c90e4609f41e881d1048a112410489d91cdd11267e3825f05cf46b410782031cfd09167eb9039041239da0f4c6e3132a28bc0f4959b123907a60f484a3145e1b8c259824504c2412414084491ee509167818f0d0426232cbca81d9243a3d147718601001a0b9c9b482811e6a21ec1418ed905b221347a1832d048912ce0f492d309471b8c251826123e64272251c6e323e63cea0f4ca2f0dc642847a0959b23e624748a0841b03d2455446581fd0426473483041e9a3e64504310876109465e540ec921d1f62054c300800d26d20b64451887b065a0bd4408884d03d2418414082831f0209148a944a3883607f410990610c92128c33a876f11e1128e20d88d310361e32233d3d107321284233449da2ee244c8b3449b814609e43f591df19451246300880888cf09f451842df84fa1c1a16ec363196d07960f282dd1ba20ba46f042dd85be0b746e7444b9d363c9487390e51ef6112487044158cc629921acc4151a020d6465c441586be0d4466743cb85f604cc09a8a7c862314c440f826904de3772186c6a90d3a2baa0f2ce1d1bc60b8c6e94151ad6e0bea0a3c2fb028e05440f288371651079617d814702a24b2c41d885f06ce4c1a0a8c1ab0b922a4454783550f120c445fb414785f6051c55e96b7035629f20a3c2fb03560c3454887af06aa0f2c4068a8d0f2e2a3c1d0876d252207142bb81472b1a054454286b5230218e4a994151a5d604642bb850d151e15d449685d90f5a5cec443879f22f623ecb90883302a1051e2bb880d0f2e06ac49685c927a6051c0f287ad2526221c89741e5951a2a4454296e92719051e28681ab151e2a443b6880d151a1e5c17d8575125624b4056832b03fa07b420a8a852dd2170caa386b520da539448189090a7a1e1c3c1888d118607943cf88430cc2221c45694df0896051c54384bb0da6126a20aca8f15221db4546892d0f5a))) (q (ReplayFast.packedGroup 6 0x742fe839d03f60b9c15242d58312012200bc04903120adc024873700be0aec15e813b002e00749cf81bc80bf09ec16e4017856e0aec15e804902761cdc39582d527221dfc01d8093002a005c02f85cf067206f41ce867e86731cdc3a082bb0b6216cc2448b3907ca000a16ac2d504f209ec173c0a3031206f47cb92e119450b765da82d482770af415d81b3027604960d5804b0bc20492142c28515e90b5635789d904e2095c74a4285955601cc17d413b809206cc15d82b70dea20343f880030652033e24d82d50dd1012606785c9027609e414294270fe2152c02485f4850b033c0d980cf057a06ac02585e10576049617d8be307d20d1c4cb40cf85760af4067812515ba26f454042599a16341a067c1a502ea033c39b860304f64e7c0af8258819f05d414280ce82bf0aec15b8328824b049439b828502be05d4067c0cf273e00720afc1250e6e0a1439c8723057a0aec15b815f06ba409c8c291751f0e074424c8a9e82bf003c0af428584f6569a092c2bd057628c40e5827d04f209ec0e98741035a0494ab9815f895e12c40de859d0b62115c204812903250496518827903a609dc13d827d057a0aec25a8285037a04942e7875102be0962092ca3104fa09e413d8277050a0af40928afb150a034457f412594620af413e827904f609dc142812509720ce2142c4b5057a0aec15b81a502ea351c9cf855d003a2d54314832905cd050e0a1873d0e6e063c14281e9856e0aec19182dd04f607a216ec01d0dea175413b82e6850b0adc00181430e6e1cf4321801d057a0aec14282790d1e228ca7042858b3e0af415d82850f2a1a3a142c01d057a0aec1c9868e8287167c00e86f5000615043f58279031e569a024c73903a5007602481ab0039012600e82bd05760adc0248285073e0b7439b873d05ee09dc232814306420ddc297939107610bde39b82bb056e0c8437442dd80060b7431b82850092180415d82b706520bda16ec3f9073e0a14024801d05760adc190835d0dd20b7413c87e687f30a14024801d07f20adc2a985df000617f42a6855d1c16050c30282bd05761c0c0e987072722028c13d813f008e010c27d86310652236a1fcc55b0a9a0e7c142804900060af415d82b70e661ce431c970301260ca41e78eb309ce10446d6439f850a0aec15b83210ffa44da024c003056e0aec024801c850b069400e40498ffa18ec30281a506521894a098175008a09e413d80a3086d007602482b703ae000c024863b056e0a142ff82bb11464874bca800b003a05968f6922880930594024800305760e7c31b8532873f000c15d82b70c020cce19182f682cb0a1400186010bfa0af415b81650e4618dc3608df703f61d7ca9c9425054905a641184a282cb0594001860102d20bde4fd8b7c82d305a43a087070e82000c31e8631057a0adc381827b04ee13ec41184e924f6024a16fce351bde09c47244169800618c402482bb0ffa023e16f87428093000c2fe82bd05760adc025808f009205a40d98df70efe07ec16a86e92a72010c46d863108710b5631b83a482d3012404782590e6e2d3a026cae106c22ca2024c08f0092012c1428003056e076c31d863f0c6a05a439582d50baa09ec13b804d05ce0bdc7a289891e7a3b647a08f430f8212646b142f784ea45048a68f811846451a173d12d1e7244cc89887ab20b509868c08f5504c242ca16ac0030c6a18ec02586050bfa0af415b94bf02da0114a1293bf05a905a6001863b011e01242a0827d282501260478048803b093400e408f85760adc0d9832080931d0439f87390096000c15e82bb056e012431f82e704ee074c41181b30871012627084f30e7e1cb439c804b050a000c30085fd057a0adc381879b0bb217f416a827705ee09640ed80490cc600fc04780930afe05a217bc66f02da190a16ac1e91bee57c4515428584f2059414282d485cf18fc37442d580060b5431a86e885ab0adc37481d703d10b4e0c79358850b000c39b863b2e2509ceadb82e70976095c2e8416585760adc191413b8c06569a001c2b703b2000a09cc4a506b62fcc69780d11a4901de4c08be6800701dc3a0800308be074a03bc00308be141c03b81cb04fa09e413d827702761cf40b28177243604e49ec81ad04e60a1412684c500161fa43c584ad0cba47b4095815d08063a7c313428580ee09f40b2817702720aec15b96f706460b4a0bbc1cb0492267a0b2c50703660aec3fe813a82af058c46d413b88be000c0e98139856e076203bc00308be0adc0ec8a30803b0e7c2b4400388be141c15e82b72c460bdc39587410e7a06cc29285dd003a34146fb807f000609e413f82850fbe096c2b2833300ee04ec2a2845527ee3f8401d813882770adcb1182bd036606946828df70aca0ccc03b82bb02764d5442e88af148207148df80d1116e2a0494b93c88277096c05040778b62125c257803b008e04e2001c2f70e560af428387410366149400e8d0500fe000c15e8df7034a177415b86070f6e07ec3f485510ab24fd4af884cb0549000e17b872b057a141c3a081b30a4a0074682807f1bee06942ee87cd0e7a0adcb11845f02960aec381962f098a096c2b283d10fd216bc25695df2be20ccc15292450d1e164c24c85f911be238c40c882902ae1abc20e8053175e000c03b407f872605ec640899e803b141c17b81b30a4a) (q (ReplayFast.packedGroup 6 0x2b8c56f880302861d8402781c50b7a15b40b291be809f2b7402781a501a22a02027c5cd02861d840bd880315be2b7457185bd0ada25040af8169155e4b8c57283ef037a2b542f38145071a55c402788b52f6202fc06d88cd286e2b620b4c5bd0f121e74b718ad52ae223320afc2fb0ec2056656e8ae30b7a05620a1c15f038a5b3c0a1415f90065cac56f8add15c616f42b6816502be17920b2c8b90b16230c57292e3270a2aba0afcadf15ba266c19b89a7119a479c14a82892196443c128918682875cac56e8ae30b7a0bec2ba814302b3046451f41438b9a2b7c5718add1d0214ac067c33715aa0f545ba958680db2b8c560806d035654ec56e40678b5e167c0338768803b2a6c2618aa2802f282c5034003856e0044acc8011056e075c00b827904fa0adc00881db057a0aecbca91ed019e000c00e863f0c6a1fac3a081e9028653a434740cf856e004400b819f056e00440ac97950576005c06787410e7e076cae6827704f205949a092a10cc20d741bb8b671385033e0ac8017056e00440d9827d033e091c067854103b1056600b82b700220af40ac804b02da057cbca85c929d1057e00b8011056e067a0acc017057a0aec0af81590379059e5ea851d26160c620afc2bd057606f400880030c6a17fc00e801704ee09ec13e82b703b60af4381815f25c258bc1268daf0cc505660a28464802f056400b82b70022075c7f4415d81a22fca0acc01105760adc0eb836306ae0d740ac8cc4802f004415b81d7002e0adc00882bd02b21d0432781db091a1cf40ec88cb25424874bca84b30c02098421f800d214605bc16c843482b3004415b8023003a5e541c5813ba3da1e52036ca8123122b8200bc2b7057600443a0873d002d017e06e93be809305d434440238726552a00bc1db03ae4a844e9843f03050046008873700460aec15b801706461ba200bc01102760aec00b83990ff9005e024802300221cdc3a08565056e1cac03682a500be063c0c6818905762ed430e813b02ba0b7439e83d1083a027c00b81a5027a003c12d82bd0e061ff44cc87cd16721e5c46d816702b201949c58407092a0d64256859303ba17ec30d85f92c3619ca0aec15d068901b6024818d057a012403694bf002e0aec09d802300221cdc007828104fe069430e81f70e5609cc0b58169068a0b4459c84ad0ef218f4ae642d1883e582c5e7427391b63e9c403815d8a7a1e52036c0170092008c0088737001e0a040fa872b017602d424b802502525a2c0b486e8802301b400887390e461ccc011804905760adc0ae845b090a10fcadb8183212e3b04813918522d645d4016838883070d8c1ae83771a5e19b4680415d830605740368017027a004439c873300920af415b94bf04e62ae41fd843f079e452c54d85a906ba1b72139c6cb23ea5bdc97882d9241e0c04643418382ba01b400b80110e721c8c399802300920af415d82b70c0a186c36086370c7237dcadb92f1030605a4181809f04e604a41bb89ab1d82461429d9070830710fc1e7837712d22a6a0aec06d05760adc0ae401180da0aec15b801102bb000c30086370665004600b815d00da005c09e8183009200ec15e800f11b618dc7d3875b05a237dca5f84970022201a168c637090e12149ba87748307058c00b4169860205a20b5c02305760adc6d8897d02d30c0c152406d8e0e008e00b814b00920af415d82b7039609f413c827b04ee028c011816902d61cf439f849b003a04f416f859b0d1a18cc023854700da125c094802503060b7408b82d10a850b766d58bb880db5a0c03686511b0505ae0b48023009209dc13d827d057a1c0c0b587430cde13ea0b5c13b0092028c06780230092028c13b827b04fa072c00b82bb056e000c00e85ff2c5e2d542a5855d0ab25a1c094832302d505a600b804904fa1cdc24d801d027a1ccc011827704f60af40b4953910fe072c02480a3002e0af413e827b04ee008c39987370936007409e81691bee04a439c82bb056e0fec21f88c70c6e26ac16a8a9b06ee1b7216ac1d1097505a6764817b0146072c36080bb088a0f5c3cc86470cba0d0c2aa92528047012413b827904fa005c15e82b702d2008c3998ec90d8205ec22f844502c6104a011c0170092008cae68163031a182a011c049056e0af413c827704fa05a42e78023000600742ff85dd2c5e1ee45aa817b0aa23f82011c27d00460af4024866f0e86028c09d80cf85761ff459c93671945008e02482b7057a09e413b827d02d209ec00b873d0e7e008c2188c7b24f9008e2e7845b0e065734244921b265e480c1759027230a45d47c3918320e207441bd401782760af415d81bd002e01240118003003a057c37a80ce804705d40a28465002e1c1c2ef8145072e0aec6a38049031e063415b828905020cac0114245831e48d492980a080471ccc46d8413061e18dc63e92350c21005e15d8017056e1cdc19586e8802f012400b804705760af409d82d50045005e16a813b00920af415d8245002e008e0e5827904f6028c21b81bc802f091400b82bd05760adc03787410e7a10fc384804902761cdc16a81bd05ee4e7c1cb8281284a187401187952d8210541a9836b0bf62aaa122c01700de1d0439e843f056e0af439b800905ba09ec140856507a2107454d820f048a17ea16ec13b057a0aec0de82b700921cac16a939f0006) (ReplayFast.packedGroup 6 0x3f8441183f3031a06c40d483c12d9a26bc0f382df901e21c43d942dd87860f041d289fe85a33b241a19252839b073416684e312450b2638d92d4857b16cc2d385ad0b420d048a242bb8f72328a08ac1152c5d0aae17682ef20410a96933832484ff1ca451e4273851a043a130c4b9166d090e55e821f15a105760ae8d2481b706bc06d421f8ade0b220f4c23302dd079e936877883cb1cbca6741d582f6173c37e41d18e7a08d41624015a80a2e340688b348027004c00a8c7482d713143f7416784321a2a09fc73d2d65024e0498f6904d63d5a049c26d04d2460a041c003100500de2e7875b241e064cac092270172003c22d8aeb1bd6165415b83431fc24d0c04d93d30dfa186c31882f90126049cb448083078200dc09f8ff306ba0d8c695413f882e087c0e881d50712103c1478f9905d2413201bc4170e0a1c4414a828f1f4a3df47fe9055006e080c02d864918fe079a041c67b0ec21d6c2e7920f0326489cac08deb0b2a2bac15b8249068602e47f0934301364f4c00786fd0c620be404981272d12105c0418343067604fc3f7854b0a4e1de209fd227051e08f42828a9b2ae21de2041d20f2686173c97b80b9027e1c040418149100206cc2f881ab1222255421f84d700de579c34286a71ef249846bf4083801e0f0440081b30356186419580831221024e3ad920f0b9e064c9139581001e37ac2ca8aeb056e4f4c37e863105f20d0c9a1809b01723f8419d804b0e8e1b3c37a8295051e304404983c1037a058c2db83f311fe112454c841d06ba313c5dd898b188d024e02582f90b9e1d8411e850502ce06c43bc8561154e55c404983f3050a1074abd8c4c82cf2a641ae8bca827f1c1422092f723ed049e09f8127029306d41528b22824f04fc09383c103d1049e09f81b503520aac093814f054e07945758deb0a7e063c15b8381037206241e286990b5e4cbc0a4803b10460b4c0cb844f13ba026a0a4c1a9036206e40da82a703ca2bac6f5853f056e09240c4816929165ea411d8243051e09fc04d82d326860034281814909b61d74214414f90e22a9a093c13f035206e40da8b1d14820a9c0f28aeb1bd614fc0c782b7027e0e040dc81b5031a0624093844f25ee1a641a181670789049e1558aa3054e07946f5853f0702049c04d84712aee1a64ad64127960e2c7415381e515d637ac29f87150e2e09fc25f82f90c9a2bb48fb9571024e07149018b1f0ed6053a09fc2a703ca2bac29f8deb056e063c0c482bb04c202e40b587b926864bdc04d813f12660ab44cd413f854e079429f82bb04c206246f58aeb056e05ac3dc93430136063c97b80a3072643bc09380b9031a02940b481971352264c1d181a5027e19fc30c8bca82d70a9c29f82bb04c202e40f28aeb1bd60adc0b58933032e0af41398992857b0a9c0f28aeb0a7e37ac15b82bb04c202e40b58933032e09cc5f842bb8bc206dc15d816b12990aee0db82a70a7e06240c681b303ca2bac6f5818f056e049c3dc80591fc258ac15d847101360a9c17d81c5057a0ab438a871715c22b8c17c876b2406053a15ecb23278e2c9215dc2a703ca2bac6f5853f031e0adc1c98189036606dc0d58535184e1bfc2f9809b04fe2bf459182fb060a2a32130c2a703ca2bac6f5853f0146063c15b818904c2049c2e983930a6a063c0ce85590f2228645cf4261900209840b5803519b60d8459242b78146486c6518058854b06e40d4829d92660344546429ba3f234b20c1c18304ce09ac811427f8e2a1c3c0c14261836e098213cc1890692132a139c1ab04c31ffc0f4c03504d65c2a0f2c50f0a35060e8bf8263207d059e29f818d0a7e2bac0b383c11a39059e0f28189031e049c3fd8d1c824f5d04a5940dd8a96349a066c303042a228a053c0a7013e28b2032c00f0a3e26d40b38183064a1de4286812d024e012403283990a425484250818d0a7d01960f683990f2e177467c86f501ba03340324167936a086c11a822704660ad400181830a3e003c3bc96f7248e0c94290812d024e4f741cc8049031a28c40de846704fa5ab48eb876902ce25bc2f9805e83bb18dc26285dd27ba45141c989c083b30a7c90f829a833f0174030829b12f20a8a0c1c779248e57320b7c003058905ae156804e82d3071c0e58aea82cb14b42da406580ca029c14e415fa19a0b848684159842e37ca0a7c3b904c6460204dc7c3013609ac1319034828727f4795406d95c62abc03681ab15c21e2457081b305f615d43b685e10f422f8c47a804b252e20f456f406d95ba2b8c55782ff15c1013e570806d009d036e0368ae0819f06cc02740a58b9e4cd2027c0db15c22a040678adf009e1fec2f08be323ba2b540528bd081b72b8c57082fb0aea06ac56e97171172230c17d88e515c90296333857115ca1e140a180db155e02943d1414395ca1e149d78adc81b72b946568ac10cce15c43c2817b03660bec09987a311e623ec44f883306ca560c08c89b125d5033e17d8a8102662b940928add070e2b8a036c1a503662a040688adc809f2b8c56e804f1582036c0368119025622740e2406d81b62b7c027806d15ae173c5718add0ada050c0e296cf2ae24dd43b080ce828714540278ac11006053c57140db809e2b0457182fb1966036c56f804f00da2b5c5608add15c615b4ab883371766561a06dcae30eda056417d404f95ba))))) (q (q (q (ReplayFast.packedGroup 6 0xe9619a922125f2460c39e853e870b1c0c379841922ee0d3c8b7437f805e00b41bf427f80ae00e43818079103a22cc13f91770de638141bfd16703b6408213fc27f05831cf48c1427fa1ce272c1bf4039866a07f416090e704fe408429f838522ee1a0c343834f285645bc8b38039074a3aec20c80eb1f0a361c40a88112262088c836978b06fd0e96160827f06790e16160827f0a7e03ec1c24221844241b21c2c65f058209fc29f8aeb20423aec081830084ff1c0c1d28ebb070a45dc13f8215074f0e1c8364385874a3aec160838514b23d4487381fd066a1a1c10c922120da459c1a7916f021e106414a878d22fe37f440a434f8e76460a13fc3a51d760b041c28a5921ce0cd432f8241051a3e1408784f72306488413f834e874b0e147a88335010e08c4910917722ce03c40848f85184645ba1cfc0f11f090e161c2838b81f63aea1c2c3850e060e1c8368389842a44c21c3d1770de647cc8b343858582439c0fe83350d0e587410c92f91d7641b48b38057005e460c392873b22fe45bcbc5841910810dfe8bf872523050d3e8b380f922fd0d0615888531b0d0cd605c833500210c06016916f0e0645dc3a3841d0c46320c180433d81f614fa19ac0b923e65cca199c28d20d90c06147906c85ef017407884a885df14fc39795c48287050cad241dd9cd609bc728401f8c6e54840c695251b6e0c4435186cb03ba0bdc177834f08a6007c19e834f263a1d64914401faa4206340ee82ef2b8a007c1dd932a85df0bdca90818d2a4a1a8c31b86cb062236dc06085cf05dd0bdea90818d2a4a1a8c9ee86370d96077429185212b8a1cd400f845309150bbe3518637228a0bdc95e84ac83bb54840c695252b8a0c4406086a30c6e1b2c2e793dd00961ddc3fe875903b9050e0a1826304d23bd216dc511049e072c3518468848b1cd4390873101fe067e8b590ed1f0e45f48c280f91d81060600186d9030206d40cf41818206003c0c085ff2c5e52ac0bd86370c5e1d2c14782950dee03ec05980b707ae379c97886ab0489067e0c085ff2c5e06dc05c837f0b2a37ac081874d0e9218c4978853d09a9060631d86352f75007600e8a9c82cb2f3460188e717f5055e30c89fa822b076c21f408f8c6201543088348801b000c004c011031e0034008808f022a2bac6f5859500121ff40bd80a305763f8437a81772d5a18043218683066504565758011017716546f582b6801300440018aeb0b2a37ac00494ab056d0026008800315d6028c2ca8deb02d2045405d80090d5600ec41185cf02ae067c24b82e082af000c5758011104600ec05185951bd605a4047800d02f609249a18749052a06040c6815703790456008800315d6028c2ca8deb05261d2415b817b067e0cec9a18db1008602f2004c01100062bac2ca8deb0176002415b40bb802206346d8400980220634001859502f62bac1a180111bd604542ce8fe10146023c00688db0a560b6c0a5800905a61d2414a86770cf2410c131910c801316741a1817b0146002405d8165070a35ac37b84a71c0e0a8a16dc59d02f605a40de861906560cd43df80bb02ca0e1407286830cfa1bb208ac00315d60d0c00885951bd60162047c011001a0bbc16d84b5031a236c04782ef05b612d46b58114811f05bc11a808e85b7000c04d84e1022b17241778011009652fc2ec8aeb0b2a028ca9c80ab008636c446d82db0b8e1aac2da817b02290bbe00682858fe205e60d98124823f000c873400d801a14fc1e181d2801b06346fc800d2a72000c2e785951bd6028c6d8811f2c5e0b84306920e823f236c6d880031bf20034a9c89e70b2a37ac2e782ef03960c04a578343068206a412493591fc206c43a4852b0d9e0c7c19a81791c8a0fcc1428aa1101e047c1ed8aa8866b0b3c619400d800616546f58df913ce0c040218db111b6028c00682db0086011c00480bb031e062415b852b06860c7c02c81650dee35ac25382a306065832180cdf913ce000c2ca8deb01461d143a683350de219bc321805500b10b6e180833b05b61834126437f89ca35aa1acc6ad00b10046008853e868f06bc4aa41bb8006552204fc03b013e06ea19ccef90ef10cde2cc8c2c866b11c422c43198a96516a187c0a3031201649a1850a85ef0934b80921b24210bbe02581b72a710bb6049883485d758bc1d342e98396109a173c22d2c0d0b8690d887881930cf443c40058192001406542df8fee251216ec2691cb1097e13582751ca1066612f819885b3439c8bb870d22fd08ee3ed8d8d07be44c20ccc1990476442a12fc19904d60944863423b84be424a0f2d08b04ba3caa09dc9311e3a3cba01fc0152ace007a019c64513d6281200fc015064e08ec8f997192b32543c0fe92bf007e39cc00f82bd0149007e1e1801f0066282a01fc0152a1e0034b8c82d905ae0dfc09d950f007e56640f293b2847754843ad951323e60cd200ac3c305ba0054a92853f0d4618dc9e98610802b0b74ac0818d05ba0f0c01b801483cf2a8c0cb8a7a823f0bec0398aed032e2a0a00ac3c30b2a06d40c781891bd627a415b83431fc216d4124818d036206a40dc83c107760b743ad882307e6079c31886110b1e194c11d82a3109e026c170926d05be1d541e982e7023e0052173c07312d6404a170d20305b9079e16e81b9036a0f0c2ca818f031237ac4f482b70686) (ReplayFast.packedGroup 6 0xbc0208ebb0e7e014c0188099005209dc8368201138e30ec24a8849103601e420684fd08b60702020c53f012a00be518853f204245dc0208203005d0106020916722ee3d44518853f02223aec20d8cb5102a204461d802e822314fc066c0290122031e0f49130808345dc29f80292262010475d842d04663912020d0210a7e00a41078041102a204461d906d043602c60b780918786460a020d021041e3d44029803100f210340148099008241b461d89c710861254410801102fe25ba020ca3104ee14fa01cc1cb1f0a3d44367916f093200e475d809122ee2be426691672262010401482330956000c584409180723aec7c28f5122de1264018809904ee41b402d80c72262209c410809122ce118c0584091886204fc8c140399f0a3d4404c916f0072080401740399f0a2d44017c27720d900a6014811100723e140178091146200a413b906d04fa45fc8108f51013208045a880cc812300a406681151d7602440178f51005200e47c282b503b6459c231821c822b041c014409180520244088c1071d7502460489177156a00a2048c1fd00723e140148209226241b413b8091215d0336086916e8123076c465979522ce46047db851703860444066911a805f0404014c11522fe439c014853f005e1c3c048402f805e047c0e48029005e047c1d8916f20420cf475d802d03fa14fc08a917f21ce41b44e580b901e507261119130823f00a4810802f067a3aec01681fd0a7e04548bf90e700723e148bb8623060e1074048c10322dd00be014853f204204548bf90e700723e14017809122ee08341d8916f0932315c2498c49083a0e2a048c0290a7e045404880fb1d76040c8bf80391f0a00bc8b7849918ae124c5b780f318910246014853f2042439c105838a8053439c048906d005208141038ebb2c3a45da014c0391f0a016c873811522fe30ec42188491042206c414811f0e1e0b648b781c92c4a042401441c9a2de08c408180299d7645bc01c8f85005e3d4404c8029196a5a9c063840d092a05fc27c411f80723e1408a917f18762124414805b023e3d4404c80c7093245bc0e4838702123aea0e4c0391f0a04548bf805b187621244148f510132031c24c916f092a206c017961d1d7632d40e096a72c05047e07d811f1de244c208fc3871d75024601781c904fe047c1c48c49167645dc1498ebb035e0242149c41b03b6459a08fc11f039209fc1c48039022a124c2068f511f0a45fc0178c57093245bc27584f50212314c4998ebb0b7632d42f488171172069c0d7887d03b64bb45e1895522ce19c4465862b230109fe08a92f305b1072608a802f0392059c16c41c983fa439c01781c9167645dc1088ebb2262058c04841c9822a439c01c802f092607240848ebb0422059c8bb41c9822a45fc87380391f0a00bc8b78499036a0aa4688411fa1ce047c8bb81c904220e2a0e4c115023e0b648bb80391f0a439c8bf81c904fe3aec07c91670712076a13fc02f01fe085c8b78c4903b6105c8b341c9822a047c16c917722fe439c01c8f85005e124c1c481db18ae459c24c80f922de03fc75d411f8432589208ac11f20da072408a8219051e589452c4115a2ee439c08f906d03920b0475d8211005e0a3c52c810322de1c5c20e9131042a045462441c9823e202c836411f823e0724081853f1c0244c20e4c11f007207241cf810e8393047c32681c915d60c3417580a3052609fc0bd808e84ff4604155818d1f6d09ce318861083934adc08fd177023e3aec01c8f85021203ec8b78f510a7e308c8b3864105ce44c208fd0e700723e1471288491036210c4108207023e3d4429f8029013232d478c840d22ce48840bfc45b0161047e01c8f851c4a212c45982070c92040c8b78b990e2e10747db92890ce6408430f9521230100e607b80388197081402b865a807303c475d80eb1ea200a407a8a5922de439c0659167083200e2065c0f501d603168f9853e80d3267c1264039851a0a54836917f040a272a017c11f070a3aec034916702fe45bc20c802f04fe00e415381c91f0a043c06280cb2305031675d8053054e459c8b78419005e1c0c8bb843f0e8e08446c38297051e1bd440a915d215e313c412809d06820dc406240cb80a61c0c392917f09320ee46c38815103a206c41288b11132215406585f909a2262c15841c9854e05fc1c2827f01d609ca0bfc06922ce0e1475d834f230645dc3a0872921ce45fc07c80f71f0901a6001830922ee0dfc02383851d7609fc0e4803921ce08448988069074a1d343a383c10532195cb088297051e1bd42ab830322ba05fc1a28331176d01a61c2830906fe09fc19a806b00d2040c75d8e2f063240841808aea86334884a1f831924910e96081837e861338b4717827f074a10942178039079e58341849130879f460c13f803903ea44c41e081af06510ee610591311de24082139c27314b10e160018109070a1d1c07d839fac3a14fa1c2c27f05830a3c07d8a5884ff41b413f8ebb01f60b048b3837f800600e40ed853e858341b413f8ebb0582041c8bb827f1d76439c1cf82070c42192413f8ebb0e06389442588b30ce6105c084916e858341b413f8ebb06fe0b0419e437fa0da09fcb0e8eba84ff09fc102820921ce0b048bb427f80720cd41bf827f081a0e148b39221074a45dc20e916f23061d041d8c1030a7d)) (q (ReplayFast.packedGroup 6 0xdc0168005074206cc0008029024900160008703005a00a400280cf05be460a002c03100030014016800122fe460c3f181b90ff50016014802d007206cc17d81b90bc200048bf86ff000a250456f8ae115c62b648c187e100761d843e289091216230c47493a103c22abc56a81ab17c61eb43bc403b8eda4602002d183005a00e40d98029028e00048bf86ff05f606e43ee81ab000a2c945668a8d2a9604cc13e90e7024e4a149d681c4800b00b4b5385e1000245fc01482ad21ce09f4002879502662b3c5688ac70aea001c25f83e726ba2b1456195971a3500e601c87fb230500de3f891828063000437a917e805b00e48c1800122fe4cdc3fe9182804f0bec01381310215009e0d28a9280131ea494a4005800245fc01482891f0a09f4857828320da05bc0fe930d0c9245dc0e891308003009c0008029000a084c0584005800a00b48734005804e00148b7800900021b3c01487470e92587410c96251d76076c7a8871b15b6459a016c00522de1c3c0138009000200a41c48aa4804f00148b7800120da00b4873870f004e00c475d9131045e0e1a018d06d004e00dc00040278002076c8b3800522de00b4873870f00121b3c0148aa50e8e25c4b0e8ec71d76009c20c89ca805b00a40588001005a3aec002916f045647041c3402d800200a40164005a26200c475d800500021b3c01d822f042a0b641d3403b896a5a9c004802900722a640188ebb000a439c25a86cf154600ec0de82fb032a05d42b785eb116e230494b887707520d9419482f5273e0104836978b108e21ac029837d0fa20c745544053a9322aa2020c303051a19941988a968077002401481a5029d00e68c183c1226100c60008031006f08b48984031a5420002016c229016100160008005044e44c2004c009000200b475d81fd254100b687381fd000208447629176801307f4002c029016100068108005000200240168ebb00ba00c42e0853e806307f47168e2f07ee45dc101807920d900b610582010061004e04f803b031a208c0c4818f056e0b4c1a1817d2d16579c26982f680130014004853f15d600048108e2d1c5e06347db82e32236004c01b80e5005a0ada01bc53f15d600a47168e2f2be2129c017c05906860ada009c0e3002600b61a1830e801344c481080cd1d760014140906d2bf6210c014800104f628c4004884b1166212440d90af0d36192c8c19167079221f402b802d037e00a41e181d122ee188c24e841b110616fc456807b0cea1e0c8a7400988f6011ca1240018052002475d9131000202440f44001800a002475d91310a7e00dc110800522de002475d91310d9e00bc873853f0e1e2bac01c902122ee188c0b4809f0076029c02e80291c5a38bc0b1940f081a02f424b845b2f9a173c17080012bce459c0c6817d06863f8201cc239006f058c074402fa04200bc8738aeb03fe0cca017c1fd204200dc8bb8203005d00de5378fb7005238b4717827b146200ec0ad91830e7a497415591808063439c017c28120d9002600490e7005e00a48988235016100be00490e7204245bc01491770c4602440b7853b00810026037916f000a40843678029054e1c3c1058aeb00121d1caca8aa4801300141538aeb0666001415380a70a7e2bac810820b22de1c3c01680291c5a38bc4e587bb083203cc1d0916708ea460c02c812705760a143fe4005a04200bc01890e715d6001475d802d04160024873916f0e1e3e1405186cf1c5a38bc898803720da272c9d8841d08321a548bb9167049a03cc2418475105500de873916f0e1e3e1424c86cf005238b47178037096212bc204859d0b5e16c414582791fc20c0c8b38a8901f245da01bcb092c4e2a7a004c03121ce001475d9021005a00dc0a580cb20da002489840379f0a00c487380051d764084105802d00a600bc57580a30d9e00a47168e2f05f619bc8b380f922ee44c4004906d2be6272c421840d10fa00dc02180bd0322062c23880c9054500de8b380291f6e048c0e283e12c56116c8c1873b0a05002601890e71f0a001475d802f00522bac337916701f245dc810820b044600241a78aa4801300a43818b5722210016018802f0d9e0014004806100762bac05180291c5a38bc05e847d08e20a8c0c480c88013001401c802f007600c457586cf00520d3c3a280370012023201bc02909d2208a004c1690076125c57580a3004a00a4094968b001200dc05e4079850e44c2002c039005e00c45758f850d9e00a48b787470932022c5b7804b160e001403c8b0b034a039a002cf850062439c8b786cf204200bc575803901162dbc014849900962c1c028806120da07fcaf9884910522c2c0688004811700a4411407980760234343939080eb1fc409240398062049c8734031812200c475d8029018d00c603780911d7640840168f85005e00a48c1803102de07f401c807900a600a413b906d1876212440d882900ea00140a58195037901e601680530052125424c916f0e8219bc28084ff22ce103422d808a807307f4810802d1f0a014c0178029215e00e422d8079092a12648b7874108f614048b3840d011718b437c4079813a07f403c40399f0a42bc04e81fd007201e64e38041a0da086c89840398052125424c808b0e8245ba018c02902de0634b538fb7226208d410d9177173241b2017cf8520423d4429f8a310072) (q (ReplayFast.packedGroup 6 0xc9c1688d1c80a3014402b80bb204d015e045970a80a343b4045910c8087010c0054045801600a419f83b7186100ce00580370066010e014818d0f7a010c38383431a61010e0c693dd11b500de00581a90052010c01b8381001605ec1a5818d008a014476789d480a3002c0bd802900860f141a58277054e002c01481e70e9e2de41389156808b002c01494a700870eec00a9228806f0acc11e83c5051630c200fcfa705ca063400f853e8067529c0054029837200a40eb80330702010a019c037056606e401983c5063e06344e74037806e010e0dc800a806f010c913956707820f0c0c68037068a05b46de815304d644d40c689cf035206e402d4037808606344e7818f244e559c9118601006e01141e083c3038e015c03c80512a7208ea028c2cd05ea1c0c0d481b903fa0e8405a805b004a01440fa809903c6204442882b121b5026683d906f04d6415a03cc1b1035206e41e08b9f00b644ec04c807901624a2c5a08b4312322cfa058d50518360afc60f407980f2305a04cc197038a01e603c8fb3174e24645d440799b3a2e94654405b983a065c492405783721fe401bc043008a0f041e185dd03721fcc3dc879502da028ca67817b2c9606c40c6946d256e1b6c01b87e1039a2da4169805700b624cc58b89552516071202dcd1b12ee1c546a4405780ae346c4bb919f0e26469202bcb17229100de01b84710e0a0522021c1b9005300cc01482b32b3100a601983c3005200d201fc26904da0002019c00b02f600cc17683c11c1d00ce1939719014a543a005c00b0162027c04c805b23e60ed443a81a9006a0eec03c83272e3200fc05e85cf10d200cc39a804300ae035203cc09f00f102f619397190cf65c2202dc05b2b890266005809f0162026402d9027186243b476480bb84ce000204cc00b013e02c41da9567244621d400085ff2c5e0262058c00b141a027e1b1835719d1002e04f80b107860f0402d800b2ace488c2ff962f06c601ee04c80008017016c8f983c107860d8c03c8327007e543cb8c800b10d25c2439a80d51ce62d8a03cc00114b201e403d92ff2449016e1e083c3002a016c05340b1927e027e04f81b5172d029e29f80bb15d5027e0d4846a813b48eca67869f0d422b2444d85b48133426c12a90d0812b097c75140918122329c7a6409184ea2742046d0f904d23d7a045c26b1bad01ee03c92250bfe547c707962f033236240af4079808a383a02dcfa7003e0b9202bd23b0d3e25d41dd87ef01ba3642021d28f06e901068b690bd04ae40ca018ccbd0faa09743ec401d80ea571461881cb1bce016c02e801d0e961bc437b80ab23ea185c017c18d005e36c200ec01d008200c4ae28c3100b60c9c03d808b01de159c1bb8244803b57146188ec900ea01040188de700b6208ca9c8567008601e431b8db106760d0c00e87210546213c02e8058803b57146189539008e015c21f8005003901e661886a300b61b2a03acc310d46016c236405780ae45d2020c0312b8a30c476486a30396028c02d832700f218bc329846900820b3c3ad832300ea236a03ccc31051a0a3cae2805b0e9601ec0458079033d022e5b984f70cdd01e602d95c518620a3c3a5807b051a01e486e80312b8a379c02d83270d62441c70c9003050e3a94107837680f3098c8188e7b207a411407c8f70806330c4ae2805b00f21cc4018823f00f703fc411403180b6571461886a3006207b4365860105ae0604a5f407980b6571461880a30d4600c403a958900f20a3c3a5822304e6236a03cd5c51862016c4638ee90302208a03ac043017a0604365405bab8a30c476484771bce121c03a86c10d7e072c23f805a80eb57146188de700ba010415e82d080b7562402d405d93ee38d202dc17b0bb5015e21990fe80835664018d2f1003e3472014c3bd0a3100160dc81b300ea05e401481b30356012c2f080050082015c27681c5035600c43b5842080af4c743ac87572589010600281b303565aa4a55804115224b0459440418aee0bec0d585c906be0104547805394fe22fc53e404185f60544556883f159d00160d58004805306ac02585e117c605e401481ab009617841af84ec807312b43fe402da2e21a5c0164013800614fc57580a3002617740068595057600e402083930995010637a80a305765ab400185dd05464aa43f7854b0aba5c946fb933f061e4e9c3a340398dea000c575853f01460aec2ca800d05221fbc3e787470dea028c15d829125520a3400185dd0eee17fc49d817b2686213c01b40138bba004437a800302d22bac0518039051a0a442ca82bb00260d6401d40138b2a2bac05181690e8e004c11f403b8d0616140b5403980062bac37a87cd000200e4145803b030643a201dc03b1ef6099c7b6403b83fa1c0c01d904d04ce3f3201dc05b0dbd00e600181690dea00e44b387ea80731bd4001801115d605a401487f3007216742d785b10d5a1fbc7cb84c50f221a0c3a38471015659b40c681bd07ea0ce432140398dea000c0088aeb01460aec01bc5dd07ba1fba016ceb722e241a408290e2805306ac0d98029005a00c63f882fb151e2ca4a5596b7159d00b601487f11c6e38cc2e488f7036606ac2f782fb005a2a1c54183ff03765aa432f87c914f900b60d982fb0fe2012c2f08007269e52ac5624029835606e4002c04b0bc22f8a000c02d0002) (ReplayFast.packedGroup 6 0x32400380dd00d630140688d5c80d7019406e806b19a24b2457a40c980ca03740db8af4811306ac60281b3170e34fc1828d5c80d7019406e8d5f01ca0d5403280dd00d60224602406b81ca019406e918f0b1201aa044c00b00ca1c0c0ba81ab034a034c0648ded0a0203ca035c00703662e1a032c0e500ca445c094406580ca1e4c08e8c0080cb04540d98b8301de002c08a81b3170604cc50785c902521e5c2ee87b9011205ec1c78349059e4a146a5850d0aee17144eb8185025a15e4271855f081201ac32a8535062e01943be411580161c0c072880325c6333408a83690732458209fc36912f504a609481b715e504a608e8d5b000e0344601411d8016069c381811d01921404094880322e904a62c3817511c2069c561835101c9049e09b836d0bed0496260899d25664f2a08ac0e51ab60d54666410b91d61c62064c007145235940644105834e2bc206ec0e5020a042c06e8c01199a05cc08a80071726356a08ac11501bb042c08280e501ba06cc09296bf17b90496072930f16ba0d444bf410b81ca042c06e81b3036e041454180e502434c3c17d410b8216001c08ac1b715e1042e0828c010f9a03942f0819700ae34ec6ad8d5506be1d9a082c0e50356069c06e8af081df03948c78ccc81cf0d7400040e58016340400580e5000e03bc68180e7034a2dac2b797171172230c4728cfe81df002c67f8d010016039c07280072a760bfc65c934918f1039e0058beb01ca001c0688cfe81cb002c0db8ad481bb001c06e80d10216001a06ec0e52d7e001c06e8ac301ce0e3405f95e11a7a0322073c56d01ce0dbca818af281cf053464940e5800e03440d3810a81bb065407280dd2d7e333a072c14d000d03760588bff034e2bba058c00b022202c406681050ffa03bc00381a50722000c07286f701ce5e0c6a387b10daa03742a6859d2b1e0052058c10501622bca082c115020a047e0d38af2820b04540888104822b002c0888c03019a22f42ac9441150503be0778057000e042c02b811181a2001a077c05701de001a058c057000e02c44f680ef000e015c05889ed01a2042e0a68c028163015c0d380b081df034460240b1800e034406a8c0280af35740588057019f06bc578405798022e0c1b880071bbe2c1448d87d70d9e0de4648805715e201c469d96c7116a066c05f87a50552312a058cd5d000e02c40d28b8302e232449648af081630d7c6ad4007801633ec0588cc901de2ff40678d4f000e34dc03881bc81df354400580b1199203bc0ca8d4f19f604160bd80c3019903be00581951a9e33ec0778c8d1aa2359406640ef8016354c67d836f1aa2354c06780ef1a9d033e0d78aec8163354400580b117fa33ec1b4966f1a9d02c60058cfb0162354c6a88195019e353a058c00b19f65afc6a740718162041403840b1832e24cc0588d4e80e3065c0bd81af16fe173c05c8193023201c2082c19709e2000c1c980230dea05dc08289710d8243ba038cd5300e23542058c19501a206bc0038b7f016204148c78cc9000e34dc2e7817b03260464a5692ed10e65af2082c00b06e20da41b68d531992499c64640f38016245c8ba40d59802033606680d501e62fec005876b17fa0534602974f181222dc5e692972eb2499c5ee40f381aa03345fe814d180a177428685cd01e60d9408296cf025615ec3b08c09179a1e5c96d905e820b002c06680d5166606f406680d517fa1c6445c812101e60d942e6850d029a301407c80ffaa762f7207cc17b0a6a02e40c940f397fa03cc0288b3281e706bc54140d5819a033c0d280d51aa603bc1b5836f199232349648aec81df24a45bf40d5819e06940a68a15142e03545c340e78ed654049e38b8681bb05346a640cf834a033406780dd034e039ca9d8aec81d3002c401803481cf0d7c3b680e30f4e1ee493f8cc881c7002c9329337282903763e68c8d169a26e44db80d58e3222dc94b97c906be1b32067c00b05ea0bfc4338cc912a20c941af876d226e44d440181a72b0251b400940cd835606dc54140cb8d760002064c0c91a8206dc57440c981922fe40d38ae8819303446a240c78e5e1cc404540bda1c63a6c20c90e08177106c7a740b580161ee43fe8014816302e40db8d3b13ea34da04cc53f2c5e2baa048d079083641ca046c0030029022e8b58ec1083245d203cc00b0379019e0ba843680bb002c9b9405b8d764a5202bc37112020eb2028c35f2571010e0058320806f09b413a853f09ee4884876873b021203dc225403381220234000401f80160dc43fe801f1b5200a61af8034803f03441b88b2100160dc40f9817b1b3e001c6b985cf06ca06bc05c8ba9032604cc08c9583105e215c94b800b0b9e05ec05c81930232367c3fe8da106be1db417887c5230e0b1c35880672451002e0da800a802b0074028400b8052002c00a83c10786007a005c00b0052015a005c029006e1c1c0dc800b294e010c0c680290372002ca5282b300661a4402d938f11b5016eab8926d07d654e2019c029006e06e400594a5008609ec1598277006654e44118047057213ec47c9156808b1b043bb82e4806f00dc021c029169d00de0148037037206340c480432b02236a021c00b068a01141a64037837200a402d80030d460c9c96a8043006d016e1e28c311c36571202bc1b9001605ec1de8c312b8a01746f3818d00a2)))) (q (q (ReplayFast.packedGroup 6 0x2b3c0bd975301022cac3d4800924de2d24358876115fe00442e78d1b021614ac0c680928343066c0a78b29163a1c64460887713922a9c45a9215009a049459192cb151e05d49cf8583017e0204595836b0341066e594812516462c740a782fb02622cac0d28a8f2ea6070a092c1c7151e2c740cd82fb0ade1c0c0928105037a4b8c0df41c78e06049458e814f038e2aec0828b2925c6070a0e3c19b0e060bd408281bc83371c0c58e814f16520694547819b03871624567419b824a041459481a5151e2c8c0a792e3024e2aea092cb2b163a053c09281311651049659580cf163a2c8c0a7814b037a066c58584c1024a06ec9e58acf017e22d41c68753151d066e067814b033606f20ddc4c1093e06ea0dfcacf029e49943d38b2906aa1adc94a41bd85f6053c58e8abb037a087c56741bd957606f403c814f037e0b2c59541bf86de011489e41bd85f62aec58e8079037a0e4456741bd843e053a0ddc8b5279503f685490ab0832105c74690ad2c3a1cbc57580fd146106e6001967c80731d1c14a8a588017002c01c41578016055a041c00b0105036e00580da82bb002c0ae41b580160a920d8c00b0a610136005804c8353002c0ec404f8016013a0cfc00b04b1066e0058dec80db002c0364139801604e20ccc00b0635065e00589a88323002c3e5418b80162f8a0c1c00b2671060600587ec82ff002c869417d8016499a0bcc00b114d05be0058b3882db002c162416b801622f20b2c00b178d058e005961e82bf002cb0a415b80160c8a0a9c00b128105460058bec829f002c570414980162aba096c00b158104a60058adc823f002c540411d80162b8a08ac00b153104460058ade820b002c40140ff801634ba079c00b1a1903be0058b7681cb002c66140dd801632fa06ac00b0655034e00587fa819f002c40040cd80162fba061c00b17e103060058bda8153002c5f9409980162cc203ec00b1a5101a60058d228097002c662401790b2106c00b404580160c9200dc01b0b4216b42d385b30006011424291f32a4a05ec8a24045800647cc00d817b014d0036001801b0b6201a402581db00fa14fc575847b008a1b9c3a3968d07c61deca23800c808b011437a86b280fb01a402581db0036121431c86bf008a5492034c169090a0302025c01b0b62012c35f806923e6511c005868f002501a60bd801a8097006c02586c10c8218f431983f10132003403e84dc8097006c0228025090a47cc575404581521bd40344025a3e6549200dd1f30016009400880c30e6e030438f86bf0c72006c02580450c0600e405a87fd03e21f7c16140c3802247cc001801c802347cc01280108037002c01281db003613c423c816f0a7d006e01281db0036000c022cdb70a7e0c44240401b800600940ed878b0c72012c061800b2a4a091c00d80c10f1616ac2d2859f246a012c00e871f0ffa00e43da87df058607dc215800b0cf6496402240c98e5e01d2061c0b518ed020600587fc804b47cc01284850006012c57580a3016a328a012c00b090a11d423d804709063294061854f0a261434066859504b603240e580a3001a05bc012944f010255f2064c0c301920336286843b1d95032624281010b29030e2428475090616d48f980031bd502c61b08000811310fc00340858016200c58782ed299e5712038ca7d195e29fa035d571000d019626396932b961f9202bc9690e6a0c2a003c057000e333c003806502ea01c4035805701ca030c0668ccc800f021403281ab000e54ec0824085823e01960388c0300e2300403880e500d6019406a85ef000e015c07f406580d60194072807117fe05d46aa80c301a501c60328071010a001c0688d54810b01c40328d5701ca015c66581b32d6e2552038c071000e03445788071000e015c04280d11999021603881af000e03446ad80e506d201c400391b1170501c60db800480d701c40358085000d01c606e80e500d6001c0d98b8700ae463c668406b81ba357c06e806b01ca015c668918f170e1ebc6d389070ec25b3c6a6406b81ba357c06e8c051aba06945c3805719a203947de80cd1aca325202bc0c901ca022405880570112001c06480e500d60d8405887b915e2069c60080711a761aec0679717252a22d42cb92152d82470c64840cf8112032407280b1000e15bc2b18b831b72352a065c6c906c2032a064c0651aaa033c03280e50192034e0668d56819f019406e8d5902f603240618bfe81930444044c1b70112019457740898016012c06e953d0111021606e80c880d703940588d5a80cb02140698c0101ca02140678bdd02f601ac3dc80650e06300c06a86b706c2059400089b30d91034e005806b0e0606ac06988030595034e0d38ac3019f03bc06781ab000d033e06780d315e5033e07280ef01a6033c7de81a514d103be06980851505034e06981a7010a300c04281a7019e03947de81af1665033e0328085179a069c0328ab0810b01940428ab101a60194077808581ca021417e80f3019e2e0a042c0070366021400381b714d1021604280e5000e06dc56196b715e5021600381b3010a03ce072836d026e0ab42fb83ad0b1a356a042c007036e0212077c0d1192101ae06e8af500d6034e0db8006819306ac602406b81ba2bd406e806b034e3012035c0dd00d606bc5c3406b81ba03940328c951abe0d7c5ad406580ca) (q (ReplayFast.packedGroup 6 0x42021c08f2772010a047c2fb011e014c049408f802206ac04740d58802001a021c01100a604740be86290085023e0358079023a4d24038c62900e2010a035c1b3034a32ea011c11d029615d4011806b163e01e4bd581c50a122cb41cd93490c52046c8b0915f01c614a42dd81050dea4aa4a319251096a444c580406b823a06ac0298a9123fe2cb2011c11d004601ac0d5805315220dc4596406b82f60d942ba814b12c62c7c03c97ab028a068c0e29349165a523447d8c5f259e036406f93cb255a15e425e806b1601008e08e8ad10c520dac5968053004601c62c180e8809b346c8284043809a010c011805d8ec201e4b6781c50ed632ea026c023009a01c4029c00500a62c92026c1b305f600142f08043009e25340268a7b15261e14b578d12809b013c00285e1129a06cc17d80230ec2219455593a502324bac63440438356010c0d280d50229010e02681a505f605d401187610086054c094811d00da16f43b5939f1062071406c80df0c2a001a021c1a5009a010c06a800305524342021c1a50086023c082805c811f05d40a2817f273e1e5c0c1404d80461db455440498af2064429597b1008e0122021c39d0722013c0928397073a542402781a506ca0bec02185e1000a253415793791a25010e1cb8043073a0452011c023034a049c09180db011e04ac04782fb024e036c2ba81792799008e093808f0246036c011804302565ac454682fd06da24cc4a6804d2251008e093812301b6023c011812bad621a9a011c1b3024e036c047812b004624cc545836d2e8d008e09380db011e15b49388a8d152619a4349836506ce008c53f412b8f9a0dbcba3894d05fa2a32093c123011e2a540938aab025629ec17e878f154606cc17d412b834a048c54a808f024e2aac1b782fb0086539c8948391152d049e04780db154a048c54a812714f606ac0d283b315460bec54f84c1274249dc9e54127952a0bf41b68aa30366013402191288247036c04781230366049c552816d055a03548684127824606cc0d580db01aa44d418a8779225e19a454680631649048e06d808f0246049c0958797030204cc0ba8145034a060c9cf413381b6023c09196b1053904ae0678034824f0d941cb83992e8e253459384d91519048e09180db01aa041489b412382462a8a092ca9726462aaa091c0d1034a29ea088ca9105fa2c7a06dc0db02b644d408887790b9a2f5c09592db1f4d045604091368223001406d815b226e44d404086f500f20e74954925116c6004a06dc0050006036c06a9135226e01e40409351283a168cac0823a81b700140d280db02225d4c56580d114fd04460d2800502222a2c549937d152104460478005003e59bc08884d9165904460028b1e81b70694047800501b60c4c5458a930ada4e4a06dc1a5000a0e64b60859f0f6a261c3bc915f06d23354548408f809e023c0028129023a15b403697530bc604b2047c06d009e1e5c08a81110cd217740478e31226a45ec06a8691027a06cc2c0938b0852065c8b9408f822a04443348315225e036c06a402382f61bec011816d190205e412390e5011e43aa058c6b70161034e93a844d0751018e056804f06be06cc17d8133000a0044069876d00c6461a056c005001e06540088071015a04440368797024a0f32056c071002206cc17d8133015a018e0d982fb0aee0044b7b93d32cde048c1b2849100c61844a31922926d5049600285e1002204440c5806d0cce1eb4003406383660bec2bb800500225adc09184910c2253840318acc82470d7c2ba8119031a52b45ce935d105e242415388570f8a2e8417940ad83660bec9758119031a52b441792ed10ae4a5c439835f0f8a0ebc17986b1054e073c29f40718eda0042031c06300e206ac53f4071802201c40d59329152501c60d9804d028d018e0d982fb0b92001400896b700c607142bb8d9315a6013409386b706c22ab4250800080c706ccb3882fa80a701340d581b3023a2a44029814715a1014e0d982fb023a0044a708053157a0b3c03194ad25da21ccb9a40638232048c2e281c480a704741b6858d2d7901360d982fb009a0e740298a91231e0e4c5684053809a00441ce839900c60d941c9966f0b9206cc17d83cb00e207142bb805280e317dc038406383660bec0028a8d164a5adc1c98acc809b0474002811103660bec008839d07320e4c08f8149025a01340038b5f081501360d982fb0b9215f4a348de5185d00460268b2b00c60e640568acf002206cc0a3814e815b013459580630f2e00440d982fb000a2c8c2e485d912ba053c0d5838f151e2ca4a70813306be4a1416781c50a1a17140c281190b72001c2b993c280c72aec00880051646053c0d58a8f024e2ca2026c01100c600440d9804d05f5024e0a58078809b053c4ad80ad00562ca201dc1a505f5004658e814f1652004455d803b159e3ef417d81a5165200ec56787af00222aec0268b1d029e2a3ca1c83730b2220e412a9297063900ee0a78b1d165201340088abb01262cac01d82fb1b7207142b181a529c62a3a01dc14f163a2ca402680111576024c595817b024a2c8c4ae814b0ade04d45ad8719151e22e44608395232e4bb443b86f502aa27241d792e100de2a9c153828d190200ec0da8240812705c40984011963a2ca42de804d024a2c8c0a7819b0ade1c6445b92970342) (ReplayFast.packedGroup 6 0xbe0bd818f005e18f42ed4039801600b400791f3006f0024a969624801700b400380212442002c0454021800e003c1f9809b0042107497c82f8805b040c007402187e6000401080bc8023001c0078001017a099c00892b71cdd00460008007017a099c01280110135009695b800e801706dc00780b90e06001c0078023000205a4012873b0e4a1a0c33e80bd0016099c12a80fd006e00b480d8ef1225500b6000800f083238ac714809b043200b424a80ec806f099c0fe8e6f043203ac01d40258086003e002800f000201340128039000e015c176805d2e6600dc39d80bb1e950176022800f020a0bb202bc039000e00940078001009a00cc05e841904da3d2a01cc00f00720094004853f1c02383a01cc00509ee13d40744025818a003e01c9525004a018c6d98063000e00e402b813b001e017420d805e80c7009400284eb09ee1b2202bc025000a03dc0128731000a015c27a8035007254940b381a880af009439888ee804b00e4a9291f3004a00e4a92971910d10096012803900ae1b2202fce5504a63a3202ecf4b04a642a202bc72f161d009600480250073017401c8057001218e44ea4057800a00e407484ef0d9100e602e80050072017c27b8057000e0054910800c80bf043c14a874a8073017400287350012006c01c405d8d464b5402e8007000a1a8c02f85cb05de1a1c11b405f8c5e1cc427586c680bb017420686a325aa006c397922100e90176351800d25a9015e23c87310e6a13a44b4800680a71f74067404f82060012007ce9b001e4392026ce9b04da3952024c4f7000900e608780390c72231a022c1b7000900ee73f8ebd1d6e0dec72e40278576033a011c0fb0202008c013804515d6376c1278189031e48d401d404583b6010e0818008804f040401180b70086487401340438d4600ee05c8103031e002429b83fb0a922582013c0b30172029c2ca817b036e03ac0c68103031e00ec06782491bd616543a386f70085008e05c96250046009c05396250172009c6f58595039602cc05b81b7035e0624075818d0206063c124803b019e1c94021849311aa1bbc02f8e150ab6055c08b4043816a028201dc39301f2067458a83fc804f1cbc31795fc80472bac6ed824f03121cbc31789e48043026c13380118832406a007c41b21c100360638056801310fc1858006800b001417d8011001a06cc00780090046034453e805d1811004e1aa9498801b00240d98a8b001e2adc09b800d06da008c1af802101a5003e00680230022002400282fb0366003c5458013078e2c82009c00505f606cc0078011001200340118a8b00ba004c565835506d205ccb354013800a0bec0d9817c801f0044004800505f606cc02e800d004603442de856d2e2e009c45b9297258605f453f40058012052c03c80050022008c9e381c500c60034011876d00122e14546400d8012008c027811f002200340d982fb278e02b40e2400d8022002408f80d10251002600482f500da06ac0118009001a003c56588670021003e00481a505f604d401180110f12261400781a502c206ac00482fb004653cc01d400d801e00340b080230012069417d882d02321784009803b80860712009c023034a4b7417d400d834a0bec00480230e3222e4461882d02323ef4007800d159a0044a5493a1081601240e2400d85f604d42b7871911724bb40aa88c3116e222441681191f7a17840ba801129524e84b3181c50ec217342958191015e00343b08e81000e2b14a16945d00261f04237400f8012008c44981ab16420bfc00840098046003c0a4835f03562adc01d8abf001204c201dc03b001e008c0d58ab700221db4ba7953b034a22e455682fb11860e548e286f5120900ee011800f035600ec3538149156e0ab408540098046004455b974f118221dc0a483af054e22e446188b5256215b455f80812a1200249f9969f0d621c4c367865f1f41010e0ba85df0f72465c4eb86ad02d6152c24884c4801f010c027802306be06ac0218081001e05d49cf80df01b2069402685cd0af206444e7808d01d1010e0ba939f0356238402180710021010e0ba939f11c204b40d58129004654ec0084023802204740218b2d00462c7c032930f0885008e032814b00a6008c02240498ec23a04003402380862cb408e80652d562a440a281750bc2052c4b180231a365afc3b085cd15a20e3406c80df0091014e029806585f606cc0334053808601ac592806502ea2cb408e81ab163e014c1b78abd273e02fc0dd8c5e80a701940218b2d00d606ac58f8b2500220474bc788ed00a60eb438b8c9b15a101ae0328043023a0014001808121ba44dc1d1913d072218a2033cb1f00ca0654021802702390196548801100862cb408e806b0241014e1c881ab019e44f2021c04300a62c7c08e808f05f6090c0498a9107662c34029839d02ea2c7c04782fb0ade010c55e8963023a465c1238083164a066426082ad0d9e0a549e5806500ce22e458092ed26220292041c05301262a448cb82cb0106254416383b3161a2c7c04782fb0ade010c55e86f502d64b84008854b0f02037c14680db116a22e442d88c325da4e14b3193df2a0e1d8432f935300de04647328aa91866090206dc56f12c6323c8df92ad096a12f40e28b0107da001a049c043157a014c58f811d05fa0042047c043157a047402981a50222))) (q (ReplayFast.packedGroup 6 0x21c006800300ea004400c848d03b618cc02281eb075628c40bb80cf00f90066008800d00ea000c04385cf25aa3ddc31786a10706122c02f81db003a023a008c00d00ea000c00380870062004413e924312ea18e400d40118b9e021c0068003000e01d4018845b003225cc022808300fe02240208277020a0044769803710c6008416a81c08033001c31c81db13aa0062018c48d03b6014200ec3d913aa3ddc73980312b4e057c0ea401b80fe0102006c087008a003400e8084801f0bb44ba95c4801b021c00680770b9e064c43487650126006c04d400d810e173c007819310d205ec00d91f30019003e043809f065e003c0378045010e173c04a848b19ba486c01e82a307260202050c143005a105cae1400f810e0cbc0478249013e0254b8c82c9001d027e062848c813727545874095803611cc31c80870b9e235c4ea91bd00490076043808d0006006c434848d0e3e5c6400e40938c7218cc015404d80c6013203ec00313aa074a00cc1f900321c2cadf407796f60bb202cc0870a7d01460d681ef075626ea025c393003d010e31d9606808301040218088805f0cb4047402b8e0a1d1c0034029a7b2001a011c59d1955007e022801f005600a200fc09f0046007c0368bc88053027c00f8c730047011403e401f8096008c66b809f003e024c02c802f2d8e22dc94b80292d8201446794029809600a202cc04b003e2034014c007005233ca025c04b005e0344049809f00da012c017801f0aea008c5f38bdf2e2e22dc94b816f00a31e9c5a4404b803e012c4068006809700a4011806d19b246245f340298052007a011c09500da01dc04385e1003e00a4003808d004605ba015c0d1005d007e015804b012a00ac67b8093005633ccb55801e8057027c015806d008a026c017402b80560114028402b99ea276c4ef809300da00ac5f24051829a00ba014c051013e01b45f286b700b21c0c01491ed008a05ba02cc093023244e43b68b9d2ec5014604f804500a2028408c80588143024c47e802e80632754018409f812a039403680d1018101ce039856b099219ac45c888525da108c98d409b98d62fa2032c0d500ca12c2049c093012b0114017409380ae01b4669409181aa12c437b8006811f06c4004407d80fa01b45f3802f05fa33cc03ec35f00da00bc02b807d165e05c45f2898d13221b345f3407d80ae00bc5ad927116c901ae001800680b347b40b7402f805e015c5b0402f80da00bc663808719ce2f8406e809f00122194675807f010a20fc2c18c6e805f01b45f080dd186e015c5b08ce7013e0aa4017405180e20142014c01f00da021c0358bde803f01b45f3400780da00a400f805900f90016003800480cb0194002406380c60012046c4f10009022e2778004810f02e4002408381ea001203fc107000901ee084800480f3035c0024075856a0012038c0fb000901be078800480db069c002406b88b6032a033c16100fd001e275800680cb137c0034063810e001a02fc431000d007e00281b700c6017c353802900b2001400f8933020a4b8c676836923620d1a031c02900b2368a02fc005036e00a4499805712aa01761ae8b5a80b3001406881b7126500a60148045126500a601485e1020901461b08008803f007c2f0894c803f24cc02e80590ade5c5c45c88c3003e30b44728c28803f017c02e893300b2007c028405f80ba24cc02c856f2e2e22e4461829b11ca01f202cc05d00be018c02c833680c7017c2cc829a80bf24cc02f80c301a201f202fc05d1266016461681411851016649980d100b2369202ec959126501661b8937700a21662014c0c3005230aa02bc1af000901563818104809b043c002404790da079413482511e29003e21f80070012003c023804d08323a841318e74809b1b0c879400f887e001c004804d00aa10742f6800e80ab123c004404d882e106c0ef4049805a106c0ee800904c609a4726402d809200b44f98f2880933d2c80d826521c100f601e828b00c248a40898612807300e40044047a066098c87b40418012010421f81df000e106c74882572059010e0048043008e106481782572175011e4f880088087061c004403f86a6002201bc0091cb609bc73d4035806a00dc01f90e080770efc01f88d11e9d00e604a825f05b900de01a803f04ea43d201acf291eb609ac7a5402f801201bc46c402d84d209bc7fb402782ba03fa012caeb2a4a1a7c35086070bfe0b6c6ed80588047006c66e40219cc23e2420d8f8a80230244743400fa1e2106c87b400daa4a14fc90d86a311ad002e0868004801300140048003006a06dc08240098016003c00483fb0a1a2dcc24280470d920ba400680110a6e1cbc343962500290046007800b001201245b9400d8c72151c2aa8405092e260a004c00b001e001444080050016003c006800709ee5ecc01b952d0012497c00a400b800a002c016800f0172008491080250011002e00780b9005a002c01a81b702ca00442009669019d0046016800f001600d40598023036e004421d802f00f6009c076402fa3e608bc00440118b2a2bac3fa802700b1002e016800f0016006c008808b002a00dc0034011805a002c00d8009001e008ca968010801700b4007800b005e1d243a38687004500be007803915d6028c6f58595001600b40b4830d05d65ed437880ab005e0024340805509a9) (q (ReplayFast.packedGroup 5 0x377c582800b12361f5c3678021002e01e403280010026006c09f80750031007600385e1231e017400e800a8013001c004400d800e015c0064007800e0092008c01100065bba000c0730001000e00180310001008636b8000803f1ae4000401b8006315200bc0031ac500560018d7080271324000401180aa0002007c00301e500360018b8e8017000c64c40098006303a003c003000200c40584005800635ea000c04500da0004004836306ba009a000c06b000200140038043008a020400a4007800a01ac03892a10a7d0016031807100de01ec002800700d614fc0088014800f000c03d807100de018c002800b00d608b400395e514b1001e001806b2cca383a002c00300d6001411882170056599414f4005800601ac29f95250d461b2c002809301410006037807100f601ac00680010096006c01082a10546056400f8061044a07ec04980a100c50006022806d000e003c0098001005d004e066918900d1003e003806b0076011402b806d007e01ec03780010026003c612923d121e21dc4e48bc100c612dc6098029002e0cbc011400f80da003c1b487af247a170c48192150a72596cb108b91088e00a2003c025007e000c012804500ae01b40038c0b231e2e22003c00300de01ec012803b00ae01b40168007181d00b6001836901a22e348d88d76804b000c022806d033d0006001803b00da01ac03d806f0026130c25c804d012200dc1a980010a7e009400a95250072025c12580112b861b2c049802d178a11747778f251b8208345df812f18b1000602181db0002118401a40138006011c0a196650065001e001803f00d600f459a87190ade230400988770d62272429f8033177a58740318007134900f62de923d0d760384486801301224b3c2b782610bd100de001804500ae01b401b80a9019a02640a887af06b615bc02d40378006011402b806d033e00dc01391890d7601a44d080ee807701140368071001200fc01b40078372001a00ac015000d00e60648006803f05dc00f4037865a04e2018c7030d9100961968c7680431bec00f401d82fa007a00dc01f2ea6001a00cc8ab003d005e196921a80231c7c003400d8dea001a005c6eb000d001634180068007000c005807b009e00340028009002214fcae1847900910046001804f011a002c03d8009001a0014008801908f2533c00b4019802200e420d91f30069004609d94cf0075003e4c78c24801b0044001808b011a003431a85cf010e00644ba800f14b210f40b18053240e25e40bd84ce803358740048635036205ec033809d019e0bb2006c011001a0162008c00b0005003631780c90d8a275401240038b9e) (ReplayFast.packedGroup 1 0x280010006007c0734005808a01b40008011004d0006003800f00da0114000800700290006006800700120074002837106f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37705 : (runProg 6 (evenMask 217) (s37705,get4 s37705 0) p37705).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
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
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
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
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1609 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4477 := (m.poolC true [26, 35] [16] 0 0 (by decide))
  have Z4479 := (m.poolC true [26, 35] [32] 0 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4589 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [35, 62] [16] 0 0 (by decide))
  have Z4619 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [37, 59] [16] 0 0 (by decide))
  have Z4639 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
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
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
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
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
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
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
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
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6561 := (m.poolC false [27, 57] [40] 0 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h26 h28 h64 h78 h80 h87 h90 h94 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37705 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3315 u124 124),Z7432,(R u1 Z3 1)⟩,⟨Z992,Z4586,Z992,Z992⟩,⟨(R u107 Z1815 107),(R Z5282 u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2508 113),(R Z6414 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z177,Z3639,Z7567,Z177⟩,⟨(R u87 Z1180 87),(R Z4774 u8 8),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1986,Z5667,Z1986,Z1986⟩,⟨Z2666,Z6800,Z2666,Z2666⟩⟩,⟨⟨(R u80 Z393 80),Z3868,Z7678,(R u80 Z393 80)⟩,⟨Z1387,(R (R Z4881 u8 8) u126 126),Z1387,Z1387⟩,⟨Z2100,(R Z5759 u126 126),Z2100,Z2100⟩,⟨Z2834,Z6947,Z2834,Z2834⟩⟩,⟨⟨(R u109 Z660 109),(R Z4112 u124 124),(R Z7792 u94 94),(R u109 Z660 109)⟩,⟨(R u87 Z1600 87),Z5025,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u107 Z2277 107),Z5849,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z2999,(R Z7133 u28 28),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3373,(R Z7457 u94 94),(R u65 Z31 65)⟩,⟨Z1023,(R Z4637 u124 124),Z1023,Z1023⟩,⟨Z1859,Z5303,Z1859,Z1859⟩,⟨(R u49 Z2525 49),(R Z6554 u28 28),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3715,(R Z7593 u28 28),(R u65 Z225 65)⟩,⟨(R u87 Z1198 87),(R Z4793 u8 8),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2021,Z5694,Z2021,Z2021⟩,⟨(R u113 Z2713 113),Z6824,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z474,(R Z3962 u124 124),Z7708,Z474⟩,⟨(R Z1460 u90 90),(R Z4897 u8 8),(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨Z2200,Z5779,Z2200,Z2200⟩,⟨Z2869,Z6971,Z2869,Z2869⟩⟩,⟨⟨(R u80 Z758 80),Z4234,(R Z7836 u64 64),(R u80 Z758 80)⟩,⟨Z1625,Z5046,Z1625,Z1625⟩,⟨(R u109 Z2317 109),(R Z5868 u126 126),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R (R Z3075 u28 28) u64 64),(R Z7228 u28 28),(R (R Z3075 u28 28) u64 64),(R (R Z3075 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3498,Z7484,(R u65 Z65 65)⟩,⟨Z1040,Z4695,Z1040,Z1040⟩,⟨Z1887,(R Z5380 u126 126),Z1887,Z1887⟩,⟨(R u113 Z2558 113),Z6658,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z315,Z3764,Z7623,Z315⟩,⟨Z1246,(R Z4849 u8 8),Z1246,Z1246⟩,⟨Z2057,Z5713,Z2057,Z2057⟩,⟨Z2772,(R (R Z6855 u64 64) u94 94),Z2772,Z2772⟩⟩,⟨⟨(R u107 Z554 107),(R Z4010 u8 8),(R Z7750 u28 28),(R u107 Z554 107)⟩,⟨Z1509,(R Z4935 u126 126),Z1509,Z1509⟩,⟨(R u43 Z2224 43),Z5797,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2886,(R Z6997 u28 28),Z2886,Z2886⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4496,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u80 Z1670 80),Z5203,(R u80 Z1670 80),(R u80 Z1670 80)⟩,⟨(R u45 Z2335 45),(R Z6065 u94 94),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3176,(R Z7282 u64 64),Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3578,(R Z7527 u28 28),(R u65 Z117 65)⟩,⟨(R u22 Z1105 22),(R Z4735 u8 8),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1955,(R Z5410 u126 126),Z1955,Z1955⟩,⟨Z2639,(R Z6747 u64 64),Z2639,Z2639⟩⟩,⟨⟨Z344,Z3823,(R Z7653 u94 94),Z344⟩,⟨(R u26 Z1314 26),(R (R Z4865 u8 8) u124 124),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨Z2083,(R Z5741 u126 126),Z2083,Z2083⟩,⟨(R Z2810 u23 23),Z6905,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z605,(R (R Z4040 u8 8) u124 124),(R (R Z7775 u64 64) u94 94),Z605⟩,⟨(R u22 Z1534 22),Z5007,(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨Z2242,Z5819,Z2242,Z2242⟩,⟨Z2946,Z7027,Z2946,Z2946⟩⟩,⟨⟨Z936,(R Z4544 u124 124),Z936,Z936⟩,⟨Z1756,Z5263,Z1756,Z1756⟩,⟨Z2435,Z6306,Z2435,Z2435⟩,⟨Z3242,(R Z7414 u94 94),Z3242,Z3242⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3319,Z7442,(R u65 Z19 65)⟩,⟨Z999,Z4600,Z999,Z999⟩,⟨(R u107 Z1828 107),Z5286,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2512 113),(R Z6446 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z187,Z3672,Z7571,Z187⟩,⟨(R u87 Z1184 87),(R Z4778 u8 8),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1990,Z5671,Z1990,Z1990⟩,⟨(R Z2675 u124 124),Z6806,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R u80 Z397 80),Z3876,Z7682,(R u80 Z397 80)⟩,⟨Z1394,(R Z4885 u8 8),Z1394,Z1394⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5764,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2844,Z6959,Z2844,Z2844⟩⟩,⟨⟨(R u80 (R u78 Z699 78) 80),Z4206,(R Z7807 u64 64),(R u80 (R u78 Z699 78) 80)⟩,⟨(R u87 Z1607 87),Z5031,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2300 45),(R Z5854 u124 124),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u43 Z3009 43),(R Z7157 u64 64),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3388,Z7464,(R u1 Z36 1)⟩,⟨Z1027,Z4652,Z1027,Z1027⟩,⟨Z1869,(R Z5307 u124 124),Z1869,Z1869⟩,⟨(R u49 Z2529 49),(R Z6578 u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3722,(R Z7598 u94 94),(R u65 Z237 65)⟩,⟨(R u22 Z1212 22),(R (R Z4797 u8 8) u126 126),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2035,(R Z5699 u124 124),Z2035,Z2035⟩,⟨(R u113 Z2720 113),(R (R Z6839 u28 28) u94 94),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u78 Z496 78),(R Z3976 u8 8),(R (R Z7733 u28 28) u94 94),(R u78 Z496 78)⟩,⟨(R Z1464 u124 124),(R (R (R Z4901 u8 8) u124 124) u126 126),(R Z1464 u124 124),(R Z1464 u124 124)⟩,⟨Z2204,(R Z5783 u124 124),Z2204,Z2204⟩,⟨Z2874,Z6975,Z2874,Z2874⟩⟩,⟨⟨(R u80 (R u78 Z806 78) 80),(R Z4244 u124 124),(R Z7842 u64 64),(R u80 (R u78 Z806 78) 80)⟩,⟨(R (R (R Z1648 u16 16) u28 28) u64 64),Z5050,(R (R (R Z1648 u16 16) u28 28) u64 64),(R (R (R Z1648 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2322 109),(R (R Z5872 u124 124) u126 126),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3108 45),(R Z7239 u94 94),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3505,(R Z7491 u28 28),(R u65 Z69 65)⟩,⟨(R u87 Z1083 87),(R Z4702 u126 126),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1892 45),Z5386,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u49 Z2579 49),(R Z6698 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3773,(R Z7629 u64 64),(R (R Z324 u8 8) u23 23)⟩,⟨(R u26 Z1255 26),(R Z4853 u8 8),(R u26 Z1255 26),(R u26 Z1255 26)⟩,⟨Z2066,Z5720,Z2066,Z2066⟩,⟨(R (R Z2784 u86 86) u126 126),Z6871,(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨Z559,(R Z4016 u8 8),(R Z7757 u28 28),Z559⟩,⟨(R Z1515 u94 94),Z4991,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2228 107),Z5802,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2890,(R Z7001 u94 94),Z2890,Z2890⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4514,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5247,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6078,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3182 u64 64),Z7399,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3609,(R Z7533 u94 94),(R u65 Z128 65)⟩,⟨(R u22 Z1109 22),(R Z4742 u8 8),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1964,(R Z5417 u126 126),Z1964,Z1964⟩,⟨Z2646,Z6780,Z2646,Z2646⟩⟩,⟨⟨Z380,Z3829,(R Z7657 u94 94),Z380⟩,⟨(R u26 Z1324 26),(R Z4869 u8 8),(R u26 Z1324 26),(R u26 Z1324 26)⟩,⟨Z2087,(R Z5745 u126 126),Z2087,Z2087⟩,⟨Z2816,Z6933,Z2816,Z2816⟩⟩,⟨⟨Z611,(R Z4045 u8 8),(R Z7780 u94 94),Z611⟩,⟨Z1575,Z5011,Z1575,Z1575⟩,⟨(R u43 Z2246 43),(R Z5825 u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u26 Z2956 26),(R Z7033 u64 64),(R u26 Z2956 26),(R u26 Z2956 26)⟩⟩,⟨⟨Z960,Z4556,Z960,Z960⟩,⟨Z1771,Z5267,Z1771,Z1771⟩,⟨(R (R Z2459 u16 16) u64 64),Z6334,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3260,Z7419,Z3260,Z3260⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,(R Z7448 u28 28),(R u65 Z23 65)⟩,⟨Z1008,(R Z4612 u124 124),Z1008,Z1008⟩,⟨Z1840,Z5291,Z1840,Z1840⟩,⟨(R u113 Z2517 113),Z6470,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z191,Z3684,Z7575,Z191⟩,⟨(R u87 Z1188 87),(R (R Z4782 u8 8) u126 126),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1994,(R Z5677 u124 124),Z1994,Z1994⟩,⟨(R Z2679 u124 124),Z6812,(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u1 Z414 1),Z3880,(R (R Z7688 u28 28) u94 94),(R u1 Z414 1)⟩,⟨Z1408,(R Z4889 u8 8),Z1408,Z1408⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5770,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,Z6963,Z2852,Z2852⟩⟩,⟨⟨(R u78 Z715 78),Z4211,(R Z7822 u64 64),(R u78 Z715 78)⟩,⟨(R u87 Z1612 87),Z5037,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u45 Z2308 45),(R Z5858 u126 126),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u107 Z3037 107),(R Z7192 u28 28),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3434,(R Z7473 u64 64),(R u1 Z41 1)⟩,⟨Z1031,Z4672,Z1031,Z1031⟩,⟨Z1879,(R Z5312 u126 126),Z1879,Z1879⟩,⟨(R u113 Z2550 113),(R Z6594 u94 94),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3739,(R Z7602 u94 94),(R (R Z269 u8 8) u14 14)⟩,⟨(R (R Z1226 u8 8) u23 23),(R Z4840 u8 8),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,⟨Z2047,(R Z5703 u126 126),Z2047,Z2047⟩,⟨Z2734,(R Z6846 u28 28),Z2734,Z2734⟩⟩,⟨⟨Z512,(R Z3984 u8 8),(R (R Z7737 u28 28) u94 94),Z512⟩,⟨Z1468,Z4927,Z1468,Z1468⟩,⟨(R u43 Z2213 43),(R Z5787 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2878,Z6980,Z2878,Z2878⟩⟩,⟨⟨(R u80 (R u78 Z815 78) 80),Z4252,(R Z7847 u64 64),(R u80 (R u78 Z815 78) 80)⟩,⟨Z1656,(R (R Z5054 u124 124) u126 126),Z1656,Z1656⟩,⟨(R u109 Z2326 109),Z6012,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3117 45),(R Z7253 u28 28),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨Z88,Z3545,Z7506,Z88⟩,⟨(R u22 Z1097 22),(R Z4712 u124 124),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u109 Z1924 109),Z5392,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2604 113),Z6719,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z333,Z3795,(R (R Z7643 u28 28) u94 94),Z333⟩,⟨Z1296,(R (R Z4857 u8 8) u126 126),Z1296,Z1296⟩,⟨(R Z2074 u8 8),Z5724,(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2789,(R Z6880 u64 64),Z2789,Z2789⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R Z4030 u8 8),(R (R Z7762 u28 28) u64 64),(R (R Z588 u16 16) u28 28)⟩,⟨(R u26 Z1520 26),Z4997,(R u26 Z1520 26),(R u26 Z1520 26)⟩,⟨(R u107 Z2233 107),(R Z5809 u126 126),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u49 Z2895 49),(R Z7005 u94 94),(R u49 Z2895 49),(R u49 Z2895 49)⟩⟩,⟨⟨(R u26 (R u22 Z894 22) 26),Z4530,(R u26 (R u22 Z894 22) 26),(R u26 (R u22 Z894 22) 26)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5253,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6190,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3226,Z7404,Z3226,Z3226⟩⟩⟩,⟨⟨⟨Z150,Z3615,(R (R Z7538 u64 64) u94 94),Z150⟩,⟨(R u22 Z1113 22),(R Z4746 u8 8),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1973,Z5659,Z1973,Z1973⟩,⟨Z2650,Z6786,Z2650,Z2650⟩⟩,⟨⟨(R u80 Z384 80),Z3854,Z7667,(R u80 Z384 80)⟩,⟨(R (R u26 Z1330 26) u28 28),(R (R Z4873 u8 8) u124 124),(R (R u26 Z1330 26) u28 28),(R (R u26 Z1330 26) u28 28)⟩,⟨Z2091,Z5749,Z2091,Z2091⟩,⟨(R u87 Z2820 87),Z6938,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u45 Z633 45),Z4054,(R Z7784 u94 94),(R u45 Z633 45)⟩,⟨Z1582,Z5015,Z1582,Z1582⟩,⟨(R u43 Z2250 43),(R Z5830 u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u26 Z2964 26),(R Z7081 u64 64),(R u26 Z2964 26),(R u26 Z2964 26)⟩⟩,⟨⟨(R u87 Z969 87),Z4568,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1776,Z5273,Z1776,Z1776⟩,⟨(R u80 Z2480 80),(R Z6348 u64 64),(R u80 Z2480 80),(R u80 Z2480 80)⟩,⟨Z3298,(R Z7424 u28 28),Z3298,Z3298⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3353,(R Z7453 u94 94),(R u65 Z27 65)⟩,⟨Z1019,Z4626,Z1019,Z1019⟩,⟨Z1850,Z5299,Z1850,Z1850⟩,⟨(R u113 Z2521 113),(R Z6490 u64 64),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3696,Z7584,(R u1 Z195 1)⟩,⟨(R u87 Z1193 87),(R Z4789 u8 8),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2006,(R Z5685 u126 126),Z2006,Z2006⟩,⟨(R u49 Z2688 49),(R Z6819 u28 28),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z459,Z3884,(R (R Z7696 u28 28) u64 64),Z459⟩,⟨Z1412,(R Z4893 u8 8),Z1412,Z1412⟩,⟨Z2176,Z5775,Z2176,Z2176⟩,⟨(R Z2861 u64 64),Z6967,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z747 u16 16),Z4220,(R Z7832 u64 64),(R Z747 u16 16)⟩,⟨(R u87 Z1616 87),Z5042,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 Z2312 45),(R Z5864 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u107 Z3045 107),Z7203,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3462,Z7479,(R u1 Z45 1)⟩,⟨Z1035,(R Z4688 u126 126),Z1035,Z1035⟩,⟨Z1883,(R Z5371 u126 126),Z1883,Z1883⟩,⟨(R u113 Z2554 113),(R (R Z6600 u64 64) u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z288 78),Z3760,Z7612,(R u78 Z288 78)⟩,⟨(R u87 Z1235 87),(R Z4845 u8 8),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2051,Z5708,Z2051,Z2051⟩,⟨(R u22 Z2750 22),(R Z6851 u94 94),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4004 u8 8),(R Z7744 u28 28),(R u107 Z542 107)⟩,⟨Z1490,Z4931,Z1490,Z1490⟩,⟨(R u43 Z2218 43),Z5792,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2882,(R (R Z6992 u28 28) u94 94),Z2882,Z2882⟩⟩,⟨⟨(R u80 (R u78 Z819 78) 80),Z4479,(R u80 (R u78 Z819 78) 80),(R u80 (R u78 Z819 78) 80)⟩,⟨Z1660,Z5198,Z1660,Z1660⟩,⟨(R u45 Z2330 45),Z6052,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3147 109),(R Z7263 u94 94),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3566,(R Z7511 u64 64),(R u1 Z92 1)⟩,⟨(R u22 Z1101 22),(R Z4728 u124 124),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1939,(R Z5401 u126 126),Z1939,Z1939⟩,⟨(R u113 Z2616 113),Z6727,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u87 Z340 87),Z3816,(R Z7649 u28 28),(R u87 Z340 87)⟩,⟨(R Z1305 u90 90),(R Z4861 u8 8),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2079,(R Z5730 u126 126),Z2079,Z2079⟩,⟨Z2801,(R Z6891 u28 28),Z2801,Z2801⟩⟩,⟨⟨(R u80 Z597 80),(R Z4036 u8 8),(R (R Z7767 u28 28) u64 64),(R u80 Z597 80)⟩,⟨(R u26 Z1526 26),Z5001,(R u26 Z1526 26),(R u26 Z1526 26)⟩,⟨(R u107 Z2238 107),Z5813,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u113 Z2924 113),Z7012,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R Z931 u86 86) u90 90),Z4540,(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨Z1743,Z5257,Z1743,Z1743⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6298,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3236 u64 64),Z7408,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3620,(R Z7560 u64 64),(R Z164 u8 8)⟩,⟨(R u87 Z1176 87),(R Z4750 u8 8),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1981,Z5663,Z1981,Z1981⟩,⟨Z2654,Z6790,Z2654,Z2654⟩⟩,⟨⟨Z389,Z3861,Z7674,Z389⟩,⟨Z1377,(R Z4877 u8 8),Z1377,Z1377⟩,⟨Z2096,Z5754,Z2096,Z2096⟩,⟨(R u87 Z2828 87),Z6942,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4088,(R Z7788 u94 94),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1591,(R Z5019 u126 126),Z1591,Z1591⟩,⟨(R u107 Z2270 107),(R Z5836 u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(R Z7108 u28 28),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z982,(R Z4578 u124 124),Z982,Z982⟩,⟨Z1781,Z5278,Z1781,Z1781⟩,⟨(R u49 Z2495 49),Z6402,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R (R Z3311 u124 124) u126 126),Z7428,(R (R Z3311 u124 124) u126 126),(R (R Z3311 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3316 u124 124) u126 126),(R Z7433 u64 64),(R u1 Z4 1)⟩,⟨Z993,Z4588,Z993,Z993⟩,⟨(R u107 Z1818 107),(R Z5283 u126 126),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2509 113),(R Z6416 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z183,Z3641,(R Z7568 u28 28),Z183⟩,⟨(R u87 Z1181 87),(R Z4775 u8 8),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1987,Z5668,Z1987,Z1987⟩,⟨Z2667,Z6801,Z2667,Z2667⟩⟩,⟨⟨(R u80 Z394 80),Z3873,Z7679,(R u80 Z394 80)⟩,⟨Z1388,(R Z4882 u8 8),Z1388,Z1388⟩,⟨Z2101,Z5760,Z2101,Z2101⟩,⟨Z2840,(R Z6949 u28 28),Z2840,Z2840⟩⟩,⟨⟨(R u109 Z663 109),(R Z4114 u126 126),(R (R Z7793 u64 64) u94 94),(R u109 Z663 109)⟩,⟨Z1602,(R Z5026 u124 124),Z1602,Z1602⟩,⟨(R Z2294 u124 124),(R Z5851 u124 124),(R Z2294 u124 124),(R Z2294 u124 124)⟩,⟨(R u43 Z3002 43),(R (R Z7136 u28 28) u64 64),(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3375,(R Z7458 u94 94),(R u65 Z32 65)⟩,⟨Z1024,(R Z4639 u124 124),Z1024,Z1024⟩,⟨Z1862,(R Z5304 u124 124),Z1862,Z1862⟩,⟨(R u49 Z2526 49),(R Z6561 u28 28),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3716,(R Z7595 u28 28),(R u65 Z226 65)⟩,⟨(R u87 Z1199 87),(R Z4794 u8 8),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2022,(R Z5696 u126 126),Z2022,Z2022⟩,⟨(R u113 Z2714 113),Z6825,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z3973 u8 8),(R Z7722 u64 64),(R u26 Z475 26)⟩,⟨(R (R Z1461 u90 90) u124 124),(R (R Z4898 u8 8) u124 124),(R (R Z1461 u90 90) u124 124),(R (R Z1461 u90 90) u124 124)⟩,⟨Z2201,(R Z5780 u124 124),Z2201,Z2201⟩,⟨Z2870,(R Z6972 u28 28),Z2870,Z2870⟩⟩,⟨⟨Z776,Z4236,Z7837,Z776⟩,⟨Z1627,Z5047,Z1627,Z1627⟩,⟨(R u109 Z2319 109),(R (R Z5869 u124 124) u126 126),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3077 u28 28) u64 64),(R Z7229 u94 94),(R (R Z3077 u28 28) u64 64),(R (R Z3077 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3500,(R Z7485 u64 64),(R u65 Z66 65)⟩,⟨Z1041,Z4696,Z1041,Z1041⟩,⟨Z1888,Z5381,Z1888,Z1888⟩,⟨Z2574,(R Z6669 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z318,Z3765,(R Z7626 u64 64),Z318⟩,⟨Z1247,(R Z4850 u8 8),Z1247,Z1247⟩,⟨Z2060,(R Z5714 u124 124),Z2060,Z2060⟩,⟨(R Z2781 u126 126),Z6863,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4011 u8 8),(R (R Z7753 u28 28) u64 64),(R u107 Z556 107)⟩,⟨Z1510,Z4936,Z1510,Z1510⟩,⟨(R u43 Z2225 43),Z5798,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2887,(R Z6998 u28 28),Z2887,Z2887⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4504 u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u80 Z1671 80),Z5204,(R u80 Z1671 80),(R u80 Z1671 80)⟩,⟨(R u45 Z2337 45),(R Z6066 u94 94),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R Z7289 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R Z7529 u28 28),(R u65 Z118 65)⟩,⟨(R u22 Z1106 22),(R Z4739 u8 8),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1956,Z5411,Z1956,Z1956⟩,⟨Z2642,(R Z6755 u94 94),Z2642,Z2642⟩⟩,⟨⟨(R u87 Z345 87),Z3824,(R Z7654 u94 94),(R u87 Z345 87)⟩,⟨(R u26 Z1315 26),(R (R Z4866 u8 8) u126 126),(R u26 Z1315 26),(R u26 Z1315 26)⟩,⟨Z2084,Z5742,Z2084,Z2084⟩,⟨(R Z2811 u23 23),(R Z6907 u28 28),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u80 Z608 80),(R (R Z4042 u8 8) u126 126),(R Z7776 u94 94),(R u80 Z608 80)⟩,⟨(R u26 (R u22 Z1537 22) 26),Z5008,(R u26 (R u22 Z1537 22) 26),(R u26 (R u22 Z1537 22) 26)⟩,⟨(R u43 Z2243 43),(R Z5821 u126 126),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2947,(R Z7030 u64 64),Z2947,Z2947⟩⟩,⟨⟨(R Z957 u23 23),(R Z4546 u126 126),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1768,Z5264,Z1768,Z1768⟩,⟨(R Z2456 u64 64),(R Z6314 u94 94),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3246,Z7415,Z3246,Z3246⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,(R Z7443 u64 64),(R u65 Z20 65)⟩,⟨Z1001,Z4604,Z1001,Z1001⟩,⟨Z1833,Z5287,Z1833,Z1833⟩,⟨(R u113 Z2513 113),(R Z6448 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z188,Z3677,Z7572,Z188⟩,⟨(R u87 Z1185 87),(R Z4779 u8 8),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1991,Z5674,Z1991,Z1991⟩,⟨(R Z2676 u124 124),(R Z6808 u28 28),(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z398,Z3877,Z7683,Z398⟩,⟨Z1395,(R (R Z4886 u8 8) u124 124),Z1395,Z1395⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5765 u124 124),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2846,Z6960,Z2846,Z2846⟩⟩,⟨⟨(R u78 Z702 78),Z4208,(R Z7814 u64 64),(R u78 Z702 78)⟩,⟨(R u87 Z1609 87),Z5032,(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2301 45),(R Z5855 u126 126),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u43 Z3011 43),(R Z7166 u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3390,(R Z7467 u64 64),(R u1 Z37 1)⟩,⟨Z1028,Z4656,Z1028,Z1028⟩,⟨Z1870,(R Z5308 u126 126),Z1870,Z1870⟩,⟨(R u49 Z2530 49),(R Z6580 u94 94),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3724,(R Z7599 u94 94),(R u65 Z239 65)⟩,⟨(R u22 Z1214 22),(R Z4798 u8 8),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2043,(R Z5700 u126 126),Z2043,Z2043⟩,⟨(R u113 Z2725 113),(R Z6842 u28 28),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u78 Z498 78),(R Z3981 u8 8),(R (R Z7734 u28 28) u94 94),(R u78 Z498 78)⟩,⟨(R (R Z1465 u90 90) u124 124),(R (R Z4902 u8 8) u124 124),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨Z2206,(R Z5784 u126 126),Z2206,Z2206⟩,⟨Z2875,Z6976,Z2875,Z2875⟩⟩,⟨⟨(R u80 (R u78 Z807 78) 80),(R Z4246 u126 126),Z7843,(R u80 (R u78 Z807 78) 80)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5051 u124 124),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u109 Z2323 109),Z5972,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3111 45),Z7246,(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3506,(R Z7502 u28 28),(R u65 Z70 65)⟩,⟨(R u87 Z1084 87),(R Z4704 u126 126),(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨(R u45 Z1898 45),(R Z5387 u124 124),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2588 49),(R Z6700 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3774,(R Z7632 u64 64),(R (R Z325 u8 8) u23 23)⟩,⟨(R u26 Z1258 26),(R Z4854 u8 8),(R u26 Z1258 26),(R u26 Z1258 26)⟩,⟨Z2070,Z5721,Z2070,Z2070⟩,⟨(R (R Z2785 u86 86) u126 126),Z6872,(R (R Z2785 u86 86) u126 126),(R (R Z2785 u86 86) u126 126)⟩⟩,⟨⟨Z565,(R Z4019 u8 8),(R (R Z7758 u28 28) u64 64),Z565⟩,⟨(R Z1516 u94 94),Z4992,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2229 107),(R Z5804 u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2891,(R Z7002 u94 94),Z2891,Z2891⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4520,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5248,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u109 Z2360 109),Z6086,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3184 u64 64),(R Z7401 u28 28),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3610,(R Z7534 u94 94),(R u65 Z130 65)⟩,⟨(R u22 Z1110 22),(R Z4743 u8 8),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1965,Z5653,Z1965,Z1965⟩,⟨Z2647,Z6781,Z2647,Z2647⟩⟩,⟨⟨(R u80 Z381 80),Z3830,(R Z7658 u94 94),(R u80 Z381 80)⟩,⟨(R u26 Z1325 26),(R Z4870 u8 8),(R u26 Z1325 26),(R u26 Z1325 26)⟩,⟨Z2088,Z5746,Z2088,Z2088⟩,⟨(R u87 Z2817 87),Z6934,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z615,(R Z4046 u8 8),(R (R Z7781 u64 64) u94 94),Z615⟩,⟨Z1576,Z5012,Z1576,Z1576⟩,⟨(R u43 Z2247 43),(R Z5826 u126 126),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2958,Z7069,Z2958,Z2958⟩⟩,⟨⟨(R Z962 u23 23),Z4560,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1772,Z5268,Z1772,Z1772⟩,⟨(R (R Z2460 u16 16) u64 64),Z6336,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3261,Z7420,Z3261,Z3261⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3339,(R Z7449 u28 28),(R u65 Z24 65)⟩,⟨Z1016,(R Z4616 u126 126),Z1016,Z1016⟩,⟨Z1843,Z5293,Z1843,Z1843⟩,⟨(R u113 Z2518 113),Z6478,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z192,Z3690,Z7576,Z192⟩,⟨(R u87 Z1189 87),(R Z4783 u8 8),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1995,(R Z5678 u126 126),Z1995,Z1995⟩,⟨(R Z2680 u124 124),Z6813,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R Z7690 u28 28),(R u65 Z440 65)⟩,⟨Z1409,(R Z4890 u8 8),Z1409,Z1409⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5771 u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,Z6964,Z2853,Z2853⟩⟩,⟨⟨(R (R u78 Z722 78) u94 94),Z4212,(R Z7826 u64 64),(R (R u78 Z722 78) u94 94)⟩,⟨(R u87 Z1613 87),(R Z5039 u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u45 Z2309 45),(R Z5861 u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3041 107),(R Z7193 u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3437,Z7474,(R u1 Z42 1)⟩,⟨Z1032,Z4676,Z1032,Z1032⟩,⟨Z1880,Z5353,Z1880,Z1880⟩,⟨(R u113 Z2551 113),(R (R Z6597 u64 64) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z275 78),Z3756,(R Z7603 u94 94),(R u78 Z275 78)⟩,⟨(R u87 Z1232 87),(R Z4841 u8 8),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2048,Z5704,Z2048,Z2048⟩,⟨Z2742,(R (R Z6847 u28 28) u64 64),Z2742,Z2742⟩⟩,⟨⟨(R u43 Z519 43),(R Z3986 u8 8),(R (R Z7738 u28 28) u94 94),(R u43 Z519 43)⟩,⟨Z1471,Z4928,Z1471,Z1471⟩,⟨(R u43 Z2214 43),(R Z5788 u126 126),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2879,(R Z6981 u64 64),Z2879,Z2879⟩⟩,⟨⟨(R u80 (R u78 Z816 78) 80),(R Z4304 u124 124),(R Z7848 u64 64),(R u80 (R u78 Z816 78) 80)⟩,⟨(R u80 Z1657 80),(R Z5055 u124 124),(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨(R u109 Z2327 109),(R Z6028 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3121 45),(R Z7255 u28 28),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3547,Z7507,(R u1 Z89 1)⟩,⟨(R u22 Z1098 22),(R Z4716 u126 126),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u109 Z1925 109),Z5393,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2605 113),(R Z6721 u28 28),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3799,(R Z7646 u28 28),(R u87 Z334 87)⟩,⟨(R Z1301 u90 90),(R Z4858 u8 8),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2076,Z5727,Z2076,Z2076⟩,⟨Z2790,(R Z6882 u64 64),Z2790,Z2790⟩⟩,⟨⟨(R Z589 u28 28),(R Z4031 u8 8),(R Z7763 u28 28),(R Z589 u28 28)⟩,⟨(R u22 Z1521 22),Z4998,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 Z2234 107),Z5810,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u49 Z2902 49),(R Z7006 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u22 Z895 22),Z4532,(R u22 Z895 22),(R u22 Z895 22)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5254,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6198 u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3232 u64 64),Z7405,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨Z161,Z3616,(R Z7551 u64 64),Z161⟩,⟨(R u22 Z1114 22),(R Z4747 u8 8),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1975,(R Z5660 u124 124),Z1975,Z1975⟩,⟨Z2651,Z6787,Z2651,Z2651⟩⟩,⟨⟨Z385,Z3858,Z7668,Z385⟩,⟨(R (R u26 Z1333 26) u28 28),(R (R Z4874 u8 8) u126 126),(R (R u26 Z1333 26) u28 28),(R (R u26 Z1333 26) u28 28)⟩,⟨Z2092,(R (R Z5750 u124 124) u126 126),Z2092,Z2092⟩,⟨Z2821,Z6939,Z2821,Z2821⟩⟩,⟨⟨(R u45 Z634 45),Z4056,(R Z7785 u94 94),(R u45 Z634 45)⟩,⟨Z1584,Z5016,Z1584,Z1584⟩,⟨(R u43 Z2251 43),Z5831,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u26 Z2965 26),(R Z7097 u28 28),(R u26 Z2965 26),(R u26 Z2965 26)⟩⟩,⟨⟨Z970,Z4570,Z970,Z970⟩,⟨Z1778,(R Z5275 u126 126),Z1778,Z1778⟩,⟨(R u80 Z2481 80),Z6356,(R u80 Z2481 80),(R u80 Z2481 80)⟩,⟨Z3299,(R Z7425 u94 94),Z3299,Z3299⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7454 u94 94),(R u65 Z28 65)⟩,⟨Z1020,Z4628,Z1020,Z1020⟩,⟨Z1853,(R Z5300 u124 124),Z1853,Z1853⟩,⟨Z2522,(R Z6492 u64 64),Z2522,Z2522⟩⟩,⟨⟨(R u1 Z200 1),Z3708,(R (R Z7588 u28 28) u94 94),(R u1 Z200 1)⟩,⟨(R u87 Z1195 87),(R Z4790 u8 8),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2017,Z5687,Z2017,Z2017⟩,⟨(R u49 Z2694 49),(R Z6820 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u26 Z462 26),Z3885,(R Z7701 u94 94),(R u26 Z462 26)⟩,⟨Z1444,(R Z4894 u8 8),Z1444,Z1444⟩,⟨Z2177,(R Z5776 u124 124),Z2177,Z2177⟩,⟨(R Z2864 u64 64),Z6968,(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4224,Z7833,(R Z748 u16 16)⟩,⟨Z1617,Z5043,Z1617,Z1617⟩,⟨(R u109 Z2314 109),Z5865,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3047 u124 124),Z7215,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,Z7480,(R u65 Z62 65)⟩,⟨Z1036,Z4690,Z1036,Z1036⟩,⟨Z1884,Z5372,Z1884,Z1884⟩,⟨(R u113 Z2555 113),Z6630,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u78 Z291 78),Z3761,Z7613,(R u78 Z291 78)⟩,⟨(R u87 Z1236 87),(R (R Z4846 u8 8) u124 124),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2052,Z5709,Z2052,Z2052⟩,⟨(R u22 Z2754 22),(R Z6852 u94 94),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4006 u8 8),(R Z7746 u28 28),(R u107 Z547 107)⟩,⟨Z1503,Z4932,Z1503,Z1503⟩,⟨(R u43 Z2221 43),(R Z5793 u124 124),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2883,(R Z6994 u28 28),Z2883,Z2883⟩⟩,⟨⟨(R u80 Z822 80),Z4480,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨(R u80 Z1661 80),Z5199,(R u80 Z1661 80),(R u80 Z1661 80)⟩,⟨(R u45 Z2331 45),Z6054,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3150 109),(R (R Z7264 u64 64) u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,(R (R Z7522 u28 28) u94 94),(R u1 Z100 1)⟩,⟨(R u22 Z1102 22),(R Z4730 u126 126),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1943,(R Z5406 u126 126),Z1943,Z1943⟩,⟨(R u113 Z2617 113),(R Z6730 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z341,Z3818,(R Z7650 u28 28),Z341⟩,⟨Z1306,(R Z4862 u8 8),Z1306,Z1306⟩,⟨Z2080,Z5731,Z2080,Z2080⟩,⟨Z2804,(R Z6892 u94 94),Z2804,Z2804⟩⟩,⟨⟨Z599,(R (R Z4037 u8 8) u124 124),(R (R Z7768 u28 28) u64 64),Z599⟩,⟨(R u22 Z1528 22),Z5002,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u107 Z2239 107),(R (R Z5814 u124 124) u126 126),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u113 Z2928 113),Z7018,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z932 u86 86),(R Z4541 u124 124),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1744,Z5258,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6300,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3238,(R Z7410 u64 64),Z3238,Z3238⟩⟩⟩,⟨⟨⟨Z165,Z3632,Z7562,Z165⟩,⟨(R u87 Z1177 87),(R Z4768 u8 8),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1982,Z5664,Z1982,Z1982⟩,⟨Z2660,(R Z6792 u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u80 Z390 80),Z3863,Z7675,(R u80 Z390 80)⟩,⟨Z1378,(R Z4878 u8 8),Z1378,Z1378⟩,⟨Z2097,Z5756,Z2097,Z2097⟩,⟨(R u87 Z2831 87),Z6943,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z4096,(R Z7789 u94 94),(R u109 (R u78 Z654 78) 109)⟩,⟨(R Z1594 u23 23),Z5020,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u107 Z2272 107),(R Z5837 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R (R Z2996 u90 90) u124 124),(R Z7109 u94 94),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z986,(R Z4580 u124 124),Z986,Z986⟩,⟨Z1782,Z5279,Z1782,Z1782⟩,⟨(R u49 Z2505 49),Z6404,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R (R Z3312 u124 124) u126 126),Z7429,(R (R Z3312 u124 124) u126 126),(R (R Z3312 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R Z7434 u28 28),(R u1 Z8 1)⟩,⟨Z995,Z4589,Z995,Z995⟩,⟨(R u107 Z1819 107),Z5284,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2510 113),Z6434,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z185,Z3654,(R Z7569 u94 94),Z185⟩,⟨(R u87 Z1182 87),(R Z4776 u8 8),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1988,(R Z5669 u124 124),Z1988,Z1988⟩,⟨Z2670,Z6803,Z2670,Z2670⟩⟩,⟨⟨Z395,Z3874,Z7680,Z395⟩,⟨Z1389,(R Z4883 u8 8),Z1389,Z1389⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5762,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2841,(R Z6950 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u109 Z664 109),(R Z4116 u126 126),(R (R Z7795 u64 64) u94 94),(R u109 Z664 109)⟩,⟨(R u87 Z1603 87),(R Z5027 u126 126),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2298 45),(R Z5852 u126 126),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3005 43),(R Z7141 u94 94),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3382,(R Z7459 u94 94),(R u65 Z34 65)⟩,⟨Z1025,(R Z4640 u124 124),Z1025,Z1025⟩,⟨Z1866,(R Z5305 u126 126),Z1866,Z1866⟩,⟨(R u49 Z2527 49),(R Z6562 u28 28),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3718,(R (R Z7596 u28 28) u64 64),(R u65 Z227 65)⟩,⟨(R u87 Z1200 87),(R Z4795 u8 8),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2025,Z5697,Z2025,Z2025⟩,⟨(R u113 Z2718 113),(R Z6828 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u78 Z486 78),(R Z3974 u8 8),(R Z7729 u64 64),(R u78 Z486 78)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z4899 u8 8) u126 126),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨Z2202,(R Z5781 u126 126),Z2202,Z2202⟩,⟨Z2871,(R Z6973 u94 94),Z2871,Z2871⟩⟩,⟨⟨(R u80 (R u78 Z804 78) 80),Z4240,Z7838,(R u80 (R u78 Z804 78) 80)⟩,⟨(R (R Z1646 u16 16) u28 28),(R Z5048 u124 124),(R (R Z1646 u16 16) u28 28),(R (R Z1646 u16 16) u28 28)⟩,⟨(R u109 Z2320 109),(R Z5870 u124 124),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3078 u28 28) u64 64),Z7234,(R (R Z3078 u28 28) u64 64),(R (R Z3078 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3501,(R Z7487 u64 64),(R u65 Z67 65)⟩,⟨(R Z1068 u23 23),(R Z4698 u124 124),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1889,Z5382,Z1889,Z1889⟩,⟨(R u49 Z2576 49),(R Z6672 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3767,Z7627,(R (R Z321 u8 8) u23 23)⟩,⟨(R Z1253 u86 86),(R Z4851 u8 8),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2061,(R Z5715 u126 126),Z2061,Z2061⟩,⟨(R (R Z2782 u86 86) u126 126),Z6869,(R (R Z2782 u86 86) u126 126),(R (R Z2782 u86 86) u126 126)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4012 u8 8),(R Z7754 u28 28),(R u107 Z557 107)⟩,⟨(R Z1513 u94 94),Z4947,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2226 107),(R Z5799 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2888,(R Z6999 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4506 u126 126),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R Z1673 u94 94),(R Z5206 u126 126),(R Z1673 u94 94),(R Z1673 u94 94)⟩,⟨(R u109 Z2356 109),(R Z6068 u94 94),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3180 u64 64),(R Z7292 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R (R Z7530 u28 28) u64 64),(R u65 Z125 65)⟩,⟨(R u22 Z1107 22),(R Z4740 u8 8),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1959,(R Z5413 u126 126),Z1959,Z1959⟩,⟨Z2643,Z6758,Z2643,Z2643⟩⟩,⟨⟨(R u87 Z346 87),Z3825,(R Z7655 u94 94),(R u87 Z346 87)⟩,⟨(R u26 Z1316 26),(R Z4867 u8 8),(R u26 Z1316 26),(R u26 Z1316 26)⟩,⟨Z2085,Z5743,Z2085,Z2085⟩,⟨(R Z2812 u23 23),(R Z6908 u94 94),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u80 Z609 80),(R (R Z4043 u8 8) u126 126),(R Z7777 u94 94),(R u80 Z609 80)⟩,⟨Z1572,(R Z5009 u124 124),Z1572,Z1572⟩,⟨(R u43 Z2244 43),Z5822,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2952,Z7031,Z2952,Z2952⟩⟩,⟨⟨(R Z958 u23 23),(R Z4548 u126 126),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1769,(R Z5265 u124 124),Z1769,Z1769⟩,⟨(R Z2457 u16 16),(R Z6316 u94 94),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3252,Z7417,Z3252,Z3252⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,(R (R Z7444 u28 28) u94 94),(R u65 Z21 65)⟩,⟨Z1002,Z4608,Z1002,Z1002⟩,⟨Z1837,(R Z5289 u124 124),Z1837,Z1837⟩,⟨(R u113 Z2515 113),(R Z6458 u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z189,Z3680,Z7573,Z189⟩,⟨(R u87 Z1186 87),(R Z4780 u8 8),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1992,Z5675,Z1992,Z1992⟩,⟨Z2677,(R Z6809 u94 94),Z2677,Z2677⟩⟩,⟨⟨(R u80 Z399 80),Z3878,(R Z7684 u64 64),(R u80 Z399 80)⟩,⟨Z1397,(R (R Z4887 u8 8) u126 126),Z1397,Z1397⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5766 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z6961 u28 28),Z2847,Z2847⟩⟩,⟨⟨(R u80 (R u78 Z708 78) 80),Z4209,Z7818,(R u80 (R u78 Z708 78) 80)⟩,⟨Z1610,(R Z5033 u124 124),Z1610,Z1610⟩,⟨(R u45 Z2306 45),Z5856,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u43 Z3016 43),(R Z7169 u64 64),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3432,Z7468,(R u1 Z38 1)⟩,⟨Z1029,(R Z4664 u124 124),Z1029,Z1029⟩,⟨Z1876,Z5309,Z1876,Z1876⟩,⟨(R u49 Z2532 49),(R Z6586 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z244,Z3733,(R Z7600 u94 94),Z244⟩,⟨(R u22 Z1216 22),(R Z4838 u8 8),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2044,Z5701,Z2044,Z2044⟩,⟨(R u113 Z2726 113),(R Z6843 u28 28),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u78 Z503 78),(R Z3982 u8 8),(R (R Z7735 u28 28) u94 94),(R u78 Z503 78)⟩,⟨Z1466,(R (R Z4903 u8 8) u126 126),Z1466,Z1466⟩,⟨(R u43 Z2210 43),Z5785,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2876,Z6977,Z2876,Z2876⟩⟩,⟨⟨(R u80 Z811 80),(R Z4248 u126 126),Z7844,(R u80 Z811 80)⟩,⟨(R (R (R Z1650 u16 16) u28 28) u64 64),(R Z5052 u126 126),(R (R (R Z1650 u16 16) u28 28) u64 64),(R (R (R Z1650 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2324 109),Z5976,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3113 45),(R Z7247 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3517,(R Z7503 u94 94),(R u65 Z71 65)⟩,⟨(R Z1093 u86 86),Z4706,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u45 Z1899 45),(R Z5388 u126 126),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2602 113),Z6716,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u87 Z329 87),Z3793,(R Z7633 u28 28),(R u87 Z329 87)⟩,⟨Z1292,(R Z4855 u8 8),Z1292,Z1292⟩,⟨(R Z2072 u8 8),(R Z5722 u124 124),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨(R (R Z2786 u86 86) u126 126),(R Z6873 u64 64),(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z567,(R Z4020 u8 8),(R Z7759 u28 28),Z567⟩,⟨(R Z1517 u94 94),Z4993,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2230 107),Z5806,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2892,(R Z7003 u94 94),Z2892,Z2892⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4524,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5249,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6098 u64 64),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3211,(R Z7402 u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z139,Z3613,(R Z7535 u94 94),Z139⟩,⟨(R u22 Z1111 22),(R Z4744 u8 8),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1967,Z5657,Z1967,Z1967⟩,⟨Z2648,(R Z6783 u28 28),Z2648,Z2648⟩⟩,⟨⟨Z382,Z3831,(R (R Z7659 u64 64) u94 94),Z382⟩,⟨(R u26 Z1326 26),(R Z4871 u8 8),(R u26 Z1326 26),(R u26 Z1326 26)⟩,⟨Z2089,(R Z5747 u124 124),Z2089,Z2089⟩,⟨Z2818,(R Z6936 u28 28),Z2818,Z2818⟩⟩,⟨⟨Z618,(R Z4047 u8 8),(R Z7782 u94 94),Z618⟩,⟨Z1578,Z5013,Z1578,Z1578⟩,⟨(R u43 Z2248 43),Z5828,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u26 Z2959 26),(R Z7073 u94 94),(R u26 Z2959 26),(R u26 Z2959 26)⟩⟩,⟨⟨(R u87 Z967 87),Z4564,(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1774,Z5269,Z1774,Z1774⟩,⟨(R u80 Z2477 80),(R Z6345 u64 64),(R u80 Z2477 80),(R u80 Z2477 80)⟩,⟨Z3262,(R Z7422 u64 64),Z3262,Z3262⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3351,(R Z7451 u28 28),(R u65 Z25 65)⟩,⟨Z1017,Z4617,Z1017,Z1017⟩,⟨Z1847,(R Z5296 u126 126),Z1847,Z1847⟩,⟨(R u113 Z2519 113),Z6480,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z193,Z3691,(R Z7577 u64 64),Z193⟩,⟨(R u87 Z1190 87),(R Z4787 u8 8),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1996,Z5679,Z1996,Z1996⟩,⟨Z2681,Z6814,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z449 65),Z3882,(R Z7693 u28 28),(R u65 Z449 65)⟩,⟨Z1410,(R (R Z4891 u8 8) u124 124),Z1410,Z1410⟩,⟨Z2155,(R Z5772 u126 126),Z2155,Z2155⟩,⟨Z2856,Z6965,Z2856,Z2856⟩⟩,⟨⟨Z724,Z4214,(R Z7829 u64 64),Z724⟩,⟨Z1614,(R Z5040 u126 126),Z1614,Z1614⟩,⟨(R u45 Z2310 45),(R Z5862 u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3042 107),Z7200,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3439,Z7475,(R u1 Z43 1)⟩,⟨Z1033,Z4680,Z1033,Z1033⟩,⟨Z1881,Z5363,Z1881,Z1881⟩,⟨(R u113 Z2552 113),(R (R Z6598 u64 64) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u78 Z282 78),Z3758,(R (R Z7604 u64 64) u94 94),(R u78 Z282 78)⟩,⟨(R u87 Z1233 87),(R Z4843 u8 8),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2049,(R (R Z5705 u124 124) u126 126),Z2049,Z2049⟩,⟨Z2748,(R Z6849 u94 94),Z2748,Z2748⟩⟩,⟨⟨(R u43 Z522 43),(R Z3987 u8 8),(R (R Z7739 u28 28) u94 94),(R u43 Z522 43)⟩,⟨Z1477,Z4929,Z1477,Z1477⟩,⟨(R u43 Z2216 43),Z5789,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2880,(R Z6982 u28 28),Z2880,Z2880⟩⟩,⟨⟨(R u80 (R u78 Z817 78) 80),(R Z4308 u126 126),(R Z7850 u64 64),(R u80 (R u78 Z817 78) 80)⟩,⟨Z1658,(R Z5056 u126 126),Z1658,Z1658⟩,⟨(R u109 Z2328 109),Z6042,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3143 109),(R (R Z7256 u28 28) u64 64),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3550,Z7508,(R u1 Z90 1)⟩,⟨(R u22 Z1099 22),(R (R Z4724 u124 124) u126 126),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u109 Z1930 109),(R Z5395 u126 126),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2613 113),(R Z6722 u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z335,Z3800,(R Z7647 u28 28),Z335⟩,⟨(R Z1302 u90 90),(R Z4859 u8 8),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2077,Z5728,Z2077,Z2077⟩,⟨Z2793,(R Z6883 u64 64),Z2793,Z2793⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R Z4032 u8 8),(R Z7764 u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨Z1523,(R Z4999 u124 124),Z1523,Z1523⟩,⟨(R u107 Z2235 107),(R Z5811 u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2916,(R Z7007 u94 94),Z2916,Z2916⟩⟩,⟨⟨(R u26 (R u22 Z900 22) 26),Z4534,(R u26 (R u22 Z900 22) 26),(R u26 (R u22 Z900 22) 26)⟩,⟨Z1731,(R Z5255 u124 124),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6218,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3234 u64 64),Z7406,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3618,Z7552,(R Z162 u8 8)⟩,⟨(R u22 Z1115 22),(R (R Z4748 u8 8) u124 124),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1976,(R Z5661 u126 126),Z1976,Z1976⟩,⟨Z2652,Z6788,Z2652,Z2652⟩⟩,⟨⟨(R u80 Z387 80),Z3859,Z7669,(R u80 Z387 80)⟩,⟨Z1360,(R Z4875 u8 8),Z1360,Z1360⟩,⟨Z2093,(R Z5751 u124 124),Z2093,Z2093⟩,⟨(R u87 Z2822 87),Z6940,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4078,(R (R Z7786 u64 64) u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1585,Z5017,Z1585,Z1585⟩,⟨(R u43 Z2252 43),Z5834,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R (R Z2993 u124 124) u126 126),(R Z7098 u94 94),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z979 87),Z4572,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1779,Z5276,Z1779,Z1779⟩,⟨Z2482,Z6384,Z2482,Z2482⟩,⟨Z3300,Z7426,Z3300,Z3300⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3359,(R Z7455 u94 94),(R u65 Z29 65)⟩,⟨Z1021,Z4632,Z1021,Z1021⟩,⟨Z1856,(R Z5301 u126 126),Z1856,Z1856⟩,⟨(R u49 Z2523 49),(R Z6498 u94 94),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3710,(R Z7590 u28 28),(R u1 Z206 1)⟩,⟨(R u87 Z1196 87),(R Z4791 u8 8),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2018,Z5689,Z2018,Z2018⟩,⟨(R u113 Z2708 113),Z6822,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z463,Z3886,(R Z7703 u94 94),Z463⟩,⟨Z1447,(R (R Z4895 u8 8) u124 124),Z1447,Z1447⟩,⟨Z2178,(R Z5777 u126 126),Z2178,Z2178⟩,⟨Z2867,Z6969,Z2867,Z2867⟩⟩,⟨⟨(R Z749 u16 16),Z4228,Z7834,(R Z749 u16 16)⟩,⟨(R u87 Z1618 87),(R Z5044 u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2315 109),(R (R Z5866 u124 124) u126 126),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3073 u64 64),(R Z7217 u28 28),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3465,(R Z7482 u64 64),(R u65 Z63 65)⟩,⟨Z1037,Z4692,Z1037,Z1037⟩,⟨Z1885,Z5377,Z1885,Z1885⟩,⟨(R u113 Z2556 113),Z6638,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R Z296 u86 86),Z3762,Z7618,(R Z296 u86 86)⟩,⟨(R u87 Z1237 87),(R (R Z4847 u8 8) u126 126),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2054,Z5711,Z2054,Z2054⟩,⟨Z2755,(R Z6853 u94 94),Z2755,Z2755⟩⟩,⟨⟨(R u107 Z548 107),(R Z4007 u8 8),(R (R Z7747 u28 28) u64 64),(R u107 Z548 107)⟩,⟨Z1506,Z4933,Z1506,Z1506⟩,⟨(R u43 Z2222 43),(R Z5794 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2884,(R Z6995 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u80 Z828 80),Z4492,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨(R u80 Z1668 80),Z5200,(R u80 Z1668 80),(R u80 Z1668 80)⟩,⟨(R u45 Z2332 45),Z6056,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3151 109),(R Z7271 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3574,(R Z7525 u28 28),(R u65 Z115 65)⟩,⟨(R u22 Z1103 22),(R Z4732 u126 126),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1944,Z5408,Z1944,Z1944⟩,⟨Z2626,(R Z6739 u94 94),Z2626,Z2626⟩⟩,⟨⟨(R u87 Z342 87),Z3820,(R (R Z7651 u28 28) u64 64),(R u87 Z342 87)⟩,⟨(R u26 Z1312 26),(R Z4863 u8 8),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2081,Z5737,Z2081,Z2081⟩,⟨Z2808,Z6897,Z2808,Z2808⟩⟩,⟨⟨(R u80 Z602 80),(R (R Z4038 u8 8) u124 124),(R Z7772 u94 94),(R u80 Z602 80)⟩,⟨(R u26 (R u22 Z1530 22) 26),Z5003,(R u26 (R u22 Z1530 22) 26),(R u26 (R u22 Z1530 22) 26)⟩,⟨(R u107 Z2240 107),(R Z5815 u124 124),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u113 Z2934 113),(R Z7021 u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4542 u124 124),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1754,Z5259,Z1754,Z1754⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6302,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3239,Z7411,Z3239,Z3239⟩⟩⟩,⟨⟨⟨Z173,Z3633,(R Z7563 u64 64),Z173⟩,⟨(R u87 Z1178 87),(R Z4772 u8 8),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1984,Z5665,Z1984,Z1984⟩,⟨Z2661,Z6794,Z2661,Z2661⟩⟩,⟨⟨Z391,Z3864,Z7676,Z391⟩,⟨(R Z1383 u28 28),(R Z4879 u8 8),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2098,Z5757,Z2098,Z2098⟩,⟨(R u87 Z2832 87),Z6944,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R u109 Z657 109),Z4104,(R (R Z7790 u64 64) u94 94),(R u109 Z657 109)⟩,⟨(R Z1598 u23 23),Z5023,(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u107 Z2273 107),(R Z5844 u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z2997 u90 90) u126 126),Z7114,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z989,(R Z4582 u126 126),Z989,Z989⟩,⟨Z1784,Z5280,Z1784,Z1784⟩,⟨(R u113 Z2506 113),Z6406,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R (R Z3313 u124 124) u126 126),Z7430,(R (R Z3313 u124 124) u126 126),(R (R Z3313 u124 124) u126 126)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3318,(R Z7435 u94 94),(R u1 Z18 1)⟩,⟨Z996,Z4592,Z996,Z996⟩,⟨(R u107 Z1827 107),Z5285,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2511 113),Z6442,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z186,Z3658,Z7570,Z186⟩,⟨(R u87 Z1183 87),(R Z4777 u8 8),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1989,(R Z5670 u126 126),Z1989,Z1989⟩,⟨Z2673,(R Z6805 u64 64),Z2673,Z2673⟩⟩,⟨⟨(R u80 Z396 80),Z3875,(R Z7681 u64 64),(R u80 Z396 80)⟩,⟨Z1390,(R Z4884 u8 8),Z1390,Z1390⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5763,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨Z2843,(R Z6958 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u80 (R u78 Z698 78) 80),Z4118,(R (R Z7796 u64 64) u94 94),(R u80 (R u78 Z698 78) 80)⟩,⟨Z1605,Z5028,Z1605,Z1605⟩,⟨(R u45 Z2299 45),Z5853,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u43 Z3007 43),(R (R Z7144 u64 64) u94 94),(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩⟩,⟨⟨⟨Z35,Z3384,(R (R Z7460 u64 64) u94 94),Z35⟩,⟨Z1026,(R Z4644 u126 126),Z1026,Z1026⟩,⟨Z1867,Z5306,Z1867,Z1867⟩,⟨(R u49 Z2528 49),(R Z6574 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3719,(R Z7597 u94 94),(R u65 Z232 65)⟩,⟨Z1201,(R (R Z4796 u8 8) u124 124),Z1201,Z1201⟩,⟨Z2026,Z5698,Z2026,Z2026⟩,⟨(R u113 Z2719 113),Z6833,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u78 Z492 78),(R Z3975 u8 8),(R Z7732 u64 64),(R u78 Z492 78)⟩,⟨(R (R Z1463 u90 90) u124 124),(R Z4900 u8 8),(R (R Z1463 u90 90) u124 124),(R (R Z1463 u90 90) u124 124)⟩,⟨Z2203,Z5782,Z2203,Z2203⟩,⟨Z2873,Z6974,Z2873,Z2873⟩⟩,⟨⟨(R u80 (R u78 Z805 78) 80),(R Z4242 u124 124),(R Z7839 u64 64),(R u80 (R u78 Z805 78) 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z5049 u126 126),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,⟨(R u109 Z2321 109),(R Z5871 u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,(R Z7238 u28 28),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3503,(R Z7488 u64 64),(R u65 Z68 65)⟩,⟨(R u87 Z1082 87),(R Z4700 u124 124),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1890,Z5385,Z1890,Z1890⟩,⟨(R u49 Z2577 49),Z6694,(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3769,Z7628,(R (R Z323 u8 8) u23 23)⟩,⟨Z1254,(R Z4852 u8 8),Z1254,Z1254⟩,⟨Z2063,Z5716,Z2063,Z2063⟩,⟨(R Z2783 u86 86),Z6870,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4015 u8 8),(R Z7755 u28 28),(R u107 Z558 107)⟩,⟨(R Z1514 u94 94),(R Z4950 u126 126),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2227 107),(R Z5800 u126 126),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2889,(R (R Z7000 u28 28) u64 64),Z2889,Z2889⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4508 u126 126),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1678,Z5207,Z1678,Z1678⟩,⟨(R u109 Z2357 109),Z6074,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3181 u64 64),Z7398,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R Z7532 u94 94),(R u65 Z127 65)⟩,⟨(R u22 Z1108 22),(R Z4741 u8 8),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1962,(R (R Z5415 u124 124) u126 126),Z1962,Z1962⟩,⟨Z2645,Z6779,Z2645,Z2645⟩⟩,⟨⟨Z348,Z3826,(R Z7656 u94 94),Z348⟩,⟨(R u26 Z1317 26),(R Z4868 u8 8),(R u26 Z1317 26),(R u26 Z1317 26)⟩,⟨Z2086,(R Z5744 u124 124),Z2086,Z2086⟩,⟨Z2815,Z6913,Z2815,Z2815⟩⟩,⟨⟨(R u80 Z610 80),(R (R Z4044 u8 8) u126 126),(R Z7778 u94 94),(R u80 Z610 80)⟩,⟨Z1573,(R Z5010 u126 126),Z1573,Z1573⟩,⟨(R u43 Z2245 43),Z5823,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u26 Z2953 26),Z7032,(R u26 Z2953 26),(R u26 Z2953 26)⟩⟩,⟨⟨(R Z959 u23 23),Z4550,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1770,(R Z5266 u126 126),Z1770,Z1770⟩,⟨(R (R Z2458 u16 16) u64 64),Z6332,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3258,Z7418,Z3258,Z3258⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3327,(R Z7447 u28 28),(R u65 Z22 65)⟩,⟨Z1005,(R Z4610 u124 124),Z1005,Z1005⟩,⟨Z1838,(R Z5290 u126 126),Z1838,Z1838⟩,⟨(R u113 Z2516 113),(R Z6460 u94 94),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z190,Z3683,Z7574,Z190⟩,⟨(R u87 Z1187 87),(R (R Z4781 u8 8) u124 124),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1993,Z5676,Z1993,Z1993⟩,⟨(R Z2678 u124 124),Z6811,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z402,Z3879,(R Z7687 u64 64),Z402⟩,⟨Z1407,(R Z4888 u8 8),Z1407,Z1407⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5767,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z6962 u94 94),Z2850,Z2850⟩⟩,⟨⟨(R u80 (R u78 Z712 78) 80),Z4210,Z7819,(R u80 (R u78 Z712 78) 80)⟩,⟨Z1611,(R Z5034 u126 126),Z1611,Z1611⟩,⟨(R u45 Z2307 45),(R Z5857 u124 124),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u43 Z3018 43),Z7191,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3433,Z7469,(R u1 Z39 1)⟩,⟨Z1030,(R Z4668 u126 126),Z1030,Z1030⟩,⟨Z1877,(R (R Z5310 u124 124) u126 126),Z1877,Z1877⟩,⟨(R u113 Z2549 113),(R Z6588 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z247,Z3735,(R Z7601 u94 94),Z247⟩,⟨Z1219,(R Z4839 u8 8),Z1219,Z1219⟩,⟨Z2046,(R Z5702 u124 124),Z2046,Z2046⟩,⟨Z2731,(R Z6844 u28 28),Z2731,Z2731⟩⟩,⟨⟨(R Z509 u90 90),(R Z3983 u8 8),(R (R Z7736 u28 28) u94 94),(R Z509 u90 90)⟩,⟨Z1467,Z4926,Z1467,Z1467⟩,⟨(R u43 Z2212 43),(R (R Z5786 u124 124) u126 126),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2877,Z6978,Z2877,Z2877⟩⟩,⟨⟨(R u80 (R u78 Z814 78) 80),Z4250,(R Z7845 u64 64),(R u80 (R u78 Z814 78) 80)⟩,⟨(R (R (R Z1651 u16 16) u28 28) u64 64),Z5053,(R (R (R Z1651 u16 16) u28 28) u64 64),(R (R (R Z1651 u16 16) u28 28) u64 64)⟩,⟨(R u109 Z2325 109),Z5984,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3115 45),(R (R Z7248 u28 28) u94 94),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z87,Z3519,Z7505,Z87⟩,⟨(R u22 Z1096 22),Z4708,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u109 Z1918 109),Z5389,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2603 113),Z6718,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u87 Z332 87),Z3794,Z7639,(R u87 Z332 87)⟩,⟨Z1293,(R (R Z4856 u8 8) u124 124),Z1293,Z1293⟩,⟨(R Z2073 u8 8),(R Z5723 u126 126),(R Z2073 u8 8),(R Z2073 u8 8)⟩,⟨Z2787,Z6875,Z2787,Z2787⟩⟩,⟨⟨(R Z587 u16 16),(R Z4023 u8 8),(R Z7761 u28 28),(R Z587 u16 16)⟩,⟨Z1518,Z4996,Z1518,Z1518⟩,⟨(R u107 Z2232 107),(R Z5808 u124 124),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2893,(R Z7004 u94 94),Z2893,Z2893⟩⟩,⟨⟨Z883,Z4528,Z883,Z883⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5252,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6174,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3222,Z7403,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z141,Z3614,(R Z7537 u94 94),Z141⟩,⟨(R u22 Z1112 22),(R Z4745 u8 8),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1969,Z5658,Z1969,Z1969⟩,⟨Z2649,(R Z6784 u94 94),Z2649,Z2649⟩⟩,⟨⟨Z383,Z3835,Z7663,Z383⟩,⟨(R u26 Z1327 26),(R Z4872 u8 8),(R u26 Z1327 26),(R u26 Z1327 26)⟩,⟨Z2090,(R Z5748 u126 126),Z2090,Z2090⟩,⟨Z2819,(R Z6937 u94 94),Z2819,Z2819⟩⟩,⟨⟨(R u45 Z631 45),(R Z4048 u8 8),(R Z7783 u94 94),(R u45 Z631 45)⟩,⟨Z1579,Z5014,Z1579,Z1579⟩,⟨(R u43 Z2249 43),(R Z5829 u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u26 Z2962 26),Z7078,(R u26 Z2962 26),(R u26 Z2962 26)⟩⟩,⟨⟨(R u87 Z968 87),Z4566,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1775,Z5272,Z1775,Z1775⟩,⟨(R u80 Z2479 80),(R Z6346 u64 64),(R u80 Z2479 80),(R u80 Z2479 80)⟩,⟨Z3263,Z7423,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3352,(R (R Z7452 u28 28) u64 64),(R u65 Z26 65)⟩,⟨Z1018,Z4619,Z1018,Z1018⟩,⟨Z1849,Z5298,Z1849,Z1849⟩,⟨(R u113 Z2520 113),Z6486,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z194,Z3694,(R Z7578 u28 28),Z194⟩,⟨(R u87 Z1192 87),(R Z4788 u8 8),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2003,Z5682,Z2003,Z2003⟩,⟨(R u49 Z2682 49),(R Z6817 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z455,Z3883,(R Z7695 u28 28),Z455⟩,⟨Z1411,(R (R Z4892 u8 8) u126 126),Z1411,Z1411⟩,⟨Z2175,Z5774,Z2175,Z2175⟩,⟨Z2859,Z6966,Z2859,Z2859⟩⟩,⟨⟨(R Z746 u16 16),Z4216,(R Z7831 u64 64),(R Z746 u16 16)⟩,⟨(R u87 Z1615 87),Z5041,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 Z2311 45),(R Z5863 u124 124),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3044 107),(R Z7201 u64 64),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R Z7478 u64 64),(R u1 Z44 1)⟩,⟨Z1034,(R Z4684 u124 124),Z1034,Z1034⟩,⟨Z1882,Z5368,Z1882,Z1882⟩,⟨(R u113 Z2553 113),(R (R Z6599 u64 64) u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z284 78),Z3759,Z7608,(R u78 Z284 78)⟩,⟨(R u87 Z1234 87),(R Z4844 u8 8),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2050,(R Z5707 u126 126),Z2050,Z2050⟩,⟨(R u22 Z2749 22),(R Z6850 u94 94),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4003 u8 8),(R (R (R Z7740 u28 28) u64 64) u94 94),(R u43 Z531 43)⟩,⟨Z1489,Z4930,Z1489,Z1489⟩,⟨(R u43 Z2217 43),Z5791,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2881,(R Z6983 u94 94),Z2881,Z2881⟩⟩,⟨⟨(R u80 (R u78 Z818 78) 80),Z4477,(R Z7851 u64 64),(R u80 (R u78 Z818 78) 80)⟩,⟨(R u80 Z1659 80),Z5197,(R u80 Z1659 80),(R u80 Z1659 80)⟩,⟨Z2329,Z6044,Z2329,Z2329⟩,⟨(R u109 Z3145 109),(R Z7261 u94 94),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3564,Z7510,(R u1 Z91 1)⟩,⟨(R u22 Z1100 22),(R Z4726 u124 124),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨(R u109 Z1931 109),Z5399,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2614 113),Z6725,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3811,(R Z7648 u28 28),(R u87 Z336 87)⟩,⟨(R Z1304 u90 90),(R Z4860 u8 8),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2078,(R Z5729 u124 124),Z2078,Z2078⟩,⟨Z2795,Z6886,Z2795,Z2795⟩⟩,⟨⟨(R u80 Z596 80),(R Z4035 u8 8),(R (R Z7765 u28 28) u64 64),(R u80 Z596 80)⟩,⟨(R u26 (R u22 Z1524 22) 26),(R Z5000 u126 126),(R u26 (R u22 Z1524 22) 26),(R u26 (R u22 Z1524 22) 26)⟩,⟨(R u107 Z2237 107),(R Z5812 u126 126),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u113 Z2921 113),(R (R Z7008 u64 64) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R Z930 u86 86) u90 90),Z4536,(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨Z1742,(R Z5256 u126 126),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6296,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3235 u64 64),Z7407,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3619,Z7558,(R Z163 u8 8)⟩,⟨(R u87 Z1175 87),(R (R Z4749 u8 8) u126 126),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1979,Z5662,Z1979,Z1979⟩,⟨Z2653,Z6789,Z2653,Z2653⟩⟩,⟨⟨(R u80 Z388 80),Z3860,Z7673,(R u80 Z388 80)⟩,⟨Z1371,(R Z4876 u8 8),Z1371,Z1371⟩,⟨Z2094,(R Z5752 u126 126),Z2094,Z2094⟩,⟨(R u87 Z2823 87),Z6941,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4082,(R Z7787 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1588,(R Z5018 u124 124),Z1588,Z1588⟩,⟨(R u107 Z2269 107),(R (R Z5835 u124 124) u126 126),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),Z7103,(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨(R u87 Z980 87),Z4576,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1780,Z5277,Z1780,Z1780⟩,⟨(R u49 Z2490 49),(R Z6400 u64 64),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3310,Z7427,Z3310,Z3310⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3372,(R Z7456 u94 94),(R u65 Z30 65)⟩,⟨Z1022,Z4636,Z1022,Z1022⟩,⟨Z1858,Z5302,Z1858,Z1858⟩,⟨(R u49 Z2524 49),(R (R Z6534 u28 28) u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3713,(R Z7592 u28 28),(R u65 Z221 65)⟩,⟨(R u87 Z1197 87),(R Z4792 u8 8),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2020,(R Z5691 u126 126),Z2020,Z2020⟩,⟨(R u113 Z2712 113),Z6823,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u26 Z473 26),(R Z3895 u8 8),(R (R Z7704 u64 64) u94 94),(R u26 Z473 26)⟩,⟨Z1456,(R (R Z4896 u8 8) u126 126),Z1456,Z1456⟩,⟨Z2197,Z5778,Z2197,Z2197⟩,⟨Z2868,(R Z6970 u64 64),Z2868,Z2868⟩⟩,⟨⟨(R u80 Z755 80),Z4232,Z7835,(R u80 Z755 80)⟩,⟨Z1621,(R Z5045 u126 126),Z1621,Z1621⟩,⟨(R u109 Z2316 109),(R Z5867 u124 124),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z3074 u28 28) u64 64),(R Z7218 u94 94),(R (R Z3074 u28 28) u64 64),(R (R Z3074 u28 28) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3467,Z7483,(R u65 Z64 65)⟩,⟨Z1038,Z4693,Z1038,Z1038⟩,⟨Z1886,Z5378,Z1886,Z1886⟩,⟨(R u113 Z2557 113),(R Z6650 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z300,Z3763,Z7619,Z300⟩,⟨Z1245,(R Z4848 u8 8),Z1245,Z1245⟩,⟨Z2055,Z5712,Z2055,Z2055⟩,⟨Z2763,(R Z6854 u94 94),Z2763,Z2763⟩⟩,⟨⟨(R u107 Z551 107),(R Z4008 u8 8),(R Z7748 u28 28),(R u107 Z551 107)⟩,⟨Z1507,(R Z4934 u124 124),Z1507,Z1507⟩,⟨(R u43 Z2223 43),Z5795,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2885,(R Z6996 u28 28),Z2885,Z2885⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4494,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1669,Z5201,Z1669,Z1669⟩,⟨(R u45 Z2334 45),(R Z6062 u28 28),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R Z3153 u126 126),Z7279,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3575,(R Z7526 u28 28),(R u65 Z116 65)⟩,⟨(R u22 Z1104 22),(R Z4734 u8 8),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1949,(R Z5409 u124 124),Z1949,Z1949⟩,⟨Z2628,Z6742,Z2628,Z2628⟩⟩,⟨⟨(R u87 Z343 87),Z3821,(R Z7652 u94 94),(R u87 Z343 87)⟩,⟨(R u26 Z1313 26),(R Z4864 u8 8),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2082,Z5738,Z2082,Z2082⟩,⟨(R Z2809 u23 23),Z6904,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u80 Z603 80),(R (R Z4039 u8 8) u124 124),(R Z7774 u94 94),(R u80 Z603 80)⟩,⟨(R u26 Z1532 26),Z5006,(R u26 Z1532 26),(R u26 Z1532 26)⟩,⟨(R u107 Z2241 107),(R Z5816 u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u113 Z2937 113),Z7023,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R (R Z934 u86 86) u90 90),(R Z4543 u124 124),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨Z1755,Z5260,Z1755,Z1755⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6304,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3241,(R Z7413 u28 28),Z3241,Z3241⟩⟩⟩,⟨⟨⟨Z176,Z3635,(R Z7566 u64 64),Z176⟩,⟨(R u87 Z1179 87),(R Z4773 u8 8),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1985,Z5666,Z1985,Z1985⟩,⟨Z2664,(R Z6797 u94 94),Z2664,Z2664⟩⟩,⟨⟨Z392,Z3866,(R Z7677 u64 64),Z392⟩,⟨(R Z1384 u28 28),(R (R Z4880 u8 8) u124 124),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨Z2099,(R Z5758 u124 124),Z2099,Z2099⟩,⟨(R u87 Z2833 87),(R Z6945 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4110 u124 124),(R Z7791 u94 94),(R u109 Z659 109)⟩,⟨Z1599,Z5024,Z1599,Z1599⟩,⟨(R u107 Z2275 107),(R Z5847 u124 124),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R Z7128 u28 28) u94 94),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z990,(R Z4584 u126 126),Z990,Z990⟩,⟨(R u43 Z1789 43),Z5281,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),(R Z6410 u28 28),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3314 u126 126),Z7431,(R Z3314 u126 126),(R Z3314 u126 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37705 ok37705)
