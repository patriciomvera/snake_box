import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s36223 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211559) (lf 57349) (lf 57349)) (node (lf 1342130965958639626) (lf 1144024267454660680) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 130306155323589) (lf 9372026958916594040896) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 7231970428395444469768) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 10268778631) (lf 3539279) (lf 10268778631) (lf 10268778631)) (node (lf 1466419) (lf 7600878297068635340824) (lf 1466419) (lf 1466419)) (node (lf 974937) (lf 1044957718224109576) (lf 974937) (lf 974937)) (node (lf 132507192107217) (lf 936845489448812564) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1243039678253408260) (lf 3359103) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 12953559213) (lf 918844280247222302) (lf 12953559213) (lf 12953559213)) (node (lf 1810637) (lf 130856850292846) (lf 1810637) (lf 1810637)) (node (lf 17114783987) (lf 936852087592419364) (lf 17114783987) (lf 17114783987))) (node (node (lf 990895282853200012) (lf 105564659540032) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 8412670170696942895236) (lf 1080987067414872160) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443547813) (lf 1044957721713770556) (lf 16443547813) (lf 16443547813)) (node (lf 141304359002353) (lf 8781713131959281877052) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 1204363) (lf 3227955) (lf 1204363) (lf 1204363)) (node (lf 130304812916909) (lf 1135020368882270286) (lf 130304812916909) (lf 130304812916909)) (node (lf 61028197556239) (lf 9371954905720602493000) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104127590573) (lf 720654015100207116) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10403029131) (lf 3440993) (lf 10403029131) (lf 10403029131)) (node (lf 103366039732372) (lf 8265042148516679974936) (lf 103366039732372) (lf 103366039732372)) (node (lf 2023623) (lf 950363984375562252) (lf 2023623) (lf 2023623)) (node (lf 141303419117745) (lf 855777398426681386) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 2080579607) (lf 878307490654584856) (lf 2080579607) (lf 2080579607)) (node (lf 8523341855) (lf 1080980466318344222) (lf 8523341855) (lf 8523341855)) (node (lf 141302345474257) (lf 1004396186532397094) (lf 141302345474257) (lf 141302345474257)) (node (lf 1024123) (lf 936852087995072554) (lf 1024123) (lf 1024123))) (node (node (lf 417827) (lf 139649520484419) (lf 417827) (lf 417827)) (node (lf 57730333745221) (lf 8855337975369133785142) (lf 57730333745221) (lf 57730333745221)) (node (lf 16577781927) (lf 1062972120760156228) (lf 16577781927) (lf 16577781927)) (node (lf 9482770506746634698944) (lf 1153049061109858372) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 9463472261) (lf 3244349) (lf 9463472261) (lf 9463472261)) (node (lf 16040468647) (lf 1144037463741677664) (lf 16040468647) (lf 16040468647)) (node (lf 132505178595533) (lf 9372081008709192351820) (lf 132505178595533) (lf 132505178595533)) (node (lf 13503584177088541573222) (lf 936852085981806604) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 13758734477) (lf 3195245) (lf 13758734477) (lf 13758734477)) (node (lf 93696104730989123407757334) (lf 9298167903037351002136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 614427) (lf 1004406080526581774) (lf 614427) (lf 614427)) (node (lf 2007157) (lf 103364830920760) (lf 2007157) (lf 2007157))) (node (node (lf 10330573028832560971784) (lf 11543011358) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 141300197744801) (lf 1135007173199233078) (lf 141300197744801) (lf 141300197744801)) (node (lf 1925349) (lf 122609506533418) (lf 1925349) (lf 1925349)) (node (lf 114852565098911132447113276) (lf 936856486444302384) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 15369347237) (lf 1144014371850010678) (lf 15369347237) (lf 15369347237)) (node (lf 1044949476249747652) (lf 8855446061760190873654) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15638257865) (lf 140753327775852) (lf 15638257865) (lf 15638257865)) (lf 3178765))) (node (node (node (lf 4765048839) (lf 3375433) (lf 4765048839) (lf 4765048839)) (node (lf 1071953479747289230) (lf 1080947480969068568) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 1728707) (lf 9372081028500401651824) (lf 1728707) (lf 1728707)) (node (lf 17114718439) (lf 7010555459613533536270) (lf 17114718439) (lf 17114718439))) (node (node (lf 149536802717708) (lf 3424627) (lf 149536802717708) (lf 149536802717708)) (node (lf 8254906429) (lf 900819985864507422) (lf 8254906429) (lf 8254906429)) (node (lf 2056347) (lf 1044957719029415956) (lf 2056347) (lf 2056347)) (node (lf 16443547861) (lf 114362363936836) (lf 16443547861) (lf 16443547861))) (node (node (lf 10805797005) (lf 116561319460894) (lf 10805797005) (lf 10805797005)) (node (lf 46734412161093) (lf 1144024268058640456) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047258181) (lf 1071979318672736304) (lf 7047258181) (lf 7047258181)) (node (lf 14093884496544902529118) (lf 140750105313336) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 11208532105) (lf 1080971125838446656) (lf 11208532105) (lf 11208532105)) (node (lf 1679437) (lf 8855355995265201438784) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 846764700003172360) (lf 7449960491) (lf 7449960491)) (lf 3424537)))) (node (node (node (node (lf 155659) (lf 3326247) (lf 155659) (lf 155659)) (node (lf 1053936882281627786) (lf 1008918477656555596) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 130306155323533) (lf 9298077857433082495048) (lf 130306155323533) (lf 130306155323533)) (node (lf 13429788191944845590604) (lf 7231979435594699227144) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 110511187370117) (lf 3490133) (lf 110511187370117) (lf 110511187370117)) (node (lf 16308920467) (lf 9297978751853001097240) (lf 16308920467) (lf 16308920467)) (node (lf 679959) (lf 140746615840776) (lf 679959) (lf 679959)) (node (lf 132507192074417) (lf 936853186030321684) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14295408787) (lf 3473791) (lf 14295408787) (lf 14295408787)) (node (lf 16980091053) (lf 1080973869248479262) (lf 16980091053) (lf 16980091053)) (node (lf 778319) (lf 1004396186398179364) (lf 778319) (lf 778319)) (node (lf 16577781943) (lf 1153029267752779812) (lf 16577781943) (lf 16577781943))) (node (node (lf 10551960982613777399830) (lf 113262785298510) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 6912811079) (lf 1144046258291196016) (lf 6912811079) (lf 6912811079)) (node (lf 7449944167) (lf 140750105501756) (lf 7449944167) (lf 7449944167)) (node (lf 17249067233) (lf 1153055657642852412) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 7158066364012550996100) (lf 3506487) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 6936768500368374268044) (lf 1008922877850550356) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12322920488879339913230) (lf 7822347340931912024140) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 9298240007368016167084) (lf 1152999579327774732) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 13624500363) (lf 3539297) (lf 13624500363) (lf 13624500363)) (node (lf 134153036398740) (lf 8265060162915189489688) (lf 134153036398740) (lf 134153036398740)) (node (lf 6510288981) (lf 122609506287628) (lf 6510288981) (lf 6510288981)) (node (lf 9445818463007429755056) (lf 96767761121328) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 10268893331) (lf 918841536568459288) (lf 10268893331) (lf 10268893331)) (node (lf 17114341567) (lf 1135030259721961502) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714698912) (lf 1004407181648838694) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 17114833147) (lf 8707718980185845383210) (lf 17114833147) (lf 17114833147))) (node (node (lf 1466531) (lf 900819991971561526) (lf 1466531) (lf 1466531)) (node (lf 12101532526851584983048) (lf 8265060179407863906358) (lf 12101532526851584983048) (lf 12101532526851584983048)) (node (lf 62129454243913) (lf 129756533751916) (lf 62129454243913) (lf 62129454243913)) (node (lf 3219847) (lf 1071984268622545000) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3440961) (lf 10000375941) (lf 10000375941)) (node (lf 12819194023) (lf 1144046259834699888) (lf 12819194023) (lf 12819194023)) (node (lf 123709085556937) (lf 9298167932724164952142) (lf 123709085556937) (lf 123709085556937)) (node (lf 13503584176538450182222) (lf 1153025967607234572) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 5301723147) (lf 3162479) (lf 5301723147) (lf 5301723147)) (node (lf 100617327796375) (lf 9372080980121890029592) (lf 100617327796375) (lf 100617327796375)) (node (lf 1810643) (lf 122609506304014) (lf 1810643) (lf 1810643)) (node (lf 1675403390463279188) (lf 17181179960) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 88520954912905) (lf 100059182293022) (lf 88520954912905) (lf 88520954912905)) (node (lf 1153027620231151792) (lf 927847087897952320) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 1925351) (lf 1099000916034355242) (lf 1925351) (lf 1925351)) (node (lf 139105067245805) (lf 1071971072335527984) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1324114368157466630) (lf 900827140743299136) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1044949476249731208) (lf 9372026953419035902006) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1908965) (lf 720652915320127496) (lf 1908965) (lf 1908965)) (lf 3375377))) (node (node (node (lf 13355786375) (lf 3490121) (lf 13355786375) (lf 13355786375)) (node (lf 7583834161) (lf 864785696656195608) (lf 7583834161) (lf 7583834161)) (node (lf 64327135043605) (lf 1004384089891045384) (lf 64327135043605) (lf 64327135043605)) (node (lf 1974385) (lf 1153024868229808142) (lf 1974385) (lf 1974385))) (node (node (lf 1543675923) (lf 3342709) (lf 1543675923) (lf 1543675923)) (node (lf 4228276267) (lf 1008906378532012062) (lf 4228276267) (lf 4228276267)) (node (lf 8389402717) (lf 122606687879206) (lf 8389402717) (lf 8389402717)) (node (lf 16980549861) (lf 129756332032108) (lf 16980549861) (lf 16980549861))) (node (node (lf 12684845197) (lf 131954482479134) (lf 12684845197) (lf 12684845197)) (node (lf 97926681115943859833552900) (lf 1080976072298594380) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7315693605) (lf 1004407182454145074) (lf 7315693605) (lf 7315693605)) (node (lf 115457101795695841518534718) (lf 140753326932024) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15637733513) (lf 1144021520621748288) (lf 15637733513) (lf 15637733513)) (node (lf 51132458639373) (lf 8265069192104676802624) (lf 51132458639373) (lf 51132458639373)) (node (lf 16846266603) (lf 1062937482117349384) (lf 16846266603) (lf 16846266603)) (lf 3408159)))) (node (node (node (node (lf 1138821) (lf 3309867) (lf 1138821) (lf 1138821)) (node (lf 95119232770189) (lf 1135019269370642508) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132676) (lf 8855365006862502707272) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 139104127639725) (lf 1153029265873731592) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1138699) (lf 3539287) (lf 1138699) (lf 1138699)) (node (lf 16443220147) (lf 7600923333064909127704) (lf 16443220147) (lf 16443220147)) (node (lf 974871) (lf 1004384090159480844) (lf 974871) (lf 974871)) (node (lf 132507057856721) (lf 114360216453156) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10268876933) (lf 123158389325859) (lf 10268876933) (lf 10268876933)) (node (lf 4362592311) (lf 1008918473160097822) (lf 4362592311) (lf 4362592311)) (node (lf 1827023) (lf 1004406082002976804) (lf 1827023) (lf 1827023)) (node (lf 140753999134952) (lf 8707709970787567370278) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 12953329817) (lf 131952938975267) (lf 12953329817) (lf 12953329817)) (node (lf 15503794375) (lf 7600923349557583544374) (lf 15503794375) (lf 15503794375)) (node (lf 7986798631) (lf 1004410481794383934) (lf 7986798631) (lf 7986798631)) (node (lf 17249050865) (lf 1062963874020294718) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 2483101701) (lf 2483101701)) (node (lf 8707709974640019669132) (lf 1135023667417153620) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967695) (lf 8855392030659290234956) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007367613317292) (lf 855771899526365196) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5167489029) (lf 3309923) (lf 5167489029) (lf 5167489029)) (node (lf 65424767508531) (lf 8265069170114444247064) (lf 65424767508531) (lf 65424767508531)) (node (lf 6510288921) (lf 140751649472524) (lf 6510288921) (lf 6510288921)) (node (lf 111830139851395719213236274) (lf 114361021759536) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12282159239) (lf 1008895936929988632) (lf 12282159239) (lf 12282159239)) (node (lf 35738356260921) (lf 1144052852273938462) (lf 35738356260921) (lf 35738356260921)) (node (lf 876645) (lf 1044957720237375526) (lf 876645) (lf 876645)) (node (lf 17114816747) (lf 114361020907568) (lf 17114816747) (lf 17114816747))) (node (node (lf 1315106069256880132) (lf 1008906378532012067) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 128106595147973) (lf 8265069186607118663734) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282160193960349040712) (lf 17181597904) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3293443) (lf 140753461969006) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 13221666949) (lf 13221666949)) (node (lf 16040583339) (lf 94568200781848) (lf 16040583339) (lf 16040583339)) (node (lf 8855446076609906966728) (lf 8855446078252865290324) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16175194343) (lf 1153051256375050252) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892706439) (lf 3342703) (lf 13892706439) (lf 13892706439)) (node (lf 1107986125593821334) (lf 112161729380382) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827019) (lf 140751649488910) (lf 1827019) (lf 1827019)) (node (lf 16443662549) (lf 1044938478381236284) (lf 16443662549) (lf 16443662549))) (node (node (lf 87971199107208) (lf 105564055535646) (lf 87971199107208) (lf 87971199107208)) (node (lf 1597507) (lf 1135012670757371968) (lf 1597507) (lf 1597507)) (node (lf 1925315) (lf 1004407182319927344) (lf 1925315) (lf 1925315)) (node (lf 9445872513900345131228) (lf 1153051258790969392) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1892519) (lf 927848738507571264) (lf 1892519) (lf 1892519)) (node (lf 5167996939) (lf 7822320312737077985344) (lf 5167996939) (lf 5167996939)) (node (lf 16175145161) (lf 720654014831771656) (lf 16175145161) (lf 16175145161)) (lf 3490065))) (node (node (node (lf 11208417415) (lf 3375437) (lf 11208417415) (lf 11208417415)) (node (lf 16174686381) (lf 954857689203769368) (lf 16174686381) (lf 16174686381)) (node (lf 134704470204565) (lf 1004396184519131144) (lf 134704470204565) (lf 134704470204565)) (node (lf 62129722695729) (lf 1062963870799069198) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 3219847) (lf 12013723795) (lf 12013723795)) (node (lf 11585104750432842235930) (lf 900825483422728222) (lf 11585104750432842235930) (lf 11585104750432842235930)) (node (lf 15101305045) (lf 122607493185586) (lf 15101305045) (lf 15101305045)) (node (lf 7986896951) (lf 1062977066146562152) (lf 7986896951) (lf 7986896951))) (node (node (lf 12684894349) (lf 139646432993310) (lf 12684894349) (lf 12684894349)) (node (lf 125908377215173) (lf 1008919577772163150) (lf 125908377215173) (lf 125908377215173)) (node (lf 15906709733) (lf 122608297689144) (lf 15906709733) (lf 15906709733)) (node (lf 141304358887615) (lf 936856487249608764) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 15637815433) (lf 1008916278633300040) (lf 15637815433) (lf 15637815433)) (node (lf 12249124496039062568972) (lf 8265096213702441074752) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16040943819) (lf 936839991085285384) (lf 16040943819) (lf 16040943819)) (lf 3522847)))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 1138823) (lf 1138823)) (node (lf 103915728511141) (lf 954876383787122766) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854107422429315212) (lf 9298113886230101524552) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 1098992667415445512) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5033287691) (lf 3490139) (lf 5033287691) (lf 5033287691)) (node (lf 12684927125) (lf 9298023787849274884120) (lf 12684927125) (lf 12684927125)) (node (lf 1728663) (lf 1004396184787566604) (lf 1728663) (lf 1728663)) (node (lf 132507057660081) (lf 114360350670886) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14295408773) (lf 94568201084952) (lf 14295408773) (lf 14295408773)) (node (lf 69823350956087) (lf 1008919572671741982) (lf 69823350956087) (lf 69823350956087)) (node (lf 1585320401457348696) (lf 1044957720103157796) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17181868264) (lf 1062963872409681958) (lf 17181868264) (lf 17181868264))) (node (node (lf 123158188531864) (lf 138550008840227) (lf 123158188531864) (lf 123158188531864)) (node (lf 15503777927) (lf 9298023804341949300790) (lf 15503777927) (lf 15503777927)) (node (lf 15638257863) (lf 1071979319612260414) (lf 15638257863) (lf 15638257863)) (node (lf 141304224686273) (lf 1153052359242137662) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4630618117) (lf 3506491) (lf 4630618117) (lf 4630618117)) (node (lf 11879669903) (lf 1080987068958376032) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125265038) (lf 9298167931624653324364) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 62129856897103) (lf 7010555458514021908492) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 112711552835723) (lf 3228009) (lf 112711552835723) (lf 112711552835723)) (node (lf 34638307680295) (lf 8855392002071987912728) (lf 34638307680295) (lf 34638307680295)) (node (lf 761883) (lf 1004393985898496014) (lf 761883) (lf 761883)) (node (lf 16846348531) (lf 140749300826160) (lf 16846348531) (lf 16846348531))) (node (node (lf 10330428896601853558792) (lf 1134996726496591896) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11806208975238779568176) (lf 927841590339813430) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876611) (lf 1004399485335765034) (lf 876611) (lf 876611)) (node (lf 14020088513050675347548) (lf 1153024870511509552) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 11611185285) (lf 1080963977066709046) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035269) (lf 8265096208204882935862) (lf 128107132035269) (lf 128107132035269)) (node (lf 16175145191) (lf 1099005867393450088) (lf 16175145191) (lf 16175145191)) (lf 3514795))) (node (node (node (lf 1006706695) (lf 3260741) (lf 1006706695) (lf 1006706695)) (node (lf 16040386703) (lf 918817891967811608) (lf 16040386703) (lf 16040386703)) (node (lf 1080987069898670280) (lf 9372081013107238862932) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 140203773485263) (lf 855771899660582926) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 3288457225) (lf 3457393) (lf 3288457225) (lf 3288457225)) (node (lf 171527639580696) (lf 131952938975262) (lf 171527639580696) (lf 171527639580696)) (node (lf 2056403) (lf 1004399483859370004) (lf 2056403) (lf 2056403)) (node (lf 16443662549) (lf 114361961283646) (lf 16443662549) (lf 16443662549))) (node (node (lf 253979) (lf 112161125400606) (lf 253979) (lf 253979)) (node (lf 1614019) (lf 954873083708735560) (lf 1614019) (lf 1614019)) (node (lf 8929278100447367282850) (lf 116012436815920) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9335178535360133824700) (lf 8707718984583891894322) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 15503646887) (lf 1008913531800387648) (lf 15503646887) (lf 15503646887)) (node (lf 13758980235) (lf 9371846814931498893376) (lf 13758980235) (lf 13758980235)) (node (lf 7315742795) (lf 936830095480487944) (lf 7315742795) (lf 7315742795)) (lf 3227925))) (node (node (node (lf 1677795333) (lf 3408207) (lf 1677795333) (lf 1677795333)) (node (lf 12953460909) (lf 1144008873553674264) (lf 12953460909) (lf 12953460909)) (node (lf 1098995421161226388) (lf 114358336774152) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 1657386792662138928) (lf 1153051256509267982) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 46730922074117) (lf 3441021) (lf 46730922074117) (lf 46730922074117)) (node (lf 173731159212093) (lf 1008911876090232862) (lf 173731159212093) (lf 173731159212093)) (node (lf 14832804045) (lf 122608298491966) (lf 14832804045) (lf 14832804045)) (node (lf 2023667) (lf 140753327358060) (lf 2023667) (lf 2023667))) (node (node (lf 14832607373) (lf 100067101401142) (lf 14832607373) (lf 14832607373)) (node (lf 117111747289221) (lf 1008922876307046484) (lf 117111747289221) (lf 117111747289221)) (node (lf 16443613413) (lf 17181696056) (lf 16443613413) (lf 16443613413)) (node (lf 9445881521099197104318) (lf 1062963873886076988) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 127554490237064) (lf 1080973874818842696) (lf 127554490237064) (lf 127554490237064)) (node (lf 114912724082829) (lf 8855446067257749012544) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 936845488643506184) (lf 1941613) (lf 1941613)) (lf 3260709))))) (node (node (node (node (node (lf 90117) (lf 3227943) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 1144024269602144328) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 9372081002112122585152) (lf 114912724033677) (lf 114912724033677)) (node (lf 68726792429645) (lf 936852085713371144) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 110511187370119) (lf 3375445) (lf 110511187370119) (lf 110511187370119)) (node (lf 11289920813158002606098) (lf 7822239225953552613400) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 729111) (lf 1062972116733624328) (lf 729111) (lf 729111)) (node (lf 132507192107185) (lf 1153018271562596372) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10268876947) (lf 3383707) (lf 10268876947) (lf 10268876947)) (node (lf 139101174472877) (lf 927851479636181022) (lf 139101174472877) (lf 139101174472877)) (node (lf 2072797) (lf 17181179987) (lf 2072797) (lf 2072797)) (node (lf 16577880247) (lf 8707709969688055742500) (lf 16577880247) (lf 16577880247))) (node (node (lf 990895282450497676) (lf 107215270019136) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 8412670172895966150788) (lf 1135030262943416416) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15369543845) (lf 1062965523153518652) (lf 15369543845) (lf 15369543845)) (node (lf 141304359002337) (lf 9003074060844199149628) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1335435) (lf 3277107) (lf 1335435) (lf 1335435)) (node (lf 130304007577741) (lf 1144027563506122787) (lf 130304007577741) (lf 130304007577741)) (node (lf 12322920488879339946054) (lf 9298239987019668127816) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 130307497500845) (lf 6936615359831718608908) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 11476770955) (lf 3473761) (lf 11476770955) (lf 11476770955)) (node (lf 134153036513444) (lf 9298059816646293913624) (lf 134153036513444) (lf 134153036513444)) (node (lf 1630359) (lf 1004407179904008204) (lf 1630359) (lf 1630359)) (node (lf 9445818464107210014896) (lf 114360619106346) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 3691192343) (lf 900809545872900120) (lf 3691192343) (lf 3691192343)) (node (lf 69823216672799) (lf 1135023662652096542) (lf 69823216672799) (lf 69823216672799)) (node (lf 123709890896033) (lf 1004399485067329574) (lf 123709890896033) (lf 123709890896033)) (node (lf 1040507) (lf 8707709972986590625834) (lf 1040507) (lf 1040507))) (node (node (lf 1351843) (lf 139651064365182) (lf 1351843) (lf 1351843)) (node (lf 57729259970569) (lf 9298059833138968330294) (lf 57729259970569) (lf 57729259970569)) (node (lf 15503777959) (lf 1099000917779185732) (lf 15503777959) (lf 15503777959)) (node (lf 3162371) (lf 1153051260133146692) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3350935) (lf 10000343173) (lf 10000343173)) (node (lf 12819243151) (lf 1135039058432458864) (lf 12819243151) (lf 12819243151)) (node (lf 123709085573321) (lf 9298113889528636407886) (lf 123709085573321) (lf 123709085573321)) (node (lf 13503521126143666995278) (lf 8707709956493916209164) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 918828891447050372) (lf 3244397) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 105015642841255) (lf 9371954879332323426328) (lf 105015642841255) (lf 105015642841255)) (node (lf 1007643) (lf 1004407180038225934) (lf 1007643) (lf 1007643)) (node (lf 68727329415253) (lf 104464342564920) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 88520954929301) (lf 11544059934) (lf 88520954929301) (lf 88520954929301)) (node (lf 141300197728417) (lf 1144014372453990454) (lf 141300197728417) (lf 141300197728417)) (node (lf 1990885) (lf 1044957720505810986) (lf 1990885) (lf 1990885)) (node (lf 14020088509751603462204) (lf 1153029268558086192) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 1368103) (lf 1144014369366499382) (lf 1368103) (lf 1368103)) (node (lf 936859236700815496) (lf 9298167919530025418806) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175145189) (lf 140753327874156) (lf 16175145189) (lf 16175145189)) (lf 3244301))) (node (node (node (lf 9597689991) (lf 3408201) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176731369614) (lf 1134990677302820888) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 1990867) (lf 122607358337072) (lf 1990867) (lf 1990867)) (node (lf 16040911055) (lf 936845489046159374) (lf 16040911055) (lf 16040911055))) (node (node (lf 149536802717704) (lf 3178869) (lf 149536802717704) (lf 149536802717704)) (node (lf 4094058539) (lf 918834384642424862) (lf 4094058539) (lf 4094058539)) (node (lf 9224371956932425629850) (lf 1062972117538930708) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 2007269) (lf 1062957274937262148) (lf 2007269) (lf 2007269))) (node (node (lf 12684894363) (lf 123156241842206) (lf 12684894363) (lf 12684894363)) (node (lf 55531042086981) (lf 927853684967718988) (lf 55531042086981) (lf 55531042086981)) (node (lf 7047258149) (lf 1099000916437008432) (lf 7047258149) (lf 7047258149)) (node (lf 14093884496544902398014) (lf 114362363183160) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 15637733541) (lf 1135012670153392192) (lf 15637733541) (lf 15637733541)) (node (lf 59928551710789) (lf 9298077853035035983936) (lf 59928551710789) (lf 59928551710789)) (node (lf 8255266859) (lf 855771899257929736) (lf 8255266859) (lf 8255266859)) (lf 3473689)))) (node (node (node (node (lf 548875) (lf 3162411) (lf 548875) (lf 548875)) (node (lf 97318390292645) (lf 1008918479804039244) (lf 97318390292645) (lf 97318390292645)) (node (lf 130306960629957) (lf 9371864833728054919240) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104396091627) (lf 936853185225015304) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13490004101) (lf 3359063) (lf 13490004101) (lf 13490004101)) (node (lf 1089971177395601554) (lf 9371765728147973521432) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 778263) (lf 140751649439752) (lf 778263) (lf 778263)) (node (lf 141303419363537) (lf 1062963871201722388) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 10268876933) (lf 3506559) (lf 10268876933) (lf 10268876933)) (node (lf 2072765) (lf 1135017065582231582) (lf 2072765) (lf 2072765)) (node (lf 1040479) (lf 1004399484933111844) (lf 1040479) (lf 1040479)) (node (lf 17249001717) (lf 1062963872275464228) (lf 17249001717) (lf 17249001717))) (node (node (lf 10551960982613777399822) (lf 116559776604244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 4899528711) (lf 1144052855360962684) (lf 4899528711) (lf 4899528711)) (node (lf 7047274535) (lf 140751649865788) (lf 7047274535) (lf 7047274535)) (node (lf 17249067201) (lf 936856487383826494) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 1089541) (lf 3178809) (lf 1089541) (lf 1089541)) (node (lf 8707709976289488486564) (lf 1080980469741125716) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100949364644899552838074382) (lf 8265069198701746569292) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855504637150434525356) (lf 738678309214519308) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7453250302387237781643) (lf 3162467) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1499191) (lf 8855355973274968883224) (lf 1499191) (lf 1499191)) (node (lf 5973385289) (lf 1044957718492545036) (lf 5973385289) (lf 5973385289)) (node (lf 1990771) (lf 846773497706807344) (lf 1990771) (lf 1990771))) (node (node (lf 10268893319) (lf 927831143637172248) (lf 10268893319) (lf 10268893319)) (node (lf 17114325175) (lf 1144037459110920222) (lf 17114325175) (lf 17114325175)) (node (lf 1153045214564941984) (lf 1004410480183771174) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 16980599027) (lf 1153025969620500522) (lf 16980599027) (lf 16980599027))) (node (node (lf 1351717) (lf 900827140072210486) (lf 1351717) (lf 1351717)) (node (lf 12101532535098123534344) (lf 8855355989767643299894) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 62129454227529) (lf 129757339058284) (lf 62129454227529) (lf 62129454227529)) (node (lf 3227907) (lf 140753059315816) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3473729) (lf 11074117765) (lf 11074117765)) (node (lf 11476983951) (lf 1144052852273938467) (lf 11476983951) (lf 11476983951)) (node (lf 132505178579145) (lf 9298239990318203011150) (lf 132505178579145) (lf 132505178579145)) (node (lf 140203907735787) (lf 1062963870664851468) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2080497671) (lf 3211631) (lf 2080497671) (lf 2080497671)) (node (lf 855784546461073558) (lf 100067101294622) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1810635) (lf 1044957718626762766) (lf 1810635) (lf 1810635)) (node (lf 13724936101522781798484) (lf 855787294031331388) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 720660063086346376) (lf 100066497314846) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 1153027620231151776) (lf 954868685662224448) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990887) (lf 140752455024682) (lf 1990887) (lf 1990887)) (node (lf 141304224719085) (lf 1098992670099800112) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10847144912192639614982) (lf 918839888039215168) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1663051) (lf 9372080996614564446262) (lf 1663051) (lf 1663051)) (node (lf 15638241481) (lf 7010393326728413020168) (lf 15638241481) (lf 15638241481)) (lf 3408145))) (node (node (node (lf 10134610055) (lf 3244363) (lf 10134610055) (lf 10134610055)) (node (lf 167133284139057) (lf 900814493675225112) (lf 167133284139057) (lf 167133284139057)) (node (lf 102762974726248130400632900) (lf 122606285029384) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 62129856946281) (lf 936853185627668494) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 3252619) (lf 3422724115) (lf 3422724115)) (node (lf 8254906411) (lf 1080963973643681822) (lf 8254906411) (lf 8254906411)) (node (lf 6241820749) (lf 122606956314666) (lf 6241820749) (lf 6241820749)) (node (lf 16980549845) (lf 130855843659886) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805747853) (lf 138549404860446) (lf 10805747853) (lf 10805747853)) (node (lf 117111747322053) (lf 1135019267827138636) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852564549) (lf 1004410480989077554) (lf 7852564549) (lf 7852564549)) (node (lf 141304358985975) (lf 936853188714676284) (lf 141304358985975) (lf 141304358985975))) (node (node (lf 11879620745) (lf 918844288233209928) (lf 11879620745) (lf 11879620745)) (node (lf 59928551661581) (lf 8855365002464456196160) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906726091) (lf 1071944681372106760) (lf 15906726091) (lf 15906726091)) (lf 3440927)))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 1204357) (lf 1204357)) (node (lf 130303739125925) (lf 1144026463994478627) (lf 130303739125925) (lf 130303739125925)) (node (lf 8117504253868195217548) (lf 9298086864632337252424) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 130307900154029) (lf 1044949471886901256) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1006739467) (lf 3359067) (lf 1006739467) (lf 1006739467)) (node (lf 12013838485) (lf 7822284261949826400280) (lf 12013838485) (lf 12013838485)) (node (lf 103367511432038938879508502) (lf 122606285062156) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 132507057856689) (lf 140748495519780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 117108257235077) (lf 89620398456856) (lf 117108257235077) (lf 117108257235077)) (node (lf 4362592287) (lf 1080976068271767582) (lf 4362592287) (lf 4362592287)) (node (lf 2089183) (lf 1004407181514620964) (lf 2089183) (lf 2089183)) (node (lf 17181884660) (lf 1153024869840420902) (lf 17181884660) (lf 17181884660))) (node (node (lf 15100813465) (lf 131952939393136) (lf 15100813465) (lf 15100813465)) (node (lf 13490512007) (lf 7822284278442500816950) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 122609506697278) (lf 6912794663) (lf 6912794663)) (node (lf 17249050849) (lf 1071971073275052094) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 4630585349) (lf 3326265) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488437388) (lf 1144030864524427348) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8781650092566125297862) (lf 9298113888429124780108) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1957999) (lf 114359947853836) (lf 1957999) (lf 1957999))) (node (node (lf 1207006482449645572) (lf 3342691) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638441930791) (lf 9298086838244058185752) (lf 34638441930791) (lf 34638441930791)) (node (lf 5973286937) (lf 140752454778892) (lf 5973286937) (lf 5973286937)) (node (lf 16577896691) (lf 1044931881311469616) (lf 16577896691) (lf 16577896691))) (node (node (lf 819738705199775878) (lf 1008913529116033048) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 35738356260913) (lf 864791195556511798) (lf 35738356260913) (lf 35738356260913)) (node (lf 876647) (lf 1062972118746890278) (lf 876647) (lf 876647)) (node (lf 1144052860663513322) (lf 140749299974192) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1315106069256880132) (lf 1008906383028650038) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 110514274869385) (lf 8855364996966898057270) (lf 110514274869385) (lf 110514274869385)) (node (lf 1621353597059760200) (lf 17181696208) (lf 1621353597059760200) (lf 1621353597059760200)) (node (lf 3326211) (lf 1153051262549065832) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 13221798021) (lf 13221798021)) (node (lf 16040419471) (lf 819738698689265688) (lf 16040419471) (lf 16040419471)) (node (lf 1008921229322191048) (lf 9371954912317672259668) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203907735759) (lf 1153052355886694412) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113259295359110) (lf 3375473) (lf 113259295359110) (lf 113259295359110)) (node (lf 1107989974220062870) (lf 113261241024542) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 2056415) (lf 140752454795278) (lf 2056415) (lf 2056415)) (node (lf 2007283) (lf 1062952876890751036) (lf 2007283) (lf 2007283))) (node (node (lf 87971199090824) (lf 107215269134366) (lf 87971199090824) (lf 87971199090824)) (node (lf 565315) (lf 1144019870012129344) (lf 565315) (lf 565315)) (node (lf 1925283) (lf 950367285326413872) (lf 1925283) (lf 1925283)) (node (lf 9445872513900345131196) (lf 1153052358302613552) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282290311) (lf 954868685058244672) (lf 12282290311) (lf 12282290311)) (node (lf 99740291179273090748661770) (lf 8265042170506912530496) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1908937) (lf 7010402333927667777544) (lf 1908937) (lf 1908937)) (lf 3522833))) (node (node (node (lf 7305658333200028598407) (lf 3391821) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1581233) (lf 1008900884732313624) (lf 1581233) (lf 1581233)) (node (lf 1098999269653364932) (lf 1004399483054063624) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 1657386792662171752) (lf 1071971070053826574) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 7748434236364146507923) (lf 3375485) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104751532353863706) (lf 918839882200645662) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 15101305037) (lf 14966587448) (lf 15101305037) (lf 15101305037)) (node (lf 8523800679) (lf 1071984265401319528) (lf 8523800679) (lf 8523800679))) (node (node (lf 14832377997) (lf 139651063988254) (lf 14832377997) (lf 14832377997)) (node (lf 117111478853765) (lf 1080977171810222158) (lf 117111478853765) (lf 117111478853765)) (node (lf 16443580645) (lf 14966980664) (lf 16443580645) (lf 16443580645)) (node (lf 140204578824383) (lf 8707746011679214305340) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 96768164659336) (lf 1008916280780783688) (lf 96768164659336) (lf 96768164659336)) (node (lf 12249124504285601153036) (lf 8855392024062220468288) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040943787) (lf 936842190108573704) (lf 16040943787) (lf 16040943787)) (lf 3178789)))) (node (node (node (node (lf 1204359) (lf 3326257) (lf 1204359) (lf 1204359)) (node (lf 97318390243469) (lf 1008919579315667022) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 9371900862525073948744) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 140751448113160) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 2885902347) (lf 3318163) (lf 2885902347) (lf 2885902347)) (node (lf 16443220133) (lf 9371810764144247308312) (lf 16443220133) (lf 16443220133)) (node (lf 1827015) (lf 1004399483322499084) (lf 1827015) (lf 1827015)) (node (lf 141303419314385) (lf 1062940782262845478) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1745045) (lf 107213927677976) (lf 1745045) (lf 1745045)) (node (lf 69823350956063) (lf 1135020364117164062) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348696) (lf 1062972118612672548) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 2056315) (lf 936845490925207594) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 138550008840259) (lf 303139) (lf 303139)) (node (lf 8486430125394151096454) (lf 9371810780636921724982) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577847527) (lf 140751649882174) (lf 16577847527) (lf 16577847527)) (node (lf 17248952545) (lf 1062963874422947908) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3522875) (lf 2483200005) (lf 2483200005)) (node (lf 16040468651) (lf 1135030262339436640) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092016033906830) (lf 9371954907919625748556) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 936845488911941644) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 11610988677) (lf 3309929) (lf 11610988677) (lf 11610988677)) (node (lf 34638307581975) (lf 9298113859841822457880) (lf 34638307581975) (lf 34638307581975)) (node (lf 1007699) (lf 1004396184921784334) (lf 1007699) (lf 1007699)) (node (lf 16577880243) (lf 846774597218435122) (lf 16577880243) (lf 16577880243))) (node (node (lf 10330573011789929414664) (lf 1135014318682636312) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 1441187619047702584) (lf 954863188104085558) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 876579) (lf 122606955462698) (lf 876579) (lf 876579)) (node (lf 14020088513050675347516) (lf 936853187909369904) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 1351813) (lf 1080971125167358006) (lf 1351813) (lf 1351813)) (node (lf 114912455598217) (lf 8855392018564662329398) (lf 114912455598217) (lf 114912455598217)) (node (lf 16175145191) (lf 1071986468652433516) (lf 16175145191) (lf 16175145191)) (lf 3547567))) (node (node (node (lf 2617319431) (lf 3293509) (lf 2617319431) (lf 2617319431)) (node (lf 16040583311) (lf 927825091356770328) (lf 16040583311) (lf 16040583311)) (node (lf 1080987069898653896) (lf 9298240000213807661152) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 17114718443) (lf 114359947870222) (lf 17114718443) (lf 17114718443))) (node (node (lf 3288440841) (lf 3482023) (lf 3288440841) (lf 3288440841)) (node (lf 4228358195) (lf 138550008840222) (lf 4228358195) (lf 4228358195)) (node (lf 1728667) (lf 1004407180440879124) (lf 1728667) (lf 1728667)) (node (lf 16980549861) (lf 1062953976402378814) (lf 16980549861) (lf 16980549861))) (node (node (lf 1269907) (lf 112163272884254) (lf 1269907) (lf 1269907)) (node (lf 1630403) (lf 1008916279237279816) (lf 1630403) (lf 1630403)) (node (lf 1876069) (lf 122609506582576) (lf 1876069) (lf 1876069)) (node (lf 9445872510601273245884) (lf 1153025970157371442) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 15503515783) (lf 1080969471201902627) (lf 15503515783) (lf 15503515783)) (node (lf 15772278987) (lf 7600977398250670227520) (lf 15772278987) (lf 15772278987)) (node (lf 7315742763) (lf 738678308946083848) (lf 7315742763) (lf 7315742763)) (lf 3277077))) (node (node (node (lf 40133852209157) (lf 3440975) (lf 40133852209157) (lf 40133852209157)) (node (lf 16174686381) (lf 7084369463003828371480) (lf 16174686381) (lf 16174686381)) (node (lf 9003002017000365523092) (lf 116012436488200) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1657386792527921200) (lf 792721505279934484) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 1243006692703223812) (lf 3473789) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953559213) (lf 1080969471201902622) (lf 12953559213) (lf 12953559213)) (node (lf 16980353237) (lf 116011631378500) (lf 16980353237) (lf 16980353237)) (node (lf 2089207) (lf 936845490522554404) (lf 2089207) (lf 2089207))) (node (node (lf 846764701211852940) (lf 107214598930486) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 8412670172896167502018) (lf 1080980470345105492) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906676933) (lf 1004407183125233724) (lf 15906676933) (lf 15906676933)) (node (lf 9445881518900173848766) (lf 140751448539196) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 127555161342088) (lf 1135017068199903304) (lf 127555161342088) (lf 127555161342088)) (node (lf 130305886871749) (lf 9298167925027583557696) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930667) (lf 1153018270757289992) (lf 68727060930667) (lf 68727060930667)) (lf 3309861))))) (node (node (node (node (node (lf 90119) (lf 3260711) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 954875282128011340) (lf 15772000427) (lf 15772000427)) (node (lf 130306960662733) (lf 7822338331533634011208) (lf 130306960662733) (lf 130306960662733)) (node (lf 13429788193594314408036) (lf 8707709954294892953608) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13490004103) (lf 3391829) (lf 13490004103) (lf 13490004103)) (node (lf 12282388627) (lf 8264961083723387158552) (lf 12282388627) (lf 12282388627)) (node (lf 680007) (lf 1071979315988381704) (lf 680007) (lf 680007)) (node (lf 141303419363561) (lf 8707709960891962720276) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 10268876947) (lf 3408255) (lf 10268876947) (lf 10268876947)) (node (lf 16980123837) (lf 954873077803057182) (lf 16980123837) (lf 16980123837)) (node (lf 1826911) (lf 17181696160) (lf 1826911) (lf 1826911)) (node (lf 17114783975) (lf 1153024869706203172) (lf 17114783975) (lf 17114783975))) (node (node (lf 990895282853150860) (lf 109962706837576) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 1630279) (lf 1144037462198173792) (lf 1630279) (lf 1630279)) (node (lf 9003074085041038983332) (lf 1062972120223285308) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 141304359002305) (lf 1153051259596275772) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 1597579) (lf 3359031) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 1144027563506122819) (lf 130303739076749) (lf 130303739076749)) (node (lf 12322848423038629232654) (lf 9372026963314640552008) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 139104127393965) (lf 7010402336126691033100) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 13624254603) (lf 3490145) (lf 13624254603) (lf 13624254603)) (node (lf 134153036513428) (lf 9371846792941266337816) (lf 134153036513428) (lf 134153036513428)) (node (lf 2023575) (lf 1004410478438940684) (lf 2023575) (lf 2023575)) (node (lf 8892402629997261095088) (lf 1062942981286101034) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2080563219) (lf 900827138058944536) (lf 2080563219) (lf 2080563219)) (node (lf 12953575607) (lf 1144030862041055262) (lf 12953575607) (lf 12953575607)) (node (lf 141302345375905) (lf 122606687027238) (lf 141302345375905) (lf 141302345375905)) (node (lf 1007731) (lf 1153024870108856362) (lf 1007731) (lf 1007731))) (node (node (lf 1368227) (lf 864791194952532022) (lf 1368227) (lf 1368227)) (node (lf 12101532535098123534404) (lf 9371846809433940754486) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 9076870068535266164902) (lf 140751649931332) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3187075) (lf 1153052359644790852) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3375425) (lf 11074084997) (lf 11074084997)) (node (lf 16040583345) (lf 1135039060579942512) (lf 16040583345) (lf 16040583345)) (node (lf 132505178595529) (lf 9371900865823608832078) (lf 132505178595529) (lf 132505178595529)) (node (lf 13503584177088541573198) (lf 1153024868095590412) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1171471) (lf 3309933) (lf 1171471) (lf 1171471)) (node (lf 105015642841239) (lf 9298239960631389061144) (lf 105015642841239) (lf 105015642841239)) (node (lf 104576584825608356753915930) (lf 1004410478573158414) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 68727329300565) (lf 13959954488) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 84122774184073) (lf 11543273502) (lf 84122774184073) (lf 84122774184073)) (node (lf 141300197630113) (lf 900825490133680192) (lf 141300197630113) (lf 141300197630113)) (node (lf 1876163) (lf 1062972119015325738) (lf 1876163) (lf 1876163)) (node (lf 141304224768245) (lf 1044949474571255856) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 1324087979878400006) (lf 1144021519950659638) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 1044945627757707400) (lf 9371954895824997842998) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16175145189) (lf 140753462091886) (lf 16175145189) (lf 16175145189)) (lf 3293453))) (node (node (node (lf 10134560903) (lf 3424585) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176731336846) (lf 1143997876691779608) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 1728659) (lf 1004379691844468744) (lf 1728659) (lf 1728659)) (node (lf 17114718415) (lf 1153018271159943182) (lf 17114718415) (lf 17114718415))) (node (node (lf 149536802701320) (lf 3195253) (lf 149536802701320) (lf 149536802701320)) (node (lf 8254890035) (lf 927841584031383582) (lf 8254890035) (lf 8254890035)) (node (lf 6510321749) (lf 140752454844436) (lf 6510321749) (lf 6510321749)) (node (lf 2007253) (lf 140750643003460) (lf 2007253) (lf 2007253))) (node (node (lf 10403094669) (lf 123158389325854) (lf 10403094669) (lf 10403094669)) (node (lf 97926681079912863791333380) (lf 954875282731991116) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852630117) (lf 140751649767472) (lf 7852630117) (lf 7852630117)) (node (lf 14093884496544365527102) (lf 140750642249784) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 11879637129) (lf 1135014321366990912) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 9371864829330008408128) (lf 42336231399437) (lf 42336231399437)) (node (lf 7181262891) (lf 882793497022201864) (lf 7181262891) (lf 7181262891)) (lf 3522841)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195179) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292621) (lf 1080976073842098252) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886822541) (lf 7822347338732888768584) (lf 130305886822541) (lf 130305886822541)) (node (lf 132507057873069) (lf 1153025967338799112) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13490135177) (lf 3424599) (lf 13490135177) (lf 13490135177)) (node (lf 12685041829) (lf 7379562404179991855128) (lf 12685041829) (lf 12685041829)) (node (lf 974919) (lf 140752454746120) (lf 974919) (lf 974919)) (node (lf 132507191877809) (lf 792723705108496420) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253525) (lf 3539327) (lf 1253525) (lf 1253525)) (node (lf 16980091053) (lf 1144024264971190302) (lf 16980091053) (lf 16980091053)) (node (lf 778271) (lf 1004400584444756004) (lf 778271) (lf 778271)) (node (lf 17249001705) (lf 936845490656772134) (lf 17249001705) (lf 17249001705))) (node (node (lf 10551960982613777367054) (lf 123156846370912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 98531217785703672605851654) (lf 7379562420672666271798) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449927751) (lf 140750105600060) (lf 7449927751) (lf 7449927751)) (node (lf 141304358904033) (lf 8707746012778725933118) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 872488965) (lf 3211577) (lf 872488965) (lf 872488965)) (node (lf 8707655931444491223180) (lf 1080980471888609364) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 131405666967755) (lf 9371873843126332932172) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368015970476) (lf 747685508469276684) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1155085) (lf 3195235) (lf 1155085) (lf 1155085)) (node (lf 34638441930803) (lf 9298077831044803428376) (lf 34638441930803) (lf 34638441930803)) (node (lf 5973385241) (lf 1071979316256817164) (lf 5973385241) (lf 5973385241)) (node (lf 8255348851) (lf 855780696961564720) (lf 8255348851) (lf 8255348851))) (node (node (lf 12282175639) (lf 927848735823216664) (lf 12282175639) (lf 12282175639)) (node (lf 139650863194294) (lf 1135039055815114782) (lf 139650863194294) (lf 139650863194294)) (node (lf 1153045214564843680) (lf 116012436733990) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 16980599019) (lf 140751448391722) (lf 16980599019) (lf 16980599019))) (node (node (lf 160531180961796) (lf 927841589735833654) (lf 160531180961796) (lf 160531180961796)) (node (lf 12101532535098123517960) (lf 9298077847537477845046) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 13282160193960349040712) (lf 130856045379694) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3252619) (lf 1071986467645800556) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3506497) (lf 13221601413) (lf 13221601413)) (node (lf 16040419495) (lf 1144052852273938499) (lf 16040419495) (lf 16040419495)) (node (lf 132506252353741) (lf 9372026966613175435342) (lf 132506252353741) (lf 132506252353741)) (node (lf 16175194347) (lf 140751448145932) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301854223) (lf 3244399) (lf 5301854223) (lf 5301854223)) (node (lf 1107989974220161190) (lf 105564659515422) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 2056413) (lf 1062972117136277518) (lf 2056413) (lf 2056413)) (node (lf 1675407238955302996) (lf 882808891795603516) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 87971199107220) (lf 100060054863902) (lf 87971199107220) (lf 87971199107220)) (node (lf 9445602264933595480224) (lf 1008911881190768704) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1892547) (lf 122607358115888) (lf 1892547) (lf 1892547)) (node (lf 141304224719037) (lf 140751448440880) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1499303) (lf 918841539252813888) (lf 1499303) (lf 1499303)) (node (lf 5302231115) (lf 7527172407557188288576) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 936825697433911304) (lf 16175145161) (lf 16175145161)) (lf 3440913))) (node (node (node (lf 11208351879) (lf 3293515) (lf 11208351879) (lf 11208351879)) (node (lf 1450157) (lf 918828892184739864) (lf 1450157) (lf 1450157)) (node (lf 102762089264516544363790356) (lf 1004392885984198664) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856946225) (lf 1153025967741452302) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 3449251) (lf 10134659219) (lf 10134659219)) (node (lf 11585104751533025017882) (lf 1135007169977434142) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 8389369941) (lf 116010289201200) (lf 8389369941) (lf 8389369941)) (node (lf 2023543) (lf 134154378543220) (lf 2023543) (lf 2023543))) (node (node (lf 12684894357) (lf 138551552344094) (lf 12684894357) (lf 12684894357)) (node (lf 125907840344261) (lf 1144026467081896012) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 1071979318806954034) (lf 7852564517) (lf 7852564517)) (node (lf 141304358985967) (lf 8707718990081450033212) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 15637815461) (lf 927851485340483656) (lf 15637815461) (lf 15637815461)) (node (lf 12249124504285601153092) (lf 9298086860234290741312) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 15906726059) (lf 140748226887688) (lf 15906726059) (lf 15906726059)) (lf 3473695)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 103915460059277) (lf 1144026463994478659) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707800064226900869260) (lf 9371873840927309676616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104396091621) (lf 1062963870396416008) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 2885787659) (lf 3391835) (lf 2885787659) (lf 2885787659)) (node (lf 16443138213) (lf 8265006119719660945432) (lf 16443138213) (lf 16443138213)) (node (lf 1728711) (lf 1004392886252634124) (lf 1728711) (lf 1728711)) (node (lf 141303419347153) (lf 792724804620124198) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 14295441557) (lf 107212584501272) (lf 14295441557) (lf 14295441557)) (node (lf 8523358271) (lf 1135019264605519902) (lf 8523358271) (lf 8523358271)) (node (lf 1843297) (lf 116012436717604) (lf 1843297) (lf 1843297)) (node (lf 16510779624) (lf 936853187238281254) (lf 16510779624) (lf 16510779624))) (node (node (lf 15101075617) (lf 131952938975299) (lf 15101075617) (lf 15101075617)) (node (lf 15503843527) (lf 8265006136212335362102) (lf 15503843527) (lf 15503843527)) (node (lf 16040927463) (lf 1044957721847988286) (lf 16040927463) (lf 16040927463)) (node (lf 17249050817) (lf 140751448555582) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409392645) (lf 3359035) (lf 1409392645) (lf 1409392645)) (node (lf 11879669927) (lf 1144030866671910996) (lf 11879669927) (lf 11879669927)) (node (lf 8191291231262545068174) (lf 9371900864724097204300) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 69826572574827) (lf 1071944681640542220) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 11610988683) (lf 3178857) (lf 11610988683) (lf 11610988683)) (node (lf 31339772698647) (lf 9371873814539030609944) (lf 31339772698647) (lf 31339772698647)) (node (lf 761931) (lf 122606285078542) (lf 761931) (lf 761931)) (node (lf 16846332147) (lf 1062946279820984368) (lf 16846332147) (lf 16846332147))) (node (node (lf 1253401) (lf 1080953530968047640) (lf 1253401) (lf 1253401)) (node (lf 35738356228145) (lf 900819992575541302) (lf 35738356228145) (lf 35738356228145)) (node (lf 942183) (lf 1071979318001647654) (lf 942183) (lf 942183)) (node (lf 2072701) (lf 936852088397725744) (lf 2072701) (lf 2072701))) (node (node (lf 1315106069256880132) (lf 1008906378532118582) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455614601) (lf 9298086854736732602422) (lf 114912455614601) (lf 114912455614601)) (node (lf 1621357445551800392) (lf 1062977070374420584) (lf 1621357445551800392) (lf 1621357445551800392)) (node (lf 3350935) (lf 1153052362060709992) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7231862348606289805445) (lf 3195205) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12819161231) (lf 864774695634059288) (lf 12819161231) (lf 12819161231)) (node (lf 1080978823360118984) (lf 9298239993616737894484) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114734831) (lf 738678309348737038) (lf 17114734831) (lf 17114734831))) (node (node (lf 1006739465) (lf 3408241) (lf 1006739465) (lf 1006739465)) (node (lf 35737953558553) (lf 116559775957022) (lf 35737953558553) (lf 35737953558553)) (node (lf 1826971) (lf 122606285127700) (lf 1826971) (lf 1826971)) (node (lf 139104664576213) (lf 1071960076145508412) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1269787) (lf 109962102112286) (lf 1269787) (lf 1269787)) (node (lf 581699) (lf 918844286689706056) (lf 581699) (lf 581699)) (node (lf 1990851) (lf 1004410480854859824) (lf 1990851) (lf 1990851)) (node (lf 9445872513900345000124) (lf 8707709977384637136946) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 15503646887) (lf 954870336271843392) (lf 15503646887) (lf 15503646887)) (node (lf 13893214411) (lf 8855337980866691924032) (lf 13893214411) (lf 13893214411)) (node (lf 1925227) (lf 936826796945555464) (lf 1925227) (lf 1925227)) (lf 3178773))) (node (node (node (lf 1122313) (lf 3457357) (lf 1122313) (lf 1122313)) (node (lf 1974449) (lf 1080958478770372632) (lf 1974449) (lf 1974449)) (node (lf 990909030104334484) (lf 1004406080123928584) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13577312605488510992432) (lf 140751448162318) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1220629) (lf 3391869) (lf 1220629) (lf 1220629)) (node (lf 1548349) (lf 927847081589604382) (lf 1548349) (lf 1548349)) (node (lf 16980386013) (lf 116011094507580) (lf 16980386013) (lf 16980386013)) (node (lf 8523800631) (lf 140753058922600) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684796045) (lf 100067101294627) (lf 12684796045) (lf 12684796045)) (node (lf 125907571875973) (lf 1135020367338766414) (lf 125907571875973) (lf 125907571875973)) (node (lf 15638241477) (lf 127558314950712) (lf 15638241477) (lf 15638241477)) (node (lf 9445881521099734106334) (lf 1153029269363392572) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 127555161342116) (lf 1080973869248479267) (lf 127555161342116) (lf 127555161342116)) (node (lf 12249124504285601103884) (lf 9298113881832055013440) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16846250155) (lf 7010555456314998652936) (lf 16846250155) (lf 16846250155)) (lf 3195173)))) (node (node (node (node (lf 1335431) (lf 3162419) (lf 1335431) (lf 1335431)) (node (lf 130304007577765) (lf 1080977173353726030) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 8855446071655795523656) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 1153051256106614792) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 5033517067) (lf 3375457) (lf 5033517067) (lf 5033517067)) (node (lf 16443220117) (lf 7600959361861928157208) (lf 16443220117) (lf 16443220117)) (node (lf 2023647) (lf 122604942196748) (lf 2023647) (lf 2023647)) (node (lf 141303419314353) (lf 801734202898137130) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 14295408773) (lf 878301993096364056) (lf 14295408773) (lf 14295408773)) (node (lf 4228309023) (lf 1144027563506122782) (lf 4228309023) (lf 4228309023)) (node (lf 193520556818524) (lf 1071979317867429924) (lf 193520556818524) (lf 193520556818524)) (node (lf 8523849851) (lf 8707664936990316838954) (lf 8523849851) (lf 8523849851))) (node (node (lf 319523) (lf 139649520484387) (lf 319523) (lf 319523)) (node (lf 1646665) (lf 7600959378354602573878) (lf 1646665) (lf 1646665)) (node (lf 16040911047) (lf 140752455188542) (lf 16040911047) (lf 16040911047)) (node (lf 17248952513) (lf 1071971073677705284) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 4630683653) (lf 3178813) (lf 4630683653) (lf 4630683653)) (node (lf 12819243175) (lf 1135030264486920288) (lf 12819243175) (lf 12819243175)) (node (lf 114912858317001) (lf 9298239989218691383372) (lf 114912858317001) (lf 114912858317001)) (node (lf 69826438324303) (lf 1153018271025725452) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 13758472325) (lf 3342697) (lf 13758472325) (lf 13758472325)) (node (lf 93696104730989123407855638) (lf 9371900836136794882072) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 679963) (lf 1004399483456716814) (lf 679963) (lf 679963)) (node (lf 16846315699) (lf 855781796473192498) (lf 16846315699) (lf 16846315699))) (node (node (lf 10330573028832560988180) (lf 1144003925751349272) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1441187619047702576) (lf 1008906383632629814) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 106994141370981130044981282) (lf 1004407181917274154) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 14020088513050675216444) (lf 8707718983484380266544) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 1876133) (lf 1135014320695902262) (lf 1876133) (lf 1876133)) (node (lf 128106595131529) (lf 9298113876334496874550) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 1099008066416705644) (lf 15638257865) (lf 15638257865)) (lf 3383707))) (node (node (node (lf 2617368583) (lf 3342661) (lf 2617368583) (lf 2617368583)) (node (lf 855780697633505422) (lf 954846689523646488) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 696403) (lf 9372026976508780085344) (lf 696403) (lf 696403)) (node (lf 16040943823) (lf 1062937482520002574) (lf 16040943823) (lf 16040943823))) (node (node (lf 1225005487863463944) (lf 3506545) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 4228358187) (lf 139649520484382) (lf 4228358187) (lf 4228358187)) (node (lf 2056395) (lf 1004410478975811604) (lf 2056395) (lf 2056395)) (node (lf 16980549845) (lf 1071961175657136190) (lf 16980549845) (lf 16980549845))) (node (node (lf 1269899) (lf 113260637044766) (lf 1269899) (lf 1269899)) (node (lf 1663171) (lf 1080973873275338824) (lf 1663171) (lf 1663171)) (node (lf 7315726437) (lf 1044957720908464176) (lf 7315726437) (lf 7315726437)) (node (lf 2089087) (lf 114361826246712) (lf 2089087) (lf 2089087))) (node (node (lf 127005875298439) (lf 1080969474624847936) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893197963) (lf 7822338327135587500096) (lf 13893197963) (lf 13893197963)) (node (lf 8255299691) (lf 747685508200841224) (lf 8255299691) (lf 8255299691)) (lf 3375385))) (node (node (node (lf 4899151881) (lf 3457359) (lf 4899151881) (lf 4899151881)) (node (lf 132504104607917) (lf 7379517368183718068248) (lf 132504104607917) (lf 132504104607917)) (node (lf 729171) (lf 114358336872456) (lf 729171) (lf 729171)) (node (lf 132507192107241) (lf 114359947919380) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10182981044251920580612) (lf 3506557) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1581245) (lf 1135012667535654942) (lf 1581245) (lf 1581245)) (node (lf 1810645) (lf 14161674400) (lf 1810645) (lf 1810645)) (node (lf 2023655) (lf 1153018272636338212) (lf 2023655) (lf 2023655))) (node (node (lf 990879889287708812) (lf 105564659515427) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 7822338331541218279556) (lf 1135023665873649748) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15906676901) (lf 1004410481660166204) (lf 15906676901) (lf 15906676901)) (node (lf 9408965512754617893054) (lf 8707908141265799938108) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 127555161325704) (lf 1135017065582231619) (lf 127555161325704) (lf 127555161325704)) (node (lf 130305886871693) (lf 9371954901322555981888) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727060930661) (lf 936846588155150344) (lf 68727060930661) (lf 68727060930661)) (lf 3326245))))) (node (node (node (node (node (lf 155655) (lf 3309863) (lf 155655) (lf 155655)) (node (lf 15771984011) (lf 954875284275494988) (lf 15771984011) (lf 15771984011)) (node (lf 121510062301325) (lf 8855355999663247949896) (lf 121510062301325) (lf 121510062301325)) (node (lf 13429734148749317144652) (lf 1153024867827154952) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10268778629) (lf 3424597) (lf 10268778629) (lf 10268778629)) (node (lf 16308953267) (lf 8855256894083166552088) (lf 16308953267) (lf 16308953267)) (node (lf 974931) (lf 1099000913752653832) (lf 974931) (lf 974931)) (node (lf 132507192074449) (lf 1153024868632461332) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1220755) (lf 3441023) (lf 1220755) (lf 1220755)) (node (lf 1548461) (lf 1008916274136809502) (lf 1548461) (lf 1548461)) (node (lf 794719) (lf 1004393987374891044) (lf 794719) (lf 794719)) (node (lf 17114783927) (lf 936853187104063524) (lf 17114783927) (lf 17114783927))) (node (node (lf 10551960965571011592206) (lf 109964250415176) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 5302198343) (lf 1135039059036438640) (lf 5302198343) (lf 5302198343)) (node (lf 1892455) (lf 1071979319478042684) (lf 1892455) (lf 1892455)) (node (lf 17249067249) (lf 1153052359107919932) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 1597587) (lf 3424567) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 1144027568137027662) (lf 130304812884109) (lf 130304812884109)) (node (lf 12322920488879339945998) (lf 9372081006510169096264) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 9298240007368016167116) (lf 936826797213990924) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11476787339) (lf 3514795) (lf 11476787339) (lf 11476787339)) (node (lf 1098981675118133396) (lf 7822338305145354944536) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1108007568218308758) (lf 116012436520972) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 9445818464106941382832) (lf 140748898172970) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 3691241495) (lf 918823944382414872) (lf 3691241495) (lf 3691241495)) (node (lf 140200686117047) (lf 1080987063388209182) (lf 140200686117047) (lf 140200686117047)) (node (lf 1153045214564942032) (lf 1004406082137194534) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1007723) (lf 936853187506716714) (lf 1007723) (lf 1007723))) (node (node (lf 1400995) (lf 878307492667850806) (lf 1400995) (lf 1400995)) (node (lf 12101460469257547055112) (lf 7822338321638029361206) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1908841) (lf 129756331606099) (lf 1908841) (lf 1908841)) (node (lf 3195139) (lf 1062977069367787624) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3408193) (lf 13221568645) (lf 13221568645)) (node (lf 16040468623) (lf 1144046257687216240) (lf 16040468623) (lf 16040468623)) (node (lf 132506252353743) (lf 8855446074954330406990) (lf 132506252353743) (lf 132506252353743)) (node (lf 13503584177088541540430) (lf 936853185493450764) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 2080497675) (lf 3342701) (lf 2080497675) (lf 2080497675)) (node (lf 135802505322675) (lf 9372026936926361485336) (lf 135802505322675) (lf 135802505322675)) (node (lf 1827037) (lf 116012436537358) (lf 1827037) (lf 1827037)) (node (lf 1675407238955417700) (lf 129753110380600) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 88520954929289) (lf 13087637534) (lf 88520954929289) (lf 88520954929289)) (node (lf 869299194305052832) (lf 918839888643194944) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1876131) (lf 1071979318270083114) (lf 1876131) (lf 1876131)) (node (lf 141304224768237) (lf 1062963873080770608) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 1324114369164140578) (lf 900825489529700416) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 1044949476249747592) (lf 9298239977124063477814) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 15638241481) (lf 140753864745076) (lf 15638241481) (lf 15638241481)) (lf 3326221))) (node (node (node (lf 11208302727) (lf 3457353) (lf 11208302727) (lf 11208302727)) (node (lf 1450033) (lf 819749700382408728) (lf 1450033) (lf 1450033)) (node (lf 1744981) (lf 1004380791356112904) (lf 1744981) (lf 1744981)) (node (lf 9372026984762366017742) (lf 8707709957593427836942) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 1204243) (lf 3277173) (lf 1204243) (lf 1204243)) (node (lf 8254890027) (lf 954863182198259742) (lf 8254890027) (lf 8254890027)) (node (lf 6510321741) (lf 122606553661476) (lf 6510321741) (lf 6510321741)) (node (lf 139104664461525) (lf 127557308776552) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12684845205) (lf 131952334995486) (lf 12684845205) (lf 12684845205)) (node (lf 97926681115941660810297348) (lf 1008918478260535372) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693637) (lf 140752455073840) (lf 7315693637) (lf 7315693637)) (node (lf 14093884494345342271550) (lf 129756331606072) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 15637815463) (lf 1144019869408149568) (lf 15637815463) (lf 15637815463)) (node (lf 59929625468997) (lf 7822347334334842257472) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040960235) (lf 114359947821064) (lf 16040960235) (lf 16040960235)) (lf 3359007)))) (node (node (node (node (lf 1106053) (lf 3244331) (lf 1106053) (lf 1106053)) (node (lf 130304007577771) (lf 1135019267223158860) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306960629901) (lf 8265069196502723313736) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639757) (lf 936856483759947784) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 900803497552822404) (lf 3490135) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12685041813) (lf 7527136356769936703512) (lf 12685041813) (lf 12685041813)) (node (lf 581655) (lf 1004380791624548364) (lf 581655) (lf 581655)) (node (lf 141303419347177) (lf 846766900637040676) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14295441557) (lf 13086515230) (lf 14295441557) (lf 14295441557)) (node (lf 1564735) (lf 954875276826345502) (lf 1564735) (lf 1564735)) (node (lf 1843423) (lf 122606552809508) (lf 1843423) (lf 1843423)) (node (lf 17248985321) (lf 1153018272770555942) (lf 17248985321) (lf 17248985321))) (node (node (lf 86441664369572064459407374) (lf 123158389948512) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893181639) (lf 7527136373262611120182) (lf 13893181639) (lf 13893181639)) (node (lf 7449927719) (lf 140752455172156) (lf 7449927719) (lf 7449927719)) (node (lf 141304358904001) (lf 1153029269497610302) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 1409359877) (lf 3227961) (lf 1409359877) (lf 1409359877)) (node (lf 8707709976289488486540) (lf 1135023665269669972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912858267791) (lf 8265096220299510841420) (lf 114912858267791) (lf 114912858267791)) (node (lf 9298226494919463764140) (lf 792721504743063564) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 5167489035) (lf 3260771) (lf 5167489035) (lf 5167489035)) (node (lf 31339772796967) (lf 9371864807339775852568) (lf 31339772796967) (lf 31339772796967)) (node (lf 6510288969) (lf 1099000914021089292) (lf 6510288969) (lf 6510288969)) (node (lf 7852679219) (lf 882802294725836848) (lf 7852679219) (lf 7852679219))) (node (node (lf 12282159251) (lf 954870333587488792) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 1144046255204073502) (lf 1581121) (lf 1581121)) (node (lf 843877) (lf 122609506500646) (lf 843877) (lf 843877)) (node (lf 17114816755) (lf 936846590839504944) (lf 17114816755) (lf 17114816755))) (node (node (lf 160535408844834) (lf 927848737836482614) (lf 160535408844834) (lf 160535408844834)) (node (lf 114912455614661) (lf 9371864823832450269238) (lf 114912455614661) (lf 114912455614661)) (node (lf 1621357445551800420) (lf 130856850686062) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3285391) (lf 140753327751276) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 11074183301) (lf 11074183301)) (node (lf 12819193999) (lf 1144052856904466556) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353737) (lf 9372081009808703979598) (lf 132506252353737) (lf 132506252353737)) (node (lf 140203907735783) (lf 1153049057351761932) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 13892706443) (lf 3285391) (lf 13892706443) (lf 13892706443)) (node (lf 1107989974220161174) (lf 109962706092062) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1810587) (lf 1071979316391034894) (lf 1810587) (lf 1810587)) (node (lf 16980549875) (lf 114361827065916) (lf 16980549875) (lf 16980549875))) (node (node (lf 84122707067016) (lf 107214597963806) (lf 84122707067016) (lf 84122707067016)) (node (lf 1153027620096835744) (lf 1080969475228827712) (lf 1153027620096835744) (lf 1153027620096835744)) (node (lf 1990891) (lf 1004406082808283184) (lf 1990891) (lf 1990891)) (node (lf 141304224653501) (lf 1153049059767681072) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1368199) (lf 927847087293972544) (lf 1368199) (lf 1368199)) (node (lf 7181279307) (lf 7600959383852160712768) (lf 7181279307) (lf 7181279307)) (node (lf 1974505) (lf 1152998479547695112) (lf 1974505) (lf 1974505)) (lf 3457297))) (node (node (node (lf 13355835527) (lf 3342667) (lf 13355835527) (lf 13355835527)) (node (lf 12953460909) (lf 927836091439497240) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632852) (lf 1004393985495842824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129856913457) (lf 1153029266276384782) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013707411) (lf 3187075) (lf 12013707411) (lf 12013707411)) (node (lf 11585104751533024952346) (lf 1144014369366392862) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 8389369933) (lf 122607358967856) (lf 8389369933) (lf 8389369933)) (node (lf 8523800691) (lf 17181573280) (lf 8523800691) (lf 8523800691))) (node (node (lf 14832378005) (lf 139648916504606) (lf 14832378005) (lf 14832378005)) (node (lf 112713432342661) (lf 954876382243618894) (lf 112713432342661) (lf 112713432342661)) (node (lf 6778560549) (lf 122608163455032) (lf 6778560549) (lf 6778560549)) (node (lf 141304358985919) (lf 1153025970828460092) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 15637717129) (lf 954873085252239432) (lf 15637717129) (lf 15637717129)) (node (lf 12249052438445024641036) (lf 9371873836529263165504) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16846282987) (lf 936838891573641224) (lf 16846282987) (lf 16846282987)) (lf 3490079)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 1144026468625399884) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854109071898132620) (lf 8855392028460266979400) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 1071971069651173384) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 2885804043) (lf 3440987) (lf 2885804043) (lf 2885804043)) (node (lf 16443138197) (lf 8855301930079440338968) (lf 16443138197) (lf 16443138197)) (node (lf 2023635) (lf 1004393985764278284) (lf 2023635) (lf 2023635)) (node (lf 141303419347121) (lf 846768000148668454) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1220741) (lf 94568939978776) (lf 1220741) (lf 1220741)) (node (lf 35738356211743) (lf 1144026463994478622) (lf 35738356211743) (lf 35738356211743)) (node (lf 1585320401457348696) (lf 122609506484260) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17181884648) (lf 8707745999584586399782) (lf 17181884648) (lf 17181884648))) (node (node (lf 123708011454617) (lf 131954482970736) (lf 123708011454617) (lf 123708011454617)) (node (lf 13893165191) (lf 8855301946572114755638) (lf 13893165191) (lf 13893165191)) (node (lf 16577798375) (lf 1062972120357503038) (lf 16577798375) (lf 16577798375)) (node (lf 141304224686305) (lf 1153051259730493502) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2483134469) (lf 3391803) (lf 2483134469) (lf 2483134469)) (node (lf 12819243179) (lf 1080987066810892384) (lf 12819243179) (lf 12819243179)) (node (lf 8781650092566125297806) (lf 8855446073854818779212) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826572574823) (lf 140748226920460) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 13758472331) (lf 3211625) (lf 13758472331) (lf 13758472331)) (node (lf 65424767508519) (lf 8265096191712208519192) (lf 65424767508519) (lf 65424767508519)) (node (lf 1007709) (lf 1004392886386851854) (lf 1007709) (lf 1007709)) (node (lf 16443662515) (lf 1071953479075741744) (lf 16443662515) (lf 16443662515))) (node (node (lf 31337759285257) (lf 1080971123154092056) (lf 31337759285257) (lf 31337759285257)) (node (lf 35738222010417) (lf 918834391085056054) (lf 35738222010417) (lf 35738222010417)) (node (lf 942187) (lf 140752454991910) (lf 942187) (lf 942187)) (node (lf 68727329366077) (lf 8707709976285125509168) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1417381) (lf 1008913531129298998) (lf 1417381) (lf 1417381)) (node (lf 128106595147913) (lf 9371873831031705026614) (lf 128106595147913) (lf 128106595147913)) (node (lf 1621357445551784008) (lf 1071984269629177960) (lf 1621357445551784008) (lf 1621357445551784008)) (node (lf 3449251) (lf 1153052362329145452) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1105927) (lf 3227973) (lf 1105927) (lf 1105927)) (node (lf 16040583335) (lf 900803493189894168) (lf 16040583335) (lf 16040583335)) (node (lf 1080987069898670284) (lf 9372026969911710318676) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16175194319) (lf 792721504877281294) (lf 16175194319) (lf 16175194319))) (node (node (lf 3288457229) (lf 3441009) (lf 3288457229) (lf 3288457229)) (node (lf 171528109367350) (lf 123156845821982) (lf 171528109367350) (lf 171528109367350)) (node (lf 1728715) (lf 1004396185324437524) (lf 1728715) (lf 1728715)) (node (lf 16980549875) (lf 140750106132540) (lf 16980549875) (lf 16980549875))) (node (node (lf 2080595979) (lf 109964249595934) (lf 2080595979) (lf 2080595979)) (node (lf 614467) (lf 927851485944463432) (lf 614467) (lf 614467)) (node (lf 1597603) (lf 114361021128752) (lf 1597603) (lf 1597603)) (node (lf 9445872513899808129212) (lf 1153024870645727282) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282290311) (lf 1008911880586788928) (lf 12282290311) (lf 12282290311)) (node (lf 15772262603) (lf 9298059838636526469184) (lf 15772262603) (lf 15772262603)) (node (lf 7449976939) (lf 1152999579059339272) (lf 7449976939) (lf 7449976939)) (lf 3195157))) (node (node (node (lf 1677795335) (lf 3359055) (lf 1677795335) (lf 1677795335)) (node (lf 16174817457) (lf 1135001674298916888) (lf 16174817457) (lf 16174817457)) (node (lf 1098999269653364884) (lf 1004407179635572744) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 1657386792662171696) (lf 1153049057485979662) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 46730922074131) (lf 3416479) (lf 46730922074131) (lf 46730922074131)) (node (lf 8389140541) (lf 954868679756480542) (lf 8389140541) (lf 8389140541)) (node (lf 1843421) (lf 122608164274236) (lf 1843421) (lf 1843421)) (node (lf 7986798647) (lf 1071986464424575084) (lf 7986798647) (lf 7986798647))) (node (node (lf 14832279693) (lf 100067102187574) (lf 14832279693) (lf 14832279693)) (node (lf 125908377247941) (lf 1144027566593523790) (lf 125908377247941) (lf 125908377247941)) (node (lf 15638241445) (lf 130856849883192) (lf 15638241445) (lf 15638241445)) (node (lf 9445881521099733975230) (lf 1044949475376562236) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 1044931881714614408) (lf 1080973869248479299) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 130306155323595) (lf 9371900858127027437632) (lf 130306155323595) (lf 130306155323595)) (node (lf 15772246187) (lf 7231916385199915925512) (lf 15772246187) (lf 15772246187)) (lf 3227941)))) (node (node (node (node (lf 1597575) (lf 3195187) (lf 1597575) (lf 1597575)) (node (lf 103915728511117) (lf 1135020366734786638) (lf 103915728511117) (lf 103915728511117)) (node (lf 61028197556295) (lf 9298167929425630068808) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590605) (lf 1153052355618258952) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9597722763) (lf 3408225) (lf 9597722763) (lf 9597722763)) (node (lf 16443023509) (lf 7822320290746845429784) (lf 16443023509) (lf 16443023509)) (node (lf 1826967) (lf 1004406080392364044) (lf 1826967) (lf 1826967)) (node (lf 132506789224625) (lf 846770199171924010) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1237015) (lf 864780748853870616) (lf 1237015) (lf 1237015)) (node (lf 8523341879) (lf 1008922871206674462) (lf 8523341879) (lf 8523341879)) (node (lf 193520556818520) (lf 140752454975524) (lf 193520556818520) (lf 193520556818520)) (node (lf 8389615723) (lf 1153019372550635562) (lf 8389615723) (lf 8389615723))) (node (node (lf 352291) (lf 139649520787582) (lf 352291) (lf 352291)) (node (lf 57729259987013) (lf 8265042165009354391606) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040911015) (lf 116012436979780) (lf 16040911015) (lf 16040911015)) (node (lf 17248821441) (lf 140751448604740) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630814725) (lf 3195197) (lf 4630814725) (lf 4630814725)) (node (lf 11879637135) (lf 1144037461594194016) (lf 11879637135) (lf 11879637135)) (node (lf 123709085573325) (lf 9372026965513663807564) (lf 123709085573325) (lf 123709085573325)) (node (lf 69826438291535) (lf 140746884055052) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 112711552835717) (lf 3178861) (lf 112711552835717) (lf 112711552835717)) (node (lf 93696104703966975552176150) (lf 8855446045267516456984) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1007691) (lf 122605076414478) (lf 1007691) (lf 1007691)) (node (lf 9224480056519836713138) (lf 114361155977266) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10330573028832560988168) (lf 1144021517937393688) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1441187619047669808) (lf 1080963977670688822) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1892581) (lf 1004410480452206634) (lf 1892581) (lf 1892581)) (node (lf 14020088513050138345532) (lf 1153025970023153712) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11611185285) (lf 1144014369366392867) (lf 11611185285) (lf 11611185285)) (node (lf 128107132035209) (lf 9371900852629469298742) (lf 128107132035209) (lf 128107132035209)) (node (lf 1908967) (lf 140753326932051) (lf 1908967) (lf 1908967)) (lf 3293449))) (node (node (node (lf 2617434119) (lf 3211591) (lf 2617434119) (lf 2617434119)) (node (lf 1071961176731369638) (lf 1008889885857398808) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 1745107) (lf 9372081019704308629600) (lf 1745107) (lf 1745107)) (node (lf 140203773452495) (lf 140748226936846) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 149534520999944) (lf 3539313) (lf 149534520999944) (lf 149534520999944)) (node (lf 4228358171) (lf 864791188308672542) (lf 4228358171) (lf 4228358171)) (node (lf 1663131) (lf 122609506353172) (lf 1663131) (lf 1663131)) (node (lf 2072821) (lf 140750240350270) (lf 2072821) (lf 2072821))) (node (node (lf 10805797013) (lf 113262784528414) (lf 10805797013) (lf 10805797013)) (node (lf 1613893) (lf 1135017068803883080) (lf 1613893) (lf 1613893)) (node (lf 7852597349) (lf 1062972119417978928) (lf 7852597349) (lf 7852597349)) (node (lf 69826975227967) (lf 1062952873400696888) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 11879637157) (lf 1080969471201927232) (lf 11879637157) (lf 11879637157)) (node (lf 8634004080183119200394) (lf 8265060184905422045248) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449960523) (lf 792721504474628104) (lf 7449960523) (lf 7449960523)) (lf 3408153))) (node (node (node (lf 9740205143286557491204) (lf 3490127) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16174817457) (lf 7527091320773662916632) (lf 16174817457) (lf 16174817457)) (node (lf 729159) (lf 122609506254856) (lf 729159) (lf 729159)) (node (lf 141303419363565) (lf 140748226986004) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 1243039678052057092) (lf 3539325) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 16980123837) (lf 1144019866924613662) (lf 16980123837) (lf 16980123837)) (node (lf 16980353229) (lf 14966980768) (lf 16980353229) (lf 16980353229)) (node (lf 2023607) (lf 1044925280483213348) (lf 2023607) (lf 2023607))) (node (node (lf 990895282853200020) (lf 105564660326464) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 8412634141899923931268) (lf 1144030865128407124) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16443547845) (lf 122609506680892) (lf 16443547845) (lf 16443547845)) (node (lf 17249067261) (lf 1153049060572987452) (lf 17249067261) (lf 17249067261))) (node (node (lf 1400875) (lf 1135017070347386952) (lf 1400875) (lf 1400875)) (node (lf 121510062301381) (lf 9298239982621621616704) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722662989) (lf 114358336552968) (lf 62129722662989) (lf 62129722662989)) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p36223 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x6dc82f50678682386a832d05b00ba382c82581c88f4f1e9c006506391d6210215cc19d038e072415c805d1c16093c6ea504b8b1e412a830c0a320bf17b482ec1a30411416e0ce82b3038e07142c7805d1c2e094c6ea50598b1219bc2d750578e6a18a470d86690cfe1a3c70b90131c2540561248df082f3028c0bc8169202a08242fa84e2a0ab119c2348e0f20a70d641c1c40d070515ae1a9856b08d20da2828c29b1c31413e20583fb09c520763d2881d05054136477881c8fcb04fc3ddc7bb0fc9412e1288e16a04b40946f95049904223ac40750478a7a22fc47788aa8ea71d4c266875a858f373404a857d1c0638640008df901ea00d415282f901660b7439a80d707c2382c70d8de71baa0b1c3478626858f37346ec8035034631ec63f8551058e119c23483831c1d0b1e2a8854f068203fc08080e7026a0a2c0cc82c5058e13dc811904580de129a821c3590705239e46788e6a083095c705503d8bb6067c81e503f85c6380a81ec09507d6181c45f903b8f4a202c10050379c2e40d612d8dd4918f1ed4463502f91de1ffa816c8bf0c0d40ae1f080b298fb19fc70d48038f5a200a63cc813116714f43da88b291cb189c411c5e90bd6138a3ebc7ff11de20520eec559005207742ac80290e121ef609882d28f6f200410cc8f110190006000902f00020864356c2dd05d237f4324c28d1c05086611a8df28003000470c86490d5a382c0008e1905b608623d7c7af10451ab60008e190536380c11b8df3052a4092324c29b1c05145e40e88ef1055086614a8dfc800337c4000821903da384a1d0d0330f81086610c902d1bfa37fc1598e0b051a380c0ce858b07421cd439b8e151c3615f434b86290baa17b46f982431baa025c80588010f52203410043a18b16157c8158dd90fae16cc1ce88530d9a238c3d287ff1bfe157c8158dd90b161f5c2d9839d10a61b3447387af10b216bc15b82b505661b0447283e70742383a1f3c35900a6160c1bf43a1a05637641ce88530432157c3608c7d18f231ec1a9835f007a0e841cf83690926222c44687bd0f6e227443d8907206a192470a83e70a2e2df470d879316f1192646488ab0cd2162c2af819d18fa15f431585d50bce17b429e8e171be61ab480587630c920f3421248e5a05637641f088e51c1e0d4c01e836891cb40ac63d835900a6160c7fa838090a7119c2348e0f107f0d64029858307011f5e2af902d1bfa40ac6ec88b5116e1e943d487ff0fae20fc46088e50d9a1b1c23384690a6e383c1ac80530b060e0c1f0828d10a6182470a48539c0610346e682f9006a37fc2c5819d05aa03ec00381c8800337c40ce902b1bb207b4709855f0b16000423384691c1e0d64029858307020e742d99037116900066f881ed1c26162c2af86c12056376463d88531c1e0d640298583000216cc1ce838106fe3fd627c84768003067445a88b70f4a1ea43ff87d71fea000481d485383da384c2c5855f033a40ac6ec803d10a619a42d788b5116e1e943d487ff0fae3fd481dc00701fd214e8158dd9007a07b4709858b0432067481b83530abe214c45a88e306d216bc36683e10c021cd43168e14a07306740e350378f4a1ffc0e3503589fa11ea819c8ef101540b66ff82af033a1abc8158dd901d60a0c40f87a9100207b4709858b038d40ae10c902d1c2a15f40f6829905260a7c7098e031bfa38642af902b0e6a386c34b86290bda0b8c6f95031900223c440f502f847a382a815c6af034240ac6ff502d9bfe0a64149829f1c0637f470c873703421abc2b2902b83be07b46f88e13055e1b1c47187a50ffe20747fa9027800e0a0a20dc6ff0e29105620d84cb0829408e7f781828433408c7078583043a385410c8e03043637341058df3037e409c1718dfd052a38642b28e190e6e376401a80950bb631ec8158609016623143e2c89b0f8940ae1ac83e1070640a627e8476a04f0a4c8125023843637341058df3012a087470a82191c06159c1f59023204b0b8c6fe502380720d4c14982951bb2386423480b306d240863e1885791d6215a80fc09501654076461901b91d61fda80cc569202f00ec0da50158bee02a410450138b1216ba808cdcd201f035c6ea500d89e214a2318c2270c5b18b42a08630a017067c02e81c8a0131f24803c9030fcd401602d858b0391400e1a9803f06d238642348dd8a0030c1c0df811705513ffe0ae80a909c5219e46d88669ffb143c7fdc45f094d3fe6287879b0a553f7e287843f07aa10d26aac5111fbd354e6aa8d53094d32866508ca3094d3fde2f786669feb162c0e54ff386b211c42bf83828bdf17c42f784e29fe30f6c27185ef08753fbe0ad815d00513fb644f85b791ee22122dac5b70a5e16d27f5c8f7113d3fa65e0860117853f9e1ee843a90ff068c0d281f88ed7144c253876b09c51ee63dc887e9fcb04540a7448b8922122c3b14fe38a220e3c1ea843d08693f8628784431fbf0e3c21c4fdd871e143c22184349fb7143c22484f30a4d3f661ea84109faf1f9c48187dc9fab1d8c7e9c7ef114e242a30fc5890bc2190a307c60f0c3e15627e8c6110c4215627e7c08d07893f3618b8fc69f97141c25484e50a353f26273851c9f8f049c0c44fc589ce0fba7e1ce171c2a19b46fc4fc18a0e12c428f4fbf89ce3ef62838fbb8962145a050c0a1014a138a7dcc19b0361) (ReplayFast.packedGroup 6 0x163c02e88b8a02f37fc0d687f311de1ffc16e905b1be50e0e3ff88ef0fe600046f7819b05220a3c70c8dd90ada405a0d9c8ef0fe606b20bac175036508868078df2836b08846ff80011bde066c1c181b51be50e0e0008def20a20e0c6f850519c0608f483350159c2e3754406c5e1207506b60008def033606b2110d015044237ca1c1c383048619266ea847b80ba066c23d81c90a5e14cc0d79003207511ee0cd87ff100223bc47887f3101a06bc298903a8707382c1108648835b06bc3da81ad0ad238641c18e14844300046f7819b0442087c70a847b1b99410603584a6a07f1fd4478882ca077025c10050318fb6233c3fc50278dfe40962e98714a02b37fc0008def033606d6107820d1c2a37342b48037036a1fcc47787ff201f08d411b8df120b6382a801d0330fe53fce0008def1c3215b4314862d0af60f848018e0e91d3226c42d440fa05e1fca1fec3fd081e138a45cce17048e375223dc5db012a40ec23d48538b1616ca41ec3930051207e1a9846906cd207604b80011bde066c10085e105ba410470b4175807600dc6ec81751b990e0e2bc80011bde00ac01f803b006e383c6ec8dcd06b211c41c147b5833615b40d747a98b1e178482b47a58cd2189a3b9c0370559192616e8e0288f71fcc0008def006e00046f782ad833606b214cc0370513066c2b181b4801701447f940018512403c6f980010bc2385c2998dff0016380c1468dfd05320ab4820400ba01e37cc0059066858f1ed4474400b8512403c6f980010bc2095c70b40018512078c70980010b12385c23d904080030004701828d001637f214cd00f1be6067c14c829b1bb2386407586af103a0b1a005c28903c6384c8078df3033e0a6414d8dd91c321abc2af82c70f4a202c4558201001614f2163c28903c6384c2af88b511c616cc364839d10a5000614481e31c2637fc0008df9066e0b1c14a8e190abe11ec70586491c2e19bc13585af10321ab647588b88c93095c144447ba01e1ab46f942c7a01e4092144d00f1be237cc0cf8dff05120b1c6fe82af038e20043d4881f207e403c6f9819f0532376407582830d5e4142163d00f1be60b1c3568e0a858f00046ff8df90c920a248078df11be60a3470182951c320b1c70a85db0e6e417c82b42c798fe068c00081fb0aee0b1c2ca85e70cfa06dc31487730c5613fc146847b0f2a1d523b9c4dd0e561dcc2ac866706b6096c21a447b836e00040fd82c70cfa15dc2f3862b0c5213fc14685950346260c2ac82870d7a1d543b8832c858f06dc144800103f615dc6ff9027201e37c46f98df918f6385c2f09031051a415c3d287c10faa205441e826b202a3f0c0dd8293052a376470c82c720aa030c5a58501081a11ea82bc19f0ffe202c0e49035800a0802818c0011bf2192619b86488f5b0cdc1354289836e14d48078df11be6067c14490351c060a3414c8dfd1bb21eb40758005206140d66f8858f1c2e14cc8078df3033e415c10086ad012e40d47055057800237e46ff83370512202c3d2882b05ad0a260d1800103f615dc6f8858f1c2e161c2998dff201e37cc0cf8df9055e0acc6fe828d052a380c70c833720ae009c14485590bce385439b905d0402202c82fc7a5107a0be282ece0b1c2e403c82e8df2a0af403c6ff852f0a6637c42c78e170566382c6f9819f20ae1e94405820120bb025c81a5057800237fc0fd85771be20abc6fe828d1c060a5470c82ab107a22d482b5027a0ba409c6fe81b70042403c0008df11be6067c6ff81fb0aee0a3414a8e031c32417c40587a5107a22d4830852f0b1e385c8348dd500ba07141559057800237e419b81a305f21cdc1458e150a9e415a834d00f1be6096c833c2dd1c1541860008df91bfe409c6fe801103f60a347018337201e417c40587a5102a09ac41e87d50f820a4c6ec829520ba37c46f9819f038e402c1598dd51c16027c12d82c71f85417e82e8091201e37c46f9819f04021ab429985e11c16402c81b505da04e37f40db80910022403c0008df3033e37e43ff88010f4a1ea43e087d5107a22d4471880d040214c429b85d50bb638542be8293051a0a546ff81fb1bb2380c70c833720ae0b1c82a86caa04f02448078df11be6067c81388010f52203440f820105c614dc70182991bb237fc07582af0505409e04887ad201e37c46f9819f038e0abc6ff4821865e1d7419647ada01e37c46f9819f0a6614d4100880d101e1ea43d68dff1002208415790270389412e4078803201540c61419031038940568338de68f471e8c006500f800237e46ff900f066e0cd47018e0b05320a6c1468dd91c3237f407586af034240546f882af0506207c3d488012096071a80acdff000237e480783350492382a807d00f1c1640540008df920d606748078e0b1bfe00046fc8251049e375483287ff0f4a2054135905f1f85403e6ff90690f4a1ffc807905b1be1403e82e900f036e41840f18e13000241b46fc5061839a2cfa807c1e31c26417418781b71bfe00046fc82ad1bfa0a3414a8e031c32092c80790611c2a19c439b8b4f170e1e541a4500f9b9a00048078df8a0db09343378e16a0bb00046fc906b20d21e943ff905d1bfe00042f685f31c2e1a940f18df1033a0acc2c781c6a0d341a40008df920d7028c0539010a0d320540008df920be41742f98fc304d541760db905ca0bf)) (q (ReplayFast.packedGroup 6 0x1f4a3e6c7e10f9921de481887682831b7c3aa41398282120c09c47978f2e437a886c44b0829442e3f08848a167117c859447388be11ca2b5c45f0ad5236646d88d8a213129438951078dfa16e438851058a261dfc37d8776a1671b748595103908a0cfa846c45f09f642323d4c31302420cec3d48fc2a2033fac42350a586423f562858fd4823b047485250ff8946128416747998f3209dc1a450fd87aa138a87dc0ad01bd434628384e90e3a434276ac3211dbd0b3631d8ed485970b2c25282cc9fab3f540c450d78e0e435a87cc10f1ba9435e289878521ad43de3758476a1eb0bdc19d50f38c023b6a878c18921df1ea419f50ed8e9e0cf2875c66b0e7143a67f7817c906f23dc41b50e788ba0d84235482592062092872c65b0e01222e481888b09251c0638087050ab1438e832833ea053117c81450e1898640d286fc50f089e149a3f3c9030fce426a427c851109d437608690db8a060c2c0bf50d9921221f646d887ca1af1ca43bb50d580fa04fa869c6eb09f61d52853c50d0646429a868c76320ae146a867c5150331433603e81aca197028401450c980fa0eaa863c10d1ba943163958754a18704340a650c18dfe1c4a85fc71d206942f6279844d0a4d42ee418853d119e22ba85cc48f027542de03e813aa16b142c37a831f0ec5429e38e90a71f8d14662578518a16713ec23b507f85da0a0416748a5908a213448188a70fce229483f81888fe321443f850b189c21d5215ec2bd104f23b441350af827a42b645087e191da1f82855c6fd0df21562854c4f72139429e7e99034a14b042401450a3908a213448188a70fce22940c484b90a35405e18c901720a11d3e3a78900a14304840c490691f75427e3298432a0d341a43f350638e621cbc2ac47ef8fde418c19e4ff588be3fd284ec45f08ed11ce1b58472a137049c7e1509989d2425e283889d0a393b0e76183371d59425622f8472a127140c1858754a123229c452508f8a061d42846c10f08ed422e7eb813ca11304847e150878726129a6ecc5c31bb142167e0889d2107240c3f38fc2a1033f0c3f3890320fb211483e507f8906146a83ec2f7067941ee2d38716a0f3196c3308558a0ef01f41d350758da61b8c2ac50738caa1dd2836c7870df6144c36786db0e5241b2838c6d30dc641aa837c72105ee1cf2836c77520d7192c32785589be7142c6f95069920622726f9c51b113a240c3f389011be523d628588f4a0cf064c27b817ea0cb2294831c8a710991ffe28781930ffd418607a82a0a0bf173438b505d825204ac0144e198a1e386282dc71d1f9640d482bc89d20ab240c48050518a161bd418c8762a06f04340bf50358a161bd419187629c33065470c50179202240c422833a91eb13a43248e0b11ea120447b889f0a35405637a83191c15404608581030051403e28787fea01b143c27b852a9fe70e3c1e34feb91ee23d27e1c50d062605640c44e1989ee1e7c2954885910a23dc431488791da221a709c45d095211bc7f68fca9c17142c38e86490ec637fe47a88f7120937f644288f70fbd37ce0c484910ec537c62ca87749bdf3fac47a4dd98df6144c2dc85590e62192c3ba4dd5825a05326e6c8f711ea31ee390873c90b70334071481d8d9e1b6c2ac480b914e1fba3ffc4f50f2614aa3fbc07501c51ea63f3874f92062112324c71d0e7918c6287900c8b471bec3728712836300fc0d845a189fa11d22b5c4f906d611d215cc3dd1fb9071e2d185a1094d06ce1028558835b06cc0bcce0b02d237f41748df3038e092c0d68179202237e2110c5710c5505e60d98e0b02d237f41748df3034e0b6c701821518f631fc0bc41c78366071c70541ad844223c43fa81ac844320046ff81b31c1605a46fe900f05d237ca0d9c0011bde066c0d98df10492095c12a8df31c2e3754406880f11d61fdc0d641b3836615ac6f941b382d237f41288e170b1e0ae40d987fe82d300046f7819b1bfe06b43f988ef0ffe05a46f882211c1618c46f9824f20ca3752318c2211c1605a46f8856b835a1fcc47780011bde1ea423d9036844305a40e3cdf1035a1fcc477880b0ffe37fc0008def03360acc82d81c7038a37cc2999034836b0124014416982d2382c0d687f311de202c0008def0336092412b8255202a37ca0b4c1ad0fe623bc40580011bde05a46fc819b0442373406b8dd504b2092c70b8df30bc206d2110c1691bf237fc19a80011bde066c0d687f30fea1fec47788f11136202c40b885b04d619a42b58df30c92375412c8e171f86178416e866f0402380c7098e1b00061c3c3a78e190c620a3c1f0840d04423762324c1ad0fe623bc4058de7103a05c4701456b82d206a41268fc3070717b40518217041108862b58e0e82d305a411b8df3000237bc11e82430c9237c20bad0630fed05a67058dff02d2380c0d687f311de1ffc16e822082d300046f78e0b0706384c2b181f902ea1fcc477880b02d238540008def033608d411f8df31baa176c81d41b5812a08020b4c0011bde382c1c18e130ac605d43fb88eb0f8607e40da82351be605a46e68037012a386c34b874f205618b20b4c0011bde382c1c18e130ac605d43fd889b10b606d4148828f1c3631ec63f86970e9e18b47f98169117317a41fe4175800237bc0cd8174870737fc0f38df10566405c7018383000237bc0cd81c7038a) (q (ReplayFast.packedGroup 6 0x454e8a98738a13f427c1e3835f0942454c23551cda31a2d228e5c467168e29a45a2807d06c206b47cd91c9808e0df28e3c7210e7147165a990b51665470e062806301be023c05691c1808e46fe209841507ae18a48dec5c90af21c527f8c4670a020d7c7f8804708d605ac0b883810d82160c15451bb8d820f048dcc35f08d523b609888eca36f242c405818ca36b1e6c29351b38f26149a8d8c30b03053fb67f6846aa35f415c28d51ad88da16dc44f851aa357223c48550e989ee43a28d4c71d0ec5469e3008676a34b174c8b9d1730789468e1908188a3432d1c5a88b4f0c5a18046f4519f82aa2b348cec31d0311466e2d38714a3330a1407951978afe0dfa8cac3d50865464e1c38428a32313dc294518f8e460c747ea518d879a10928c5c4c108494626062818691271ec444951878aea0dfa8c2cdfd0275460e0e682648f7b073416941d383a61ef28c0c421108545fe3008672a2fb07340fd517b8f461f528bcc13f0fc2228428f5177a00e227428f5175879a108a8b9c4a10e293f1e7e391110e522d4a8adc3cb0bf2105a8aac7a3105545260e682caa1470fdc271509f8ba60f22838c57506f540ee0de81bb20853fc61af8b451fe20e9c20b838707aa2d2280cc38f07813fc65a2835f008e15ec1d3837f070a0e1c1fd8fc9886a2d22709c6c10e7137661c2848d070e1d845a486330871240e021804708e923de09888f180d2129a1bbc377212923be36085f90e7123b6097802891d71804470c3ed084621dc43848db8e6a4552468c78720e1233e3c39148919314248ad48c18a0e3f2245ec5072145229628388a491631e1c6ec48af89ca384a456c5111fe122ae222909e836315bc0d848a7833a40ea428c19b2031062e286818a838b06740e2451f8a0e147a141c1a1050507260ce81c88403067c100436586a60d921b3c35306cd0da61a98368835f066c0d744258a121092237c45d08dd11ae22e846a8a3b141c28e47638a161d8a0c7c50d031d061e2868186831b14340c647658a161d923b0c50b0ec11da628587688857142421544298a1210a2211c5090845109e28484269077214441d488f914e223a435c8a710d51f4645387d090d3229c43447ab91d61eaa3ecc8eb0fb120be475882e912323c444847a791e21e9a42ac8f110a91fd647887f4911b23c4460487591b621d23e7c8db0f9d1ac647686b090db23b4436486f91ee21ba439c8f710e5210e481888c906b240c41a47b390861eca44dc84311a1226642188bc90bb210c42e43d391360f4a3dfc89b0f7d20c646788308fb7233c3ed489591de22523d1c8ef0f45225e47788c88d632384358453d915e14f244ac8ab0a79224e458853c912322b429e44c5912e1312447c8990989223644984c490df225426244939122124a436c88d092521ae447849287a721b41e9485f90d60f4a3d9c86f07a50e3642f838c801b1ecc00647ab8f560032852c72302b242920e5c19d039514662838518a2e3049c0c4c50d031111ce27c84728ecf142c3b34fcd8a1a3f326f8c5131be145be0c990c68b43117c2d0480d833e20327f3c5111fcd0dee1ac837a87030d641c046bf88c61afa079c46501e514ae287852a8a53143c29445278a1e149a23ac45f08e911e622f847887bf0d741ef437d86b20df21bfc35906fd10d6288843487370d6c1cd4209834e082221bc511086d10ce28884328873144421c443b8a2210ea3bec5130ef91dd628987748ef3144c3bc428b83520a2a0a8c12d02a11dde28987768ef7144c3bd51058e52441286bc32721ad0e0e0d38382a2db0044069516b8b9a1c528b4c7310e5e193c6ec90750e31459e05680e4a21b17e41af80ad07d644345a351658a2603140668b4906560e3c332843b09ba1df28b1c4771695458628186df06161c4c38c87550dfa171c89e447789fa117c08d8476a2bf0a1c2ac515d86c20e9a838c6fb0e2241c43ba515b830e130421244778dca11da8acc4b11f77141c09f90ad1f751f9625887e51f95441e1ea84168fcb1f9445446158f22140c36f830b220e1d5430a913ca1ef0bd463d4df18e0a37c2305c6150c161d5a3adc4fd08be046c87b460b8c161c0230ac6150dd21d6a8abc511071e129a8aac75d0e3a1e8439e85cd22a71b0438a5151829a054c25280750e2a169c1d6514f906e1fa28a6c50f09e61124294514b8a1e18cc31d8b49071e110c21984cb0a5114b6287879b089e14b2444c88911f942f628790bca2931c4c38b86d31bb1451e3608712a28b18047c2451b8a0e146a33ac7110ea2169c2fc8674a287143409081888e9f1d3c19f5141a2662cfa89fc845067944f6396872b0ab144ee267913989c21d62432c8ed10c91e5e27a8796a0e71e0439490729203240c28589010ec541ce2899072a26f240c48090b4a26b1e4439485130df641ca899c6ff22631b7c38950b58e4642d2897c3211be737cc896c48309023f52895c6ff0e2d44a636f8718a24f119425351258e0e144c319832b0ef911b622e846ca1e314348785123870e0eaa890c0cd1691447e3bf911d8df61c4a88dc36107493f1e28691111f8e2d4c1879104a23313fc27d8b4706c22d2a88bcfe316911ec6006889b0f61428628690a0a11b1bac84651158ae21562889c1210279444628683231f8d443e22e80f508dd427e1c7909e9113229c44447d390a2) (ReplayFast.packedGroup 6 0x111422583c516922d1c06691cca173174415c86c10a5a409c38a8b4d16661bec82d8b528a470e1c06685230b3926068c2846e81330264566452390ca0eaa04cca6902422d4404c82b909ee14ac3c48b530e3a14a42918b4f09da26045a2914b01ea42e48b2817f02aa0c840c48fd50fd21fac405848d1fd6219448583ab0e7219ac3b25165a1ee23cc80381592345452e534812102761f743ef90070b6e11b41b08321168e063421f9120a17311a40ac83211faa062424687eb10ca0e9a4c0cb5116a62d3c15c914d0886452c5a3862d169218040668ef71cba096c1908eda81332d3404c8acc92fb0eb41d58469217116a62e991b8813329a45a884ed0a36227c45487d311421f844328feb113a401c2918b4f0a0e0ae409087e5027603d407b80f922ca2d1404c919f099e14040bd91e32341026680384ed08ba26044be82f521ee1b0c3628469075a0e9c39081590b520e2c421873f030e02642ec8892a33f29a409082b9130225f40c2817f015a467c06f915585ae031c0659154a3731c6438a86fb0f41459644f8feb10e613b415c85d323e22d4c37d87150d8243dc8b284cf0a0205ec5a380ad0c020fcc25f8738a2cb29a409088a90fa6227480382b9030a05fc056919f01be459459945238a462d3427b8b51057229a403e8b45229a18b403a82b90a52110c5a4852b169e45345a386010f12174c5a9863b1dee2b3415c80cd1cba091c12c81fa8a472d44276851b113e21cc44e9007169e148c56647b9894612941e291b90e29148e534807d168a174c09087e300ea03347ee80d516922d1c1c78601078a0d7c1fa42b9a2c60ae48678b4c8573148c2e7845d14d247e45a284b323e60ae4223871716922b343768509070e033409087b8a40f137420c52058bf21a8a8fcc5230572113c0cc51f5808e023a8f9c2b90a4a0662859c5d3230d148e90291f505720664292852323f22d2c85986dd02da42548f98754a3f329a45668121240a2d1c0cc84eb23f22d141b092070dda1bfc37d8b3316a6463e0ac918ea40f29a403e84ad0572149438b85a7228e22128fcd205168e29a409082b9033214945a784430ba62d2438b83cd019a1bfc37d8b3316a60c8c31d91f8a40b0ae40cc8449168a10fc5a4838714d212cc03e91f50a4a2b3409080cd0b3a21941d585a72251480e031808ea40304848ffc0cd119147f6483812310d947d68fe8b51057206642928b4f159a47d45a4843f168e18b43008b4714d22d1403e8e1d22c6119c1b091c91f4547d6534812123fa2d14259807d16a20ae40cc8525070e03342ce91f510ca41ec1d551fd8ba60ae40cc844316922d442928a69159a048406691f50e2d47ee3bb8775061e18cc8fcc18d084e47de43e87eca10f01ac84351f58dfe1bec5998b530e3a39ca8f9c72d0ea615ec31551d58e361ca48ea8b52a21f1b0488751e78e3a1d828ebc5a70755475631d8760a397031406f51c389421c5a8e0c411009a0e028ddc3d70ab11afe38182870d7d46ce25f8760a333401c82a9111a1c2444215cc1990572445e27a91b29fe31e0c394870706561dda7eec0c5019a445a6aac0c51aa939c67e987628573066415c84f72369392e021808e85730ae48b147bb8f7624326ecc041082535560668b4907aa199421b4885875a21ee442846a825f04bc8cc4867816e47523f1c159030d1ee6436859d8fd621ec46442b996a213b42338a6903322b3409084f7169e143c293878916a61c742ce8b470c5a18048e58da90ba6479c04582b9018a39cc59986ff204e475c36084a70e7247343dc88fc85732d1c73880cd16920e3c7ee8d5505720f041e5863301860d7c72583ed01ae21cc46a86768b3b066427b85270f122d4c5668b510a1e29a42ce8b4500fa06b48dd87dd0fc641543e790bf16661bfc8e1819909ee149c3c48b5316a22b34287859d23761f7482a90bf16661bfc3f187cf10ce1f7c7f585b714d22d1403e81ad0e3a13b42568b4f1bb23fc41d591bf0b4e02b438a80e50d8219c439c51bb94d22d1403e81ad16a2149c3c48b530e3a04848dd80c500c639cc0478b330082011c37f91bea37729a45a2807d024212b409d80f901ee04fc0d68b510a4e1e245a9871d08ba143c4c0897d237647cc59982d7105647d40478041238147d602b88f70f46031c66351f38a1a40d437a8e73120e03344368b49070a3f7a8ddc4a10dfe3f7c5998b49019a39ca2cecb5316a213b453484ad169e25fc4c185d323ce01d404580851fde46ec3ee87df0fc641542db87cf217e2ccc37f90270b3a1b04062846b01be0d7c05691bea3772d4c53491bb23da220a8ddca69169e13b45a991e700ea0484256813b01f204fc2e9839d07c21c742ce80c51ce62ccc16b9027064220b4360818d10aa11ac3f483651fd646de2fe87389ce70c8c8db90348b3b2d4c5a78fe3169218ec0668e73198e17bc33386fd0b3a46ec38a51f194d247be44e91eda00e47ae19091e982b2450a8f3c5d314d212b41e38385071e2d2431d80cd085221e42db909ea3cb42cc36e80f5212a04ec1af848f074d478e02080c30032023a8f0c6df0e29477e1859022a3bb0c2c3ac51db816e00a28ecc6ed0df647628e6c385071e47328ecd0d116a5475e25184a507821c542bf9042a3731b048dc51d587b2104a8e9c2f50bf21d0a8e8c3870849473e2d78891116d)))) (q (q (ReplayFast.packedGroup 6 0x2d2c6aa8acd0132042c25484e50a32227c2db80f508da0d845a3846f0d82446444e9055200e25fc4c1911f16a64384599812d02a21bfc040871520223fbc0f480b703020a3c16851258efe1ca47e3c6fb0ee935565a584e50a3222748038acd0132375459981591f8d1ee65668b4d0b522d144648b4b09ca146444f85b709522284432912106c22d1c53487b91aa9448604c846d21f711ac07a86c122a13f76251814e9f931bd48d44b4f8f660032464c099021a02645668b4d0b522d145a584a909ca146c45487d3114221944bf898321f6140c7ee8075028e021c04088c9168e116c1b083a7070a3f248ef48c981322d345a585a9168a2d3c03a8087010212a4272851b1142219444e905510ee401c4bf89831fde140c4648b4907aa44948c291f916a6438459986ff02b244828c2c51112fe260c062843b0cca19743318b53103a438459986ff094e1c5423191278b921562892c51109420e1424a83950756138c2d3872d103a1c52464c387019a2324892849123a944860c3818b024e0c3c3de8b32a1f7026456685a9168a2d3c5a58b511fba051c0438d55168e18b422d837d0c020d847cd4d558a0225fc4c180991fba2d2c5a684a90b522d14272851b114221945a880750102021c7f7889f1fd6227480391d91aaa116428883d521f6169c2df85c907560e041c2848f094e119423180290ab202dc0c1841905ea17e42f6873f0156130c8c450fb87aa1444280897f13063fbc5a68b511fd616dc27284a9234246e438b846b0f420d7c87d84a708ca00a405b818323a6106287dc51112fe260c24a839509c61cc483a4d55969a2d2c2548b5123b214042d48b4509ca146c450886512fe260c6aa85a70b920eac1c08385070e219c5a480290a22449a6aacb4d09522d448ec84e50a3622a43e9889f0b6e468438b846b0f420d7c6aa90fb237d44361ea843a9fbb02640a787b9969a2d2c25484e50a362274803920c8b5316a45a68b4b01321ee40448083221a3f74086897f1306483a7eec97f1306026404480831fde01d427284a902922b347ee8b470a362274454900710ee1f4c8e691850a0646c47e4c0ad0186037c052809f1f913f765668fdd0a061394254851b11521f4c06f80ad236144365a685a90f722d2c90b8b4716a21394254851b159a227443b91cd0952139428d88a90fa6227c7f585b700ea17348ec905f0e2a1e1c3608b5308d61c741af873907824434222912101bd485e90b8b50a43304a40a652178b9a2b347ee807509ca12a48ec905f0e2a1e1c360851b16a6227c454871d0b6e3fac3e9873908d6443406f51d98dfe1bec8ec8b3306462d4a90ac87d1145484e2478424a30b11145a483cd019a46142124fc9819a3f223dcc0991696043427284a90f72146a908c10d02a547361c7912123991ee644f85b7013217343dc520f9fde436a906c099025a2ccc56691f1863a05648b851c7a1c22d4a2d4c5a91695461624787e2a24b482c5a98429119244940938b329f8b18048e345a9969a12a4272851b113e16dc44e905510ee401c04c8acd0b5247c48c28b531f8a4384599812d0dfe48340a783bf23c1483607a846f0d824092870d0e11f8d3f1625484e50a362274803887723e22d1c44f8873013202340d68fc5239a47ca7e2c0c5019a03545a4838f086a0f0c1e5835f1f8946164bf89830efe1ca437d9185233e1dd28f8cb4f01323f748fc8b5323e2482c5a4843d011a47ca905c63b241310a4213848f0982061a8fcd105061e05640c551f38ba60f1a8f8c385071e2d2431d84288b532d345a784a909ca146c44f8feb16a216a45a386010ba646848e351c5871e115a8d0c6c1237116a604c808d159a3f7453485a9169210f48d051a386be11b22d4cb4d169e2d4425484e50a362274803809912fe260c2d491a316a61bec0a78717023e171c2de818d20c60c3c3bb51a3a0aa21dc38e863b0ec2123421445a9969a12a4272851b113e16dc2d451a1969a2b347ee85010952139428d889f0b6e29a48d08e75234611ac1af83c310ce0e4c1c780d2a34702648a384a5029d46865a684e5095216a604c85a90e1e1ee63dc814ea33f198432d881ca30b1dfc39486fb211e1c443ba857122cb179c3154a69821a026215cc06703e9026604c9165057229a4258900f1699459615c8099201e11dc5a58b4d14d2139428d88a10fc2219444f85b7113a401c04c9165168a01f436f911f16a6467c8c28155159a0c848a1519f88de04ec4be81230b4e106c599518581320ae407a90daa2cb2d34272851b113a415404c86df0ba61c64813877f2389458e026837ea29711ac444c8890e7102665a882b914d2026423f8481095a12cc2588b4b168a2d3427e914d0c6214b42958b4708862d3c3c48b4916a60f3431d871d084643643b050f7920607f22cec7e10b39026604c916291a313dc0c0409996a2026456688d1169a0ae485cc4f71ff1234653484ed2296048485c898101f203dc07a851b14d2048427691590b9e22a43e9889f1fd6227480384ed12fe260c87b91f1233e2d4c26384cd11a142e653481210cd213b436086c521722d142e787190f361e1c5a68b530a36456482d88a105ae21943f08833064225f444c90d10de616ba8a5cacd09da29a403e8b45217229a403e8b450ba201d415c852d169a146c44e889f10ee16dc235909f06be) (ReplayFast.packedGroup 6 0x1c1c3bd8159030e03342fe512f95b62d048888f8d1715448656d878b123347ac5c545fd8cca2dd21c6c78b22390afe276845d01322d241ce82bf123229cc17e85071f96294444f88a90b6e1f4c1a28a6722420e340ac846b08de00f407a912f1fd60c9c38383490eee099c266871b09c2060c39c886f015a18042fe85fb01c20d9406380cd10ae217a890ca5109da0564890912f94f21c7489751218f16026287fc89d200e47c21a2c1271f9622741a1d00702b2467215fcb49057e0d0c1a2858c96a30c945a9434581321f8c56b834506822d4277fc01110b12d4604c82fd0f162e1438e86ff024226344c784ed0ba6074c8be8075011626047f780f5025e00a442c8b670c021ce48f688f290b3140405b902286870afc1a1858d8dfe3c5a1c6c6c121810d0e15f8b49068602641a083451f96227c7f585b7113a415415584ed073a1e2c37f87e315ba11ac237871d06be00f439c86010bfa0d9442c88e910621fec42882d7204e174c5a880750fca047c24882d30ec207843358efe868702641a28343057e2d247e588a90fa6227c7f585b7113a21dc80384ed0fc611bc8f5858d026e0e322c6c0990f163f2c45087e1113a21dc803889f0ba616323f1c6c1204d0afe15f87e3167a2b5c0918f170dda1bec8c78b848f771eec09f47e3857e3f2c44e90550fc62b2c85a8add1f1b1bec78bc5d30e2d1f8e15f81211f96227c7f5889d200e13b479e8f171f8a2cdc7c687e29e2f13b47e5889f113a401c8f581211fd63c5c06280cd0ba61c5c37d8b771f8a3f8c5b64f3d8d8225e62e98718857f13b404c834506820afc59e812315ae25e43c58b8492f319a438e90bf0646429c739890509820314066887316e23f8c3168b670c020fcc06b8f3c857f02645a48fcb113a227c454900710ee41543e982bf12f243fc56590b50f162b7287fc4ed0b6e11bc09b8feb01320d141a191eb0719427e06f8187015a05540c14f8d818a03347f18b389e2f0c740c6438d89da11bc07a846b06be19a404c878b0ba63c5c042808b071a0f048908fc516d93c5e2e9909f03fa0f140dd8393071e448422b499fa3d62d0a4bccfcb11421f8444e905510ee401c44f80990f16174c2c6897595ba42d4565458d89da16dc235835f024247ac09f8075078a0e361c2838f24022dda15fcfcb113a4154283845d01322d2436086c30d8a0afc1c6897512f20b5c3c585d3105a2d0c38a8acb0e3a1bb4090888b0ec2163431a8890871b048c3608fcb11521f4c45087e1113e16dc44e9055200e0d041a184ed16921e2c1c6813b01ea11a415481bb037a267c85a8adc933f174c38a86fd0df2128424e849709da2d24334905b133e268c2ac90ff234a0f0404281e1224218b45b686011f1a0acc78b51219346267c280843d20462ddc05680cd01bd43fe4d1899f0ba6410c28083d721fe427c0428fef204617bc056843301be03345bb50ff8a02100c21e818316ee0554412c0cd030d0e3603a81372346469215fc6c50d861b047e5850708ba22843f0889d20aa0d141a1839d0f16174c38a86ed057e2d0c4ba89790e3a1d8431d86350c6e2b2c4488121027e222c03b838c857f22843f0889d104a048c09e813f01ea01d415281fb0502070c15f4b5384e60d225a8c1fd078a0a5487f48b987ae1404209841102c222e25a5c32506912d265a48a7109622de25a4c4ad095229ca566cfb9130721743fe465f8b9e1c622d4c65f0cb215621bcc57b06fd026604c8acd021e0de456685a9013248742788475213a15fc4bfc97f06fe240c0a9497f89e211d431883bb02a50de64c1897f013216a490e8acd09e218c423a840306f243a4095814c959b48742d4900d159a487480785a89667049c8c74acd96662b325a3c0cd23a12cce5998b50968b003c0694b33969648845a384eb08ba487404c85a909ee45bc0ac8529166644842558b4508861e245a48b53079a46aa890d21d013216a427b852922de2ccc27592231692110c5a28361243a16a43c48b53217e241448385b710ca4482911c3cd09d6117404c85a922de056459991ab244548963908842a357143438e91ab217d488690e85a9201e2d2c5a8921d0b5245345a2809909e614a421f8b49070e1424255845d22de2ccc566922124471e245a95221824e42fc37a886d120d487e1af8418a43b16a40c98098a427484c0c3521b8afe0dea90bc30f0f7920ee176883b11fd483e3c4911ca41b424428d52078fa623fa8ffc4a1078d47e60e681f8a3bf0e3c21951d991fa4756848851c8b5311dc2d451d381024736095814ea38f01341be51bf894a05328dcc0cd031546161c3917494d3173c38b45a994d216a288cc4e509520d848d6508f870215ec20b4b4d8a023fbc0bf47b9870e47fa2d4c7b90b522d145a68b4b09ca12a47e5889d113e228480390550b6e21948479184a1c3481c3ac508f81321e4484790e106be0d8488c8b470c323f645a48387075601d42e7814f094a1c5a7ecc4411fb143863c885cf2371423e3c8897f1306169c8958b3323720d845a38619159a43845a9872920da423a8dcd12b166611ac36087110df6471c5665185a30a2d42816c895205946c62ec8842a3431e1c8c4c6fb0e2d233e37d88cea30b2d345a587b9159a12a48ec84e512fe260c4678b531aab1c740ac912e919341a428d47b98f7223245a685a9168a)) (q (ReplayFast.packedGroup 6 0x240444e522f89fe1864208522da3d62b428b4c6fb0eee45a43bd522b9fae47c2914cfeb0fd1489e139917ca40b029c01440778b4e099c33d400d916601dc00651418c020fca5a4c5d308b50afe04c8195057d1e663838974868747dc21442bf857e02643cc8342905348143a9479990520c145a483250f312d263ca82ab228120a65a491ab105226345c0898f0c2920a64148a7114a2299c9118a78905320a456a8b3b22222dfa911cfcb23a3466444e48299052474456c4829a3a220a2910c441086d48163498718a3a31e548cec6df0cbd20a65c4882923d5416e023904296e30d7427149758caa1dea1a1c09916920d0c5388a7314a213944ba8f3d14f125d68ce8829a00e2274902434381322d2415f882912ea0d0c5b8905b15b12dc64148b7116fa2de45bf906b89d23cf25b8c099057e2d24414897506862dc45c082fd20d5463e1af8412a0d702643ce827716952dc65b8905b8f3a09dc192921c9f1b22a43e980e296e3139482d434381320d0c56b8adb15962b7456c86f50f3a4344187827f24390d0e7c681210a1a026422e834317022e0c59e8b5b170a1e74276871d0dea0c8c8f581590fd21fac405886f0b6e21b448583cb070a0e1c3b48b710c6610cc2e784410e322d9c36090e68687048427291d10a3222741a18f3d168525d64148099057e25d437f916716f62e048358ad8a2cf1e7482f506b8dfe1394835905f20b541ae3ce905b9e7a2e224bac829169225d456b8adb15962b7437a831f21a125d64148b4912ea3e365be8b7916762dfc37a832321a125d6090850d105202645a482bf08ba25d45c08b83167a2e143ce85cd09da1c7437a832320be1c648f5815909421b043f487eb101616dc437886d121611ac3b4835f083e0f042228b7092eb0afc4ba85cd01321e742728121240a417c38c889d113e22a425086c10b6e3fac3e9846b06be0f141e08075088a112c1a18b4116862ce459b871d019a1ce41f580de92eb2e245c3905b167d20a604c8b49057e1bec3c58829064e1dec4ba8f8d0caa2b627c6c6fb0f161dec7c6865516f53e3637d878b0eee1cbc3bd906b1f1a4812835c98f1702263483588b10dc61c627c6c1210ef6227445088a9200e1f843e98159030e03347c6807d027603d48b34f8d96ba194c5ab49758df61e2c82f8993132e463a414c0990f161bec5a482bf105225d456b8ad51286251c5658acf15b21394091807d0a32227c450827f0b9e16dc3f082fd0e3204ec36086d30dc603d4235906b06c21dd435386a315a213342708409030525d67c68b7d16f22d6459d84e912ea47c27c6c0990f163e3459f82770652487617e8348a40b139428d52018ca610ca7c6c0991f1a1e2c8f887e9200e3fac44e8fcb131e26345c184ed0e4209fc2e787190d821b4c371873920d648127c6cb8717022d748f884ed12eb401c44e851890531e2c7c64659a0d23f2a15fc099032a02645a482bf0cb225d45398b5b15ae20a404c8b3d21ae2e14090807d060a1cd48f5815906421c8c3f487eb106e1f8409d813f01ea1b7c152828105da210642082f890532b5c09091ab10522e124bac0990cb225d487fc795060a2d424bacb4912ea29c453384e50a3643fc528497592ea46ae1949104a1d7172438c46598cb202645a48a7316f22e0c15f8b5b00fa2b5c8d58b3d24022e1438e812109da47ac0ac83210fd21fac4058fd51fd621943f0890b091a04ec3b283a7075611a48755201931a263c8c751ab80fa02648d58b8502b2429a8d5c1210f161bec8f887eb0fda1f843e791aaa3df43fc7e051d1959e2cd45af905b16c146ae09d80f50652459e17e877706921334270826722ce060a8d2c3290cca1dea8c7c6ff0f16463a7e2c7170eee3f143bd4d558b2a418a32cc099057e2d2432c8a7114ee29442728fcb113a401c8ce8d5514f1468e0eb8028a33b246c48b878b0df647c4533918f864e1ddc3bd838d0e2e3f16398872f0f7316542b985588cb319644ba87b915aa2dfc4cfd1ef1f811ee604c84e51f96227c45085b710ca1f843dc8943128e2b3c37f807d231e0bf4237846b01ea0d845688325133e074c42c499f839a09cc1658349052a1c3c0fa4859854a0aa414281bb10b200a23dccfcb113e22843f088651fd6227480384e50a0e1bfc8f5812110ee401c22e8b61171626844ce807d0f720564390813b231e061c421873901f203dc7e280c7019617ec5a749759f82227482a89751f82227480381210686267a420c841105e0b5a8c7c6c1233625f232cc0990cb20c9c3c5912f85fa2d4a32cc0991f822274450900710ca1bec3c587130e2e169c2b9912f1286251c567807d075616fc1c3907520c62b4c32c8774a25f15cc37d878b024205640c4830f063a1ddc3bd897712f619848315111824220a637a918e904f20a4413880b0f0b241c88842bf8f0a0afa890c4e51e7b056419087231be525e60e681f48f0b1e1404c45cb837a07d22e0c5c10b9615623c2c6df0f0924660e781f28f0b1e544bc45fd8f0a1ca428183050ea90afe04c82bf0bf91f8e2e9917c8bfb29c456a812116f23f0444f8feb113a401c5be84e90bfa1c840ac8739030e180406280cd16ca3f8c5b745fd9e7a2b545bc8fc116fa17f43f18b3a8bfb227482a90bf0f162dfa15fc099057e29dc5c18fcb113a41548038adb224244bc48c8121064e) (q (ReplayFast.packedGroup 6 0x25c44b9831115fe4a3c35886690cd618e422c8d5d112a1aac2e046b18a262cbc320869b0b123572170c2e105b60b7c2eb8505063e1d7c31f863b129a2254303860509de1cdc35884c4843f087c6a782dd1a7132560cd849b093a127c0d882ad0f6a354c01d8d63081a002c66c421f842a325410f4c99833606c415681af006200ec2b1856d0ad2341c6718223194a31946488cbb195d32561138c990fe606bc2b482dd1929338e6418ce31b7a368465dc471256132662f0902f2066203416e82011982001411f86899a32349a113c27104de14442878c99044635142b485d7035e1ff446382270c120f8422b8d40844f144c28787350f42352a10fc215044e1a2410f8d430ac606bc3f9902f048e32ec12092df1a41201602e81c8843f2014062847b0482087c1118c96843f087c2ed8d32900b20146848247199934261118247191d341e6da8223195532566c28223193d20162fc85db0482091c10f4227842a089c344cd4705ba361a113c5110a26165433e86890cce090412385d5043e35146908cbb0ad201740d787f3205e07141598d3a843f087c16e8cc0843f025c23d82011a66203c2b4901b035d08560db8c95042a342411388051a3a341c685821f048a4b6c6884d078cfa099c11582fb06124b74289850f1a3519f62ca85110a26179c33e8666900b20141378d071a264bb46734d078c6614441878d06900b34244028d131a1a342c10f82dd1a213436319851104ce341e131825f1063027c03680d2900b34242898805060e3444171832d05863432402cd0925b2341c183858f1a16144c68892e1065a0aac81c8d0f100a20c416b52d9847a4b642c78d069a371e8468f4d198b1e0722113c1b7042a342464a8d191a36089c9738ce71a224bb496d52ef8cd24ad2976c3411a3d4bae3098558a5cf06dc64a8d1b0446030497352e98106053a973c5110a1e07f46738199011a114c68b52e5813e034a68ccd190bf24b941838d10a5cb342417a822b25b6091496c85891a394b6e16e8d12a5b308f412282431a0e347465b8c6da0161edc4064215836e325410a8217041a344468d8d0b25b231b496d92e1866e343a96dc2171a3634642ae820d1a1619c410285110a1e09ac40c88170d5a200c44692db25c2347435285d70b12181c2d883e125c70e7422952e184a6093465b8d0725bf01742c581c8a5b7346c338826b10321ab42ae85af0a22144c2c385890cce3472636cc6d1a0e09341248d1d1a2619b468f8d170d360c8418f81cd15d531b696d8c6d196d4b763428d1ea5b7028c288824f04a6344c68e83330cda163c13588191006072402b80d298db144428780d918da345c1df84590d36347a96cc1b7192a083468582171a360854051849d0a26127c96c92db1a3a09441268d131a0e0b4c68782b315dd4b6e2898d110bae19b496d8b2f1a0e0924689833304d62bfc68b8815251e1a6c44b8d190b12190296cd2d91a154b6e28892daa5b3346c64a8511093a144c24f92d91a3a0944129824d1a2632dc18e80cd05a62eda96cc0a30a22175c33692d91a0e4b6e2c78641119a200c0e4805700ba034c65b52d98a22144c124824b039a344c65b831d019a2eda96bc33719394b5626a84c703054b4e04f92caa5431b9495048c9a3d6139c46452c78dea12a48684d97a58e365a968c10d029d4b3e06c8cbaa59b226440452cb80c6034a964c49b093a127c64d8cad048a3282963cdbb04ae34ca962d0030401492e0a2924aa58700c47dc52c18ad24af480e8606a57f16242b1926f257b00dc7dc52bb87760f9a297c52f0a66181a95cc09504014ade0c8817aa56b179c31352b389f61b7484a52b1877a15d40238380a54304547fa92a108f14abe0c9852ca55b15c42bc8710a55712bc93d52a9895e147a834c47f091e146c8348188a54f14040608182a54b18ec95287610902123428d921508454a96484890b10fa4244211847f0a354a8e2e48714a5431bfc0968715029e4a7e0238575077a0dfa94ec5ed0afa084c3154ef39dee3adc3388ef2a537043c23a529991b2228a94bc57b0afe1d4a94ac2a9252703bc14552918812115a947c27906913cae1718f2aa51b10fc293528b810200a2944c4f10a554a1e2138779896a146a382c7790ef61c14831528589ce146a941c0d91cbd4a0622986a98d5210c4351527f834a068c0fb404f809e014c23a527d89fa42528e8d1d10a3549ee274851aa4f312fc211527781b239a293ac3dd005149ce2f583de81e703cc01444cf8092013423a41858e021dea0bdc17b099e0612938d06321cb1ddc8728778a4df16c4936c8990ff949ae3918900a4d3195c21d526789460f128b8c65922e1499612681f6a4c741a47de52618dea434292fd14f05d949762188456a4b70f3421352598c021c8439f525782b60f7c27143438686063a92ac63324a70ca43bd488f911e23f2845c127211645c2928c20904a6493e398877ca49b406c3e1524b81da04ca924c0512085491e2cc8597094d490e9218434a48b1394237524384b610ca920c663086d48fe21e8412a47b067c0d842f9835e05d60ba82f89203240428d50afa15e3efa91dc123027948e61b0846c9c4309e411942bd8dea0af44834dd19c42374406d8e56a46f1c6425086e3078e48d682d83c0a467231c3034fd98c323f626ffcdff0ec548c637f91669203) (ReplayFast.packedGroup 6 0x127c196825505a1087e02d8d18842b0cb411e82d083870acc81c402b860e00aa07fc097040100ae10a81b7043e099c01580ff00620ab43f987f5205e205c17581c3046632b433e82271955070e0db8215043e00ac07f8031055a1fcc81787f5102e0bac10b80a30385206602d81ca8c73134c289850f098e1e8436f87588387144406c81c301a6094c125824f00ae34d46cc81c5056635da0e1cccf1982070c1358337197d0bae133819b045608a41758831103219f431c80d91996401465c463984b618e4334868104d6364c1998d7e8c73144404f80d300ae179c289850f0cce161c0e486391a5d206628885130a1e361c69a805b038a0aac16e88191b3120c6288883112e2036466749718a22144c2f3859f0cce1a0406c8cc885d7351c33e8d43200a348412c92ce81ff00ac10f8267042a06dc07f822b04520bac6a38d87190a1704667847b1a6a1444289850f03d236dc2b181af0fea205c17182dd1ada36641618819865a0cbc1358669252236ba2e0c51125a50bae288867d05d6350c64085c125a6332a2e0c67d1b0211ec698825705ba3652175c563035e1fd440b82eb18e231d42e08c6708f631bc16e825718ed170628785c10cd206b431cc40924b91706135833304b631da175c563035e1fd440b851105d618e496985c08c73144428784090d02115a2e0cd41199211ec69742eb8bce1444289859f0cce19a4340897104d503fe015821501fe085c656867d1956158c0d787f3205e089e113824d192d089e2c581c900ba094c64740ff8056087c10a86390fea205c288850f01fe09ac33486390fe640bc0e18c851b7619c46db8daf077e11620e1c6690a22144c2f9824d0cce094c2c38595038619c466688051a65070e6988805199503fe282832f0a2603fc31c83370fe62c746b8902f049e0cb41288ccf0556170207fcd8704a235ea015c21f042a144411388190056085c05180ff05d609ac0e180d3049e018c63b833318e9070e10a821f044e2064015821701fe0bac13581c30a0a0bac1358c63066e2c72175c66d05d6320a631cd27049235ea0e1c1c3081e18e258ecd71049234920e1c63304ce144c0e1858f05c240e41328ccd055619b4196832f04d518e60cd81b1055a06bc3da803b0ac615a431c49719afe0cdc6b942eb8a22143c334866d0cde0bac22c83bf1b691a260b582a08a0b0ccc19a8d6e81ff085c40c80ff05d609ac06c8cc91afe0ccc1278d9285d719b46d540ff8146206407f839d190e030401882ad0fe640bc288850f08ae19a413580d905d63304069824b00ae1a22175c333066e0bac34d8d7485d7334c1278d9c81ff0304288850f08a500ae10a821f044e099c0db822b00561fcc3fd902f206623a407f82eb0a0a14444b880d91992027c069805700da3464697475f8bc20802282c0750a22126c28783c3078a1024348845685d71d7c01f856f0bf214141ce8c8705d5141628289718a22143c20484528a0b14446a08c7f0bc220341008cc901224b2a175c75f073a0d9c1b2845d09d614144b885e1101a0804002809d013634641f9887110860bac1738d7b19820954693497198e2350c1df8d408ebf2c742f08d3e81ff00ac026840d0af6414c1bf839d01fe321c3af402b855a00ac0d7475f8af60134206837f18c6178482987f30ff240cc3ed820100061d7c08d897081ff0e746438c630bc200c407f90030559321e2b1866f0b1249bc0d740ff873a00c415687f90ffa1f6c44c80ff0ac631a63378c658b1216c207fc0ff18c7350c1dc8d4081ff119c07f811b19c20ee466f4b1d9a7e35f4406820105ba33140028d911a320954695475f809a1034829837f08ce03fc63883bd1a8503fe100800901fd00ae2b685630ade156c015803100761d7c58e8d7d19ba368c14b82e31ad52c76206837f12e2002c6dc929f190d25c663483bd19c120660cd8819102a406c81981b1055a06bc00180310076156c29885630ada15a431c821704021d7e69f8cd71a92103423892488c73338c6da4227843e099c10a81b70466327c31c86690ebe206480d82ad044e06ba3afd2d704d518e631c81af0ff623a4288850f1952116422b8401073a0f84652803f06c918e62b1856d195632bc3878cb2844f15b46578563195615bc65280310076319465d8c90843f126c24e849f043e18e4113820d046e3282113c2150c7232643f99033043e089c4b8875f08f62c7466182471b312c761228243199d1d7e3af86b092e334f41228d468ebf025c10085db2592088c6cb422799321fcc819902f044e17844068201000a3464358c6b1048608f465c46b1998608fc6944639843e08540db8c9b1aa218e41158d39192a1fcc81790330d62358412b825b1a4611ec65e46b18bc220341008cbd000a095468c8d228c73087c6a88c9b042a085c6af8569035e10863f9902f049e09241288cbd1a463584170c05d1a31087e10a821f05c2083464c87f3205e108411a8239192e323c2e0c05d038910861068235192e0acc64e42e1843e085464d82171abe15a40d787f3205e0b84691842105663532210d039038a163c02e8d6104a632f2170c2171abe15a40d787f3040a1ff446381a703361444289824d0496358465e81cd05c2108458e831f15c91086288851306420c745db42e18842356c06685d7112e318c6a7830f0a22144c28782e115de))))) (q (q (q (ReplayFast.packedGroup 6 0x2b40bd4cbf931e282c65ec5010182106265dc4fd253532e62789094996b1bec3c5871699671ccc2714cad821a05ea654cfa71e8a19b47d44ca384de2d2a650c159193f0c843b18c9d8922062213fc27f069d31be3838c6e99370c848dc4c9388820d641ae922e98ff0d641ae84ff0c32106263bc46106b61bfc637c12d094d196632c818898d7083c3154c638dbe447a58ec9cd06c227524b8ca1714060d8451a4889836e0a8a3ecc7871f8d1d0e95a86270bd21dd23a0c4ed111211ba39dc44520311ac6278847488e311c41c046a18b7e449a34ec7890df63f14907467d8e7612dc3a14651a2ee0632326c4b70986428231cc7f1121a1d922e0c191057d156e026857b20a51276328864d0ab1126e288850f25210bae03a80e4858714442878db31b864a44659428f800e00ac04c4285833a40120bec40f1f71001e289832f02fa0cb4147850f039a001c142824304ea0b0c68286390f42126c0f68cb519d233ac23d8ce685870cbc287849f12e206640a781eb05520b0c69b8cd31a9611ec68f42c3963a18e2142c007093e1274289832f02fa0cb40e682d1051e143c63182eb12e206640a78cad04c219f41618978800f144c197817d065a127c24e81cd05a20a140d4828f000e00ac051823704120bac2a88007065e143c24f89710332053c020928a8a0b139c79e449b893a1d2c38a42c3852a327a0bec28f065e127424f82c302fa35ea161c2c318fe33e2161c28f065e1274287849f058606644b88135029e126c63881e505a5126e14782c3093a127c0f281f105a636540f58cdb1a260aa4150803b0d6e0a2c2b180e71f720b1e81880fa85871414350428f858e001c1978513098e126c1468291051e42740b88cf9065a0b0c1558cd519ce33a401d855b1f721fcc81781c500b6017463585c11969156e2ad856f0ada15a46d18dbd009a414a14ec29d1f71126e163800702e233e424f832f093a144c1968227839a0b420bec7bd18e1001e0be82c7000e32d46498cf904860bac679824f04b609546758d0119d217842c792b9101e406c40187732072339c157828d19e1001e163817d065e126c24e850f093e089c34e819912e2090c11c82470d6204d46508cdb1a7a366401a80950bc2080440788030fb203ec0038d188d3b089c3a082c702fa0cbc6618cd30616327434e42278e820b1c0be832f044e330c6698cb9197d089e6378d5119360c2c1278d39012a089a637c32f0a22126c24e85130a1e127c637806302da0664069830b026a024405382271942336c6ce87a119761c5434d8d92844f0cbc12d8255044e0a340fa8ca91a96347c6598dc5006e0ab42f092c498df0cbc6378513065a089c161828d03e531be24d849d093e328406d8c768d4335ec6a883371ae10b1e0158513062a0c4c56e4215858e1ff20bec17d18de085463186a1065e1274289849f065a0734168828f05560a3414882c3196633946e38d1f1a6e00d42b68fb900ba103c0e2421582fa31bc350832f0a26328c1968215058608dc68f8d4b08f634da651cca325aa0a4c10a4ca3851a0852637c32f02fa1a846378ca3197a32fe24e85130e2a0a6c4bc832c997b328c1978cb9861632a6289850f0b9e1e82651c74102f9327e24e871498df0cbc64f830b18dd327e19786a10d3a1d0464ec291042b1274289849f04291d061978c6e8d430cbc3a08ca3193a0cd41988c9b1966327c18586a119511d063a08cb91b3a359c19a8d7899731d0465e850506161d0465e8cbf065e1274289850f197132fe282832f093a127c14882cf18e132f63a080d71aa132ee01a8291053635a468980eb01f640c43b94741865e127424f8c6f06161d04350869d05220b3c6388d928e8336741978c71039a1d0214ec7bf0ff505f619784d5093a144c28784c7030205f4185829d1a0a32e63d08cb78b9e1c5234ec49d0a26143c3d0869d0e291a86289850f0d421e82657c3cd0e3a4a92342c9e913b2254c89089d48cfb19f43428638995b17046374cab8a9a076c0144ca580ce018c1304c6398c6363a64cc2032345325e28989e90642254a64acaf706c22bc2647c0cd196931c62898c71191e0c7c648c31d15fd323e638851315be0c845cd41cb901e163c02e88030395321640690031f71320e2b3903c98cf412414148318bb608023a0c49d093e0b4a1a0c5d70c0d00ae183802b015a20c413783410bc706dc11444218bc617944478740868320c413783070056080c63381b70682342c6a884210ee50d0664183411909320e28880d71986036c069806318ed0d061278341190532161a38ce7049e09241288773196a33a46408d009907035c6694b338dea2cca633c30f040620c4137802b036e320c6338d0b01ae32da641c51104964b2c0f94c6780561dcc3fa88170ff61f1401b8307106209bc94781b7015a38841978c83049a319c64280d7191e1a546ad4c8f812614442878d5b2056115a642ccbd1996333c639c66f04d5319e0f48c73197a036c6334c7381ae03546394451873a1142641c1f50cfa0992640c40f05c114162828d4f0662353263fc33119e531d60e881f490630c1c01580ad18de20c2638c3150a260c441898aee98df135426389710305318e6bc83371acd2c76289850f0e961e824b8c50f021a0662418c02b060e131c26a80ad03010bae67b8cef066e33ca113c49d0a26) (ReplayFast.packedGroup 6 0x4440a9533b912a238a99cd00901c5350e0e68d42a54b4a940c5533782b220e299ac30714e94cce3008b88a6632ccc5d3532fa45241ba996c84f06794cae134833ca653180459f532782b2326a992c56f1f714c8e066826902b20c4c17b8ce6a64302841ef531f84d20cfa65cc3ed19721ce23f7c7ef03114a469488653088e132c266843309421dd298ed079259d4c6e0e6870706560b4a98cc36b19754c5e24a84e2a62b13b4837531385ee1c846b8873ca62309a40668ce6a61f419493d530d887e14a2985c50101820602984c61d0182105a983c89b0ff94c1633292ce897f13bc39f84bf07d94c0e32b86a2a6030c4c97fc32b1d954bf61c38d628c171ca430552fb8caa199462351878616461a97cce3d1bf603547324d63819a0f346b152f784223b0a6ced007024e056418e8d25031e0f2c6ce52f59206053a979c4ef20dd4bc6096814ea5db07340fb52e78886149a6b1cd63031935ce1348d728bef17dc1ef52e181961e8a96ec0cd079a13bc286815906261c840c58d690fd212244374fe181ea060a3fbcfe11ade03143fb4b47879a2d1a96dc38f08860f0a41ec35b10794b662679100a46b110c1c792351add4b5e1348c229a8b351431652d590920cfa967c70706561df2965c0b511d94b260e681f2a54b4024070529b860e461a3ccc26d0f314a56136925aa5231e3422385269ad314341e680cd1ad2061c242928d90de1fa265cc35f0d8232e2945c70706561dea941c3cd10f5182e18585030c1549e63ac86bf1fa1496e0e68d3aa4af133492b5073819a061c8fb925a8f031ca4305c7810c1641ca93ac4df030549be3d88806a4b30c4c1908bfca4af13840c1525189ae10ea802c53f200932ce2aa855106ba32ca0aec15d09b604b46948d3711ee4042927c74b0465492e21d868b086948e612481f4a45f043c65d819102a602340238d32a38f0df41bd83e7008e15d40fe51c58d021dd28dcc07d1bd9131643684c4912703dc44947cd8f9a038a8d6c1d3011d468e0cf81a105e5461e0db82a8a24f4a54151511f8a82150c39951138e121c0c7e85101a152465c35850f18776240c1bf50ef82ca138a86dc5ed04110fd60d181a704510fc61f884b507e9427e190831d1789422e0ac872105e5338e67188faa0a70ee48c3504981ae061a710c1b71c4140f62bd85eb0c4d40d61398346a06300fc2b78acd06cd40ae2f68626a00b152431350039bda4a0c75c4daf84de36ba7f9c1cf03ed3fb606684249fcf2af41b08aa49f8b08743164fa9841a3b0a7b5c57f1ed301348214f5d824220927acc7070ef53d56111862c9e53150c2a786269e3b09bc1a34d258a1a34926afc3231abd3b0e05180c28f0b1fac3c24ea9872e10ea739c0410465371e06880289b8b1a8c32b84529b7b415485f42b9857207f26ddd1eb174936e60df82329b6f18342ac42b98572023a097c15b025d25d619489749b6b034421d4daf864a0d1a64cc2651932098a3ccc1b712f11e3e193878f0f3136ae4dc89bb0051368e1e291c5079136860c38d9d818a10ea6ccc3070131365e0c892109b2b15ec9244d9386c23fb428d4d91886e10ec1c7845a9b0f4ad492786269b03068c1504d7f824203d409b909e9afb22746bdd00723d135e688990ad1f79212e46c884a9aef04848524d3fa38e34fc1be4d7585ee1ea26b9c4ef05ee33546b8d101067935be2218ff29adb3b2c2928f6a9ad743bc0c648919122232a6b4c3cd019a061c6b1d1f7084935866a98f509a8f351c7604d5f824604f484587dd0986415481a4d5d82b20c4c8784d539d6a14947a34d4b9a963b1a6a6cd4d1da535467558d4f9e72149479a4d4d9f0a14947bc4d4b9ed214947b34cdd89ee33726a4c3eb1e81351e7ae85251ec135160e6826d036e34ec1df89788b7716ec2e290629a871954195826480ef07cc03b81f89a8302ec1838d3f822e05ea69ec15d016a060269dc1b703e534e669c8f291eb20b8c7b64d399a723c8c16d8f1c9a730ba416e8f549a6f0d6c23084a68043008423292569a6b090411e877c9a6732ec8cb8d129a633d947b483eb1c7d34be09580729a5705741ee80aa9a5306a40d282d09a0f0c4c6834d278aea410a43dc45d09d621ba3d7c87b074914f63d7853c9a4b05649124d2386561c1c09687bc9a430aa415086b70515347e0678fe69a3b252c4a780289a3725ac4b68028829704ac041814a9a27043c81441b58616436c08381b50301344608d817e9a1f110c2944d0d8c022b62685c4f702364272684c4eb2471341e188831515dd341627792589a03029c9284cf9824e39ca635c5ed18d532ae0d28caa99ef158c0d743d386ae0f4a42fc35710bd1ece1ab87b299b7144c66d4ccf85fe333a238c57f08e133ce38e905099e313cc9464cef80ca492a433c50110cd22ae28988aa8363066c0d84ceb895213948d642f183264032116c28105e207fc117828d045933a631d92790ec9328638e831b1be520e61768839106e202c4828ca099cf1fbc0c54ce5887210dc1cb927499c7236433d4ce1870e108a66fd0070a1a1c847e181590912210a470c3cd11c123ae1e684ef11d5337608d847499b711841ad8cd98df6129a66bc7232549335617b925899a73b0c19883331d51333e3ca8ccd8dbe1d4a665ca41166626da664c4b1095a28a2662c79d069d330e28181809983)) (q (ReplayFast.packedGroup 6 0x49124bec4a927310fee1fd903c92eb12ac68448599b02216227dc4fb23c924f6259897c8843176c210488589d23282419c78722d120b625588848f6712b44c047a789de33523bcc779200e22740a086fb0a2a06643c584b10f4e146c7e584e908ee310a3d3c0cd24aa4a1a3bcc515033205043c591e9061e4874197826f0dbb11dc15f46298c52104a2b5c6fb0f1625d229dc32102b2033464d90690ef111ce35384010d4509ce2468768828314540cc814108e609cc23b8abd1f96227480391f1151614ec87f8ac88a770504239827308ee2af47e5889d200e47c454586ff0a2a066419284e508ba24f449f8159065e140469283cb057e04bc060853b156a3f8c21e80d1019e4e7c209453b819a061c08f87bc84e705042398159024211dc7e0889d200e061c06680c51fc631148f88bb71446289428a8199065e0afc17e826f04e635fa239c51503322ccc79e8321103a13a4272889d23ee3f042398abb21fe2a0a239c56b06d64acc55941d38dba11ca0a0c1410a2a06644168aa52552227480391f1151611dc49f832f057e0c04192826f06921bfc0e9925b1c9626fa139c07524b5050628a81990a020484258851f113a228445490070fc21f4c8f891e9061e09cc3ca83050a7604ec07a834904ce03940569257028114ee03e8b511b7509ce28a8199105a11dc0ac81210962147c44e9007030e032c06391f111421f841978273027e04ec29d8c27149a292c62c807b0f4d14ee28a8199105a11dc19782bf060212c428f84e9024222843f0813b01ea04fc0ac889d200e061c06380cd23d20c3c8f8832f07c2267c4e1845d1a4a0d5c6bf853b0f6620cc16b49c3860228d41378349137f1bfc6c081d325c245524cfc4b10a3e2274803938b137e270c6bf4273a3e214540cc832f00ea01f46dd8273039a34ec15f482d96663cf440e84e909ca2274954899f153e29f44168aa2a2ab0c941398979244e074c022808e9aff12c409088a10fc214043f2813b1afe03dc07c9154a5c31c3c42c4c9f818e4b82416c7950dba43023d3c0f70f4e20b416b481d82b241548038723193d183e331865d103a183a9dbc127276d47de06693c90a3e12e425a847f031647dc7f653d789064d129eac4b90a394d160669345084d4f2e9e5931918854f4e23b8c54a42b03349e4851d061e22743be900710ee4826319920886871ddc18780cd242a120c23f91fb09820d0a996d32d11514f468cc9096a79f4ac402383810afe1c529e6c18b031a130c24553cba552304a9e4c51d276a22729e3c66308751d9e80390550eca1d9c2618c9ca78b1bf438b53c3a15a04ea0eecb7109c60f641eb81dca7830d741ac8418a77f1c7439f4e279c4e036c7314ce98ece123467453bda12249ea8bec5cf22f94ee63ee87e1200e22849dc53bb87aa3aa2405d09110164ee67de84b922854746258812106461bd48e8864d09723f529dbc6f51fa9236e46d905e9af312c46bc51d5a3aa242a03dc07b01f204ea6bfc12111521f4c45087e1113a401c6bf813ea76b21dc80380cd231706340c5848f23154ece090818ca76312c493d52798f3a0d226becd7d1f7d499e832851e8cc31ca4967919f0cc249e22e8c08d0ba2499a9d7d1f1134d4eb68f88b9aa4cf499c0a753ab8a020304311841708320db422c53a98c4a08c29d3c62512352dc62308b70a443194c91053a58bca0f4e1e9881104010bae05682ea88e30c3423853a399760dac5eb53a1883210541ea8458a38b1a548e2408181024bc26c0c1a91b014e7e1b78028a73b0c1c953539b87aa10da9ccc4e508d54e5e232846305154c5e1ea931708754e561348b3ea72702340a75391826a0662910c3d5244143f628890fc8ad70f5421e856aa2f301f48bc520b819a482a9c7c1b70455371e0678dc6a71b14049c651398a02189489c92a6a71b137c0b08418a71747ac5df521f8a0203d40b5921f19d54e262508072a70f03d4675518f8a0203d40b5918f08d94e160669208a70723b4169412f820e04ba6bfcd7f02754e0628080c10c4608cc2c18418a6ff0704119537d87aa10f48ef4d019a02097a238c3d50a06189406087570ea6105c21e8470a6f701f407147798fda401c43e889d0ef21092238c4e109ba11c40c152158eea1ddc319830f250e062c25c84c10a364854213537989ce146c44e900710ee484a9bbc4b90a354dd638383270ef5484e1e680cd242515ae280836b0ad605ac2095373830e4a1e3f6900710fa2274943520187aa110490053718a024dc2869c30b21a54dc6235846f06be03d493ad27508254dbe08d90289a6b0cac69a82d2a197126409590caa6db0e54253536b8b4e19ca9b4c57b20854d9e190831d17354d9601893638ad23ee29add35b1d914d862b481aea6bf01d40fd447188320144238535d914a0cf29adceb9066e3b5a9acc89b1011427623a9197213948361c392a9113a21dc8ba484da41a2132307c60f0eb14d5e3fa8fb8a6ab4a6433c46eb8dd642a29a9c1bf04514d4619883351d554d3e77787711db14d366698ecaa6974a5c8215349861a34f29a3c57b0af242529a2c8810fe2061a314c57b0c5148a6914873ea6871c744215341863a42828edc10d05fa4ada820c4df030101be0379040a14313a48504d7989d235e28a7d14f05dd43a68ed90e8a67f04840938a88a11f423c209533d810e) (q (ReplayFast.packedGroup 6 0x4cec3644dbb821a06dc1504cd5913a401c0ac83131f86047c6dd47518e523f1c27a911720da1bec8cf865b19aa1d4418692ad0c554b8622391b4a58306dc35081f4a38b10fc9cd506d8e521bec8e2906d0ea14a1e09091548fb322c439787d8a2f713a4258884d22f5496e195869ca0bb06448ed90c31a8202d482e483b8e4220ec39e5245a3e2401c84c523b86564412913c78905e148863c99132a43f19ec46e90910a3d48763aa85978e321c4c2cb913ca02f0b5480b4d099a12207444e521786361d9c89f4d719ae21e9a880c4f112064402904c6e30ae21c6205cc0b9017e00a2669d34d19a64d44760504ba096229a8fbc6fb0ef547962ba838081ff176c07f51cb87720dea74fcea11d960b6c1748e9e9ed315d47b44ea185b60b8c7504c8199023ee27ccc03b1f3146ce21d8454a31f3ae472f80d71c6d082610482609f3315a47dc87f32066176c45346af8cda0d02141c6af050515b62b6803b1f7114d61578534902720244098f93839200141004edd9f263b742928f98a2f70b543b5517785aa48ea86ac4b321a945a61f0846706c234fc6f24197832e14aa8aac1590fdd25fe6898cbb0afe043c27e819312fd44b607580faa1eb368c22d50d99c0e0e8c7ba507f87220f12834c7f5036141361ed843a9f6f19bc3388fb6a07b0fac9604535a05e413440c8535050540667a6866f1f55063e0ac8127063a063a7f3c50107aa110498448558ac20a141b2885510013f4e67e8cff09c536ee44e883520fd368618d871d0eca3f4c8a14d7f832243e269dc6530e521f6266fc4f70a4d335639484f50f061d52160c6f505813336138849d0d4532868bd80fc99370c246664a4b887a4062261cfe7155d107e242841f10dd109e2148427091a46ca247ca83113a4f54525442b831a062c24784910982130c21590d90ed129369da8a4d113a326a5f3c02d0aba0fac511c3a306c9269618c90ed19e51dae18890f48e9b1e2429546cf8df61e1c53445d982b20c4c0c54471863633520a0c37708e205040c892a91f9617645998a23211a2e4c5e8812d0dfe1b3a2eccbd926322fda238c5d906ee11c433ac7290efe19947e345d988e217646918377113a401c0ac84710e9a1bec8f885d90322227c7f583d50a2a2e6433284e926fa026441989ad018247c433a8501134a1b043b549ad823e128c6d049a5a75e04341839001204520ce06893ba8ed71c8428087390bf2043423b876b27411d3637d865324421e1c3bd80c5061e062a33ac9a50c1f04b437f8d2888e3227480381590bb2064445487d3113e3fac2db837707aa20749d689e913ce04b437f86cf0e9a20cc8468bf70cea183c23846758322279c4f487150cea1cac39686a0906714542808c0309d21c843d0871301321b0406087390bf2043423b84190ed74f3c0a7474d87aa110432b8437018a485c0c5447188e20262367cfe326fa096412d82d28ceb064404c85010c4a0c343ac460f87aa144428a85010d821b3c3a2874d0e9625f4307921f06be053c9d0938d00ea02b48e593168bb30ddc28a819902820f4e3c586fb23490dde1bb85d90ed60f4c5128fcb0a024f2c394908d0efe2dbc312830d0ead0f4e419876b0bb20ddc1f0889d1146401c46c91f11f86047c1e98cdb0a022f9c882913506561ca43bf8fc70c661bec4d68bb3233e09a433a4be79a462ed21e9c15906262274803818b018e227c7f583d290671dac2ec837703220f844198be7113a3f2c66f4be782b21bec803883523e2062c0c48b91018e047c244832b220a0b3c5f6828109d21c8469293a505e520ce37d81910a2a0c3c18e910517222fb40968477059e0b4c2748be703b211747e5889d1a4a0f2c4e789d110660a1c04c93ab188b418c98e476b8ed60c4c4e1476b938617641bb8191061e44143b58a239f96147495484e927462fd23b5c5d9061e0c740ac80cd0df60ddc0c88501113a227c80388771506288c2db81870c661e1c08f8483091e1df466d842509b2137427084b50ed611dc6508d3b0722311469482cf16a2418c38a836d052e15e40a783b50821311626e8515134a311269dc1910a2a11648c7939d013132866918b92988b418c9d5809896a3171c2de90628bb30ddc0c88b51194217647e58d09188a423498c8c4f25563052684c1590e4644b428f4cdf97ce423498c8bed25562f3a2ecc37703222d44650889d113e3fac6849007103a05640c580c707c22ddc1e98c4f061a043436f913887a7056441a84e90e420bdc66f873f05de17641e94d09903a2fba66ad055200e4f32650c32106262fba5a8c37703222d447e591f706420c4c23b8bf6993706340c5848326ed2d4606683770322227480393b5061e05648f893270626061c5cd811f0f7b1bfc3de4a8390ee401c9c243778ef20ddc0a08515033224b449586fb0f161454194856b0eee1dec26e872f20f24eac537437782821bec28a81990f160ddc3948fc70c660d0a1bbc1410a2a06643c586fb1446227406687790a0247dc7e586fb061e1ddc3bd872f0c66056452681870906146c2748abb127224ec1bb9078949b1fb4943887d08fe10a2525c51d0a3e12d49eb4a2589d21472511c0cd200e21dc9da830f24121dea4e1d3b5137f22748fb47798a2a04d40cc8141235604d40a0851503321e2c37d91a50ef10dde3708376933f45dc8f449818952) (ReplayFast.packedGroup 6 0x2d74290843f16ae18ec567831b0857109c066842a8a43386404c82cb05e21e6c5ae8269244e2d848078b5f16aa18b43008acf06363b6c2968d5285970b2c29090b916b91486165852116aa13cc3a68e1901320b2c134852116aa13cc5b0900f0a522d7c21f8b570c7618de38e82f7062a39c2290c2cb201e2d7c300866907c218b470c809904d23ba477c8d610a421d345b08acf06363b6c296c243048a08dc11e8e5d1dee3a9474d86370c6a412a165ce190a5a0b2c8a68a6d013213dc2958d0f14de09a48078a7726a21e2453c42cb8a5a386480782ca831b109c0c642cb8cd2453431684f71a1e14ac04c826921da0b2c76386011ac23b6c1228237047a090c3448ef71d4a3a6c72e8ef10b1231b2763c4f716ea2b6c09080cd031a1d342138b8a859713dc295809905963b1c3c48b8a9d8f0c6c56d42cba29a13dc2958d0f21da026413486690c5a18043a682cb242e0b54763521796724d445a142cb861e07348138d4b05960cc41488d4ca1db2d8c3c48b6b013209a45b6863b05ee485c5684e71a1da1d92207c40f258514b670c852d229a2da427b8d0f16e62b6404c8a7509ee0484066900f0e9a2e1c5c4871d06364ebc0c6848d1ce148de86f844f0b9a417c2789236a16f12cc85b53e5870e4eba2cec0cd070e04842ce90d4832f13cc0cb53e3896601f429153e195b21e5c56753df834a068c0fa449388ba124a9eec01d0046034c9ce505b8afe416a3d7c4ab06c20e1c3d74fd9877e116a2e8c5d116b513fe27f8fd8a7b71bf42dc8716a7b307bc00053d781ea3302414c6df10520d3a6aac5731aa9288e0198a22a7ab007c01381331a6d0ce619c90d4a79b1bec5a88716a77b043417e8d809aab1bec8fb8d550eed4dce84491f114cd4c3e23b8b7ca5ab299c0938a50a2ef064404c482d89d620b23e6c07d0f9a4352856d0ad22ed1a0e2f386830c55414e2019052a59b15d48b1402f826e00bc03f519f8b16467a7cec5890b623e7445a519f8b624b3480547a3833e025c02c87a2903f225c32142af855e40e201ec03d103d14d60758534a0fb0eec83e808ea31715d4349c04d2052410a110c6930441442e2c593bc86f3011c1bc50d389421c427ced02f05091cb61ce808e814318b431585030e5a02826b6cd6d1edd0ce688583388ecf0c6c3b34e179c2e0e8c7ce507d9a660df27fac1932321122624484871fa9224e256812100fa01ec07183ab0276031c06585ab1125109e3f8890d0fda21f4066863b084d3b5648287e90e46122c7e14dab90f21fa48c54079930606c2006c07900192f2618d881d20f92f1e391876497830bdc987833c97771cac35f438d8dca0e325d9c6e51fe92eae17d8f1c974313cc21f841295d7049428b4a87810e053a4dcd19f2249052e41d86fb17922bac4dc8bc11076052c5e386ed0ffe35dc5434b97862a1d8a59fc07d01c920ee41d8aea8b2f1b7c1858753212648242cb483b82962f1c5cb883b17762cfc5e4872921a520ee5cb883b178213940a58bc70dbe424c3948f3d17912e5e0a58bc7167e1dfc5e44b3f90762f044dcc47722422eea41dc14b178e1b7c0a58bc70f261c4a344c5290ba611522f8c5f107bd13ee3f092d48297052c5cb84fb06262baa27dcaeb02b213ec0a58b9705ee1a245438193021a2f0427488a5067a4e5418381b705420aa414086c110751a260ac84fb02962e5c17b8721211204843f487ef106e099c9ca82ef05da0c1c0db81ff05021a24114450582b20c4c85044fb82962e5c2828bc109ee1d345e4831505ee0cb427d8eca8a0b11dc5dd84ed02962e5c254851b113a401c2828a8721122baa282c14b172e430c08f8fc315d513ee1838b3e82974f344dc8bc90a0a0c3c575814b150e04845d98bc702b247ac3f5900710ca1f8444e8fbf175613ec5d081d30cb22eea27dc4b100fa3f2c27d8bba9a7f4df412d8fe29767052c5438505061e2bac4ddc159214126e619485058a0a2f2437d878b0ef619944dc450595d6052c54389bb032a2f043bc850493774f3457589bb20d62f1a282c505175526ee57587951da926e65758bb3019a052c54381211c3247dc5e08633096205649b9414ba79a26ec5dd89b91756052c5d083610a2a116c0c88ee127aa34fa0a5c10d0322052c9ea817b167e02d405d92191b554f561808b3e937748bc4dcc191137226ec8ed82fd2186043405e812b16994f3670c8bc0a1c313fc31290e0a79714048208418a79306a40d282ca944715845114f938b1e17847c948a7a05e40cc8058533114d4ef60e492cd0b5d4ebe18d81211ac54eb62b88626820b04a4082814c9a87336c4f44d01839a350c32a8d00a7570644863515586264552673c15919cd4e962b480371f72493405943a587da19ac1d24e2f9c5e03546ef476d8a261db4050939b09c5408681080b298df144c63753a3825623c29cfd32109c50e6e1da806907354e760d281a704c1432e09490caa73717bc21683dea7331bfc253538b821a365c0f582a0959b2b341b25385894a430a416c361105920663bf8fc68fb31a1c3ec451785b2145c141417d806205f440c53778ad24af29a8c63b0e3a469c469917590ee41548ba934d891a1d8299dc60116f54c7625890d0a62f04b4167530d89e64c32984d3bd11f9326e6f7928490731c8c0ac83211071186e30d879119352136426833ca0db)))) (q (q (ReplayFast.packedGroup 6 0x1174276886f0e7e0f342fc8cbe8cfb0bdc3cf8359004a007c3c484f70e9a483c06986c10cfa0bdc06682691cde39a464181711c511ebe37d892d12be1e7c4e889650f121bec23b8961241e1c5c27686c10b4e4c5447d88d9143225a482f90bd12ae1ebc4ad4a1984d219e419586331eb1274617b872106b20d7425884e924f6227c7f5906f0e7e1b042fc8cdb22121e1c4b487a712b632f44a3495f826a005c0138025003e04cc4c4895f1a3a45ec4b2495f85ee0c4c0ac87a921420b544db492d8df6144c09a93d524761e7c012801f12da04841898fc3200e227423b8a311f9628f43c480d3019a0cac736441186b20d7428084108f3f24b45138a1b0f121bec4c4811f0f3e27441ac895f1f86318c3f48a211fd6337450c911d135f1b0498a492d943624b4510879312be2ccc89989ae943b1bfc4c4492d96e224b43cf89d1143a35d44af4a1d94360d6450e8cdd143128765b8892d0f3e274450d82d5135e257c5348a1d09da43b617b881d179205644798da1171719b49df4a1b92be43ec5138a1b21da288250dca1b21f6289c5c58a1909ca3cf44af50fb9436257c5b8892d0f3e27440ac83132142318c5104b7196e226bc4af90fb1666289a5b8cb7122de286a87dcb71244e286a5b8c359197628643cf89d108c20d6c5b88a2718de26bc4af9093862e2eca5b8cb7114421e7c4e89093135e001e0038c76a1270d6465d8a1909521e7c4e8831924c12dc64af8359197628647e5889d200e2dc440e8a2696e3140c3cf89d108c20d6c2898c6f0e522dc44af89af02aa3f32710c2fb1c4126262878d368f3f11dc50c8e1914361e7c5108c63144e26244d7922312bd26263cf8a210f2a1b7c84984d318c6289c70c8a1b08ee286463b895f125a056419081210cb11e7e3cf895e92030c7c480479f9c32286c17e8555004e05643cf8989135e0a2c18e90fb03224e2c1a750fba14224b24c4ce19143641ac513879f05fa0c9c1a4826f13111e7e3c5879f144e43b68358a1aa1731d2c313507789b2134c253501d895e448a323c5d70ad2181480e92c28c8b191429986469def13cc2934edb82424f8a6dbc6171b6d157e27a8526807b157c1d1803c9d8f1e2438848eb870e0d844754ea5849e0d2274dc5db2571397628081809a6b035c7344ce981ae37225c5c359256520a63ce882896eb49ec24091a8968306742c788b2930b18ec8ba4797824613ea226cb75032a2e1c5ba8b410a4602640c98b8b19d20c5c093898514ea1e5c535844d14da445c22392fd14dd261604c87931a6a39744c2899713261d444c3cb33171126163cb8987130a185272ecfdb16ba113622691169a6b049c16a922b21a933a64bd89770c2a052a5c5cb8b01312eee09382691ab92e2e1348bbb12f625dc5c54bbb824e2eec16a8d5c9777246c48b8b8b8f26165a27dc07d09660b5427d813e970f2dd45a0852315962e1c0ca80990326294403e812309660b5409f87e110922e2c56c8269067e0c3c18c910515b92e2e0c98a5100fa0b542598123027e1f7482a8947128642d43058adc970f2d045658b750a464f845678793222e3f6c2218193032a29445698793128e250c04c82d517061d4456e4b8384d20c64290910296fb064c5284b75a01e148a4ccc12123320b544cc4b5f862e0c6c5a14b41a442148a56dce1901311b5e36b8bba94ef149479d4a698dfe31b23fbc6ff14d1148e3fb852317051fde3fb809916be29dc56d9089200e11dc44e8fcb16f91fde5c38b410fee2e2c3838adb02b22d7c53b81210962147c44e9007104a2dd43c591a48fef1fdc56d4b8795b6148c5c18b8708ee2df45d9c15922e12e1e18e8ada96d701d46d1478d8f1a4a425afcadb261e148c5c18fcb113a401c5af930f0a462e0c2728f3d1a462e2a5afd1f1168111e608a847893371c1c69a49998fba4352413c11517650b060938827058125fe1b090768fef11dc8908b7c8a4725fc70c84f70326026456d8a7702421fdc5c3879b217a437c8da8b6b16be111c259807d16ea148c9f285a723422e2a3fbce19013209a43fb897f032629dc56d8e1901321bfc37d8b411716224e18c919905aa440a3fbc97f1c3202641348adb032629dc0908ce90e2e1e245c58315111e20745ba88610f921f7423b8b7d21121c8c85287f1091a1bbc379890d0eca18cc31a899b1332224c3fb8b5e99d325fc56d819314ee04842d385d316be12cc03e852316ea33a43898cf10d822dac416930e99d325fc2e98b5f032629dc03e84b30b4e386404c826915b61e242928b8b035a4f640f88efb103a21843e488d3075a0394071867b07d6031c9d24c6d8f3629a25abc81d227d103e207821e92ff386404c897f21722e1a4bfc2cb04d2464427b874d15b62e2c18a888f16ea207421f884510c21f243ee8883067a0bd44bf8a7700fa048407293d7216d25fe5b582cb12fe2df427584ab06c243ec4ba4521a0aa21dc31d8ce8859714848a682cb244e13dc6878e1901322d5c5b68b7718da4b748078b8a98db489c56e4b578596148470c809909ee343c957914d16ae2b4456c809909ee343c8078ad315b609a49a84b5796ae2da44478b6296af2d5c5b992dd201e2e1a5abc269111e2f248078b74911f0c6c21546898c021c749df863b22ea23ca296c88f1a0910ae31d842a8a430b2c91382f11c323fd45b0879b0132) (ReplayFast.packedGroup 6 0x24343b4841f08ee33242498a288eef0c843ce8f3d143628e232cc329251d0d4637d878b24a5082632c82fd0cb20d44104810d0322009c2aa82ab0516054c0f782a084131964013855506a20aac1458551004a153400f8cb50eee199c0698d97021a0bf4150938b0aa200940db81e104111dde0c8879d270a1c5a32cc35102ce001c3cf865912a51c6e8ea90b48cb3276418e89c286a3059c003879f08c20d6c012801f06a227644d3812d18de31dc6a18c9712a6034c3918c8f08fa05044e6435182ce1964192830f0f3e005c0138025003e0d444db46598f3e059c38d89b7002e009c012801f0cb11c6e09687bc88fb139c1e6850902b203346d5937908fa21ba32ccd1d1386123c1908633138a11d63c591f686a3270c68e42738a1232246eb91811c3d063e122877682cf001c3cf81671c32254c0c787ff13c9063e2878c77134e03340c787ed10fa1fa40ac872104e627341e684ef08e909ce390850f18ee269c066818f14422784139922713d1059e00381671c32254a0b3c0070f3e059c1a88e1912420d6495989d509d604841e68159059a4d1438d87230c6620644f4448582b213ac1664429879a0564284892f127e21ec3f4932686a338644f2815912421c8427782cd824235a20b3c159000e1e7c00b8025003e059c06680d306a2288470c892113c227940908721104a09cc4f487891fb6023c1664167800e1e7c012801f01a6059c1a8ce191399059e3c98017003e3f6c0478167019a1e4c70c82cd93920ac603e8dd684e71fc448687ed10fa18ec19082730851059e70c8920800f059c00382b1059a0d4449d922112390d4616682b1000e143c63b87ff13790b361588007090a059c16692270ffe2ccc52742cd8556143c9ea86fb166624fa158c007090a059c3cf82b105ee056418992dd1252288498889368563001c242879f05620bdc0ac83130a1e31dc178879b2622052a158c007090a05643cf82f12646429c3c4879b1491001e24282b10f3e001c1668a4118c64b7451e42cd8e460f340ac850906a21ebc27782cc86a31c8c1e681590a1213ac166400782ce0ac44998911090a0564189879f06b20d445058cbb1452001c51c80cd03161fa43f888371fd624343678a410cb228f463f80c1131d196639182f709da4efc8d482ef0c9215942ed86070de61bbc82340078562059c4998485000e26dc665812702b20c4c6318a3d05ee09a43f744858f3e0ac44b28167122a11e44b4801f004a005c013850f18ee3474188832f0aa2153491389730cce0cb431d8edc88f31e6c17842b18f3e1214158835908f225b495989611f96227482a865912d219f463189728cfb0c5450d4659802e009c012801f0f2244d44b990b52266347223cc3130f3e1214158848908f2336c08f8fc3200e26fa244c3131a1111e60ac83130a2a0d6452792b3000e2742158c72109d20ac423c831302b237cc2448127000e271223cc2b1002e009c012801f144a25cc44e9055216a001c68e42b199b6047c1ad846118de1bec27482f70e4214241ac8017004e009400f84891a3a0c44512889d113e22a441a88771fd6213c39f906f067a0cec36087130f0e11e4812896912c2255c336845d09520e1c670888b09820ac4176448989d23f0c8039096890b059c48a8159090a1c8417b84e9110a24fc37d851d113a12248038fcd123912261958cd4890b059c48a815906260d6449d92b31a1224bc49f8659220a049c195891c88eb142443784851fd9059e33e879f125a286418a82f70e42405c4af86ff02ce11d40ac881d1b424284479863b147211dc2e78a29135e1c5223ac72105ee405c4af831506a2243c4b284b124f6434447a889d114222a437986ef0d824154432884f204e1d9450d833d12ae18f44b48267148a07342e7935e82cf118449687350cfa143c3cf84f71966055450c82f70e4214240b383cd09de1a241668a6912d10b3618a8ed5091221ba0b3c461125a1cd433e850f0f3e13dc659815514320bdc1ac85510a9a265c5c3895b12c2288423a866712d2057c0b382cc970f368431d8a69145b11dc516495f802e009c012801f12be34745b8c6ed1aed265e2768a1d023e265c4ad90ed14d228324cbc99714431e6c85e4997932e25a431bc63b04d218da4cbc72109da0c5417b9081103a3b54876826711e620dc4cb93bf05de0c1c0db85f903fe08aa50cc97302420c4c0ac8d752102428416a8a41138a29a41348a48925b24b44b68a19062a1c8c496879f06b20d4400b8027004a007c959890f12c212b45b889651f962274450905510ca1d943b190b5143618fc31e86ef1a3a25a45108957148a01d413a917c96e3005c0138025003e488468e82d5170625a430d8b86948b0e1c80e8a27874e15848e74a218f22147c44e90550ec61bb482f4a19925a19f44b9492d8f3e19f41899089200e1fc444e890d08ee24b450c8a1b14823f2c51a4a1b8e4618ec3b24a19a112401c44e8477125a332428f8a3d1472186c4c749d1948228d48b889c4925b0c4c3cf867d065e009400f892d149e1e4c0699133019a0cb4736492d8a1e42243f8890d062604d43918b330eca24b431d93d5244229a452247af86b21eba496c6ed0dfe2e5c4e247af947a4acc514467d8f3e14241ac835d125a1c8417b87af02420c4c844815921021fa485088371fd60bbc33e84771452)) (q (ReplayFast.packedGroup 6 0x286e31d871d09de18041e6917510e223cc65c49018642286a03cc079120136ae1ad835d0866001a566d09f15d20c7c59546cd89d62b3224ec657000e1272284c50925050fc61b083f0842b08543664d938e460564190925f23d535a60ac914f23e1350e13380d91c4d05360a681291a4134de7c68fc0997b42ec16b441f883e3a7c65e82dd1d39347634a90b89a1304ac9744d018aca40b2671c4e923b21e9a3abc7290efe1d5a38fc71f23621cfa5bad05521222dd2452c1590626229419d43418cd60d02670c56700720d9266dceb11bce036c71947b7812a1eda66ac625190513e627c90fc999f1c7467c4ccb800e49c433341858e5e1cc483c81849993162c8254cbd9d3e3aea174cf6f05d23d5a64dc1a5034e097a174c2e91e49287664d8d048e2328743708710993b05649a04b5f9bde1ce250ec5750ae6425241dc32b1edd20a637d920f0ae61c5a410c2591e2518a6314862c82a7054c360844d104220a4096860f0dfe287492d8add16be20ec1348c6d17112d7e22684ed16fe064c87c483b86264c4a414d22710422d0c226847917122b7413488289043064c863815305e21c2c7fa847903261b042268821107632741338cbf19a6429c17a84b9202920ee3ae844d0e6a20ec565888f16be2ce421f862d21e62cda64ec6c1089a1b945e482f715aa13b480a4987887e0f548e0910692f7180467187a692ef32748d44153930e04348e990a9197a064c0a68dd5059646fc0a9812912ee25ec59d9395073a1c549e7808703e23abc8748361166d261e9078cbd199232fc1348986999304342268cc91053049c4144cc9a3a642a4907844d15ba251c4a18ad506323f240c989070596041499e8865095643a48a8836115a132fe1348ad8997b1e6c32f4cb38aea472a657c3bb2391326633685d707d6181a649c1a708c611846494c9785ee1c8418a9336992717b488a47b988c611843dc4c8f8fe60ab2646c58f207114be47488c5117614bc2d84c898b021c52641c04726d131fe2b1858b0b6131be122843a972f1a1c92e4b8790021fd41444855874621525c1c4db0992060a5a9c52f0b5d2b3625590e6949b11c444e4a4b8a02423a522c4d7086505f62c7817c8f6f178410f87b70401286603e8e109417001c1ac85d3149505d60ba8fb893a31a3492e4855806621524dfc4b322f11dde01f8776937b1e6c91b427f8f3a09fa4d3c0cd149911f6273847c9223009448849018ade24022fbc6fb1d8d02a605485f6932f324c00348dba2ce236a4afd39d19311986184866082bb13540ae41b58a0606d2496c4b1215d01ee256807a9223008c77f490f861a44e2278c4f125b1240601f836890530c4c840481983220d1a3ebc2690fde0cf424192668f7b056427482f726b91ebe7e8911303b30764169479f8a0213f482147778ade2b3238dcef30e3619b43378ef08e373ad43358eb28c3700ec640461984d61f5c81c454d9f563ebc3358fb08a770b545c1452d84fa49e2214c4e7195d0e9618e917086871c8c48042ff80fa379216fc4591ddd0b2616f884285631c8c18a82738c7639c2104cfcb1142219444f887309ca12bc1c383cd06c20e9490641dd8e4214241e6852c82cf0cac38382751a01001e003820903ba059c158827313ca13a4490879f1f7a227480382c9134e47c44a942c9a636047c4a9815910490ac60ee878b065244ba0b3c1dd0412059c003879f13b21e2c37d851324aa2594499812102b203340c387ed10fa4f548c9858d13e509ce0ee86fb0a2608240b3800704e6276486b93d484e70774003879f224a18cc3bf87290df646ac1a1895283bb077421482ff041209cc49d8929274e333a139c1dd08520bfc3cf82b102ce08243de84b10a3e227440e896d12b6251c3128cce83bb059c104879f0f7a0ac42748f3d05fe256c21482fd02ce08243cf87bd056213a479e85550aa21cd43998723002e11840138557004a15342a2801f0a02034c48a8fbd0e36227468e86ff04e648c433389690a42251c187802b018207741378bab1a6e4f04132826302be0b2410982a084e71e7c28089151f7a2284432889d003e00940698359002e0d74230808f12ae01f480e853b0f3a37b470d8273191a138a139c15504e61a049c6453b92ae1e7c1ac85510a9a199c4b484590c76385a214c79f0562001c0b382090f7a10a44f284e91e7a254a214c2b10412001c49084b10f3e059c3de835925662754272842885ff0ac43cf84e70412001c17f892102ce1ef425884298a76254a17fc2b10f3e059c10487bd09ce0f3466b82ff126e12c429d896885ff1e7432f82090f3e0ac427381670f7a1c8c36086e505fe10a430c447d8952364a214c159059a10a217fc79f02ce082400387bd05620bfc3ce905f0dda1c8c17e8b53061e11f448a931d12d91866273891512c2255c2588d92890b24ec03e89fe85ff0d6495982ff0c360afc41442b18f3e001c0b382090f7a276449982b10f5e28f466789650e464c9c24284271416186451c42b182ce2064104879f05621ef220fcecb1d423af2158c20902ce24cc00389d90f3e005c012801f01a625940669327083e1fc44db890d0eee109c51c9231011e0ac44f9481989da1ffe23b8a288f7b24fc5208477146a3f2c44e900712e61da60ac8f5c89270554850441f8dea048419081590e4614248f587e90fe2) (q (ReplayFast.packedGroup 6 0x6dc83041b99ede34347c2910f1e723394722832d0c5a036c06b8f7b1c0e39a412780631a8a08a40dc808ea29f12348eb514d89de4efa8a3c0db1c0d39ce27b8d450a4d34368878f391a1a44547398269227f2bcc3008afc9ce7448c30083210626300a686c5f9221e3ce46c58d8f1ede0cb489f914d228e2cb45898a611612343403e8e731c0d451e6c48d8d229e451c61f8ac718c247a43f486ff0e263fac36092f29ce71bfc47b8717011e07bc73951478bf2056440e87231ba223cc41b82ef03fe4e3c2268a7516d235dc97986ed228d453e5f08a9718022f545ff84ef096635dc8f48159103a1c8c03e848d0fd221841d383e310dd45367b7858d065944fe19682ab0cda3e1c12d825704a239a47898f2500ba03fc40788030389443e8878f8504da18b2897c315162d443e897910f222b44541908313180144e61908c02a25f072c7b7826d089a1804568912386420c4c5f2511595f60c54597510f9ede072e1968237048a090c11e82ab1e4a3e1c7348f1303962032881c7032103065476b4b49a1020d841654703a1ee2d2431685f91dae09bc79c870321f2339472250f981ae036c7bd8e691c0e116c92e83bf1f0e19bc7bf4ce58c5a362c6c780b502e60584472911f0ae2138c7bf866f1f0e33947bd470398ba30dc5938c5b09de20743814ea5965234145884b49a1ee36246c68f8521da11dc76b826f1e723a9487c816b21f63a1c881903b1eea2d2455f8c5d186e1c848f584ef07c6441e0ac928ca2073e14782822b0ad200ec651909f1ede093c12482511cd23c4c6408f86a1f72c9c3008b10a1f3316c5a4c6711ef62d247bf4ea59c8a08bc79c80d71d4a39a2876d0ed0a4543de0cc8ed6a1e7093c7b743a187421d7a876cb810c022d9a64ad0b515d917d62fa87329203325457948798e46142448289008847142c4378879120a4d34211470980820ae20ecc70903b143a619193b6a1cf109c31d88252416124443e890923cd331613e8cc4954f09c455350e58bc2016c2c781c926b2190285dc0112175435e3949304a1970fac7c250bd80ea4a5285dc3d9211d414e29281ac8f7b0c4c3de468989de1a22160c323058138be2c7864299cb135c7174ce19b5633921a0c55d068126f6018828892230fac67048298f1220a2329ca211379006600c89108c9f0134829464b8c9e192c32980070ab1028605a80a08ea31e0c3a850b9873a45a276ac49f219538be265939a9ba30c8476a4ce99ba238bc06c8ce8a15f0c4c5324dd781ae375a736cf3f01ae39b2575caeb05d9428607a909ca12f1444384936c97bb418c3be473b84d21cea2e5c35b06ba2f720c2c18521c904563728114893b4f7c24e82570b9542561968d071edd420e19592cf27923bca08ad1090229420699d8522a0f341d432f474f86321d3a836c84f265509ce1348272904f1e448ce41158dca045465d8827029e4a7c38c506588be4d1c4725015886a001a5abd01505451cee18d8b568b9b173439d502d8dfe4c5a184d025205904460888308a08f11a47a5502d92ea2c1a184c309037e0aa2444c30911110db67ae8415082e0db48dd498789e6261a80ecf410a4a3d0a80ad10f05413fd621f91948bc709b42f14feda33619ea7d7c2391e493e361888c0498f331e4418499b83aa07d23d7c3090dae1ca43838d2906564b3c4cd8ef30f5e4dfa7aec62325d53bfe7b783351ec12a1e0888a86916313cc2e1c43f220d16e63c387190b72170c45890630d7d21fe00e8015011e21fa779c665000e41e2778d0631f8d3b7624190829d8f0c445764ebd862e049c3f74ebb8e621a826aac5132256183c63b832b1aaa430275ac2d502953ace36f91869d431b7c9074e8386321e5a737c7231ce1387e73d8e830a4a3a02381c8f3277d0b3e38182ce9b9b3be41118e369b7319c477347438df64ab43a14cb79b22115a32cc78b0cb1322615f834a986b207444e851f090612048524c338796335a602cc050a3928d626684dd082528ce51a8a3300510c161378795064a0c141a44c2f817e36e2614c57719112f7621d8006974f02fc9a942fb85f614b2587c613040a08ba553c61d0d45281e37d877c940b129465b48f581ea42da3ecc403046516762ce8bdd11ea2c3a2cecb0f0fb206443ec859d218e2e9a2cec59d166630d23ecc59d186a0c840ac87d9185e281c5028aa7214230cc3ca859696cb37343f4459d961e16745ee878b18522d9270bc1911dad30c628f9065263d1f663ec8b0e98530bec13783490cb20c949988c348fb31f6470c8bdc980b09a499648f58b3a30d43ec8489185d16762ce8ba711ea48ec61948f58fb230bc47a9245174d23d63ec8c2f062605648508d23154d1f665038a05180a30c43cd88f5186a1bec66f87d90e2d301647a8c350b3a2e9c1898e171fe230cc4d3c12104d2420247ad331244223d4619459d9c3e2a9c16a83171cde30c42ce8c2f134e45ec619459d8f0e2a9c3c68c290b3a301474ec44f19bd39be70f8aa717770b545dd4e1f862e489c61786cf186209a463187bd1865269e8928d3b0c66269c6144e17a2de2a9a47ac8f5185e13a479e8b0e91eb23d41348a69186123d65e48b0e8acb1c7427484b111ea49ec868889d113e1bbc37990551fd61d949df85650bae41b23a7d05105aa1d3a6f9cd01277d37be1198229268e40aa65cc04f21ed) (ReplayFast.packedGroup 6 0x4aa420e8e69114210c435488651f0e169c2eb8c99075622fc1c4881e988f036c79c4c3787ce3ce48a38e449177092c73443e78e0622ec1f34365a0420d921f3c7030cd20f9c7c28f7b0d1a3e1c2eb81eb1e0a30dc7ba8047232e197a61bd03d1c892f9e1238e6887cf391438183e71f0a22ee34c8f7a87cf19a40dc85151ef61a7c3468f8707ce107422943e78bae3dfc2c48e0711763dd41f38f0526ca207c3f948bb8b1215741d18be711d222ec2d64bb982f63f1414f85032162330a5a5c09501262d2a381c1b90a2a1c0a5b2c57b22c52d2e7d78e6896330fac7bd83bb1ee92a0e11f8f870f6e3c4a4d3c2531cd1233609b8100904320847c348cb9d0e05ac76b484b888e034a421ce07018603643f7c09f1cd11d5e2cd871684ef164c03081c883973dd48658e44837306e40e582768e7b0b546ba427784ee29a439e8751a12a1d5c3f7473d84ee15ae37d8c6c89f70a5416842778d9e1fdc84a875715f1072e0e581b909f609dc76b819116963ce470c832f213e173c32f8f7f0d8215ac39e881d16661f744418ba9173e2a1436684b300fa04845dc813b09fa32e4850473d98762b0c39e8c5f23d213bc5b2456b8cd20e742da8899103609aa27dce1912ca258c5888b2b04ee0d241928ae9216a24147f5865f0c2a1b0459481dd89de31ea0e5c56b037306e40ee81cb21ee13ec631875089f713ec63192210eaf0cb49b38f6e89f7210c27d8751a442425227dc84309ea441489287570c6613ec4b389690ea113ee18784fa9087210c91087ee908725444a987508fdf2bfc1968adf063e3dba3b5c12104d2455227dd32b109617e41348676839742040e581dd037243fc27d873d16662a146bb86ed1ef63c5c22d473d947e29042cb44fb92ca258c7bd916108b50d2e192834a844f090478941dd85e2077470b81b9044e49647b791330659089e57c8b2b062a3dbc196812d0dfe362c7bd845b22ae115a0eecc630371072e8d581b98396385c0dc41cb8372072c0ee82f1165243ec39e41dd839606e46c58d8f05e22cac57c8b29164e2c4475287ef0e3a1a2487d831511e62c647c28f6f20aa0cb43b28763025a18cc376912b094e4eb42f6826d039a09842178f7a8397072c0dc82f10eba07741138bf918b64b741898721188e4bec7b78f871f8e0cac32284dd029623344658d911ad2200c10c8255045b3e4c7894227844e1cf4300826902b20c4c75e84fb1edd089e4218bfa83bb2f7c61b831304d205647b78ebd0459072e0dc82f11dae49647b7832d025a072c79c81dd18ba20e414086ff044d077687c82691c8a2f7c5fd8ce5228906e60ee81b90ed63b5a3f7c62d21da3e123b5c1951ef61bec8d284568e07116c7bd45f794b229741b08a5689f70cac5e1422d86562ea20eec1b91dae43dc0ee822d09f62cb45898a610bee0c3c4b489670d3917de7b7870305aa1dac091884710923fac3f092f321aa1b0458485d30bed13ee87b87ef09f6210c1888aed12d625b492d48438c021cf63a18f8489f71fbc4218a6304d23ce44b5896d1ede1d0c7c2832b15da091409184fb1f0e3f1c39e8b0a9203211c7f587a68fdf43dc3f7830f12b2256c34e47ef9ede09a479c895914b2256c3a18f8506562b8c122812309f63e1c7e38b010e7b19ac5a88f7e845b08b43f7873d15891fbe1898f6f0fde1d0c53a87030e42056475e8d6904ce07fc9c747ef8f520b54381422d845a24041898f6f02b209a43f7832b267d240618988438f4e41b447f422d845a2aac39ec7a906260b547b787038656052a116c313045a2ab41349286845b3dbc0ac89a704d23af41958a7e83bb43dc27b8d891b1a08b457d913f15e62bf452a8f8509de1c846828f7b11e61c0c0aa816103ba210c7228af507ca110c7ba8af10af60dfc03e80471c0d1c0e57d913f1f0a362c6c7882311ca4eb42bc85f6845b43dc1168703152e2ffc0ac872109de0b345f5873d23d20c3c33291f68e7b1fa47f5873d0d824472381c703061e240454c91f702420564319866520e62fb2480c30f0c023e1437d92ad1b0d1c0e27b87031202278c4f286fb19be11543328fc70e2e1cbc75d49019ede3414479900723d247c41958a7a8e073dbc97380070e06278c54c8bed0df604840ac83cd019a47ec9a28e6916a2090c7bf866f1e711c0e6c484ef02b234140ee88f31af62a42116cd8b1b1e2f8c54781590e420484381830f063a2e3c3838f590c6619945ed8a830ed203349a28f7b11e61fa473484b508aa20dc123908704a61cfc04c80d305d217e404f822c8e072a3c090815921ee13dc7b791e90fd21fac41b87e105de0bb40ff82810e062f3403e90b71ef6381c07a8455054219940dd81eb03c2480c130470397c24b9c5ed80cd1cd2090c12d8f391f0e19bc2e98f7e8373440c3818ed7221e3ce40dc911504d2443c79c8d0d1f0a06e488a8ce51c8a13dc7398aff01b6035c18f8f7b1c0e39a456f8d452406011c48189011ee939ce89191390e4213bc39f88f3200e0c8454d8159024241220dccd0d1f0a3dbc19681b920c22cbc5968b1314c21c848a688f311fa39cc82a88690dfe2c243b18717096601f48a750619f0a39cc8308c3f158e31848f4872109de48a2830cf850c5a454441c881d05021f74479914d158a308c0909061216d45465558c071b26048440e84b300fa0a043ee813b20c3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14547bd80411f523c942b485db00663dfc02d839d07763dd421781b11f0e1ff444c80e880b700cc7bf845b0d1a3e1c2c480411f523c940f2827b1e26030c82587ee80671a7c7ec402f805a00240dc802f0a2a3dec79c80411f0a4aec7ba856725ee3c94019839d077e016c7bf8e690ce203fc8cf880f20663c4c356881518d209ac7c382571dfd00ce22d845303de4c0a017cf851e723c1400481b9005e3dec1ce83bb077e3dd47bf81b10ce21ff444c85b4805f3dec7c28f050a2a116c229841d260619a494f86871eea3e1c0d885d70fe6225c71781e91e2500260168009005e3e140f68f7f0436012c7d480c31e4a027c2ed8e6903be3324789402f805a00240dc8515005e3dec79c8e0700660e7493b805b9f0a3dfc2ae8f390ce2012c04f80c304223c942ed805b1e2609647c386a318d2162422b88b5083a207a02dc58b0b62226440940339e72381c93b928108b500be7c28f7b1e72381c93b85151c0e00bc1ce864f1eea00cc2b383530096027c5cb80c31f0e0844792805f033e175c336805b043e163c8728801100e202481788b3111a1efc40a86ef0c0a01fc1358315263902be0978028805f49dc22d8453172e19a420e8f870bae00bc02fc1e31e2500be10f93591c5d00267038f85005a06e47828569005e3ce49b287fd113200241ce80d91cd2017c7bf867118d231fc410405f9ef64d941ce80d91cd21fcc81985151b1236343278f750eee40c427383e31f9622745cb8f870cda191c02f8f250ebe026c912405fa6ca036473487f3205e087c029c24b1e25002670381b9005a00bc28a8f7b0012371422d4009837200b47828f391f0a4d947bd87f3112e40cc81785151b1236349668f7500121ddc81884e707c63f2c44e845b08a619a4343841d1f0e087c3238f1300a63c943af809b26861912004c02d259a3dd40dc8f0500623e149b28f7b0ffa231c3fc87db0fe640cc2b4851500be3c9411585db01fe39a404f80c308b6012433486871d0e181c7c383610ebe002403e80fc80bf3ce49b287f3205e06e428a845b0d0e3e1c10f8f1300a7036445d402f9f0a3c142b48e070a2a3dec9b2802f0fe61ff4327804d112e22647bf8fa91e4a014c1ce80e91f0e274473488a7044d014e7bd851508b6114c334868d083a187c7c3402f9eea0d4c7bd85691c0e00c428a81b10fe61fec3fe87bf1132014c22d839d2062017c0248e87005e3dfc0748f8713a208ec73480af1e4903a63358c64805f079c7898f6100b600ba02fcf751ef61454703856903621ff444c805308b60e740568fa900be3c92057c0590f4601fc07b88ca80bf40c47e588a90fa606c43f9903304ce017c789823f01fe39a202fc8a701c1014e334869f0d1a3dfc7c383a318c900b602f80af1eea0e7c7228e07188e02bc7ba805320763914703802d26de077c1c440539c8a381c0298c471e0a39140748e0680a702bc7ba805f00a60e7e1dd8f7a80a73e147228e0700a6311a1c4c11b073e3c4c7b082951d0e1f5429a8f5680a702bc7ba8e4500be0e242c180530f3e40ec0d18e0706b20e740dc85151ef60ee47bf855d0b5a39a44e88f870cd63e74789806d0236408a2d6c0d51c890e7e233811b1ec2233474343899c0e311c7828e07073a06e428a8f7b07723dfc06a8e6913a23e1c33592be815f017c057839d073e1c0c7228f3907123e147bd83bf1efe15840dc85150c5e3c9404a80d71cd20f9c7c3866f0b121d7c40786ad0b5918be2be85ed253a084c413862e87130e7458c8567122223a41b280d7118a3dec04a8e6907123c92381c39f03d602ba1dacf87134e3c921cfc0af1c8a017c1ce81b90a2a3c142b7839f1f0a0ed479c8f7b077e3dfc14c87fd1132035c2eecc691cd23e1c1f3c68124b90ed6722805f015e0e7c7c28b4b1e0a06e428a8f7b0d320ed422b83e71e4a10bc7c385e1258a06c2257cc851cd110be4e882411cd23c4c45387f303610f9e107823b1a3e436a1b2c03906c90e7e01c839d16322444474885d118a1f1c059809501263c947348f7b07130efc1298f7f06823e1a057ce45015e451c79c40af9c0e391401c81b90a2a362c6c780af071208742be86831ef61a647e2862b1772140c2f485eb10461d5422b815f052a3644743823f1ec23d5c78981370a6a1f5489643899c0e391401c805f073a3e141f5891110ba1f1c06a80b31cd202547d740af9c0e391402f839d1e0a02bc7c280e99ef62d2c0dc851501d23dfc4de87f32066035473489d104723e1c3af8f2481d31a640dc85150ae231ac79280d508ae39a42188a82815f3c141f5877680bf39141f38f39186e017c7ba91c9008e34cc06b92031cd1017e61b83e71e7239141c4870318da19a47bd86910d023dfc7c3856100be1f0c35690131efd017e02281b90a2a035c734920308a6078420e842f1e2604d401c85610372362c6c48d8d1b1e3b5c0a481471d0e129c3768c99015e230444e905500be31a445a8899205e225c40d8c8d1c5e191463985dd20a1017e0ce8353095e0e7c1b0888b00be03a46504c99816600148854c6d8e0619a41c48e451e0a15bc35487fd11323dec34886811efe404c7c346a99e0a15bc01c8fb88713391461b83e71ef61c0c1c48f39037214542298d3503de1aa21c4c7031c8a0f9c61b8075037208cc7c283eb1e722d5425786691ef6159c28a845301ae) (ReplayFast.packedGroup 6 0x2ba017c39d08a900b61ce837e801305cc0b084e2800b00bc004805300120f84002802d006607ac70381ed1efe090402f8f1280673c14017800500120f8401c8e0700b63c940198e45006e00f43e1901b1f72158c0f88f7e80733dec782802f00120f8420084091eea39142b7805b1e4a00f492692c2805f00140168f85005e00e47bf405f90aa3dd201cc2411e26162c11d8f250bb6412c5f3402f800a00b401780391e25016e002823b005900e67c281ed1e0a08ec79282471cd2229c3f99365007100be0168241000900b6002800907c200b401781eb1c0e017c7bf80911e26215402d4091800a077c017405f800a07b4017cf05005a00241f0805f1efe158c0178f250066391403cc03d249a4af202fcf05005a0014004802f1e4a3e1c0f881e71c0e3c4c3db821f1c8a200420687f503623dd2017c005005a3c1400483e1070639145a5803701661f0c017805b9eea014e2008f7a805f406c992402d9f0a00140178f7f005a014c0f58e0680a700b47c3800907c20d0445f902f00a60a14789405383be0012016cf8700120f841a088bf206640bc002802d1e4a2034734823f045900f601b901e805b00241f083411186406c78289bd1c0e1ab445f902f0cd6069c0168f1318fe4ddc9b182e103620e74722803b1cd23dd40518e8700c60d6480891f4805f00140f680051f0a00bc01cc1f11c0d00be78285691f0e001401c8f25005e00c42b4823f095d00e62b4802d005f103c789402d846a00167bd802f000a15f40168045034600242048e4508023dd401c83e1007a3e1c34081ef1efe15840298f25012a02cc1b287c30f820e744019033040214cc0f08f1325be40e473482ab0862480c0038459032e1d4412d818480a700f47c3802f0012102472280911e7100f601780050012102472284011eea00e479c83e1007a3c94109805f049e34d201ec095074202ca002c02f0012102472284011eea00143e1901b0d5100160028f87005e00242048e4508023dd401c8f3907c2035c0598e69012a00f2002c02f0012102472284011eea00e479c83e10d521fcc3fd902f0f8a035c0598e69000a0254792824b1a323c4a01ec2531e4900be7c2805b1efe157479c8671005e00b400483e1007a391403c8f8703c23c4c2c580531e4a02461298d3480f33e14004802d005e016c79c8f7f0ce20f842eb8589068222fc463902f2066225c40d81e11e264b7c7c98c8d0c8209ac7348f25063243ca01ecf851efe0f8401e855d1e7219c41f081e11e26162c0298f250422094402f403d9f0a3dfc79c8f870b121574338803d0681016e01681ef005d014e2ed9233102500f646186ad0b5d00be7bd8f851e0a00bc72280371e7215a400483e126c61fcc3fe9033118e3a6c06b86af076900be7c28f391e0a15a4016800907c2100c7ba803f005e3dfc33893630ffa231c44c8b52805f3c1401f8f851e7215a46c48d8d0b4e07a478993630eee01e43f987fd095640bc81988c70d5e3e1c0178f25106209dc00280531ec100be03a8d891b1a094c734805d100a09dc0e285910756218444582bb04a23dba016c02d1c0e3ce47bd8009081200ba016ce071e7200bc7bd8f85005a381c79c800907c2100c7ba8567007a3dfc33890d90a5e288a01ecf391f0a00f47c381a30aee1a1c2ca805a80bf3ce477f83490131016e1fc8403080e362c6c780d91dae39a42188007271a138c8318ff680a7176c2b387f30ff61ff4817903311d2231c0e2883106d2182415b82b5013602742768721098900f62018f750ace0f8435788bf118640bc42b821f14463c4c0f18f7e805b381c79c8009005a00bc019c4091ef500be06d8e44805b00241f08f391f0a3c142b48e0700624d8c3fe88c70d5e3e1c93b825903e500260dc802d001200bc01e803303d63c12019cf7b007a088c01780410186027c73480a51f523c9428a8d8b1b1e1a6401980531eaa115c7bf92971b223dd4120803f1e26162c5c3900a807b00bc01e822503de3dfc0f08f130afa010428a8d8b1b1e4bdc0618f25013e0284734866925be202444d8f7b03de3dfc2be92bb00b63dd47c385610c3e467c20e92e2807b00bc7bd8f051e7201042fc80ad0a2a03a476180c31e4a024401e8f870d02459422d862d252e0e7402f40e98a2a17e405682171e4a00f47c3868124ba116c734839d0776025c02fcf75247a40c43bb87f309ca3f2c819889f040221cc2f283f2807b00f47bf856300be0e741dd8c691eea22dc3fa923c80bf00f47bf866f08a60de420e8f750c3e4c1c91e403d8d223f62017cd8b1b1e00bc01e804b0afa3dec029c2230d320284061403d9ef63c1401782230a2a1a6422d84571eaa0e3c281805f007a1a0c94b83c4807b381c7aa850300be3dfc11180530af24a5c7c487551eea13746c8809f01860124743856d130600f2029cf550a06088c6c58d8f00a618aa02fc2231b16363c11080539046058476b402f80a600ba02dc68122c9014e025822510863ce2017cf7b1c0e3ce478280310a2a00bc7bf856300a60e747dc85630ffa226406c85dc80a73c142b18f3908b61a047c38b651eea43646349069116d00be7828f390c9e3dd42b785150d22116c1ce85f9015a4b0c81887770fe613947e5902f2066227c06c88731cd20fcc1f383d11f0e1d7c10f80531e49002601681b9001200bc0f58f051f0a)) (q (ReplayFast.packedGroup 6 0x4cfa2bbc14b0dfe1c5c38985a70d8220b2297c52f05fd15b66eb8dce8a7b38446e783eb1c3914be0758cdf05ea0c1c297853d01322e243b58adc8a7b0264223852316ee4b7456e452f8a5e026413580eb05ea14f422684ef0e3a15b480b8acb272a0a122b6c0eb05ea1bfc38b87130b4e1b04148864911fa23fc434884f22920c3c705932b090212348648b5c8a7b18b418a858d065a3e5c291871d202e4ca2297c09905ea111c53485230e3a405c56592dd16710c661f58f4285ff0c2c297826b01d60bd4116853d060e0c6417f453d84d603ac17a82f1060e337c2238a6d16da14f45798bdb179a35dc37685328a7b1c7480b8b5516c62b4429e8b368a5f09ac075852f1d3a15b417fc2f1151e0bfc555456d81d63a74183826b05ea0c6604c831916d114be13580eb05ea2f8c62084f721be2c5439d8c3c85370e1c5a38d6310fa124448491a884e712cc4bf426b81d60bc417e8d9904d60a6c13980eb19be10fc003826905ea0ce40ac83131d7a4c44540892b24b509ce0758cdf087e09a417a822d04e614bc39d8ab48a5f09a444780cd215e339a139c27314c90ce61838a50853709ac5109334830b0cac0c2426b9b3209ac297829b04d20bd414280eb19be10fc00382f5060e09a44a183390acf496c56545358df603ac38b429b861614d414d453d8dfe14ca29ac2f50ed50a6e0758cdf087e09a417a83070a6a0a6c56e453596620ac458d452f84d609a417a8285060e03ac7ed8ace84d703ac7ed826b144214bc5ea8afb0a6a2fac76d85a7231114d60758cf08a5f288413580eb19be10fc2974533a0f63b6a297c00705ea0c1c56c89930f52496c75a44c581ae39d2135c0eb19be10fc51083e105ea0c1c23b809904d611321c4cd070711130e07585a2897f0c54737433985aa048c1888338895f47d46ec406980d23f7a15ad0b50295095e276825681d703ac1d042838ed2402442d416d8c023582075c78901d5058e76e88f281d70a0c17a816d01d61e6c1858307045a058c27b852908ee0ad4257843f088618b48e484bf26663b8c1b08b6082c708b43cd847701d60bd40b184ed056b315c55e876b1649058e0b181710a4a08b43cd830b060e03ac27b82f5095e0ad425f8add26661c8439f88f3200e422453c44bf955e0c6461f44af85ea2b740ac831316ee4c445c440eb861603aa229c72305dd03ae14180ea885f080c6954283860e054a075c0eb0f360bd41838a510e7629d2075c75d0f3611dc183822d09ee05b403a82f5062a03ac141852915b20a6c995843f08a50a0e17a816d00ea1e6c116830708ee03ac27b852502e2058c21740eb862a1c7480b812102b235dc6c9881d1ba21cec6d084810dde1bcc0d087dd11e620dc4ca8b7b02764c5417780eb0d8a0a0c2f0853c885f0c543ae842f056a2b64995845392020c62217c29b15b1019603280691ff9103e28786b12202101e1d98ffa87cf056443c43d195362a641e88a5487c7056416643d1903a2a3c4798348876b42d453d43a185fa36621cfc0db1c8d0e2613d8c91173509ee190827a82db0bf40b68d9886770c8452a42b7884e47aa13dc31f15bd05b618384f7045a1cd43cd82f50f1205b413d833b0a4a064c0b88163056e0ad628783d50b8618a42f382b510450cee9869211060e0bd415bc2b714f209a4139c3150e3a2f2413942b7860e0bd4134829b050a2b7214dc2690e3a0c545e48e710c762b4a13dc16d0f120c1c116879b053614940c98a7505360c1c5c48477060e13dc56c8b7b08ba13b413d429b87c211dc18382f524224c3453a826b971226544c88ad916f62dcc6bb81591b422074276863d0c7e1bbc479826a82db1e24183822d0f360bd414d82b70a4a064c0b6833b04d229e45e48a5086771cd431683190c02385474581371a950c661348319050a2c5a18cc31926562114803922c86330c6c89742b78e6a0c1c316847709ee0bd49088529056e0bfc134833b1a1e0c641bfcab525ba299218cc2bb06310cee17f860106763b8c1bf8cb32436211c20d8d0706790cee26182bb0bed0bfe55782bb14b10ade17f8601060e0b2c39a862d056d0bfe183826915a22f245b6429b8f120c1c116832f0f360bd414d852503260e2488a833d067629d413382d5029643343f18b5c85370c1c9088a75060e11dc19782f5222a0e2419e833b04ce0b540a582ff0ba6409c14d92ec85ff1cd431691c716d20b2c15b873516920bfa1c4c8451712207456c437f90e63fac25f4379a15e35c21b4c601056d0d26300914c868315242a587328633296c3448a5884e709cc52d42bb84d22f2215bc07d1bd10ad624a919481930c1c291400d81920032142c12122a909ee0ac83210a161c7417a8171228620743f488f310de456c9df42778a161bd48fe8cf284d737cc324425b903a23ca12bc4ef0b3908b6183844c81e702d47f7816b01e5089e9048ef08187199400381a7018508866c09074842f140493a41e386b60d7480a41df834e093c38241d7833205ea0dcc0b720222d320cfc4a52711065e03e8de0831f0e7422d414780ca23c207ec6fb031e3f1a074c4592776116a061c251030902ce0a384a6815f16543ab40a582e64c8400440a18d7a0a2a04dc70903f9024609593a3029d014e06980532089017e24b84d90ee9016e06c80db1c45014e03580d2807340cc7c9403383ae) (q (ReplayFast.packedGroup 6 0x6dc44f88a10b6e3fac3f086c3162e18042dc8739161a1b042c886f920491b0e0db897312de030411985f90c46184c39c90ab0d820aa481280f5216e2c321d2c7a9074a1b0c23b91d1068a3162361cc9d07490a5e14b81f5049218b21d2c7a9074a11dc38191db0d86030435743a588ee13a43d486c327a20e92361c47703221b0c8ed90c3020a2eac05a812b061e4f445d98a328b731b342dc91188f530c0432c456da5f215b406c80db1c511e8e3008b5f25091dae180810f245e030495b47038e062a223abc4a924d51d46286910723d11cfe2df93c48e7703b4253471386b60d641e04709965647c45e240ef855203bc15147059bfa42da381cac91666298a357c4e709ca16721d2c159157a0e9435746c3860202ec08592b68d7f2b045318c3515911abe5428a53186a2a2a356c11b02f51aa67958f5a8d1b3d048238e808d133cfc70680db1c910c8e20087d8857b049c19182bd217d1a0e25881211f751a06258812127863ef2324d17f25322892323c1d9188919162f38666836708cc11781c10365190689986df22621be42c8910903de053a31fd3550a3518f6360873726d61c52317c1b70c5b032415488ef045518ae37c81b70b2118a602280430551187e0d481a305f918260f7814c8c0f1b148db45f78dc60aa22f2c0c9185d178e7ca82dd1e5917760d481a30545176e3358f488b9301d469b44f988be13e2167c287059d170e0e8824d17b916e636085b581ea0aa22d8c04720f916b6255911a8b47125c38b45918192449a2c6c0c91a4116268788cae8b0701ec6a6457d80f6351a2bbc0c90bc515960648ba68a2f032493c450580f6419a153c0c9054d0a9606482a48553032415442a381920a8a150c0c9054112760648d808843194c46d427584ea12720a6cdd502990c1e1838dba8743172c4af430b8192216217ec0c916ad0bd603d8d6c85d701ec6a8429180f6353a146c1b70cf219dc2d385f903fa0bac11940c986160322135c14b02c746bc85a40c9819209ac0b1807b052215da135c28d05220c1c03d826b02b2429c59e428d87420a4423b830700f62b5c5bc881d11e626bc146429185ea0a4207fc31302b21c8427484a91f9645c418c889d113e1b0c80388351fd63f0c2ec82ef05da1cfc0928c6701fd0bd627483a11e7a0c5417a830708ee2b549638aca85eb0bf42748f3d0a2e0bd437f92a1060e2b5425485cf0841130e5a0881285fb0c1c17e851702c60bd404c84c314f2141456e44c38e4213a433483151e7a29444a089450962130c93d90d105a21594360889d11421bb424686ef0de64efc362905510ca45ac3b28acf0bae34048e7911a851b145c13a86ff051914d63ce865e85a323cc5ba88fc851b07342e78979140a0a34168451782c601ec28b85350aef0c1c5c245358a2e01ec29a851705fa09ac17a873b1b3114d61838b808a2f032428b8291060e13a479e8ad88a5f01f449e451785220bf418384e905ea026418a8c048523058c17a830705fa026423b8517026a0a4228bca7916fe3f2c44e900721122b72148c51715b9058e0648163052201ec1838387931a263c467429182c60e841c3807b060e2e0418382690a5e01ec691893312620a42297c07b167a0bd4188833d108a401c8f8826a870f058c1d083070a5e0e1c03d898d052114be03d898e870f01ec56b873d167905c637190ea82c70e8418381710a4613a43c386fb05ea0e1c38986c120de058c18c4387860e250c4a388ce82e30c1c29183a10a5e05c21bfc4a9164105c63de830706fe1c8427484770df601ec17a8a5115b2251c56a810d19c612a47e58ad10842213444f850106223fac565873f218e4bc41c385f902e24ac49d0452f860e0dfc17a8517197d0dfe27484b122f6146c44e90072112250c4a38acb05230a442df85c920c60dfa28bc4e9114a056418987212132401c41a8fc32136120e1768483024a145c18c44c38632148a210c7150d820c621e8c31d1ad10c66274831887171e1c38385b9221234a21c3c32b2792171c5a8837e85231c1c195914905221c520c2c18501d6001a1bfd08306af1b4c35f4319a61231ea135c07b060e2b5a116c45d09da21ba075c665251501ee03d826b01d608b418382fd0132113417883190a6a130c2d3835704d225ea1abcb7b15b229d45ae8d7505aa01f42bb4319845a174c29a429b9c7a0c647a8426b845a1e3400380eb0a6a337c14d88ce80f70bf41c380eb06fe0bc41858307013209ac2918a6d045a130c13582570b3a12ac22e85350b4e1bec28680eb05ea048403e853302b21c8418990890fd21fac41b886f10ca1f8417791a306ae0eac49e90b700f6108404e838b01ee2d3a1c3c26b045a14d418385d316a90dfe135830715a10de68f8814a845b38641164339a43641c438c422d861608b217fcda51b820fac658429b8d3e1a1c9ee422d8a5e0bfc14d80eb05e20bd41bf822d15922b1c1348378845b0a6c1bf833904590dfe07582f104d60bd41e88a96867303ac17882f506720c1c15d8a748673298413483490c02269447d8a5311b21bfc83d867a853703ac66f844705e20a6c54d837f15910a6e0758cdf088e13dc86f82f1070e0ce45468a5515220cec14d433981d6337c22384f721be0bc419c831b060e29ac14d8a6e867303ac1788338870f298c54c8aa315660c6c1c38d6314d2) (ReplayFast.packedGroup 6 0x1bfc169831f02a2080c2bb4151a792061a0a0c151018214040508301064a09bc09a86ff02820d7400b8359000e104c21e83f0828303040a041518196028418081510612297a0a8c0a10dfe032c18084e90f5205441378325279220645308a65122a2964512871d0852180444f8a5b1fd61ce4360812f20020e820a8c0a1060203040a8891504de0c940a0cb0f02b9032e05083010196050413783250cb2206462f8ac1074e307c03e84b3103a35dc430848d04f20eaa0a0c0a10602050409a86ff064a328c1d392950f320fc4387862887e346b494a43a7868e02821d0cdc70316061a1a3c5d30f310c7e0df9001045208cc37182050c4d0b4e9e480bb016a0bec01982d285f702ec965418b816a10ba0aed3c9039a452414392c08283032c05083010dfe050438e826f064a20649e4852d12662afc0ac8321103a439c43888d311e62ac40ae8477025e2adc276818b1552180439c86c12002371c1d083f10c660f2c21691a707e6035c735418b825e056449993c9063e03146e3818b022e06fc2b287e9054207fc41b82fa863f030423b8ab709da04bc49993c90dfe0d1c2fc87390d8240041d383a082bb0c9441c82812291054637f8301032237540a8815d2615050606580a1060209bc192865910322b0a065cc35063e032c0508301065e1ea46d7814118823f0444f85b708ee31640db87990b72174c613431f8196028418f875d08563cf427386af1afe2ab2215c0a106020cbc21586be863f032c05083010cb20c041848ac8819713a479e80ca830f00cc9c140cb81420c949e4826f0a2e13a42498fbd113a401c44f87a9063e048423b850d065e1c840ac8769030e03140658a4918ae313411683cb1b22197433190750a1203d485e86808a130aa415281c122bd032e2748fbd113a401c0908187018a227c7f5812f08ee1bfc15580cb0c021ce43609001074218cc32482798b4e1e62065c4e91f7a22748038121030e031c06288a311b2227c7f5850d142a284c2ce8c2d08ba08b41e580cb10be1c7c2fd85088197031c065882f04f20b5c6bc450987e21ce2249c7a9014204bc37f84e906020cbc13783251b5e145c40c93c90282289444e889f1146236479e8feb08ee24fc5578ac7157a180422e872102b2341439c8d250a121b041e58ab52002371c1f8431f86020cbc29a8493063d14d60a0930a88571bfc0608141261605ec0ae815087e336441d3c6330c790d1e2f2822f0742080c1269382863f0c043bc8f1c861306446d742759fae42da12bc3f127ae25d2050ce1904ae02843d48bc315da30d45e540a1860209d412b80a106122a143d48bc50e3a26dc57489b302960c7c5d484ef1fd22b342158d7723d220745d884870fe223cc3a8890d0e720f2c5e386c10c6640046c88dc7036e03ba18fcae9024226c44da8bc5065e2b342158d7723d220745d88481091a1bcc37787f110c21f744868bc70c6618d49be8b9f00fa0eac86a85ab19790c2612b80a1136e26cc82e40a184ae0c0427483090e3a0c7c258927b113a227c45090550b6e21943f080a10f3a14b418790d10eca1bb4248848d0c66417c79e8ae100fa0eac85b83a70b4e03d41af8719154e16843608ae30d9a2b9a050c31f029630d423b80a1096249ec44f8feb09d21c740a58ae30c021ce43608ae70c564a6c07a9119204a2b82050c4b124f6227c7f5871d09d211dc57386071292253444e9055065e0284187931d0a421d9424886f30dde2b9431a88951a7e20ac57082d7137d028613783010a0212c493d889f1fd61c74274847715ce00ac2db83470a6a17e439c86c1036e0bf415480ef272e02840af90fd09c630cc572453581823882249c30f09250c7e61a8a531296253c82e430984ae1ea4180832f15de0c24545831f0a5a331418781411afa2eba18fc12104de13a42838301065e052c7e0889d113e228c8038feb11b21c840ac91e90ed2061c1878bb7018a0d1c0a08baf0c021ce43608477177e21ec1e58d910c66469c06c81b70b6a1a02184c9c1138a417214bca27075509e607c80f70f55095e13c87a904ae317c37a8a3d14762ca482e8d77158109f62e981f484af0c0412b82758a5a1e7413e85350b9e06dc369827527be07d4351825503a218342e5907884af11dc14b82790f520c7c38e862d04ae44445938b1f162218045668fc9120a16dc7f587390d8206dc154859101ea1be4184462d863e1c741378477052e048c13c830101822c3c1fa911112ca2c7c27690b5120a241c7f587e1036e38842fc86230e7242ac36082a9204a03d485b8b06874b056c2c6431f84de11dc14b82790f520c045958c5309da12b418f8acd0e421c243f488370b6e3fac0db82fd0502422c0ff822b1e524a4c316431f895a13b459580c1159a1c243f488370b6e06dc2bb82fd03fe0bee140908a852f09e414b896312ca417452f42978f5209e45998ac3148228fc82e4279852e12c413c83a50f522cc423b8b2309ca058a14bc279074a1ea45988a63192a242c8488fcb0ed62c8a13cc3a504f21bd414b831f26390a5e37a847709d20a5c0c893bd17564174187875712c10a5e37a8a5d09520d0a13cc477074a1ea44b78973164a417453281230e4209e417d827d095213a493d889f0b6e3fac0db85350b9e0a5c17e42798f521c844b7897320ba299423b8b2509d20c045978fc104f2)))) (q (q (ReplayFast.packedGroup 6 0x324688409d813a03e209cc0c90d59027604e81530132004c25484e50a36227444f90551fd642d409c80b715950abe39a82f70f423b5a09cc15301320c5400984a909ca146c44e90550e461d8c376848b11521f4c45087e1013a04e452882b115b203240098269180a0bdc29186df204a2b3c15790b685630324334815301320c5400984a909ca146c44e90550e461d8c37986ed0eca42d444f8feb013a04e423388270b9e148c17b931508423b4436285af116a22dc81787f5191a06bc74b8e8f03c220fc6f08ecd07462b3a116c0c9198504e609c822d002612a4272851b113e3fac0a980b7013106f60de85f6845b004c867815388ce0cbc2e08152832312a427287a282a70c9409cc01302721bd400984a909ca0d0a09ccc3515950276890801380262b6c04e801303220ac4165801303220ac409c826902a629d204ec2b10026064409c831b089a1c742858329132a264417b81591aee37446d086f30dde20dc7f5847705de06142f084ed045a4c549df809d0d8a31e2194c2b10026064415d844c85972f24226413989ee11e43cd8ff9144246d422390df0fee0c6c09c92d514da29bc97e8a6a827304e459b8b3927ca2cd209cc121089a1c7428584f700f60b5482882bd21d2466437a874f19f2242c0d08155097a1f7413380c502720b2c0c184f1030a12b4435835500c10b2e0b5856c827313dc03d807523c63f8409c42b180260644165832900ea251c5be8193089a1c7403d850f05ee0c5480b8acb14d22b64134932b097e0ac44228847109218cc56990551fd61f848d487a709221204568813b1fea20cc9be843f01ea12541ca91f5061622e4110432996fa113438e82f7062a405c5658a6915b209a499584bf0562211c3198ad31fd61e9c568937d087e433456742cb8026113417b832900260b2c1ce844d03221c7427b807b0a1e0f5c0bf817b09b6294480b8197159601041c3808e87af0ca400982cb073a11340c8871d00f6143c528901719ea065c5658e4b070f1bfc47b432982a6004a0c8c19100260ca40a98a788653004c2268191065235d414282d504d22d0c5348b8886532b740c8c0130f12064210cc2690509064619489471286004c2b380130432064404c82d5089a01ec17b8f60865308640c88099002611341948d75050a0b5436793948653064404c8013089a01ec1944219832202640099227089a01ec528821906530bdc189883a8433004c91381910132294448b891b089a4b5417b915504d2233c53a41919c32004a0abc0c902f5004e0098ad6820b0bdc160401383222cf4009809902ae348c082419182b2004c04c8fcd200e211418981050322148c17b833d04d20e1c5c0419198c604165c28105167a2ccc56b410595ae2e1400980991ba23fac0ab80b7825a043423b814f030a02dc36086df262a148a05bc2a903de106a009c01303220cbc36e4013816e2cf40098a7306522e1437a8d7715ad02de1eb8013802607ac5c240139b2e476c00993ab1679004e85a89051fd616dc009810d237e0324082814d185207bc05b871482af055c10c82c198c6148a10cca73043242243f4883701920c4c0ac8157065e1c8417b82ed05de07fc0cc832b1d3d08665398b3d05aa08646ba85228433055c59e831714e60b544c6898f0c162e0498f8845200e4dca0abcb85065e066410c40f988ee0612030c71d095a117416a82c104ee357c8538cf900c2164c07b80f902ae49bc402428585ee0a12194c1eb065229ca0f5c78b019204340c88d97069e07ac0a64329865e04d4194804a86730ce47b2421982b21c8c8748b3d07ae0264539881d0fba1f2409080c9131a263c10c85230dbe18548138b8116b642dc13482af80fa03d466080e48097026406484770f163222009c0130096010408692f10b1902de360898d131e11dc36f91d3030a148c014871d09da02dc39c8b67208643b436685d0843329cc23b818507ae0264276845d05ee032439a80990eba3b5c76087a10b9e3b4418d871d039a3a5c0ac8dd110721d442c582af1b4220dc4008453043202743af43d788ee0cbc15f832581920c9481a43ab8d5e3cf21d3c4e905ee229218fc6c10e6e3fb2184c1d30a4506161848b7909ee06145bd83a7236a111c5b7418586122de456a831f089a061415d8b7e874f2b541848b79063e06145bf83a716b211e45108a7127ca16721d3c3090ca62de21d0d0b7103a1f7218fc30915b62de20c2c30916f22b6c56a830916f211349138a71131635d416a88290f12061459d430995aa0c2461a8b7e86130c2404c878b063e2cec9ba8633091e0f4c5b7431f861202640648c630a4632745388cb5032204343048d9686130c2459d8c63248a148a184c3132476148c4dd8d2314e10b4e13382d319510c1606093a8860740647d843019e8a176c7a342d38cde3eb2168c549212e0f7a13cc3d7082d044e08992f484df13a438e82d10e71065626590408283261431d88d30ce500ae01583030f2a0c1436f8503036e05020c3c4d909a6491c89e415d817640040df924e809f013c2678232828343142c840cb896e43a2050d339276500ae01580a1060206546d7402b8142032c015896d0dfe09bc19282d302ba08142bb402b8056028418083250a5900ae05083010f5209bc1928daf028200ac0c3854508c215542a8835d0c4e1ccc0048e20830f) (ReplayFast.packedGroup 6 0x14a40e98733001100961348359000e4b6c03d85510a8a10fc14687930a4a189c012816d1bd2028418d8a170c02293a0b6c07d090a27ac136816c8143001c1ae835b1bbe02846f180c518dd009600b8027004a007c4ab895b06d2346a146c269051a255c03e826d1bf50a361348121051a172c06282b90f9a280c18d8d6a85730b5415f831b014201f494a89aa851b09a431982b914061d9c3e488d304da0a3215cc26900fa0ae416a82bf063637ec1228e0c857f4a544e242b982424354158c7dd200e4222075c6fb0f122624075813284ff075c0f1802b13c200341ac800725b627e403e81ad04da28b4003843f141a0d6496d89f900fa01ec2338361217238046fb8525066e0ce20f1c0b7000e005c00f808f0886174c38941d783ae28b40eb8a39005627847e5889d200e42244b441d7801a02dc00b82b1095a0afc28f88a311b20b042fc81e303ae19ec15c85a704fd078e16082bf0aaa15142a882b1095a147c44f85b709ca119c00680b7002e009c00f826903c6189c505808f252a06dc14582fc85830afc2aa82b1095a147c44f85b709ca003401580270462075c13489cd036e16e417e89c9068e0a2a0f1c02b000e19d434241d7857e0ac4256851f11521f4c44f85b709ca003416082cb0c6618fc2ae81d701ca038c062809303c6116c1ce830906ca0bba184c3eb05df25f467586c101ea4a6a0ebc2bf056212b427282cb0c6618fc2d382c10a3e22a43e9800d005602dc1ac807500fa368c87a89eb03c6180406289ff01c20c3405683eb270e075a165c2bf06b236ac2e5845b018a34dc03a85d31b450b0615f82b1095a147c45188d906b219ec33b85a70c6636ac2e590f5018a172215fc02b13b209a415f89b702460b546ae8964857f00ac4ec8269001a02dc0038511002e11841ad86ff094e25941428a3d0dbe222481382c507e108c6060823085631ffc006802b057e0ae423b89d504d20ac215fc02b0962147c44e82c1057e11dc2ce42c1a00e0d6495989d52112258215fc2bf08ee28c215fc4b10a3e228c46c88a90fa600ac1ac860108ee2754134867b0cee169c31985cb018a038c5b582b08573001c1ac835d0a02030491f42b1800e0d741ad89ef145201f47e08d371152228c06287d311b210ec0f18b3f0c66116c05686770bf208c213fc1b704da0ae2118c501278108be0648184805700ac00641ed819232b20f5c07b11a1079e186800c816f02dc00641d382ce01ec00385510a8a078c6d591170cae094c1238627030b08bc0064167800e0d641ae8ba0827b0cb43d083891dbd0416060800c816f001c2888c77004e04340db858c813b0cb41c48eac80ef001c22086571b55012e2048ef6802708c4006c0c900ee0034009809d009611dc0c28fcb113a401c05b937314a102de0098477030a3f2c44e900718c6148c05b81050d9e0de2082c01301f309a43de40b7821a12740098c630a4613a45658947119e0c4417b8c0515b102663718c290551012e0068077013a0264009847703d60614528804b14ce0c3c5d9409d80ee027404c81eb064e012a04ec00d00ee004c23b81851f96227c7f58c630a46145419780b705ee29440cc930080ef003404e8a7900ee02740098fcb11824aa40c28b6d26322d8203bc09d15ba003453c889d113e401c7f591f1168604b486180b722ed00360068077013203e409a8105057e1e2c1a54105801a01dc04c80f909fa1e3c38383270f1611d41e98711015e4f2432d8cca81f3027403b809915ba004c09a80f90a4626ec1878477057e40d207cd0ff001901de04e807701f204142918add02423f0c803889d00263f2c3ad8184820b004c04e89bb15b903e603b801301f226ec16040f980ee003408288a9109e03e4134816715b1041600984b11f9649ec0c2875b0a4503e6082833c80ef0c4c187800d002612c404e8add1286251c38391050a460bdc18c86c122924a8c14387150b7e3112006c077013203e41888077001a03e404c82d5002612c409e8943128e45ec29185030f0230c456c413d85aa048c00984b1277222f409f833f01b2194207cc0770132004c25880f90a4649ec44e900721122b2a07ccc63001b01dc04e8b43013a026416a8123002626fc5b080f916da139c4969159027a004c04e8b6d0ba63efc44f85b7113a21dc03a80f509ce048c4d0899d134612c42838477030a117407b81d3078a41fc8b98385071e0884360888b16ee175423586f10dee46341b1800c83a740ec7b582a8827b027404c82d50026048c07c8b6d125a03d409a851503ad03e604e809905aa004c09189bf16c212c409a851501f2075c07a813d0fc222847e5927b0612061207cc09905aa004c07c917b0a4503e604e8013024626fc5b081d3030a1f9403a85d30dbe1c548b984a1080647ca03bc0f915960b2c1c68013030a3f2c45487d305960ac403b80f502f602b43c58ec9069e04dc13380e480ef004c7e588a311b222843f082cb024603e415884b1115e04ec36085fd0a4601d43c5827f1dae0d3c38c8ad90e6e07b40f38076859703e404e8adc81f30b2c07c834500250b2e158809d00262d0c3c58ed7059606147e5889d200e47a418782dd06a20d3411d8ea6859702741c68b428563004c258809d05620b2c5a181590ef22cdc9bc83d316710b2e8f78012856304d419782bf013a0e3456e415389fa)) (q (ReplayFast.packedGroup 6 0x894006421d843a00320dfc1bf00190846108800c8437086c00642238446003205fc0bf001902ee05d800c8427084c006420b84160032107c20f00190836106800c840b081400642038406003205ac0b5001906de0db800c88e31834006427184e20032235c61d001908ce119800c88d3188c00644618c420032226c617001907060e0800c845308a400644478c4a00321f9cdef00190f4e391875087a306a40d1810d054106ce0d9800c859f2b1403e8c22856b032476542af80560abc62e8c63001a0ad455f810d18b60abc62e8bf9146e11dc37d8c51164e026427683d1029604b419582cf07a50f460ac82f70e4247c41e88ebd0fd207fc1338feb0c5d0ad662d82b517f235d459342b5856a2fe41898b26856b03245fc82d502960bdc09a82af18ba066497f42af97f21d7406483f3056a316c0cc82ae856b0fcc55f8bf9164e42243f8890d056a2fe459383f3157e422436f87eb0fc204840069027230e23d460e43f3964e003408683f317f2003462d82f710720a041ef4305860a0032220c12d029e375437d851308be13f4689811302da4e8c37083770462425c13684f8837303240bf40bd817a06e2135c26b06ff00ac57d426b84d61dfc135837f165910be0868099059e0e321bfd227164e043423b837f05ee0c64208c6c1065f4a6c006426b965e0cbc3ae8411085e1e84593810d04d510f6281934884d7423459084e509523754135442f88221d7419789670f2607b408687a109ee1414861842ba4221384020834c88430d6c38a441183261d7419784078f420fd600683f3821a3aca1f8c5030eb100e6817803887bf06dc150429d88d23e0a09bc17721dd01fe09b829d00fd0bee2f981e2800f001c17d4187800e061a1b6c00706d9054600381508367001c0d943d7800e371a05cc00701710f4e0038646871b001c622438b800e0e2a1c3c0070b8503ce00380f2844f001c11341df800e077a110c007044106e600381b88067001c0194379800e3bc21b4c0070f5d0d960038f5c86bb001c92d435b800e42aa1acc0071b6d0d4600393cc869f001c2cb434d800e3b521a5c00725810d1e0038ccc8687001c3304339800e182a19ac00722250ca600385ba836b001c0da4327800e23b2192c0070d410c36003869c8617001c1854309800e26e2177c0070b510b2e00388ce8583001c89e42bf800e185215cc00720e90a360039010823b001c08e427f800e1c02136c00720c5095e00390228463001c7f7422b800e3f420f1c0070ab100a6003802883af21cc2db825683a7052c5cc8601171d065e00393db1b6d05b62d084072139059e68a8d1709c503ae1878321220a279a06fc699002503061fa800c816f08ac00640779a7a0032012c007034e481200fc0070ea6482427a921c802f09b40064007818201dc015800713b200940b689f3016e005c00f808f01be066417b80c9032d037e0128077000e209c51e4007804a009c0034077804a05b401580771392030403e816709d2145405b8017003e023c00383590332254c6f28de70d02110407a85a1163901de0eb802b0a2a02dc00b801f004a05b404780c101d601dc0cc81d280ef0304258816703ae49ec07588a90fa600940b6802b016e001c1ae835b2496031428a8017003e023c1ac819912ae01f403b90cd01be37944ad869507d637a20ebc1670056078c274802502da0304003835d06b6280c4f4807d2556227445490070fa6075c92580c526f625cc34183352765075e01581e3004a05b450180c10a2a02dc00b801f011e075a0f1c16709d2145405b8017003e00940b6808f018200ac2aa85570a8a1e1c32585cb23ee031418781991f7a227480393b303a746e44ab416782ce145401281d3016e005c00f816d011e0304003835903c64acc69d879112e2286450141e3816e005c00f802502da023c060802b149e27fc3c381d7833246e20e9c00706b20d6c27f9201149d059e05b8017003e00940b6808f000e0d640b384ff088212146d58c7d0821059e23b802502ce209c508416782ce25840608515016e005c00f802502da023c015835903a601f41b081991bc9074e012816d104e27fa0b6c00706b217320b3c0c10962009401580eb13ca265c46489cc81d712c418d880b0c9a242c3b286330b960314526851e8183009405b800706b2009c4998915018224ec9598d3b132e1abc79e893e818302dc48a802b1242001c01280271266030449f800d1fce24a4460889d08e2195c06285ca818302dc00380250056009c49984e9122a06641ae85550aae0d6c2a287871156192c681892525164aa448e8d9d1139009e27b92e0804b009405b802b124224dc134800d0aa2151448a80271276030449486270c0203ac17b858281d724ec49b892104d203ac48a40c18182059c075c7bd1265009e01280b7001a009c49486250461009e05b802506b24acc4978503122a001c27580eb0f264b9c01340eb92663cf4631893e804f02dc0128359256624bc006802b124224dc134892506c209b47a14025816e001c013801f03ae03ac13f8359000e075c0f192db005615442a28025139201f40d6843f139a05b431389e50c0237a42928e1c82db254c1ac800725b627244f492b3163a0c8470492210659009613f81d703c6003405b802481431c7431c4025800e13dc288835d0aa215542308025222e) (q (ReplayFast.packedGroup 6 0x17cc0f480671efa158c08285b11ee606c43fe889918d20e742f845f3819217547338f031e22017468c88010fea03240d88f7308060eec2f8c58308b517961ce83bb0ac631a47b988b7007e4d5a0f2c0c90baa399c2f28e05041a3c8c406880f10060b840f28f108bcb01d40648e670baa3c0c7028f79041a3c8c406880f2036176e4de8f7d0c9e06c47b945d58192399c72185d501aa38122eac0c9046607c40648013046608d40648f031efa158c721803719023c422dfc0c91ef1125e064869b1f0910ae24b842a87e303241f8401981920062267c4cf0699166613881fc8b2f010404f85d4818709fc061442d8b2e3ed47d9866d1e9d0fe61fc842c8b2f3edc7a8866b0ce23d4a2c0c2b9050e0a8a2b5c5470aa6189c0c945339e1a3c3c2928e9482ff01dc08e817e8a5b2a6457e8b9917f6474460144b98daa1b9c0f141fb839e32940fd449d8da240a2215c49508c614b2065d3d10972032a1fec27f0ef90de6015911482831c7430081408187030c3ba435588ae3bba0c9c1a3034e02da03dc19309ee01ec086903703da430c24e842a810f021c118435180360e5c41e8454823313f4007811902fd06061eb8ea9005102f605e8181021605ea1a3c075096d0c3636b822a82ff05ec0bf84cf04610c261eb8ce0853f05cc41183fd0149062e3a2873281fb2f6c0668af280bf03943e788a31181012e11d801280471e24025920f0046017c15c87890e7d017e39880fc809713dc907802300961b4c3718ef28097012c03d805f016e08cc3c485270df61dec1278105068e1374011856b0f121bec414871706a20de42cc91b280bf1e2437d8717241e16043c4802300be1d34025807b0da6062c192422784d20d720c5c5130a921cc41aa837909be062c004818480bf483c011878900f6017c11387b9036e0bc2113c7892311012e90780230ad61e24113804b06121d0a113c07b053e08a43c486fb00461c5c18682510b7e089a14fd20f00f614cc14f92568a67008c37d87890e2e483c1a38df10bce0ae213ac12104ea4eca178c5f30bce02da0cbc2e31e5d008e0d3807b034615ac3c480231fb63a843a18013032e4032011c1a7034615ac3c4807b1d42008c06080b700961d0a011c2671d42069c0d1856b0f1201ec27b874d004633c43a18013032f05ac24e40238f12005400e82f1011e01ec70c8ea100461bec06985db0a66165c0cb8955050a248a2cbc95d050a24aa0cbc1970b2e244a0cbc07d032d14ce50f896b127214cc4fd45db939e254448f8533138d170e0db85c28843032421045d580c600a22e8c4db028e08c21a7c6df0bba0d3a2e6c4db09920c022e5c0b5005117260648b828b8705ac15445938932125423285928b8305ec72e80430461060628080bd0462060206fc0df045116ee34f8691046516d61988f3a8b5f12c485693b08b531b846894559815249cc05b44bd85aa438a25dc6010bae180c44886428883043c22044218a061ca43bf83090ea90d1e3c48fc6824f049c1a343558e621562182c3131d8d0bee2ee842081d70c4c075401f8f26007a168c4d705a10af62df899a83cf079c182406d834a01b20c5c1a705f5033e067818a844306a435b81e2831b0c840c640f3817603ca0a6c0c9029906860648220806706940194061895a16a416a82bd06aa06840304347868e12f425d90e8868f142c37a886d0f09065e17b8e0682e31e6c17884f721be173c0b8865f0da621fc0cb83468b53429c25e82768b2f033417b8e688b2b16541144567910e23e498a40bf817e159a2cac697002501a61ea84f300d1164e03980288aef3ac472d80d91bcd159e0df82328acb14d40d64117822e041c0144025820e045c012455d888e1052036c09f00da00a217dc59505f512be36f82a8885b10b42f8406980d212bc047406980c601a22acc5130bde3f1a2abc6bd0e6509b6136877c880b101485145559d6238cc06b8e5a8aa31dfc6aa45458962267a156c031055914d66a18e2701aa38ea180c0c903010b4e18082d30ce232a2296c5a503c502ae10180aa86bb0d7453041838192060a28dc0c91dad0d760158a970a6a0abc28d8ac7126a14b41ae814a8a5b14b4562851b158e47c43f4920f08ee3fac3609315157114d6015852d158a2a5c23b8ab91f96227c7f5889d106a401c0ac831305ee2ecc7e18721074e2bac98a452d8a36318c563451b8a5a2984599881d0296227428d8fcb24420aba296ca6100562a5c5628159166622140a582af0a3601ec2768a6100562a5c18d81591ba20bdc5e488371fd6114c9df826703fe17e40db80b689ff032427f4523820a111c458451b8a460abc8b7851a8a47148c23b8b2120d63152291c3f50a3711dc55c45178df21bf4160822b0eb100160648004887b04343209128801b10f400643df87be00320cbc1970019062e0c5800c82bb05740064007800e0032027c04f00190db61b6800c817302e4006432386460032079c0f3001914262bb800c86d30da4006436586ca0032088c1110019141e6e6800c8a0b2c3c00644ffa616003227cccd500190d661ac800c89eb43840064307860e00321a5c34b00190d1e1a3800c86870d0c00644f1921e003225fd381001912de94a800c89271e640064335866a0032248cd410019122e953800c890b4004006422b8456003223cc613001911d6308800c844b) (ReplayFast.packedGroup 6 0xad41a88bd709d22bc40ac8a25113a401c43b91f1171a1c1c291860b242a484c2708bcd06ee13fa291d3050cca1374243c9ad26350d4601589c708410636015802317b2148c5e683510c1601ec5468af1138e063423b82bf17a22f5c275871d07c5063601583510c162bc40668023031a2f621a8c02b0a462f342cc8bd7004e2f54300802317b21c742778af10a1a01ec54689c702b247ac050881d1aee2ccc3f4863311e6121c5c6886f0e720f2c06786c1025e12141eb830900520d4421d45998056008c5ec85990dea48845c6459980562bc403d8a8d004635dc5ec4523804600ac5ec8af100f62a3440e8d771106120423b802b0a462f5c2cc83d5087e13dc5e884ed020a423c29b86c1090902868f583210141148e2918599805616640118bd88b3300ac578860b019a28840c6c07b151a2f54090818c895f1b7c00f42df8cd20b7a183c5cf036e166215ac9f1060e308415a8421183d0d1e00b8232856b00ac5e982f70e422c1c0ac8313060e30844f882b505960abc134833d1d7a21145cf82ed906a0cac176828120590ad60158b0717a60bdc189830718422a840cc8d75056a0b541958b9e8687140c1a14307868e0c1c583434795421d74583802b068e2f4a183c02b17a60c1c140883905ee0fd460f4347984204d41a381b707be12bc1408c97183d0d1e6108aa121122ccc5cf8121214a12043f587e101ea0d1c09d45cb8176172a0a8c60b02a22c1c0118b0d02e218dc58441518c222c2427485150c1a2b8437f8477160a12a47e582f7113e28747f58b0120de140408286c1090a116460290bb061e0542308c4e90c1a2b84512889f1fd641bc36085cf0835183630586110c1a2c1a308c07b0046295c586853b02e22c22306c95509d2289444e905519e62c341658b0905ee3e32305cb0300562f3c3058c0f00f62a740118c1506361832305cb030c161844609460b98c63054890860a8c2300ac27489ed179e3cf43de8c15059609a4608460d80562f3c84487e90fe23fac486860d181e008c60a817118222ccc5e38b9d08ee48846068c1309da0bdc5c582848c1b00ac5e79089200e22747e5860b88ee3032304c12124c620922afc7830abd181e02080450465180e35e86b5054d17f605a85fa8007158c82c88b5116e40cc3fa875f00060a222fdc203045117de12680b68be707d412682288be320cc08b45e5820a1a4a2edc2f7180917560a18182899b137c0c1425d899a138418041038216040c06783d71d520a3210bc25d04be034433340c98192085a0e5c0c90395037e06480de8ad703242b5417f819205fa08cc0c902311716064935a832703240c945c181924d2a178c0c905e116fe06485c08b7703242dd40bf819202fa2acc0c90ab1165606485948917032424545178192145a03bc0c900ed13d606484f4803f032400f41d78192075a060c0c901810576064815c832b03240ca404f8192013a0d9c0c903650c8e064832280b7032402d45b3819244ea282c0c90a090fce06483f285d30324174441f8192107a2c5c0c91cb9160e06493ca8ac3032485c4233819208ca29cc0c924ad12fe06484be8a6f03249b845318192334a114c0c90451095e064825688f703247ba43fd81923b321fcc0c91ee1004e06480128733032474740b7819202da194c0c91eed0b660648f34858f0324720429d81923c0214ac0c91c050a4e0648eaa83cb032479041e187aa49020cec0c91d9d06160648229081202da05ec0c9017905ee1cc84a700e2169207bc56310a5024e064817b271a122a025c5c506520ff201ac0c9006a3cdc0258e6701ae390c08280c90096399c01a8f3701ae390c04982111e4616fc06c8e0503ca3e040f78f7d0b063e14345845b25760e747b9856103c23c442c588a7116a16ca049c0c903ca3e0401a8f370096399c06b8e430b7e02dc05183f91e063b4c06c8e050b063e14345802b1b063614049845b073a0eec0b0817302d600247b9876d1d0a1e8481887450539024e06480351e6e012c73380d7020a390a025c0c903ca3e0412980c903ca3e042c185bf1f0a1a2c92e8035020a061201ac0c903ca3e042ea80c908f6390c1638f1103ca3e0406a8e050096082c12280c91eda07bc7be858b1e46024c02e819d114e412c0e4882b11c614c429c8537100e34e414982951d0a3e0c01a87b11ebe0acc36480f705b1012e06481e500963e022eac2471ccd0ab640087f5055916c603d835c88f703241638f110192086c0f28f8104763c8c1238e67019211ec78142c7819207941208f8083cb06dc06481e50b7e175405b8233058e3814031824f1eda176c788858f1e0604142d88f7303621fcc81781c31ebd0b1e06485db058e3c422edc0c903ca175412580b6858f03242ea82330b7e0b1c78145d581923c0c2ea8e050b7e079411f82391e22004c163c21f058e20022eac0c90baa07c47be45d581923c0c2b181e5035e1fcc064823f04723c4401c8f22892f00c401c8c8e858f1fd424b41e58192399c0f282c71c0a032406c8f36892f03242ed42c78192175478185bf058e015c0338f111a3220043fa81b11ee6193c67b8f7c858f03242df85f10baa01040f28f371e06125c7be85e5058e023a2f2c0c90bc90b1e064819300823c0c05b80a30052039c09a828d1d0a00ec144803b058d17c60648f79019217540f28f371e06))))) (q (q (q (ReplayFast.packedGroup 6 0xac48f461180562e62306c02b17c9182e0158af28bb700ac5c745c580562f822d8c02b17bd16ae01589ca8b3300ac5f5459580562fba298c02b1521148e0158af48a4300ac5c8451f80562fa228ec02b17ed13660158a92898700ac5c944bd80562fc225dc02b13a512d60158bec890700ac5ff448180562fea22dc02b17e911060158be2884b00ac547441d80562a621ebc02b15290f260158a7a874f00ac54d438b80561e821bbc02b13cd0da60158c0286c700ac57c435180562b7a19cc02b15ed0cb60158afc863300ac57f42fd8056295216fc02b06590b2e0158bf2857f00ac60042bb80562ff215ac02b17290a4636c81e2851f00ac147417f89fa05fa140d02700b506361e4805a811b023402d4171849608a20a8ca771d5903fe8ef805a81d316ac03c405b81d203fc02d895502a20ce4585415182e203fc52b80e900b6063417b81510f1a0ad4258917b06322b84360838a82e30a04074c0e9161203fe02d80e9031a03fc1898291184605c415a89bb06ba0aec691814a857703fc074818d02e20ad40ac831322e21482148cc6300b503fe02d9135050203fc0b88281031a0ad40f68aa28503016c1e882ca81ff06341898171056a0bdc4dd847701fe2a7a0b8c02300b7016c0b880e9184a0a0415a8a21181628040c68027057e182c96e8c268503016c0b8818d05220a04613847701fe306a148c05b031a03a46128a0105ee0afc613428180b603a44138c24843317f42ac414d897a3f02074c18d01d20c44140814d04320ad46318b0b09d2176a074c0e915c20a060a6828100460ad2140c18d050209a4148818d068a1ef423b8c188523063414083171386182c33a814c8503053407489a9050210845d14281829a0a040748a7d244e0ad407c818c8503063410c81ed05690866011814d831a016c0a682b500f62a940b880e917762e920b8c05b1619053602d8171154a2c341fa814d184d05c602d818d04d203a45d2816385aa3f04454884f06220cfa074c05b01d22c340c68171056a03a402d8163184e07b41fa8aa482e3016c07481632442309a0b1c0e900b62c34074814d82b2063418982f700b609a43eb8285056a01ec55240e982c60534011818d01d2054415a8ce3160213fc270930482c705340b18d2314ad058e01580232721053601180e90556063415a831302b20bdc39083a713764264803883509063f0a074c02b02e23fc40748135033219d43bf82de81d305c47f880e902c605320b8c02302e2063415a8b0b03db048484241719546489c0748163825a1c1c2a889fb16160334305930509b21cc4397909703c6043404c414d94ae2a8c39480cd260a182a074c2b501d222044548fcb0a3e147423f84b5084a182c0b1814d0aa22c2a0b1c6751545053615a90d713f6110460c40e9831a09a43f887d301c202b4074814d0bb22c2a0a6c12d06d103a60c685d914ad026e12382531e360b7416c405b80b6058c04d900f0569026e23b809b1f9630d4582409b831a053404d805b0cd205c430583150a2a058c44e9055103a2f1c85a89550c662b84248800d025e0f5c18480e9005105c633e90571f81026e04d8477182e4484584414d986a016c0b18503029a255490890c321ba07b427086df0c520d320a6cc3514ad016e04d8163029a13dc294818d02e2016c1408455083a08644fa89f71612301c40e82f7014235dc47986f30dde12ec8a6421980b60a040c6821916020c546b9421984320632140c07b031a0d4415d8a5680b713dc2878163031a4c34305815100b6223c1a8405b831a054418d871d02c6048403b84ff020a055426d815722863f5407a87eb0dda12043f0805302760bdc02d828482e3053404d828102e22e8a140c72300f62a8c0c692d70e9d05c609786ff031a0c5403d8aa313f6308c0b184f70a1e124403b832700522c2c84482b70fe2182c4868397178e129c31984d71b69053615a814d08ee0ddc585414d831a0bdc015809b0eba1e840b1851a813709c40b1809b031a173c29885c5036e48e42ca409b82c6173c0db809b021a05320b1c02b02c605c422d4163831a0a44261836302c6007c96b416388ee058c0c690890fe224343f485b705220c5417b91a9107212041408269182e06dc27682fc8a4311dc60b44c38056116e9c8816285e70bdc002422781b60b1a0b1c291031a058c179822700f6122415a42278522089c0b1c171056a11dc0b1845b22422a7a22dc16302e211dc15a83d1057e41ac1bb416382e211dc15a8b0509ca12a40b18ae10b9e124a179c2f30319089e113818c86c70a440c6817105e709a4584429185220d8c1794377a24230621b1c07b186a0ad2179c18d052201ec15a83d10e460c5423b8b05095213947e582f31782058c44e8b0916162b8482a85210dbe1d943058485025e0434319830909e2116a179c18d062a01ec15a83d109522f0415f8b0a85230bcc015818d002e066400f8b0b05ee0a42179c37702b206345e4872306362ccc40e8dd10fba20dc29182b508ee007c6118c1917462a8c4fe84ad0dfe223c0908d772112182c37986ef0fe2005c25b8493039a06dc4868075279e1d9409d863501ea0f7c15482810e1e0bcc6788f431e1e30241b184c2803f1b7c2ee801e8a4700ac8674377805605c40cc435182e216c20c6c02b15e2063415a8351186a2f621a8c02b031a) (ReplayFast.packedGroup 6 0x48d2103c08100f60d741bf834309060afc0ff805b00fa1174256871d09da188430e8d77091a1bcc3778379014220743a888610bbe0a5a0ffc1ff08ee0b2a0ffc08100f60d741a1820708ee315c62a831b145605640508dd116660bdc5e48633106e052c2298267025e07340ff84b704c2165c284420788ee2c82040c34307160d3c040834305e62cb2040c2af08ee0d0c0408c5520d6315a040c2af069e3f2c44e900707460abc1a78fcb113e16dc44e9007095213941a1838b0c3e0204844835c8103043489592f103e24304369912b021a4bc4096812f01020c9454381ef0052081c019434f857e0abc1a1848309d23cf41bf434387ea318c1a1834f092e227400f846c892f0afc8f6835c88db0d3c1578fcb0eb60b2a22ac395278d0d3e1a7879306860fd41ae81ed055d0d0e63183f506ba11dc590837f08da3f2c44e9055165e0d0c22a8bc688db259c25782ae88ab227482a863308aa052c85a9125165d1156910889f0b6e0abc4b3813508ee1b7c8138455036e2c8402d830d0b7216cc589819909fd0d0e4b3837906220d0c0a544558a961524192841a889f052412b41f383e6386a221c49524a110262e9805a880f113c02d41d9836e08ca015c44900b5006600c826b00560abc23b82cb0c4a0d140ec814a803309ac01582af1a46052c203805b021a342423b83d12726174c25181291f9e163432180192075101e95487e71139100e84993d28747426c0a5438da4da03da1aac65f06aa036406d8e2486ab372c06b8dd2869b0b041a640078262001c12b42c385863ada1a6c22b23b90bc626a8182858737ac06d8e3484fb09f494f80470eb6410c37485430836164213ec75b2075098e3248de284ab10049b441f98e1e07e20f9cfab07463e7a0bec403208505de8cc84c282e7073400b81b701f60d2c15e858082cf110c02d40fb840a00ca049c4b30e0a11b2047c1c1046501b6082809280073ac47758ee71d46000c7484033806602dc2f485eb05e2153c2a985490a8208a423a8359017601b4652817d0b96039c2328167026e0024271879f02e605dc7728e931d4e39fc28d803f03621fe43ed82dd01f63b7c09a825504fa023a0bbc1730452154c178806d02fa02dc2f48ca50b9611942f5803308ea15242a7835902ce138c27b838b140e095433b81f482e715242a9854f016e0d6411482f100da05f42f48ca50b9611942f5803308ea0d940b384e309ee002409b80bb04c232dc0f49219011e0e747488eb11dd6321c77341678a1e144c24d862b05be192a036c2290aa615242a780b706ca0d6423a854102ce05940bb8173058601b4114816702d605dc2a985490a9e02dc1b28165017617f41ac85e90bd60bc40c084571fa501b60b980b70bd617a41148167006602ec178850f026e119403641738a9e00cc0b3822902d6154c2a480b706ca0d642f582f104c60b7c011834c82cf08a42a985490a9e02dc1b283590bd60bc40b384f702e607cc1a6ccb70aed07ce114816702e613dc2a485530a9e02dc1ac8475006617a4178813d03e609545034167845202ec05b80330bd217ac1788167069a143c004846500da0d521a6c0b70bd208a40b380bb0aa606641a6814e8587006c23292e50a2223920b3c229017617f42a985490a9e02dc1b2835908ea17ac17881b909b613540ad81810586059c22b838b0df6014c2bb42c3845202ec01982f1071a01b603682c304bd0e3601982f106ab098c161c02305bd05f60208ca50461059e05d818106a900ce114810504520bc42fe80bb0cfa154c1148033025e165a019c6810a8208a405b803308ea153c2a48553071a0aac2f485eb05e2101c0b3801b08ca002428892e482cf02ec036816102e602b42fc81ad02ce05f4287838b058505f60b08173001241946968dad0ab605f42b78d9e880f08a405d803305e204bc03681ad1d463bac74884971d3100ce05b8471016e08a420482f109361a0c0198261080e034422a86ff210d101e2a98406806708a405d85fd00651a0e2a9822905e211942e58ca525911a0623880b68cfb00cc13046778e1e03ba336cee91dd619b4758438784920e1a33ac11704ad19be037811c878b0f1402d444b8896016a330d2e700b50a5612980b6844f0a5411382d88cbf37d471c80d51cc10bbe177843a8cb71a541c54659849e08a2329ca07071519461258ce88c9f0d6c029464d884a180420e464b87163e52324ce5901aa38c2323c0b70ab21d1c2714643805206ec2c643a5891606dc1d245d58256140c118834d0baa08b2320c105088e08ca31fc12b0b950db6119902b04510246086848b0032163426d81bf012200a2152cd6f00b50216042805a850f1774242841b020a18fc1af91e508da16f407a836d050e0a9231fc105146a1054433841306ae0d9419384d7248d18f638e84ed0e821ce407a88f30916401c82a815512ed18e69979088885f1b94689438f871e016a0ecc32b025a0764383842e8c6f455c02d463584a6091c1144407825e172a015c02b080d14b6015852c81fb00ac07e40eb805603aa0e9c02b03a50276015809c827b00ac09e427b805609ea1c4c02b07110cee015833a876b00ac1da462f805644fa316c02b224518ae0158c708c5300ac4f1462580562772311c02b139d188601589da8c3b00ac4ef46178056254230ac02b13ad066601581988c27)) (q (ReplayFast.packedGroup 6 0x3b9c3358eeb00963a8c0ce824500f30b7476c4037836e3a442b1819d006e01341118ee9020a00b4167857f08ce3bb439b82150f6900de02581b71d223a8c0098e330af64af43fc87db006e0f8403c4037836e3a4401b802d0636014402384671cfa379c03e810080bb091476c404b8096070c0e2801904e2155466d825300b9070e0258e331d2200dc0e18239041e08ec11a8e5b1dd23bac74c85691901070e0258e911c66155432c863504963b643b98eeb1d321fcc2c7902f03863b120e2c04b0416084c7588cdb1dd207bc6dc405d842607bc169404b838a3ac41c1821100ba069c07d82530496093c775866d05a63a6476c858f00320ccc30c804b05560e220e2c23900bb083472d8eb10aee08441c18e911dd24d843f987f5205e205c0f48e9900ba0b840e28eeb1d8a0acc1288ed883d306740f48ec51b721eb219bc19d066e3b12199c0b7033a3a44774833305ee15a476c93610ffa231c30285d704a23baa1c3c4770ab50b8e75182e31d7d0b4e16986a500310bc626382f0861f07841874381833206521bfc4cb09990df615f827d00b50dee015852886f313b48a54375808e0b3a06ec27f01b90dce26485c902920c0205ec44f01790b2e08782ca825304a431f42a382e6005c0db82a9054617f42c88117272e1aec0a3891886e3140c0cc81b886df06640ab40818b4e0202183c30700310d960d984a686bb0e148ae838e81230434245815b020a1404147847707a202442c684a50df21bf40df81c1029e0d9412b806d0616020a1a2c10500590d0e1c782be85a3033c09686ff0a06043409786d70dbe026408884f1069a0b440c0431d84e20062043c10d23a60e94245808725e10c3e09f82be85e7169c15f42cb89fa060a157c38f0871058e13481628297117c337411588120e3c02d408186be0632034c05b1a4e0ae2030c38f086900661a182f30906020415780690032052c08a8c9d06b9006603082f300321664332806902b202041578343090613a4982836f09ba0d747de889d200e121a00cc06902b20204157834305e6120c27480611386123c304830f063a18cc1ae814b00323d6208ac081055e01a41798019068a045416542f381020abc1a1806905e60dc4201814a86e3020403482af06260dbc2a2835c85e701a418982f286df020403080191aa90bce040836f00320bca1b7c081055e01a44dd835c853f058414f436b89aa17420dac00d03690d3e11a865083171ad40c5417d809a05f208cc01502310c861ce845886370e741bd430b873a0e02167c39d06f9016e1e3805a857f0f0402d42b98786016a158c37300b50a5e222805a850f0ee402d42778776016a13ac36b00b509ae1b7805a84c30ecc02d42278762016a103c3af00b5022e045805a83ff0dc402d41f986ea016a0f0c5bd00b507561db805a839b171c02d41bd877a016a0ddc3bf00b5020e041805a8113022402d41b38726016a09fc39100b501fe19083d2807700ec03f4127832606ca06ec1a5070d01a60348081055d01a61bf8343165a09840a5806922f60d72034c06904d60012040c02300c101a61a18b2d05ee0dfa030c343010201ec1ae81ff095a06f41588061165a01a402d807d024e03740a5412785aa0a5a06ec06104c101a606e8069029503761a18081040e11240308b2d056206f403d835d03fe12b422e82d5052e09dc03a838523e501a68138207020a0d0c040844900c22cb40de81ff09da01ec1ae84ad0d82159c29b40618562081c0de808100f60d740ff84f70a1e01a427680610296037422481270d8218e2093c4ad08ce0a1c40e888281bb07fc04081bd056201a4103807b06ba01840a586ff00b601f418d84f70a1e041406e81270d8243042ee84850a4a07ac2e884b6824f01ec1ae84ed0c7103762768121095a119c06e84df091603d409d87b30fbe1b042db828681bb04142338417211e17e424286c10c7901a61a1808100f60d740ff84ad040e0ac40348075059e11242e991f323fe128c1c281270296409c0e684fb23f101a61a1808100f60d740ff84ad037a081c158831b024201a406e8c4b019a4ecc3f587e1027e0b542e98493029503761038081068601ec0ff81bd05620d74034831b1fc64df4062863327661fc44868bc680d3290c18d807b06ba0484256805b1332052c15f8c4b087e01a406291c51fbe0784319865d072e1d9c3ee813b01ea0ae4185406980f610fc03483d519e21bfc02d8a4306ba048423393b304ea1fac3f680f50fc21f3c86a8099130e089c06e80ad149614e400781bb06ae0c2c0fc81d506c9089e1338337020a089a15fc99902963b6c2d38492856306f4040807b06ba0d0c6308b2f148e35d416a81730295081e040807b06ba081c03e805b00ea174c0db801703f9081e0de808100f60d7410382d502960d0c00b856b02e509864b38172840f06f4040807b06ba07fc1038260852f33cc09187ba84c306f41a18b2d01020bdc2be4207895a0484158813e837b0afc1a184830e3a0dfc0ff808100f60d7410381bd089209840a58cf9018a03347f1859884c313b425690270d82207444181050a6d06f610382bf06fe07fc04083430906174c2e2871d09da01ec1ae81bd00ea35bc13041bd8ba6171403d835d095a119c0de86e3246a09861f18598837b174c090841b02961e1467c87e1019a04ec2cc80f5037a) (q (ReplayFast.packedGroup 6 0x3fda039c6eb0b8100ce027802708ca1264008840700320a1c1038277036e005c1198193085a02dc2e58253049a01ca008c15304aa00440138033009e059c00780d3005636540ab852504ee06dc0a5820f0ad9054e013804f005615ec2038153040a1d6c3134153836e00cc0a5c0170451050e107834f03ed00ce02780270056037c27b857b02ce101c28781b70ab60e0c11180b502964a2401981431a3a059481440df8af6117c2ad80de8297156c0b58161053e40a43a49064826304c49cc414388be191c832413d821e13f47f281290339046608681988207179c82640dd8a0e37b406a8e5e81b313f41658199060101760d380dc804f06dc013804f04ee0a1c0fe40579d5a378c06c8e58804f009c08c804f040e09c411c823b00ae07e4135817d0205015e08c823b047208dc11a820d04e2080c0d3804f040e09dc2c9803d08ae015c27082311a5e01cc0cf819902621df402e813c80af162c2458143033201cc146403d8a2210ec0c084cb032a060c01e8198804f046410181a7009e0a1c1038277036e0ac413a81f3004e115c02b820d047210ec0c081950596066202bc04f04ee0a1c0db81f7009e09d401384570a2206dc13b8287023208140ff81f308be069c103824b049210ec26584dd09be054c0cc8301200606e41c186530016015a013c04f04ea0ac40ff8119050e081c13b81b704e20a5c10181f3034e13f4013801b1fe600a2013c027040a069c0a581e302fe0d6c2d2417f89fa080c1028cab051e00820a5c6d926dd009e1388383007208140a580270ede062c9b7414b89a6080c10281a7049605fc30186b9029505fe0f186fd0b49009e269827108be08140d38265004e078c0ed81c702fe04a40cc402789a6180c39586b90d7a009c7fd41f3847649920e4c0b70ab608a208cc017023105f626f84cb249205f40c141538596344c26781c7094e1acc0f14119836e08a41c380b6820710ec22b40df88be49242e4404f820607240f9804f036e079c18d844d0465013e08c81c925c6040c0278d1301be02d40f48547009a195c0c08d130332054a0c0c4df02b6060206fc1f3023207240db82330af600b4028836e809f13f40f981c9020606dc2bf81e9005a013c2c485bb01be1a542b6824b03ed07ce13881028393040c0db82710645040e08c81b70642063c1ea810508020ffc1918013034e08e411d93bb221a040c1188051008e055c7ee819882070c040c18103033104660e4857b03d21004016831b0232011c008800f036e07cc42580170eb60db20f9c525034107a6026834483cf013408282ce8393005c0db83230466013401682cf0afe342a0e1c47302130c0c00c401b8036042412b41a985be0e241aa41a1802e15b20ced1cd04ad065e082810d04ad03b61d4847f075902a608d8d948147043497840719e36065c16c40498d7217d2013c0a9004e03b424f8499034e06740b58049014604dc193802904e20414677807104ca195488f811b2492068497180028343128c0348687078906760a1819d229233ba0cec27119d10636021836a8153009c26f80a9144213fc0a1c1430331009e07681a7004e06341ee82710cae0994038828d0b960e020c6c4a324d105ee7368e4882eb07cc0c6413f8352069c174813f05ba0b6c78f413f8352069c35482e8823b014429f85a502f604fc08e830a807b0524146819f007905c63458431064104e6106821b03cd049e00b81b701f60cbc36981a1064a31d206dc5251ab102e61e683ed11c221cc1c288d526d6016a055c53f0a8611a40934097817217ea03cc46509ae136c055802880bb111c36f85b280af132c26e91dc8097094405b403d82560d92012c1b7004900e621686a3003100966748229049633a41148253058600f474a8e8d0072009201ecce90452094c161802501b638ac7168039855a087a012c1b7045200e46ee8ce904a60b0c2c78dc91bb61dcc3f9902f0392015c012403999d206dc0b8402599d200940ab403788ae000e0018eee80631f44070400380963a8c0ce82dd00063ac476c8031048a3baa018c1b71d2200c4770804b03621fcc7518039047a3a62001c1b7009600dc751819d04ce02dc1148337020a464401e838b05ba4d3c00180fb275900f60db8e9100623b842b7803f033a1cd40ba4037836e012c13880b7006e3bbc33f8002806f06dc0258271016e1a3c7774031836e012c0188037016e103411440378062041401b88110f8a00c41f081b71d22012c751803d1c6500de018804b1d46067401b840d1c66025410085e105ba01747754037812e3ba2018c037009606dc748929f1bce00c403c80b71dd215a47dc87f32066025e0258ea3033a20c404b82dd1cb6090c76c4079806e4a7c6f3804b1d4601e41118e3301aa396c11f8e990f6e091c7754079806e012c0db8229009a42ca01bc04b036e3a447738563006e3ac405b82290ab615ec206804d005a321c0d78eef1dd61fe433f92b511ce09f493f8078806f06dc0258ea3033a070c0098e33006e0b7476c81391906379c06a82431cb501e67778467036e3a4477385630e6a11d43a5837d1dda04fc36586ab03c500de0e181b70096004c7738271006e33f467f81e7081609ac1bd8eef07161bec0e280790ede413c025819d05c606a4118407980963a8c03c819c838b06cc0a3805a838709c41118ee90032) (ReplayFast.packedGroup 6 0x4140158091036e00cc31a81490476065a0a4c1050a1104e601981b7020a09141288228812300642808105003600ac0ba80c9082605240ca4019803204e403681ab034a0cac04881b98066041401581990a02065420941ab8272006403686fb035606dc082801b002e17ca0d5c105005600cc51a877c834b1dc403641a1848e00ca04bc0970051006e00b801a832f39347a6802b0989006e082801b031f06dc114401b831e00ac2808105032e104c00d82530ac9063e0158501020a065c209835f031e17e400c85a700ea06f4076886511ae19cc319801a832f063c2b88105018200ac054835b09ae13441ec83d506fe065c00e8116832f041401580530ac9006618e8105003104e6223802b032e04e42ae81b70026067e11d8032832f111c0c7c10503b100ae082802a81b319a4322401981b20062013c669004d0616334818e830719a4228402f8cd200ba0bfc66908ad00de334803682fb19a41b6417b8cd2085a0bcc6690ad505c633481d2828719a4832413f8cd20fca099c66911c904ae1ac8018823b19a49d641198cd2401206ec66907f503563348f28818719a47fb40bf88e20062055c5cf0031021e226801880db19a41c5405d8a26336200ec01d06b6051a024c1ef03e208ca022c01d002a1cb2015c05d00da004400b80c10a0a00ac29284ff0b06055c23480d480570174015807b00da005c28280c1087e021c510850f01ba0124117818508d201140f7872d00e607ec13f859b0c89012602e802b00f601b400b843f010e037428280c11442143c0248233017e07bc0e08073007209442cd8cca80930174015807b00da005c21f808701ba1414060811d07ee11a4055804909c2030a05ec1ef042639dc3388e788157004402e811d00da00ac03d80170182141421f808701ba140420c84bf009214ac0af815b04260d6c05580bd05be0e240bd40bd802e0af2055c05d005610fc03d806d010e005c06e850f028e141451086670736129c0999183058a0f7a024c07b0056143c2458405008601cc13f8048810f018c8b6872c80db06dc03681a10c6a005c9648509015619640ef83890d1101b602e843f0a1e1404008852509fe160c03b84db08d211e403680d300a600741ad406d80ba149408c405d802201b405e805d0256160c10e813f0049017604381990286004c23c8469010e0dbc05e84ff00ba0356021817e80bb01b4225805d023a050c0c2825d02e2376c72a80d51c5505c631a82430ca63a4a0a1c0bd00da00440958583042604fc2048142827f02142df412b810e066202ec087023a066402e81ab002e061208ec0110dbe13d202ec2050356021c1b780bd00da00441f084ff0b0611a410787771dca196c1ad805d081206340fb410b822e19d40458054817b069c284408787a202f403680870022042c074c1bf00a902f60368087017a04ac96840bd8a02065a043c501010602241e880bc80db01b41e8808700db066403640dd9962334406b8d6480db0374280801100da0c841ea8419088e055c021872d072e018c21d80e90cca196a074c0dd02ae010c3968063231e0374036832107aa1404008841900320f8410e820f03e23bd47498ea701d238da06ec501002201b419083d5083217e40cc811d027e0374674413f80da0474280819900ee055c190843102f204fc2f8411d8332140412e801100da0c841ea8419088e04740b8865302f3090c0db8658823b066408cc01719d101b6008846b0b06046403641098992135c20940d988d60762032c01d008e019418540a98a02041423c827880e7051c396406b9ab2331c06b8ca6809f066400140058bc60012019c0170035009e13e836c8037004400d80270d4e0422013c1b701f60044013804f02fa326c12f820300360b4c1c1803308560994039846b015206dc07d835b05e201bc035804703ed00ce1ad842b0a2600cc503811d0a7101ce1698265004e11dc0fb804700c6320c27c830b071609847fa80d2803706dc07d8011004e05f464d801b020a3da40f4801103c201cc24e81e280d71e7c12b401b809e05f412f820304ca326c0088027036e03ec0bc8227030613f4158801b00520d6c035845f1ffa01bc26a80d8830700441138027036e08cc0c18d95232a034c035835b03c2324c0cec28f094d060e008802705e217241bf84330c9d05e60db804f02fa097c10182650022009c23b92b10616060c02884a10a721df4964817907120e7c79d418386360c2c8ca8b4482fb013c23b81b70392080c008802701f6060c0be804d020a410a0c1c1b70392069c0088027008e4ac43cf904305a610ac082864108d6060c0c5c50f06b6051c33a418385a6011c01381c306b60e2c1b585130ede413a032c35b00c905fe1ad836a82fb00440db823304520e0c127856482a703c49238220809f06dc008804f009a011c052c22904961592027c1a50022009c0db879f009e08a412580a504ae019c2b240a5836e17f40d281cf022d013e008804f00e705ac001404f8022009c0829043036e069407d869303a20a42019c27f04d9009e2bd857505a500460278287004e101c00c80110066149403980170e3501ce00b81b7002201cc027828704ee07da025c245009501ce12085f6806700cc008804f004e101c00c81670056143c14381b709ee14ac00b80fb046610b4052804d02d6058403980230682)))) (q (q (ReplayFast.packedGroup 6 0x1960b681b902e601920b6c00b01f205b2032c00b00ca05b42d780f9038905b603281ab037a062c0d5816d02e5062e005873d031506ae03281978046002c12f82f7040a0a1417a81b902e60b7a032c065001603240cb810583a6008c0a4810480cb065c03d816d00c9065e00580fd01f2032207ec3d100c9002e0df81ab039e076c38e800b029605ca005c07b0212052c0cb919919f21f7407e8477038612b40478121027642dc00541cf804606ae0ba847703863f2c44f85b703561b044c080f50296049a0d5c17508ee070c7e5889f0b6e12a4274832f01ea11bc0e781ab0e31074638a87190df601b20e7c1750e6a01b437d86c10e2a06ae086810908ee070c7e588a10fc221942d3852f081106968f8819682df040c90481e882c70144167414d895607cc1b0872106f103be0af816f0265034e2bc80fb03d102ae0b380fe814f0614077409f8af207a2018cefd02ce00c405380d30496094c0318f0f1ea637ec10f88010fea26f47a7828703623d0a018c0c5016e08a42fc80ad013e02ac01888dc813f059c11492d30022027c6b28d670b4e0f142508052829308145e4808681bb15ec06e820b01fd02a60b380a88017059c00541299e6216d416c40ef82fe00441c783c481530e3c1654099871e05fa043c099010e04a4054816301dd02a6054842f038502a60948099010e424c05441298132021c6318311040a053409480cb07ea0412094c3f50191029623b82968133026404381cf02da06f40528421038d0296102889307ea074a04cc0230132077c04382050e461d3c03d80ef035612ba04cc07b0046021c04c8b33020902660118087062e081416a879711260cfc0948845222e4ed40b381d0810f021c0528099030e052491081d2829301ec281860f037a15440e38255029204340fe866305a1061e0c5807b03490266052809918c607ec24481c48133029404380990a2a061c394819900064c140bf4187820a12240644099814a42340e184a9025a183c10286ff021a1b7c20d8099030e07b212fc31504e2077a0fec6d70dfe1b7c04c834c83db0fc42fc841b0b4e0aca052c08703fa029407740bd82b20c4c12f40a580f6073c23b80a90586348c0944087810e029405e81cf03da02a205ec185017a1b7c2ee841b03c20734160830d07e102f60e281ed03150296052801f03f9029691080a4803302f400c40d981b20062013c54d0031001600c8005004d037e00280de85d300147b440b981720062171d141003100b6002802c830b00140c28018830700640028182805f0064002802e82ff0064002817e82c7058c00c40378032001401b42cf800a0b3a170c00506e90b6e002831a859700141be4069800a01a210cc005043105f600c800502f90b16002864d003103e607c8018858700141d5417b82f6006215ec005273d05e600c800502f105060a0801881fb001407e42b7800a1562159d21f003106460c8801882e300640028170855b0c7c00c4297800a1aba148c2b700310a364c2801884ff0014207427d8692006213cc005195d09d6002862f003109c6002862c84db0f9c00c4143803200140a1426b94360062134cc05003104fe00c8005027d09964bd801884c310a400c413380320014099425f8fae006212bc53b003109564478018849b23ac00c42098412006211fc0051b2908e6002903a846f00148c5411d800a047400c4235884e0062113d3510031085e7db801882330064002811881bb037400c40d5800a035400c40c381860062010c0050041085666b80188423469c00c420d8f4e0062105c019000a4bba103c005249108161348018840718ec00c41fd800a2eb20fdc005175d07de2ff801883eb19ac00c41f38c0200620f4c0050f4a00620efc005162d076e002860c83a7001455441d1800a30b20e7c0051871071e0028c3a838b001457141c3800a16720dfc0050c1506f60028b10837300144ac41ab800a249a0d2c00514fd065e00285da831700145d44175800a16c20b6c0051411052e00285aa8293001461541398ce60062095c005088104a60028c40821300142124105800a2aba077c005155903260028a58817f19e400c406d80da0062055c67b003102a60028b14814b00145078172812f1b7c1514087800a000c09a8199222e283c0b98bac801701d403e8114800f001437f841b0016021c003816c81230dfc07f863500c1023e07a8126810f001482d406b8c0e01aa03cc1c10b090066055831d27be00640838126803302ac18e81b7060e4f7c0fa806700321b4c2e5823318ea04aa00cc0ef0b96006411980bf05f501ae0db801a80cb0434861812902ad011e0088cdc8057001402682cf005a15fc854401b814a07f200cc087011d0016002807b036e00ac00280a90a1e041400c81a70122032401980470c6a08ec0ec846906b60dac245806504c2006c04b80790e75006e0648065000a00ac0828019006608ec0ec8469034e02a41ad86350a1e006c03581c480cb001401580c90122011c0828019006608ec0ec84690152019439640c9800a041401584f3012203240218019082a11a40848203034e02a40c540a58e5a073c0fa40918032041400d802b012200cc20a820f014a07da048c105005618d411d8564803304140a54005820a00ac00c8501012206640dc8195082606dc09c8635231e08ec00240918032) (q (ReplayFast.packedGroup 6 0x4d40068001000e1494017804509ee143c00c816101761cb41cb80630072370403988ad002e1be40db8325003500e60058041001a001c292801102d6168400f81f303ee116c1b081b708f60be47844019801a000400380410a4a007c024912b003209d45998170803301240178e51002e3d4401c822f0466035c21880188083000409a800d000e010427b852700de005c035406f8e1e170c0244041800204d40038045003e035402081f1064a07bc07d4041801617e400384b3000201d400f84f70a1e04d402084ef0e3a01fc037808706a21bfc20d86c1013e1ce42f385eb11fa10cc434849506ba01cc4818338810f010438e8007226e002c09184ef0bf21f7447990b70e72020607a841080ff010403f8b710e2901fe005871d09de17e40404041800204d4003804502e6007c000832d024204d400380450c2246643ee808f216d001e000801f09ee143c3ae80070812022c042808700fe010415f84a1002e05e411891bd0265021e000808501161024003801f001a13dc2878525241207a42d18553046204ca03fc11901ba03640194041892a037c15f40078812010400f800d000218a4049852509ee143c3ae808b010a005c11882d3000e0c3c15f8343092a030a003c01f00020cb431484f70a1e001c599861080831024005800d012614940f98da7015e010403f86330066021c7cd407f814202ba020c00b015e00340f980930a4a3e9c1c7834306be01fc31980410982429c0db8f671e160b5c2b1903f035d0106005871d09de07cc1f6804110ea1d8447d86ed22a501fe005838f03e6369c2778433079601fa057c00d012614940578343017218cc01940b9801600340498525015e0d0c1af838f03e63e9c6d380351f5a02e41e58435036e09647858f190ac60e340d740b980161c7427781f30a160fb4020887105921d92057c00b0c2e07cc6d48da70e3a13bc27b850f0eba148c1e68203044e108c7d6826702aa030c2f7859f0a960d2a049c00b0002007c27b850f0eba337c0b381bb01260cb413a852309de1c746df8dc11f660f3410182270846085c0aa80af0185024e66f8167003e0324005800119be09dc0b381f31b7e3e8c043c00b09de0a4440e807f07ca03b2000c00d010e01f4829800b001a021c03e801f09ee143c293802f19160044708809306c207cc70e80b90976033c00092090266082c0b080e903010006005800d0a1e13dc00f8527010e01f4008809303e6387405c8e1106c2322c2598001024203d4077813b255a1f7437f8176817316840af81428127002c6458e1106c2116c2d0927d0dc205ac077853c810f021c0068525002210248e183c4810f021c049801f01920002043c00b000207cc277871d0812016c250871501031b0412d87388003007c006832d04ea1c7400080870102148c049c4090549020600584ef040602e40408140810f14940b380930a45000613a832d096601f4005847706720d841bc86c1010e00040b48e151c1e08fc15340878a4a0044708404180162414484887311b20fb409c835f05e500360068041010e02f406880770c46148c07580ad103a03b6005871d09de07cc43888f305c61ce426086c1214e0a0429040eb80161c7427781f302ae07ac6bb881d0dda234c479818d0e7209f40128267055901de005871d09de13dc1e68227051a099c03b887102f20b8c056815703d600940ad8043010a00a2068c00d065a032614884b4817b010401b409380161c7427781f3079a050414685a710e223cc1f6873906be1b0486983c4810f010404381830005021e02084f7005e14a2037c00b0a4609841018363049a09ac19c40418082002c3ae800d065a1c74037805700fa09d423b833906c205340eb86c110c6241413980ed091a169c8d4841b04f501be005832d09de09d41b184b1250a227c7f5873900161b04036800300223b9493e833906c201bc0dd87188083002c006875d0082015c1c7806d000601bc0dd808703e61c7477c80930eba01b40b78717018a1bfc66782b48127002c27781f309624a1444f8feb1c260742043c06d026a44ac296406f800610240534041808201960c280028083048428884f70a52010403280f5074101960ab802b0d6212ec0934041801601f4090813508ce13ac1b08561012609e407a8cfb02ae01045b8807280af059c8c8400da01e003400586150c2e03ac6be400d8dbe140c3ae8057045a16cc230851709b600342488675032a0a3c807800302fe0e5c0a384a700de0094193843b048a0e2413140578dbe04d402b81650b6608941544057a01e0dc408381b500060044807818502fe1b7c281805701a213743958455069a08ac0e081cd0b09015e0da86df0a060fc40b98223070611d414782df0712107c9cb828b057a152c068817b00ce015a005c065017a0424005812b037e03240ba8199010e3f0400181db113a05fc3949007260a0692064c00b00ca04ac0a584ae817b019403d800b0256052c0df80870842076a043c065186a05d2032c0870017002c05e819700ca002c0cc40bd817a0322005c0bd00160bdc03d81bd09d209a412f83111a46071205ec00b05ee1c84189815901f204d403d8205017a052419e8ebd038e2114176818681f3002c07c8205050903e600580f90209019600581ab00ca03d40ab82f7040a0a4c001821b002206141cc877707f9) (ReplayFast.packedGroup 6 0x13ac59181ff06b6007413f85cb01e20a8201ac001003e003c05682050b4e02fc46e87d101ca01d408a40158032445c02740058002007c10285a7001e02b406280e10fa6237c05f863301fe0f6c00a838f0a22001401982b8800b00042b982050b2e07c40a98129049e0012007c0010032007c1c78205009e13dc330800f06fe02ac0309243048e026c0a8400f803e0e3c01a800f0082007c04240358002007c00c804f071e081428880390a0602a401a82b903e207840e681ef1ab2030411482c11ffe042a01ac0390032013c00f80a90eb600d201cc01f071e00e40218051057100e600f838f0072010608d80688073007c01c834301ba00fe0db8346807307c40f781cd02f9006600f838f0032023415c402d8002006c005820500710066000801b0016007c03d838f040a000c0168019015a01341748069059601d401cc05f16510066016801f071e006401ac239003e15d41038090805b007c08781b70122000400d800b015a007c158807b040a000c3ad896b1652017c03a813c803f007c1fa801f0006006c0168477164500b6005801b00f62ca4086841108f9007e0168003009e008c000801b002e25ac1028173003d00b6000804f0abe081428881b7002e35647a6801f096e04bc022812902ba0c2403983350095007e1c482df1e75005624a8a44800706dc0014005800208140384003803e000c002811b047d001600f80030af60014111837f006a10dc03084350bce082c01682db072a005425c9028806b00140d0801e800700040018035002605ac002801f00660684120804b06263c547c88f271cd63c1c7cc8e88806b00140cf801e800b000400f8003040a00141898f3b009600ca002c001040a15ec01a8383000a37e429a8253006500d6000857b040a14440e4822909fa05ac0b085e502861d2c7a6401f8002002c00182050a1a005c16c8f411df60d4c2b7819b007e007c01a8f1b045202b40b58e8103621fcc3fc87fb20661f6c474831302b20b9c95280c7193e080409283cf1f861fa43f6887b0f9e0d9c59f8100806b0004102803506263cea01ac0010016006c10283831c760f941f485ed1df600fc0cd856f06a6355c16c850d02b219640d88e630fe61fe464f88e7024a3f0c3f4886f05ca1c943938f2f112a161c3638f4b0af2088200fc001040a005c7a08efb007e066c1a98003003e08cc7a38193017605ac74088510fe60c4c0ac8f3b254a012c64f80e70611006e00082f70002006c102801705d5006e00082050002002c00d81f3007200d402082d90652083c111821d03ca0b1c14e820d012a0a6447d87f311b240cc3af821080830004020800a803700040058205003601062d3826480370004005873503e600e401a804103d217ac105801b02fe10ec0628205014e074403a86c101c6481c0ee4041801607cc01c80350ae215e439a81d080730bdc000402f8036061400c4001802e00040118c6302f206dc09385fd021a045c0cc891900ca0212013c4650b960dca000c02700020ddc1478096804f002c000837706d207cc3908027057601b40178dc308ee147402d8190805f009c036920903d206dc07d4027801600041b4872109de07cc1bb850f00f60e9c23b851d005e337c008831902b20b342ca816706c2009c7d1402f8002143c1bb82a3036e1b8c369870f18ea03ec0f14027854606dc069401f801635247a3401b830a026200cc08d000d003611a93268003002c3ae8039000201ec006801b05be09ec0208511003201b400f8f951b3607cc0178f970d82009c90480ef2212018a00cc001087a140c00083d10092004400c870d0e161bf437c8517045601e200cc049000200348f081cd07a2140c03d870f03c20d341608463003204442ea4049801a01041c78409059501060058001003609ec3ae82df00f605fc7ca806d211a0124275804100ad006e000800d00f61d7409686ff003601b48958067003236cc25381d50145019e6d8810d00c706ec0a7401b80160004006908d009213ac0208057071e006a020c00b000201ec136804106c5015e000807b0a3e3cf4291401b8a061d74000800d00ae1bfc096860f20ee006c0ce84630dbe0d3202bc07b03c2106c89586df00d900360008057025a003427e8cbb022616a4016400d80160004024836100f606143ae800d00ae3e7c036873500f606141fc8f630556210202bc00b0eba000403d818505be09ec7ca806d211a01241b08f8b001b079c00640018016000402b82fd02b2143c309872321d220741e488f32442107416284ef0e72016e36082a280af002c00083d709ce3cf417e4039800203f401c83d7186a0bf201cc00b01fa000402b84d90e460cec807841d058a00e40a681d70d82218c48283b50ec6106c24685a70b59015e08d80fd00020bf461a83d70c620044358404980f612f461a83388083002c27383cd042900e6000841d00ae01dc298402f80161c7427781f30e7209bc47982b51b7a0d8a013c00b0e3a13bc0f987190e2e1b043768dff0e71007e240832d0196184200dc4610db60fc200cc1850c6e05fa006c1b705b6058c2ba857b0afe14e4009823307e208ec03680268003000409a81990019001e02d801107890006000801f001a001c0208525005e006400d9209036e005c0be401b81aa04d402280bb04461cb41cb806300ce040c1a540198082))) (q (ReplayFast.packedGroup 5 0x128c01d80050002143c27b80fb02f2172c01080510aae03cc04e403b804a125425081b70bfa0004287800500a606a2012c1b3092a00c40db8005043203ec0bc800100a213dc2878029003605443b8876f0066138c01082310b9601540af8024805306dc2fe8179025e045c2e5802902fa07e402a4031836e000427b8527002214ac0288dfb1e863bf4018856f0ada39940b580591c3e00ec79940378046000600b8001000a00da000c077000a01440bf8f4d00da01e471d805f0002063c2f68213023a3bec7a282890ffa092444c80f71e190006028800502fe000203ccd5905b2356c1c1829f1e361dbc16e8f3a80ef0014028817f1ab63d346ac806d03b202d40db82b700121dbc000c1290001006e00d8305000101ce449800080e33a0c000406f84ae0002005c209001501ae2b0800a80d317640004067a30a002a032cb470015018e23e800a80c34464005405f8162002a02ec3610015016e00d896a80af006c5174051840a0002026c01b1769012e0fb800a8093006c62440438036310a020c01b177900f600d8ac88073006c62740358036287a017c01b18b100b600d8aba804f006c559401f8036298a00ec01b1645006600d8b28802b006c58d401380362bb2007c01b16610016009800302ce003c0368409071e001c03a816f0002002c00d8205018a038c3e487cf200e228c00240138016000400181670032003c0368011081208141c7829b03960bfc0098ef90332001c1e880cf011234c41988f97048a08f4121803c8027002c00080130022072c102829b07d63e840fa8fa5048a3e3c1988d308027002c00080110396081414d8e4f1ca207d472982451c920cc471f400f803210240018167071e1444053801d03321734001840902ce029c00c8511071e00740cc815700ba33bc20d800f0346069c2a9809f0025003e000800b003610240018167014e0064288838f003a06640ab805d19de106c08f825d032a005410283570dc60bbc06280e30f921f3c80388a31f86003a00ec6fb07a2020c0448231004e0174059814502ad00660008409000608140b380ad002e006403680a700ea00b407287c9200e0004102838f0cca0c4c0ac92a5018a0624221811f00b9006600082051d7200bc0cc401580ea029a007c8c11651001646085d91651000e00d80010006081400f838f0032003c027919102d602ec00a896b003a00d40029029046e2c8c03481f10d1900d600e8015003e0e3c15f81b701ba00cc1238294803b0004005801b000600544b5800f003e0064027919102d602b41c782050a220abc030863309ae0f2c1ed8035054a0afc03a835f036e03943e5887307de) (q (ReplayFast.packedGroup 4 0xa3c2ee80970003001403d8007003e008c01e800d004e000c008800119ba00b2000c00b000e001403d801f004600f400680270006004402880010a4a0024016805d002e3d0a004c007000a01ec00f8023007a003401380470005001e00284f7000201f40038009002206dc0d682e1002e04fc0b5802a8013005c007800700a2001400081790012017480e400f800e001427b850f0d6205ac0af8143007d001e000807d000a13dc2948011000e002c66e80088017001427b852900220144000805d002e3aba004c051000a0004011802f00e205cc0204007800a01ec000804519ba01ac02b40058002001400c81850006012403280cd11021fc4034400580020614001800508ee010c030808100c5001600080a50a32227443b80650016019c3198005003a00cc65d40058002061402740018002008c003800f000e001400a800900de004c02d8172800f00240288005006e001c01c8073009a00d40b940078012001c03a80510505001e00b80068013000403d8005003e009c00680230079001e01281b701f600040108007023a02dc11980bb0062001410c85fd02f20144287801b1aa6054402582df049e0944124876f0b2614cc00481371cf63a3475b861b1cad009600080210062014428780290262036c6764021836600a40db80250366) (ReplayFast.packedGroup 0 0x10dbe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36223 : (runProg 6 (evenMask 217) (s36223,get4 s36223 0) p36223).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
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
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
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
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4607 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4645 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4647 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4669 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4671 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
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
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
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
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 39] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h29 h40 h64 h78 h79 h84 h87 h90 h92 h108 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u20 := (R u84 Z989 84)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s36223 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3500,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1065 u22 22) u23 23),Z4618,(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨Z1981,Z5785,Z1981,Z1981⟩,⟨Z2748,Z6849,Z2748,Z2748⟩⟩,⟨⟨(R u84 Z175 84),Z3688,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1254,Z4995,Z1254,Z1254⟩,⟨(R u43 Z2213 43),Z6012,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2869,(R Z7232 u40 40),Z2869,Z2869⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3880,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R u78 Z1559 78),(R Z5277 u79 79),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6284 u16 16),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u107 Z3037 107),(R Z7455 u40 40),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u78 Z721 78),(R Z4331 u22 22),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1781,(R Z5499 u22 22),Z1781,Z1781⟩,⟨(R u113 Z2557 113),Z6584,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3292,Z7791,Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3557,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1136,Z4668,Z1136,Z1136⟩,⟨Z2012,Z5810,Z2012,Z2012⟩,⟨Z2778,(R Z6885 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z225 65),Z3760,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R u90 Z1354 90) u92 92),Z5024,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2238 107),Z6070,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2886,(R Z7324 u16 16),Z2886,Z2886⟩⟩,⟨⟨(R u43 Z519 43),Z4084,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u29 Z1588 29),(R Z5299 u79 79),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨Z2475,Z6352,Z2475,Z2475⟩,⟨(R u45 (R u29 Z3115 29) 45),(R Z7599 u40 40),(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4367 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1851,Z5676,Z1851,Z1851⟩,⟨(R u113 Z2616 113),Z6640,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3314,(R Z7826 u64 64),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3601,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1181 87),Z4708,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2078,Z5837,Z2078,Z2078⟩,⟨(R Z2809 u23 23),(R Z7003 u40 40),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u78 Z293 78),Z3811,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1385,Z5049,Z1385,Z1385⟩,⟨(R u45 Z2310 45),Z6136,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z2946,(R (R Z7353 u16 16) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R Z591 u16 16),(R (R Z4193 u22 22) u79 79),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1661,(R Z5452 u22 22),Z1661,Z1661⟩,⟨(R u113 Z2507 113),(R Z6428 u40 40),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3183,(R Z7667 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R u90 Z927 90),Z4510,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1884 u108 108),Z5698,(R Z1884 u108 108),(R Z1884 u108 108)⟩,⟨(R u84 Z2664 84),(R Z6698 u64 64),(R u84 Z2664 84),(R u84 Z2664 84)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3652,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u87 Z1197 87),(R Z4933 u79 79),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5871,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u87 Z2831 87),Z7110,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R (R u8 Z377 8) u16 16) u40 40),Z3837,(R (R (R u8 Z377 8) u16 16) u40 40),(R (R (R u8 Z377 8) u16 16) u40 40)⟩,⟨(R u29 Z1470 29),(R Z5249 u79 79),(R u29 Z1470 29),(R u29 Z1470 29)⟩,⟨(R u109 Z2327 109),Z6216,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u124 Z2986 124),(R (R Z7377 u16 16) u40 40),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z699 78),(R Z4232 u79 79),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1742,(R Z5480 u22 22),Z1742,Z1742⟩,⟨(R u49 Z2525 49),Z6484,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R Z3232 u64 64),(R (R Z7740 u64 64) u92 92),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u84 Z1018 84),Z4576,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1943,Z5764,Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R Z6770 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3506,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1093 u93 93),Z4630,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1985,Z5794,Z1985,Z1985⟩,⟨(R Z2759 u22 22),Z6856,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z182,Z3713,Z182,Z182⟩,⟨(R u90 Z1290 90),Z5000,(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u43 Z2218 43),(R Z6025 u64 64),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2873,(R Z7266 u40 40),Z2873,Z2873⟩⟩,⟨⟨(R u78 Z492 78),Z3884,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u90 Z1563 90),(R Z5281 u79 79),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6300,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R u107 Z3045 107),(R Z7473 u64 64),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4344 u22 22),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1792 43),(R Z5505 u22 22),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2576 49),(R Z6597 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨(R u124 Z3296 124),(R Z7796 u64 64),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3578,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1142,Z4676,Z1142,Z1142⟩,⟨(R Z2021 u40 40),Z5817,(R Z2021 u40 40),(R Z2021 u40 40)⟩,⟨Z2782,(R Z6900 u64 64),Z2782,Z2782⟩⟩,⟨⟨(R u65 Z239 65),Z3764,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R u90 Z1359 90) u92 92),Z5031,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u43 Z2243 43),(R Z6080 u40 40),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2892,(R (R Z7333 u16 16) u92 92),Z2892,Z2892⟩⟩,⟨⟨(R u107 Z542 107),Z4092,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u87 Z1607 87),(R Z5305 u79 79),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2483 u108 108),Z6372,(R Z2483 u108 108),(R Z2483 u108 108)⟩,⟨(R u109 Z3134 109),Z7608,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4478,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1860 u40 40),Z5682,(R Z1860 u40 40),(R Z1860 u40 40)⟩,⟨Z2634,(R Z6658 u40 40),Z2634,Z2634⟩,⟨Z3320,(R Z7834 u40 40),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3616,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1185 87),Z4720,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2086,Z5845,Z2086,Z2086⟩,⟨(R Z2813 u23 23),(R Z7015 u64 64),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u8 Z304 8),Z3818,(R u8 Z304 8),(R u8 Z304 8)⟩,⟨Z1400,Z5056,Z1400,Z1400⟩,⟨(R u109 Z2314 109),(R Z6148 u40 40),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R (R Z2970 u26 26) u60 60),(R (R (R Z7361 u16 16) u64 64) u92 92),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z602,(R Z4205 u79 79),Z602,Z602⟩,⟨(R Z1673 u92 92),(R Z5466 u22 22),(R Z1673 u92 92),(R Z1673 u92 92)⟩,⟨(R u113 Z2511 113),Z6444,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3189,(R Z7675 u40 40),Z3189,Z3189⟩⟩,⟨⟨(R (R Z959 u20 20) u23 23),Z4556,(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨(R Z1889 u108 108),Z5704,(R Z1889 u108 108),(R Z1889 u108 108)⟩,⟨(R u124 (R u84 Z2669 84) 124),(R Z6715 u16 16),(R u124 (R u84 Z2669 84) 124),(R u124 (R u84 Z2669 84) 124)⟩,Z3392⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3658,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u8 Z1221 8),(R Z4956 u22 22),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2175,Z5964,Z2175,Z2175⟩,⟨Z2840,(R Z7144 u64 64),Z2840,Z2840⟩⟩,⟨⟨(R u1 Z408 1),Z3849,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u29 Z1477 29),(R Z5253 u79 79),(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u45 Z2332 45),(R Z6240 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u90 Z2990 90),(R (R Z7384 u16 16) u40 40),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 Z705 78),(R Z4240 u79 79),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1756,(R Z5484 u22 22),Z1756,Z1756⟩,⟨(R u49 Z2529 49),Z6504,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3237,(R (R Z7765 u64 64) u92 92),Z3237,Z3237⟩⟩,⟨⟨(R u84 Z1025 84),Z4588,(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1961,Z5769,Z1961,Z1961⟩,⟨(R u113 Z2712 113),(R Z6775 u16 16),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3524,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1127,Z4644,Z1127,Z1127⟩,⟨Z1990,Z5798,Z1990,Z1990⟩,⟨Z2769,(R Z6868 u64 64),Z2769,Z2769⟩⟩,⟨⟨Z194,Z3724,Z194,Z194⟩,⟨(R u90 Z1340 90),Z5014,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2224 43),Z6036,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2878,(R (R Z7301 u16 16) u40 40),Z2878,Z2878⟩⟩,⟨⟨(R u90 Z499 90),Z3954,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u29 Z1573 29),(R Z5287 u79 79),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6316,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7535,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩,⟨⟨(R u78 Z815 78),(R Z4353 u22 22),(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u107 Z1818 107),Z5665,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2590 49),Z6604,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨(R u124 Z3301 124),(R Z7804 u40 40),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1146,Z4688,Z1146,Z1146⟩,⟨Z2032,Z5824,Z2032,Z2032⟩,⟨Z2786,(R Z6924 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z260 8),Z3773,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1364,Z5037,Z1364,Z1364⟩,⟨(R u43 Z2249 43),(R Z6098 u64 64),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z2916,(R (R Z7337 u16 16) u40 40),Z2916,Z2916⟩⟩,⟨⟨(R u107 Z558 107),Z4102,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1626,(R Z5312 u79 79),Z1626,Z1626⟩,⟨(R u49 Z2491 49),Z6384,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u109 Z3145 109),(R (R Z7646 u40 40) u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R (R Z906 u20 20) u22 22),Z4493,(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1866,Z5688,Z1866,Z1866⟩,⟨(R Z2651 u20 20),(R (R Z6670 u40 40) u64 64),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨Z3325,(R (R Z7841 u40 40) u64 64),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u87 Z1189 87),(R (R Z4922 u22 22) u79 79),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2096,Z5853,Z2096,Z2096⟩,⟨(R u87 Z2820 87),(R Z7033 u64 64),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u87 Z345 87),Z3825,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1410 u92 92),(R (R Z5214 u22 22) u79 79),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6166 u64 64),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 Z2975 124),(R Z7365 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z616 u92 92) u108 108),(R Z4214 u79 79),(R (R Z616 u92 92) u108 108),(R (R Z616 u92 92) u108 108)⟩,⟨Z1678,(R Z5471 u22 22),Z1678,Z1678⟩,⟨(R u113 Z2516 113),Z6464,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3205,(R Z7684 u64 64),Z3205,Z3205⟩⟩,⟨⟨(R u87 (R u84 Z969 84) 87),Z4564,(R u87 (R u84 Z969 84) 87),(R u87 (R u84 Z969 84) 87)⟩,⟨(R u45 Z1899 45),Z5755,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u84 Z2673 84),(R Z6732 u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩,Z3397⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3671,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1231 87),(R Z4960 u22 22),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2201,Z5980,Z2201,Z2201⟩,⟨Z2853,(R Z7159 u40 40),Z2853,Z2853⟩⟩,⟨⟨(R u65 Z446 65),Z3868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1491 29),(R Z5268 u79 79),(R u29 Z1491 29),(R u29 Z1491 29)⟩,⟨(R u109 Z2356 109),(R Z6252 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u43 Z3015 43),(R Z7388 u16 16),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u78 Z711 78),(R Z4251 u79 79),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨Z1771,(R Z5489 u22 22),Z1771,Z1771⟩,⟨(R u113 Z2549 113),(R Z6540 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3246,(R Z7776 u40 40),Z3246,Z3246⟩⟩,⟨⟨(R u84 Z1034 84),Z4602,(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨(R Z1966 u40 40),Z5774,(R Z1966 u40 40),(R Z1966 u40 40)⟩,⟨(R u113 Z2719 113),(R Z6800 u40 40),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1132,Z4652,Z1132,Z1132⟩,⟨Z1994,Z5805,Z1994,Z1994⟩,⟨Z2774,(R Z6872 u40 40),Z2774,Z2774⟩⟩,⟨⟨(R u1 Z207 1),Z3739,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1350 90),Z5019,(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2234 107),Z6052,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2882,(R (R Z7314 u16 16) u40 40),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z503 78),(R Z4063 u22 22),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1579,(R Z5293 u79 79),Z1579,Z1579⟩,⟨(R (R Z2457 u16 16) u40 40),Z6332,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,⟨(R u124 (R (R Z3104 u92 92) u108 108) 124),(R Z7553 u40 40),(R u124 (R (R Z3104 u92 92) u108 108) 124),(R u124 (R (R Z3104 u92 92) u108 108) 124)⟩⟩,⟨⟨(R (R Z828 u72 72) u79 79),(R Z4361 u22 22),(R (R Z828 u72 72) u79 79),(R (R Z828 u72 72) u79 79)⟩,⟨(R u107 Z1830 107),Z5670,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2604 113),Z6620,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3305,(R Z7816 u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3595,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z1177 87),Z4696,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2047,Z5830,Z2047,Z2047⟩,⟨Z2793,Z6974,Z2793,Z2793⟩⟩,⟨⟨Z283,Z3795,Z283,Z283⟩,⟨Z1371,Z5043,Z1371,Z1371⟩,⟨(R u45 Z2301 45),Z6116,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u113 Z2930 113),(R (R Z7342 u16 16) u64 64),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z586 u16 16),Z4114,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R Z1646 u16 16),(R Z5447 u22 22),(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2500 49),Z6404,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨(R Z3179 u64 64),(R Z7659 u64 64),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u84 Z921 84),Z4498,(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1875,Z5693,Z1875,Z1875⟩,⟨(R u124 Z2659 124),Z6684,(R u124 Z2659 124),(R u124 Z2659 124)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3637,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1193 87),(R Z4929 u79 79),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R Z2100 u72 72),Z5862,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2827,(R Z7060 u16 16),Z2827,Z2827⟩⟩,⟨⟨(R u8 Z359 8),Z3829,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R Z5218 u22 22) u79 79),(R (R (R Z1437 u20 20) u26 26) u60 60),(R (R (R Z1437 u20 20) u26 26) u60 60)⟩,⟨(R u109 Z2323 109),Z6188,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u90 Z2982 90),(R (R Z7371 u16 16) u40 40),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),(R Z4222 u79 79),(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5475 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2521 113),(R Z6470 u40 40),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3209,Z7708,Z3209,Z3209⟩⟩,⟨⟨(R u87 Z980 87),Z4572,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1925 109),Z5760,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2687 49),(R Z6758 u40 40),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3682,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨(R u84 Z1238 84),(R Z4965 u22 22),(R u84 Z1238 84),(R u84 Z1238 84)⟩,⟨(R Z2205 u108 108),(R Z6005 u40 40),(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R (R Z2865 u40 40) u64 64),(R Z7169 u64 64),(R (R Z2865 u40 40) u64 64),(R (R Z2865 u40 40) u64 64)⟩⟩,⟨⟨Z474,Z3876,Z474,Z474⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5272 u79 79),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 Z2360 109),(R Z6264 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7394 u16 16) u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u78 Z717 78),(R Z4323 u22 22),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨Z1775,(R Z5494 u22 22),Z1775,Z1775⟩,⟨(R u113 Z2553 113),(R (R Z6568 u64 64) u92 92),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3261,(R Z7783 u40 40),Z3261,Z3261⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),Z4608,(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1973,Z5779,Z1973,Z1973⟩,⟨Z2734,(R Z6823 u40 40),Z2734,Z2734⟩,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3501,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1071 87),Z4620,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1982,Z5788,Z1982,Z1982⟩,⟨Z2751,(R Z6850 u40 40),Z2751,Z2751⟩⟩,⟨⟨Z176,Z3707,Z176,Z176⟩,⟨(R Z1278 u26 26),Z4996,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R u43 Z2214 43),Z6016,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2870,(R Z7237 u64 64),Z2870,Z2870⟩⟩,⟨⟨(R u78 Z486 78),Z3881,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨Z1560,(R Z5278 u79 79),Z1560,Z1560⟩,⟨(R u109 (R u78 Z2365 78) 109),(R (R Z6289 u16 16) u64 64),(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u107 Z3041 107),Z7457,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u78 Z722 78),(R Z4332 u22 22),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨Z1782,(R Z5501 u22 22),Z1782,Z1782⟩,⟨(R u113 Z2558 113),Z6586,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3293,Z7792,Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3559,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1137,Z4669,Z1137,Z1137⟩,⟨(R Z2017 u40 40),Z5812,(R Z2017 u40 40),(R Z2017 u40 40)⟩,⟨Z2779,Z6892,Z2779,Z2779⟩⟩,⟨⟨(R u65 Z226 65),Z3761,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R u90 Z1355 90) u92 92),Z5027,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2239 107),Z6072,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2888,(R (R Z7326 u16 16) u40 40),Z2888,Z2888⟩⟩,⟨⟨(R u43 Z522 43),Z4086,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1591,(R Z5301 u79 79),Z1591,Z1591⟩,⟨Z2476,Z6356,Z2476,Z2476⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7601,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4368 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1853,Z5678,Z1853,Z1853⟩,⟨(R u113 Z2617 113),Z6648,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3317,(R Z7829 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3613,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1182 87),Z4714,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2080,Z5841,Z2080,Z2080⟩,⟨(R Z2810 u23 23),Z7005,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z296 u72 72),Z3813,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1397,Z5050,Z1397,Z1397⟩,⟨(R u45 Z2311 45),Z6140,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z2952,(R (R Z7354 u16 16) u92 92),Z2952,Z2952⟩⟩,⟨⟨Z592,(R (R Z4194 u22 22) u79 79),Z592,Z592⟩,⟨Z1667,(R Z5453 u22 22),Z1667,Z1667⟩,⟨(R u113 Z2508 113),Z6432,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3184 u64 64),(R Z7672 u64 64),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z936,Z4511,Z936,Z936⟩,⟨(R Z1885 u108 108),Z5700,(R Z1885 u108 108),(R Z1885 u108 108)⟩,⟨(R u124 Z2665 124),(R Z6700 u64 64),(R u124 Z2665 124),(R u124 Z2665 124)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3653,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u87 Z1198 87),(R Z4935 u79 79),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5906,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2832 87),(R Z7112 u40 40),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R (R (R u8 Z378 8) u16 16) u40 40),Z3842,(R (R (R u8 Z378 8) u16 16) u40 40),(R (R (R u8 Z378 8) u16 16) u40 40)⟩,⟨(R u29 Z1471 29),(R Z5250 u79 79),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u109 Z2328 109),Z6220,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u124 (R u90 Z2987 90) 124),(R Z7379 u16 16),(R u124 (R u90 Z2987 90) 124),(R u124 (R u90 Z2987 90) 124)⟩⟩,⟨⟨(R u78 Z700 78),(R Z4234 u79 79),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1748,(R Z5481 u22 22),Z1748,Z1748⟩,⟨(R u49 Z2526 49),Z6488,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R Z3234 u64 64),(R (R Z7748 u40 40) u92 92),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u84 Z1019 84),Z4582,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1949,Z5766,Z1949,Z1949⟩,⟨(R u49 Z2699 49),(R Z6771 u16 16),(R u49 Z2699 49),(R u49 Z2699 49)⟩,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3517,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1122,Z4632,Z1122,Z1122⟩,⟨Z1986,Z5795,Z1986,Z1986⟩,⟨Z2762,(R Z6857 u40 40),Z2762,Z2762⟩⟩,⟨⟨(R u84 Z183 84),Z3716,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R Z1306 u93 93),Z5001,(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u43 Z2221 43),(R Z6026 u64 64),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2874,(R Z7279 u40 40),Z2874,Z2874⟩⟩,⟨⟨(R u78 Z496 78),Z3885,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5283 u79 79),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6304,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R u124 Z3079 124),(R Z7475 u40 40),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z748 u16 16),(R Z4346 u22 22),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1793 43),(R Z5508 u22 22),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2579 49),(R Z6598 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨(R u124 Z3297 124),(R Z7797 u40 40),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨Z35,Z3581,Z35,Z35⟩,⟨Z1143,Z4678,Z1143,Z1143⟩,⟨Z2022,Z5818,Z2022,Z2022⟩,⟨Z2783,(R Z6917 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z244,Z3765,Z244,Z244⟩,⟨Z1360,Z5032,Z1360,Z1360⟩,⟨(R u43 Z2244 43),Z6084,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2893,(R Z7334 u16 16),Z2893,Z2893⟩⟩,⟨⟨(R u107 Z547 107),Z4094,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u87 Z1616 87),(R Z5306 u79 79),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R Z2484 u108 108),Z6376,(R Z2484 u108 108),(R Z2484 u108 108)⟩,⟨(R u109 Z3137 109),(R Z7611 u64 64),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z883,Z4480,Z883,Z883⟩,⟨(R Z1862 u40 40),Z5683,(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨Z2640,(R Z6660 u40 40),Z2640,Z2640⟩,⟨Z3321,(R (R Z7836 u40 40) u64 64),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3617,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1186 87),Z4729,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2087,Z5848,Z2087,Z2087⟩,⟨Z2815,(R Z7023 u40 40),Z2815,Z2815⟩⟩,⟨⟨(R u8 Z305 8),Z3820,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R Z1407 u92 92),(R (R Z5210 u22 22) u79 79),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2315 109),Z6152,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z2971 u26 26),(R Z7362 u16 16),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4206 u79 79),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R Z1674 u92 92),(R Z5467 u22 22),(R Z1674 u92 92),(R Z1674 u92 92)⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3195,(R Z7676 u40 40),Z3195,Z3195⟩⟩,⟨⟨(R Z960 u20 20),Z4558,(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1890,Z5707,Z1890,Z1890⟩,⟨(R u84 Z2670 84),Z6723,(R u84 Z2670 84),(R u84 Z2670 84)⟩,Z3393⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3665,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R (R Z1223 u20 20) u22 22) u23 23),(R Z4957 u22 22),(R (R (R Z1223 u20 20) u22 22) u23 23),(R (R (R Z1223 u20 20) u22 22) u23 23)⟩,⟨Z2176,(R Z5968 u16 16),Z2176,Z2176⟩,⟨Z2841,(R Z7146 u40 40),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),Z3854,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1481 29),(R Z5254 u79 79),(R u29 Z1481 29),(R u29 Z1481 29)⟩,⟨(R u45 Z2334 45),(R Z6244 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u90 Z2991 90),(R (R Z7385 u16 16) u40 40),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 Z708 78),(R Z4246 u79 79),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1768,(R Z5486 u22 22),Z1768,Z1768⟩,⟨(R u49 Z2530 49),Z6508,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3238,(R Z7770 u40 40),Z3238,Z3238⟩⟩,⟨⟨(R u84 Z1027 84),Z4592,(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1962,Z5770,Z1962,Z1962⟩,⟨(R u113 Z2713 113),(R Z6776 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1128,Z4645,Z1128,Z1128⟩,⟨Z1991,Z5800,Z1991,Z1991⟩,⟨Z2770,(R Z6869 u40 40),Z2770,Z2770⟩⟩,⟨⟨(R u1 Z195 1),Z3733,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u90 Z1341 90),Z5015,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2225 43),(R Z6040 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2879,(R (R Z7306 u16 16) u64 64),Z2879,Z2879⟩⟩,⟨⟨Z500,(R Z4054 u79 79),Z500,Z500⟩,⟨(R u29 Z1575 29),(R Z5288 u79 79),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6320,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R u124 (R (R Z3101 u92 92) u108 108) 124),(R Z7538 u64 64),(R u124 (R (R Z3101 u92 92) u108 108) 124),(R u124 (R (R Z3101 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u78 Z816 78),(R Z4354 u22 22),(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u107 Z1819 107),Z5666,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),(R Z6608 u40 40),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨(R u124 Z3302 124),(R Z7805 u40 40),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3587,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1147,Z4690,Z1147,Z1147⟩,⟨Z2043,Z5826,Z2043,Z2043⟩,⟨Z2787,(R (R Z6926 u16 16) u40 40),Z2787,Z2787⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3774,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1365,Z5040,Z1365,Z1365⟩,⟨(R u43 Z2251 43),(R Z6100 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u113 Z2921 113),(R Z7338 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z559 u79 79),Z4104,(R Z559 u79 79),(R Z559 u79 79)⟩,⟨Z1627,(R Z5444 u22 22),Z1627,Z1627⟩,⟨(R u49 Z2495 49),Z6388,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3153 u93 93),(R (R Z7651 u64 64) u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R (R Z907 u20 20) u26 26),Z4494,(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,⟨Z1867,Z5689,Z1867,Z1867⟩,⟨(R (R Z2652 u20 20) u60 60),(R (R Z6672 u40 40) u64 64),(R (R Z2652 u20 20) u60 60),(R (R Z2652 u20 20) u60 60)⟩,⟨Z3327,(R Z7845 u64 64),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u87 Z1190 87),(R Z4925 u79 79),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z2097 u72 72),Z5856,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2821,(R Z7035 u64 64),Z2821,Z2821⟩⟩,⟨⟨(R (R Z348 u72 72) u79 79),Z3826,(R (R Z348 u72 72) u79 79),(R (R Z348 u72 72) u79 79)⟩,⟨(R Z1411 u92 92),(R (R Z5215 u22 22) u79 79),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6168 u64 64),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R u90 Z2976 90) 124),(R Z7366 u16 16),(R u124 (R u90 Z2976 90) 124),(R u124 (R u90 Z2976 90) 124)⟩⟩,⟨⟨(R (R Z617 u92 92) u108 108),(R Z4216 u79 79),(R (R Z617 u92 92) u108 108),(R (R Z617 u92 92) u108 108)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5472 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2517 113),Z6466,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3206,(R Z7686 u64 64),Z3206,Z3206⟩⟩,⟨⟨(R u84 Z970 84),Z4566,(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1913,Z5756,Z1913,Z1913⟩,⟨(R u124 (R u84 Z2674 84) 124),Z6740,(R u124 (R u84 Z2674 84) 124),(R u124 (R u84 Z2674 84) 124)⟩,Z3399⟩⟩,⟨⟨⟨Z139,Z3672,Z139,Z139⟩,⟨(R u87 (R u84 Z1232 84) 87),(R Z4961 u22 22),(R u87 (R u84 Z1232 84) 87),(R u87 (R u84 Z1232 84) 87)⟩,⟨(R Z2202 u108 108),Z5984,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨(R (R Z2861 u40 40) u64 64),(R Z7160 u40 40),(R (R Z2861 u40 40) u64 64),(R (R Z2861 u40 40) u64 64)⟩⟩,⟨⟨Z455,Z3873,Z455,Z455⟩,⟨(R u29 Z1492 29),(R Z5269 u79 79),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u109 Z2357 109),(R (R Z6256 u16 16) u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R u43 Z3016 43),(R Z7389 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z712 78),(R Z4252 u79 79),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨Z1772,(R Z5490 u22 22),Z1772,Z1772⟩,⟨(R u113 Z2550 113),(R (R Z6548 u40 40) u92 92),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3252,Z7778,Z3252,Z3252⟩⟩,⟨⟨(R (R u84 Z1036 84) u92 92),Z4604,(R (R u84 Z1036 84) u92 92),(R (R u84 Z1036 84) u92 92)⟩,⟨(R Z1967 u40 40),Z5775,(R Z1967 u40 40),(R Z1967 u40 40)⟩,⟨(R u113 Z2720 113),(R Z6812 u40 40),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3551,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1133,Z4656,Z1133,Z1133⟩,⟨Z1995,Z5806,Z1995,Z1995⟩,⟨Z2775,(R (R Z6873 u40 40) u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u1 Z211 1),Z3756,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1351 90),Z5020,(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2235 107),Z6056,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2883,(R Z7316 u16 16),Z2883,Z2883⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R Z4064 u22 22),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1582,(R Z5296 u79 79),Z1582,Z1582⟩,⟨(R (R Z2458 u16 16) u64 64),Z6336,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3105,(R Z7572 u40 40),Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4363 u22 22),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1833,Z5671,Z1833,Z1833⟩,⟨(R u113 Z2612 113),(R Z6626 u64 64),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨(R u124 Z3307 124),(R Z7819 u40 40),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3596,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1178 87),Z4702,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2048,Z5831,Z2048,Z2048⟩,⟨Z2795,(R Z6976 u40 40),Z2795,Z2795⟩⟩,⟨⟨(R u78 Z290 78),Z3799,(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1377,Z5045,Z1377,Z1377⟩,⟨(R u45 Z2307 45),Z6120,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u113 Z2934 113),(R Z7344 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z587 u16 16),Z4116,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5448 u22 22),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u49 Z2501 49),(R Z6412 u92 92),(R u49 Z2501 49),(R u49 Z2501 49)⟩,⟨(R Z3180 u64 64),(R Z7661 u40 40),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z923 84) 90),Z4500,(R u90 (R u84 Z923 84) 90),(R u90 (R u84 Z923 84) 90)⟩,⟨Z1876,Z5694,Z1876,Z1876⟩,⟨(R u84 Z2661 84),Z6692,(R u84 Z2661 84),(R u84 Z2661 84)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u87 Z1194 87),(R Z4930 u79 79),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R Z2101 u72 72),Z5864,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨(R u87 Z2828 87),(R (R Z7062 u16 16) u40 40),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨(R u8 Z365 8),Z3830,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u29 Z1467 29),(R (R Z5220 u22 22) u79 79),(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u109 Z2324 109),Z6204,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u124 Z2983 124),(R Z7373 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R Z4224 u79 79),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5476 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2522,(R Z6472 u40 40),Z2522,Z2522⟩,⟨Z3210,(R Z7711 u64 64),Z3210,Z3210⟩⟩,⟨⟨(R u87 Z981 87),Z4573,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u109 Z1930 109),Z5761,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2688 49),(R Z6764 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3417⟩⟩,⟨⟨⟨Z156,Z3683,Z156,Z156⟩,⟨(R u84 Z1240 84),Z4992,(R u84 Z1240 84),(R u84 Z1240 84)⟩,⟨Z2206,(R Z6006 u40 40),Z2206,Z2206⟩,⟨(R (R Z2866 u40 40) u64 64),(R Z7176 u16 16),(R (R Z2866 u40 40) u64 64),(R (R Z2866 u40 40) u64 64)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3877,(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R u90 Z1556 90),(R Z5273 u79 79),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2361 109),(R Z6266 u16 16),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R Z7428 u40 40),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u78 Z718 78),(R Z4324 u22 22),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1778,(R Z5495 u22 22),Z1778,Z1778⟩,⟨(R u113 Z2554 113),Z6572,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3262,(R (R Z7786 u40 40) u64 64),Z3262,Z3262⟩⟩,⟨⟨(R (R u84 Z1040 84) u92 92),Z4614,(R (R u84 Z1040 84) u92 92),(R (R u84 Z1040 84) u92 92)⟩,⟨Z1975,Z5781,Z1975,Z1975⟩,⟨Z2736,(R Z6828 u64 64),Z2736,Z2736⟩,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3503,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1072 87),Z4626,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1983,Z5790,Z1983,Z1983⟩,⟨(R Z2756 u22 22),Z6852,(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u84 Z177 84),Z3708,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u90 Z1283 90),Z4997,(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u43 Z2216 43),Z6020,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2871,Z7261,Z2871,Z2871⟩⟩,⟨⟨(R u90 Z488 90),Z3882,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u78 Z1561 78),(R Z5279 u79 79),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2382,(R (R Z6292 u16 16) u64 64),Z2382,Z2382⟩,⟨(R u107 Z3042 107),(R Z7460 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u78 Z723 78),(R Z4334 u22 22),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨Z1784,(R Z5502 u22 22),Z1784,Z1784⟩,⟨Z2574,Z6588,Z2574,Z2574⟩,⟨Z3294,(R Z7793 u64 64),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3572,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,Z4671,Z1140,Z1140⟩,⟨(R Z2018 u40 40),Z5813,(R Z2018 u40 40),(R Z2018 u40 40)⟩,⟨Z2780,Z6893,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z227 65),Z3762,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u90 Z1356 90) u92 92),Z5028,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u107 Z2240 107),Z6076,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2889,(R Z7328 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u43 Z525 43),Z4088,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1603 87),(R Z5302 u79 79),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨Z2481,(R Z6364 u92 92),Z2481,Z2481⟩,⟨(R u45 (R u29 Z3124 29) 45),(R Z7604 u64 64),(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4474,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R Z1858 u40 40),Z5679,(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨Z2626,(R Z6650 u64 64),Z2626,Z2626⟩,⟨Z3318,(R Z7831 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3614,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1183 87),Z4716,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2081,Z5842,Z2081,Z2081⟩,⟨(R Z2811 u23 23),(R Z7008 u64 64),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z300,Z3816,Z300,Z300⟩,⟨Z1398,Z5052,Z1398,Z1398⟩,⟨(R u45 Z2312 45),Z6144,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z2963,(R (R (R Z7356 u16 16) u40 40) u92 92),Z2963,Z2963⟩⟩,⟨⟨Z593,(R (R Z4195 u22 22) u79 79),Z593,Z593⟩,⟨Z1671,(R Z5464 u22 22),Z1671,Z1671⟩,⟨(R u113 Z2509 113),Z6436,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3185,(R Z7673 u40 40),Z3185,Z3185⟩⟩,⟨⟨(R (R Z957 u20 20) u23 23),Z4512,(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨(R Z1887 u108 108),Z5701,(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨(R u84 Z2667 84),(R Z6708 u64 64),(R u84 Z2667 84),(R u84 Z2667 84)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3654,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1199 87),(R Z4936 u79 79),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5956,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u87 Z2833 87),(R Z7117 u64 64),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R (R u8 Z379 8) u16 16) u40 40),Z3843,(R (R (R u8 Z379 8) u16 16) u40 40),(R (R (R u8 Z379 8) u16 16) u40 40)⟩,⟨(R u29 Z1473 29),(R Z5251 u79 79),(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u45 Z2330 45),(R Z6232 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u124 (R u90 Z2988 90) 124),(R (R Z7382 u16 16) u64 64),(R u124 (R u90 Z2988 90) 124),(R u124 (R u90 Z2988 90) 124)⟩⟩,⟨⟨(R u78 Z702 78),(R Z4236 u79 79),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1754,(R Z5482 u22 22),Z1754,Z1754⟩,⟨(R u49 Z2527 49),(R Z6490 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R Z3235 u64 64),(R (R Z7753 u64 64) u92 92),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R u84 Z1021 84),Z4584,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1950,Z5767,Z1950,Z1950⟩,⟨(R u49 Z2700 49),(R Z6772 u16 16),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3519,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1124,Z4636,Z1124,Z1124⟩,⟨Z1988,Z5796,Z1988,Z1988⟩,⟨Z2764,(R Z6862 u64 64),Z2764,Z2764⟩⟩,⟨⟨(R u84 Z187 84),Z3719,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u90 Z1338 90),Z5012,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2222 43),(R Z6028 u64 64),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2876,(R Z7295 u16 16),Z2876,Z2876⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3886,(R u90 (R u78 Z497 78) 90),(R u90 (R u78 Z497 78) 90)⟩,⟨(R u78 Z1565 78),(R Z5284 u79 79),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6308,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R u124 Z3083 124),(R Z7506 u40 40),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4350 u22 22),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1807,Z5663,Z1807,Z1807⟩,⟨(R u49 Z2587 49),(R Z6599 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3298,Z7799,Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3582,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1144,Z4680,Z1144,Z1144⟩,⟨Z2025,Z5822,Z2025,Z2025⟩,⟨Z2784,(R Z6918 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z247,Z3767,Z247,Z247⟩,⟨Z1361,Z5034,Z1361,Z1361⟩,⟨(R u43 Z2246 43),Z6092,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u49 Z2898 49),(R Z7335 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u107 Z548 107),Z4096,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1621 u79 79) u93 93),(R Z5308 u79 79),(R (R Z1621 u79 79) u93 93),(R (R Z1621 u79 79) u93 93)⟩,⟨(R Z2486 u108 108),(R Z6378 u40 40),(R Z2486 u108 108),(R Z2486 u108 108)⟩,⟨(R u109 Z3139 109),(R (R Z7622 u40 40) u64 64),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R (R Z904 u20 20) u22 22) u26 26),Z4486,(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨(R Z1863 u40 40),Z5685,(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R Z2649 u60 60),(R Z6662 u40 40),(R Z2649 u60 60),(R Z2649 u60 60)⟩,⟨Z3322,(R Z7837 u40 40),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3618,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1187 87),Z4731,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2089,Z5849,Z2089,Z2089⟩,⟨(R u87 Z2817 87),(R (R Z7026 u40 40) u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u8 Z309 8),Z3821,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R Z1408 u92 92),(R (R Z5212 u22 22) u79 79),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u109 Z2316 109),Z6156,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R (R Z2972 u26 26) u60 60),(R Z7363 u16 16),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R Z4207 u79 79),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1675,(R Z5468 u22 22),Z1675,Z1675⟩,⟨(R u113 Z2513 113),(R Z6456 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3197,(R (R Z7677 u40 40) u64 64),Z3197,Z3197⟩⟩,⟨⟨(R u87 (R u84 Z967 84) 87),Z4560,(R u87 (R u84 Z967 84) 87),(R u87 (R u84 Z967 84) 87)⟩,⟨(R u45 Z1892 45),Z5753,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2671 124),(R Z6725 u40 40),(R u124 Z2671 124),(R u124 Z2671 124)⟩,Z3394⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3668,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u87 (R u84 Z1228 84) 87),(R Z4958 u22 22),(R u87 (R u84 Z1228 84) 87),(R u87 (R u84 Z1228 84) 87)⟩,⟨Z2177,Z5972,Z2177,Z2177⟩,⟨Z2844,(R Z7151 u64 64),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z434 65),Z3861,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1489 29),(R Z5256 u79 79),(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u45 Z2335 45),(R Z6246 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z2999,(R (R Z7386 u16 16) u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u78 Z709 78),(R Z4248 u79 79),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1769,(R Z5487 u22 22),Z1769,Z1769⟩,⟨(R u49 Z2531 49),Z6524,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3239,Z7772,Z3239,Z3239⟩⟩,⟨⟨(R u84 Z1028 84),Z4594,(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨(R Z1964 u40 40),Z5772,(R Z1964 u40 40),(R Z1964 u40 40)⟩,⟨(R u113 Z2714 113),(R (R Z6778 u16 16) u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1129,Z4647,Z1129,Z1129⟩,⟨Z1992,Z5801,Z1992,Z1992⟩,⟨Z2771,(R Z6870 u40 40),Z2771,Z2771⟩⟩,⟨⟨(R u1 Z200 1),Z3735,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1342 90),Z5016,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2232 107),Z6044,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2880,(R Z7308 u16 16),Z2880,Z2880⟩⟩,⟨⟨(R u90 Z501 90),(R Z4056 u79 79),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u29 Z1576 29),(R Z5290 u79 79),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨Z2435,(R Z6326 u40 40),Z2435,Z2435⟩,⟨(R u124 (R (R Z3102 u92 92) u108 108) 124),(R Z7540 u40 40),(R u124 (R (R Z3102 u92 92) u108 108) 124),(R u124 (R (R Z3102 u92 92) u108 108) 124)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4355 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨(R u107 Z1827 107),Z5667,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2602 113),Z6612,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨(R u124 Z3303 124),(R (R Z7807 u40 40) u64 64),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3589,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z1175 87),Z4692,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2044,Z5827,Z2044,Z2044⟩,⟨Z2789,(R Z6929 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u78 Z281 78),Z3793,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1368,Z5041,Z1368,Z1368⟩,⟨(R u45 Z2299 45),(R Z6108 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u113 Z2924 113),(R Z7339 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z565,Z4106,Z565,Z565⟩,⟨Z1630,(R Z5445 u22 22),Z1630,Z1630⟩,⟨(R u49 Z2496 49),Z6392,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3158,(R Z7654 u40 40),Z3158,Z3158⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4495,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1870,Z5691,Z1870,Z1870⟩,⟨(R (R Z2653 u20 20) u60 60),Z6676,(R (R Z2653 u20 20) u60 60),(R (R Z2653 u20 20) u60 60)⟩,⟨Z3328,(R Z7847 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z87,Z3633,Z87,Z87⟩,⟨(R u87 Z1191 87),(R Z4927 u79 79),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z2098 u72 72),Z5858,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2822 87),(R Z7053 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u8 Z354 8),Z3827,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨Z1419,(R (R Z5216 u22 22) u79 79),Z1419,Z1419⟩,⟨(R u109 Z2321 109),(R Z6172 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z2978,(R Z7367 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z618,(R Z4218 u79 79),Z618,Z618⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5473 u22 22),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2518 113),Z6468,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3207,Z7701,Z3207,Z3207⟩⟩,⟨⟨(R u84 Z971 84),Z4568,(R u84 Z971 84),(R u84 Z971 84)⟩,⟨(R u109 Z1918 109),Z5757,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2681,(R Z6742 u40 40),Z2681,Z2681⟩,Z3412⟩⟩,⟨⟨⟨Z141,Z3675,Z141,Z141⟩,⟨(R u87 (R u84 Z1234 84) 87),(R Z4962 u22 22),(R u87 (R u84 Z1234 84) 87),(R u87 (R u84 Z1234 84) 87)⟩,⟨(R Z2203 u108 108),Z5996,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z2863 u40 40),(R (R Z7162 u40 40) u64 64),(R Z2863 u40 40),(R Z2863 u40 40)⟩⟩,⟨⟨Z459,Z3874,Z459,Z459⟩,⟨Z1519,(R Z5270 u79 79),Z1519,Z1519⟩,⟨(R u109 Z2358 109),(R Z6258 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R u43 Z3018 43),(R (R Z7391 u16 16) u64 64),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z714 78),(R Z4321 u22 22),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1773,(R Z5492 u22 22),Z1773,Z1773⟩,⟨(R u113 Z2551 113),(R Z6552 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3258,(R Z7781 u64 64),Z3258,Z3258⟩⟩,⟨⟨(R (R u84 Z1037 84) u92 92),Z4605,(R (R u84 Z1037 84) u92 92),(R (R u84 Z1037 84) u92 92)⟩,⟨(R Z1969 u40 40),Z5777,(R Z1969 u40 40),(R Z1969 u40 40)⟩,⟨(R u113 Z2725 113),Z6821,(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3553,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1134,Z4660,Z1134,Z1134⟩,⟨Z1996,Z5807,Z1996,Z1996⟩,⟨Z2776,(R Z6880 u64 64),Z2776,Z2776⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1352 90),Z5022,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2236 107),(R Z6064 u92 92),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2884,(R Z7321 u16 16),Z2884,Z2884⟩⟩,⟨⟨(R u90 Z505 90),Z4076,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u29 Z1584 29),(R Z5297 u79 79),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6340,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,⟨(R u45 Z3108 45),Z7584,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4365 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1837,Z5673,Z1837,Z1837⟩,⟨(R u113 Z2613 113),(R Z6628 u64 64),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨(R u124 Z3308 124),(R Z7820 u40 40),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3598,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1179 87),Z4704,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2076,Z5833,Z2076,Z2076⟩,⟨Z2801,(R Z6981 u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u78 Z291 78),Z3800,(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1383,Z5046,Z1383,Z1383⟩,⟨(R u45 Z2308 45),Z6124,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u113 Z2937 113),(R Z7345 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z588 u16 16),Z4118,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5449 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2505 49),Z6420,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3181 u64 64),Z7663,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u90 (R u84 Z924 84) 90),Z4508,(R u90 (R u84 Z924 84) 90),(R u90 (R u84 Z924 84) 90)⟩,⟨Z1879,Z5696,Z1879,Z1879⟩,⟨(R u124 Z2662 124),Z6696,(R u124 Z2662 124),(R u124 Z2662 124)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u87 Z1195 87),(R Z4931 u79 79),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5865,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u87 Z2829 87),(R Z7064 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3831,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨(R u29 Z1468 29),(R (R Z5221 u22 22) u79 79),(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u109 Z2325 109),Z6208,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u124 Z2984 124),(R Z7374 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R Z4226 u79 79),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5477 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2523 49),Z6476,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3211,(R (R Z7735 u40 40) u92 92),Z3211,Z3211⟩⟩,⟨⟨Z982,Z4574,Z982,Z982⟩,⟨(R u109 Z1931 109),Z5762,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2692 49),(R Z6765 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3432⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3684,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1242,Z4993,Z1242,Z1242⟩,⟨(R u43 Z2210 43),(R Z6007 u40 40),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2867,(R (R Z7182 u16 16) u40 40),Z2867,Z2867⟩⟩,⟨⟨(R Z481 u14 14),Z3878,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5275 u79 79),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (R Z6270 u16 16) u40 40),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7433 u64 64),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u78 Z719 78),(R Z4329 u22 22),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨Z1779,(R Z5497 u22 22),Z1779,Z1779⟩,⟨(R u113 Z2555 113),Z6576,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3263,Z7787,Z3263,Z3263⟩⟩,⟨⟨(R (R u84 Z1041 84) u92 92),Z4615,(R (R u84 Z1041 84) u92 92),(R (R u84 Z1041 84) u92 92)⟩,⟨Z1979,Z5782,Z1979,Z1979⟩,⟨Z2745,(R Z6833 u40 40),Z2745,Z2745⟩,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3505,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u87 Z1084 87),Z4628,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z1984,Z5792,Z1984,Z1984⟩,⟨(R Z2757 u22 22),(R Z6855 u64 64),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u84 Z181 84),Z3710,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u90 Z1284 90),Z4998,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R u43 Z2217 43),Z6024,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2872,(R Z7264 u64 64),Z2872,Z2872⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3883,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5280 u79 79),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6296,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R u107 Z3044 107),(R Z7462 u40 40),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4336 u22 22),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u43 Z1789 43),(R Z5504 u22 22),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2575,Z6592,Z2575,Z2575⟩,⟨(R u124 Z3295 124),(R Z7795 u64 64),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3575,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,Z4672,Z1141,Z1141⟩,⟨(R Z2020 u40 40),Z5816,(R Z2020 u40 40),(R Z2020 u40 40)⟩,⟨Z2781,(R Z6895 u40 40),Z2781,Z2781⟩⟩,⟨⟨(R u65 Z232 65),Z3763,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1358 90),Z5030,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R (R u107 Z2241 107) u108 108),(R Z6078 u40 40),(R (R u107 Z2241 107) u108 108),(R (R u107 Z2241 107) u108 108)⟩,⟨Z2891,(R (R Z7331 u16 16) u64 64),Z2891,Z2891⟩⟩,⟨⟨(R u43 Z531 43),Z4090,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1605,(R Z5303 u79 79),Z1605,Z1605⟩,⟨(R Z2482 u108 108),Z6368,(R Z2482 u108 108),(R Z2482 u108 108)⟩,⟨(R u45 (R u29 Z3125 29) 45),(R Z7606 u40 40),(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4476,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1859 u40 40),Z5681,(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨Z2628,(R Z6657 u40 40),Z2628,Z2628⟩,⟨Z3319,(R Z7833 u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3615,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1184 87),Z4718,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2083,Z5843,Z2083,Z2083⟩,⟨(R Z2812 u23 23),(R Z7010 u40 40),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u8 Z302 8),Z3817,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨Z1399,Z5053,Z1399,Z1399⟩,⟨(R u109 Z2313 109),(R Z6146 u40 40),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R (R Z2968 u26 26) u60 60),(R (R Z7358 u16 16) u92 92),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z596,(R (R Z4196 u22 22) u79 79),Z596,Z596⟩,⟨(R Z1672 u92 92),(R Z5465 u22 22),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2510 113),Z6440,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3186,(R Z7674 u40 40),Z3186,Z3186⟩⟩,⟨⟨(R (R Z958 u20 20) u23 23),Z4554,(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨(R Z1888 u108 108),Z5703,(R Z1888 u108 108),(R Z1888 u108 108)⟩,⟨(R u124 Z2668 124),(R Z6712 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3656,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1201,(R Z4954 u22 22),Z1201,Z1201⟩,⟨Z2155,Z5960,Z2155,Z2155⟩,⟨Z2834,Z7141,Z2834,Z2834⟩⟩,⟨⟨Z406,Z3847,Z406,Z406⟩,⟨(R u29 Z1475 29),(R Z5252 u79 79),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u45 Z2331 45),(R Z6236 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z2989,(R (R Z7383 u16 16) u40 40),Z2989,Z2989⟩⟩,⟨⟨(R u78 Z703 78),(R Z4238 u79 79),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1755,(R Z5483 u22 22),Z1755,Z1755⟩,⟨(R u49 Z2528 49),(R Z6492 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R Z3236 u64 64),(R (R Z7755 u40 40) u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u84 Z1022 84),Z4586,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1960,Z5768,Z1960,Z1960⟩,⟨(R u113 Z2708 113),(R (R Z6773 u16 16) u40 40),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3521,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1125,Z4642,Z1125,Z1125⟩,⟨Z1989,Z5797,Z1989,Z1989⟩,⟨Z2768,(R Z6863 u40 40),Z2768,Z2768⟩⟩,⟨⟨(R Z189 u72 72),Z3722,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u90 Z1339 90),Z5013,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2223 43),Z6032,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2877,(R Z7298 u16 16),Z2877,Z2877⟩⟩,⟨⟨(R u78 Z498 78),(R Z3906 u79 79),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1572,(R Z5286 u79 79),Z1572,Z1572⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6312 u92 92),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R u124 Z3089 124),(R Z7511 u64 64),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z750,(R Z4352 u22 22),Z750,Z750⟩,⟨(R u107 Z1815 107),Z5664,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2588 49),(R Z6600 u64 64),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3299,(R Z7802 u64 64),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3583,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1145,Z4686,Z1145,Z1145⟩,⟨Z2029,Z5823,Z2029,Z2029⟩,⟨Z2785,(R Z6920 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u8 Z251 8),Z3771,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1362,Z5035,Z1362,Z1362⟩,⟨(R u43 Z2247 43),Z6096,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u49 Z2902 49),(R Z7336 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z554 107),Z4100,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1625,(R Z5309 u79 79),Z1625,Z1625⟩,⟨(R u49 Z2490 49),(R Z6380 u40 40),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u109 Z3143 109),(R Z7637 u40 40),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R Z905 u20 20) u22 22) u26 26),Z4488,(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1864,Z5686,Z1864,Z1864⟩,⟨(R (R Z2650 u20 20) u60 60),(R Z6664 u40 40),(R (R Z2650 u20 20) u60 60),(R (R Z2650 u20 20) u60 60)⟩,⟨Z3324,(R (R Z7839 u40 40) u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1188 87),Z4732,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2092,Z5852,Z2092,Z2092⟩,⟨Z2818,(R Z7030 u64 64),Z2818,Z2818⟩⟩,⟨⟨(R u87 Z342 87),Z3823,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R Z1409 u92 92),(R (R Z5213 u22 22) u79 79),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 Z2317 109),Z6160,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 Z2973 124),(R (R Z7364 u16 16) u40 40),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z615 u92 92) u108 108),(R Z4208 u79 79),(R (R Z615 u92 92) u108 108),(R (R Z615 u92 92) u108 108)⟩,⟨(R Z1677 u92 92),(R Z5469 u22 22),(R Z1677 u92 92),(R Z1677 u92 92)⟩,⟨(R u113 Z2515 113),Z6460,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3199,(R Z7681 u64 64),Z3199,Z3199⟩⟩,⟨⟨(R u87 (R u84 Z968 84) 87),Z4562,(R u87 (R u84 Z968 84) 87),(R u87 (R u84 Z968 84) 87)⟩,⟨(R u45 Z1898 45),Z5754,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u124 (R u84 Z2672 84) 124),(R Z6730 u64 64),(R u124 (R u84 Z2672 84) 124),(R u124 (R u84 Z2672 84) 124)⟩,Z3395⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3670,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1229 87),(R Z4959 u22 22),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2178,Z5976,Z2178,Z2178⟩,⟨Z2847,(R Z7157 u64 64),Z2847,Z2847⟩⟩,⟨⟨(R u65 Z440 65),Z3866,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1490 29),(R Z5257 u79 79),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u45 Z2337 45),(R Z6248 u16 16),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u43 Z3011 43),(R (R (R Z7387 u16 16) u40 40) u64 64),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u78 Z710 78),(R Z4250 u79 79),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1770,(R Z5488 u22 22),Z1770,Z1770⟩,⟨(R u49 Z2532 49),(R Z6536 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3241,(R Z7775 u64 64),Z3241,Z3241⟩⟩,⟨⟨(R u84 Z1031 84),Z4600,(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨(R Z1965 u40 40),Z5773,(R Z1965 u40 40),(R Z1965 u40 40)⟩,⟨(R u113 Z2718 113),(R Z6787 u40 40),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,Z4648,Z1131,Z1131⟩,⟨Z1993,Z5803,Z1993,Z1993⟩,⟨Z2773,(R Z6871 u40 40),Z2773,Z2773⟩⟩,⟨⟨(R u1 Z206 1),Z3737,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1343 90),Z5017,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u107 Z2233 107),Z6048,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2881,(R Z7311 u16 16),Z2881,Z2881⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R Z4062 u22 22),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1578,(R Z5291 u79 79),Z1578,Z1578⟩,⟨(R (R Z2456 u40 40) u64 64),(R Z6328 u40 40),(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,⟨(R u124 (R (R Z3103 u92 92) u108 108) 124),Z7548,(R u124 (R (R Z3103 u92 92) u108 108) 124),(R u124 (R (R Z3103 u92 92) u108 108) 124)⟩⟩,⟨⟨Z822,(R Z4356 u22 22),Z822,Z822⟩,⟨(R u107 Z1828 107),Z5668,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2603 113),Z6616,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3304,(R Z7814 u64 64),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3591,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1176 87),Z4694,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2046,Z5828,Z2046,Z2046⟩,⟨Z2792,(R (R Z6931 u16 16) u64 64),Z2792,Z2792⟩⟩,⟨⟨(R u78 Z282 78),Z3794,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1369,Z5042,Z1369,Z1369⟩,⟨(R u45 Z2300 45),Z6112,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u113 Z2928 113),(R Z7340 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z579,Z4108,Z579,Z579⟩,⟨Z1636,(R Z5446 u22 22),Z1636,Z1636⟩,⟨(R u49 Z2499 49),(R Z6400 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3176,Z7656,Z3176,Z3176⟩⟩,⟨⟨(R u90 (R u84 Z920 84) 90),Z4496,(R u90 (R u84 Z920 84) 90),(R u90 (R u84 Z920 84) 90)⟩,⟨Z1873,Z5692,Z1873,Z1873⟩,⟨(R (R Z2654 u20 20) u60 60),Z6680,(R (R Z2654 u20 20) u60 60),(R (R Z2654 u20 20) u60 60)⟩,⟨Z3333,(R Z7850 u64 64),Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z88,Z88⟩,⟨(R u87 Z1192 87),(R Z4928 u79 79),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R Z2099 u72 72),Z5859,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2823 87),(R Z7056 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u8 Z356 8),Z3828,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R (R (R Z1435 u20 20) u26 26) u60 60),(R (R Z5217 u22 22) u79 79),(R (R (R Z1435 u20 20) u26 26) u60 60),(R (R (R Z1435 u20 20) u26 26) u60 60)⟩,⟨(R u109 Z2322 109),Z6184,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u90 Z2979 90),(R (R Z7369 u16 16) u64 64),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨(R u45 Z633 45),(R Z4220 u79 79),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5474 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2520 113),(R Z6469 u40 40),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3208,(R Z7704 u64 64),Z3208,Z3208⟩⟩,⟨⟨(R u87 Z979 87),Z4570,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1924 109),Z5759,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2682 49),(R Z6747 u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3680,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨(R u87 Z1236 87),(R Z4964 u22 22),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R Z2204 u108 108),Z6000,(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R (R Z2864 u40 40) u64 64),(R Z7166 u64 64),(R (R Z2864 u40 40) u64 64),(R (R Z2864 u40 40) u64 64)⟩⟩,⟨⟨Z463,Z3875,Z463,Z463⟩,⟨(R u29 Z1523 29),(R Z5271 u79 79),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6260 u16 16),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u43 Z3019 43),(R Z7392 u16 16),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u78 Z715 78),(R Z4322 u22 22),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨Z1774,(R Z5493 u22 22),Z1774,Z1774⟩,⟨(R u113 Z2552 113),(R Z6560 u92 92),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3260,(R Z7782 u40 40),Z3260,Z3260⟩⟩,⟨⟨(R u84 Z1038 84),Z4607,(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨Z1972,Z5778,Z1972,Z1972⟩,⟨(R u113 Z2726 113),Z6822,(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3555,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1135,Z4666,Z1135,Z1135⟩,⟨Z2008,Z5809,Z2008,Z2008⟩,⟨Z2777,(R Z6882 u64 64),Z2777,Z2777⟩⟩,⟨⟨(R u65 Z221 65),Z3759,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u90 Z1353 90),Z5023,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2237 107),Z6068,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2885,(R Z7323 u16 16),Z2885,Z2885⟩⟩,⟨⟨Z512,Z4082,Z512,Z512⟩,⟨(R u29 Z1585 29),(R Z5298 u79 79),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6348 u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,⟨(R u45 Z3113 45),(R Z7587 u64 64),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4366 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1840,Z5675,Z1840,Z1840⟩,⟨(R u113 Z2614 113),(R Z6630 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨(R u124 Z3309 124),(R (R Z7822 u40 40) u64 64),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3599,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1180 87),Z4706,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2077,Z5834,Z2077,Z2077⟩,⟨Z2804,(R (R Z7000 u64 64) u92 92),Z2804,Z2804⟩⟩,⟨⟨Z292,Z3810,Z292,Z292⟩,⟨Z1384,Z5047,Z1384,Z1384⟩,⟨(R u45 Z2309 45),(R Z6132 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z2942,(R (R Z7347 u16 16) u40 40),Z2942,Z2942⟩⟩,⟨⟨(R Z590 u16 16),Z4120,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5450 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2506 113),Z6424,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3182 u64 64),(R Z7666 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),Z4509,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1882,Z5697,Z1882,Z1882⟩,⟨(R u124 (R u84 Z2663 84) 124),(R Z6697 u64 64),(R u124 (R u84 Z2663 84) 124),(R u124 (R u84 Z2663 84) 124)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3644,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u87 Z1196 87),(R Z4932 u79 79),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5868,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2830,(R (R Z7067 u16 16) u64 64),Z2830,Z2830⟩⟩,⟨⟨(R (R (R u8 Z375 8) u16 16) u40 40),Z3832,(R (R (R u8 Z375 8) u16 16) u40 40),(R (R (R u8 Z375 8) u16 16) u40 40)⟩,⟨(R u29 Z1469 29),(R Z5248 u79 79),(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u109 Z2326 109),(R Z6212 u40 40),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u124 (R u90 Z2985 90) 124),(R (R Z7376 u16 16) u64 64),(R u124 (R u90 Z2985 90) 124),(R u124 (R u90 Z2985 90) 124)⟩⟩,⟨⟨(R u78 Z698 78),(R Z4228 u79 79),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1731,(R Z5479 u22 22),Z1731,Z1731⟩,⟨(R u49 Z2524 49),Z6480,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3229,(R Z7737 u92 92),Z3229,Z3229⟩⟩,⟨⟨(R u84 Z1016 84),Z4575,(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1939,Z5763,Z1939,Z1939⟩,⟨(R u49 Z2693 49),(R Z6767 u16 16),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3433⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3686,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u84 Z1245 84),Z4994,(R u84 Z1245 84),(R u84 Z1245 84)⟩,⟨(R u43 Z2212 43),(R Z6008 u40 40),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2868,(R (R Z7187 u16 16) u64 64),Z2868,Z2868⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3879,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u90 Z1558 90),(R Z5276 u79 79),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2363 109),(R (R Z6272 u16 16) u40 40),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7448 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4330 u22 22),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨Z1780,(R Z5498 u22 22),Z1780,Z1780⟩,⟨(R u113 Z2556 113),(R Z6580 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨(R u124 Z3291 124),(R Z7790 u64 64),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩,⟨⟨Z1042,Z4616,Z1042,Z1042⟩,⟨Z1980,Z5784,Z1980,Z1980⟩,⟨Z2746,(R (R Z6842 u40 40) u92 92),Z2746,Z2746⟩,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36223 ok36223)
