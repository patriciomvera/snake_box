import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s33438 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 220075) (lf 3589) (lf 3589)) (node (lf 22051) (lf 13213492084752) (lf 22051) (lf 22051)) (node (lf 28641168005) (lf 15350786721804) (lf 28641168005) (lf 28641168005)) (node (lf 117349) (lf 8319479992864828) (lf 117349) (lf 117349))) (node (node (lf 40178311) (lf 209815) (lf 40178311) (lf 40178311)) (node (lf 16243074880652) (lf 26889195566) (lf 16243074880652) (lf 16243074880652)) (node (lf 5984585725245949964) (lf 16383600024618) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 62772907)) (node (node (lf 21378702983) (lf 211325) (lf 21378702983) (lf 21378702983)) (node (lf 16792832795812) (lf 33341632596) (lf 16792832795812) (lf 16792832795812)) (node (lf 28105611408) (lf 8177086256685064) (lf 28105611408) (lf 28105611408)) (lf 13097123769017444)) (node (node (lf 28635902613) (lf 14044991363118) (lf 28635902613) (lf 28635902613)) (node (lf 8740697631) (lf 8881053681887278) (lf 8740697631) (lf 8740697631)) (node (lf 56988313) (lf 8386134664569892) (lf 56988313) (lf 56988313)) (lf 66975475))) (node (node (node (lf 99979) (lf 214291) (lf 99979) (lf 99979)) (node (lf 10347922430116870) (lf 27688737816) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 54365831) (lf 15972886433806) (lf 54365831) (lf 54365831)) (node (lf 62245541) (lf 17620154753092) (lf 62245541) (lf 62245541))) (node (node (lf 19667467) (lf 215375) (lf 19667467) (lf 19667467)) (node (lf 8468059663) (lf 65103992) (lf 8468059663) (lf 8468059663)) (node (lf 8318658068976836) (lf 15352409923644) (lf 8318658068976836) (lf 8318658068976836)) (lf 34019318445)) (node (node (lf 7259959083474570) (lf 13426105548816) (lf 7259959083474570) (lf 7259959083474570)) (node (lf 5588619561984085014) (lf 14180412857374) (lf 5588619561984085014) (lf 5588619561984085014)) (node (lf 32940337813) (lf 6696456936770572) (lf 32940337813) (lf 32940337813)) (lf 34021427893)) (node (node (lf 48050839) (lf 14595423774792) (lf 48050839) (lf 48050839)) (node (lf 5730834862954798110) (lf 17481637887048) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 113307) (lf 17620146364452) (lf 113307) (lf 113307)) (lf 34560404189))) (node (node (node (lf 39131781) (lf 202023) (lf 39131781) (lf 39131781)) (node (lf 43600008) (lf 17062862831640) (lf 43600008) (lf 43600008)) (node (lf 31325523593) (lf 15349719267364) (lf 31325523593) (lf 31325523593)) (lf 62770887)) (node (node (lf 72205) (lf 211297) (lf 72205) (lf 72205)) (node (lf 16378768215182) (lf 54041658) (lf 16378768215182) (lf 16378768215182)) (node (lf 32132931215) (lf 34418293822) (lf 32132931215) (lf 32132931215)) (lf 32138698415)) (node (node (lf 21242377) (lf 100020) (lf 21242377) (lf 21242377)) (node (lf 21456599675446) (lf 47274042) (lf 21456599675446) (lf 21456599675446)) (node (lf 60951) (lf 17623361310732) (lf 60951) (lf 60951)) (lf 65400551)) (node (node (lf 14863981684872) (lf 20438855696) (lf 14863981684872) (lf 14863981684872)) (node (lf 17480567053470) (lf 14045642004552) (lf 17480567053470) (lf 17480567053470)) (node (lf 58043085) (lf 17617463572522) (lf 58043085) (lf 58043085)) (lf 13449173378055230))) (node (node (node (lf 52236935) (lf 210231) (lf 52236935) (lf 52236935)) (node (lf 16103756617354) (lf 92332) (lf 16103756617354) (lf 16103756617354)) (node (lf 20747787) (lf 15972892725286) (lf 20747787) (lf 20747787)) (lf 65393381)) (node (node (lf 14041896524426) (lf 216433) (lf 14041896524426) (lf 14041896524426)) (node (lf 32662972051) (lf 28506630216) (lf 32662972051) (lf 32662972051)) (node (lf 25469519) (lf 7327988395808776) (lf 25469519) (lf 25469519)) (lf 55889)) (node (node (lf 40708755) (lf 13424767036446) (lf 40708755) (lf 40708755)) (node (lf 16794286651) (lf 8738254608165934) (lf 16794286651) (lf 16794286651)) (node (lf 8670640303869078) (lf 8386818906552334) (lf 8670640303869078) (lf 8670640303869078)) (lf 34559355609)) (node (node (lf 15281266963598) (lf 33860679696) (lf 15281266963598) (lf 15281266963598)) (node (lf 34410429628) (lf 14311929716744) (lf 34410429628) (lf 34410429628)) (node (lf 54887) (lf 34409577528) (lf 54887) (lf 54887)) (lf 34560932545)))) (node (node (node (node (lf 9735) (lf 206089) (lf 9735) (lf 9735)) (node (lf 39217809954) (lf 14038125811728) (lf 39217809954) (lf 39217809954)) (node (lf 7473132551373956) (lf 16797519636492) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 30726757) (lf 8601229849581628) (lf 30726757) (lf 30726757))) (node (node (lf 38081157) (lf 206149) (lf 38081157) (lf 38081157)) (node (lf 12342823) (lf 45662254) (lf 12342823) (lf 12342823)) (node (lf 28105348749) (lf 34415137834) (lf 28105348749) (lf 28105348749)) (lf 121453)) (node (node (lf 27824824975) (lf 217469) (lf 27824824975) (lf 27824824975)) (node (lf 16792832788628) (lf 66123872) (lf 16792832788628) (lf 16792832788628)) (node (lf 42515) (lf 17620139024392) (lf 42515) (lf 42515)) (lf 33484564181)) (node (node (lf 14592728181394) (lf 17480965225518) (lf 14592728181394) (lf 14592728181394)) (node (lf 17062723127) (lf 8954171205679150) (lf 17062723127) (lf 17062723127)) (node (lf 63069) (lf 7331290688813092) (lf 63069) (lf 63069)) (lf 16809519725))) (node (node (node (lf 3412485) (lf 210207) (lf 3412485) (lf 3412485)) (node (lf 48062119) (lf 33862776856) (lf 48062119) (lf 48062119)) (node (lf 14114132549) (lf 15346493835284) (lf 14114132549) (lf 14114132549)) (node (lf 8601235784829092) (lf 8389851421921360) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 11286027) (lf 214357) (lf 11286027) (lf 11286027)) (node (lf 5444222897720151054) (lf 25817546806) (lf 5444222897720151054) (lf 5444222897720151054)) (node (lf 8318657665534092) (lf 16383604743228) (lf 8318657665534092) (lf 8318657665534092)) (lf 17349179185324)) (node (node (lf 2285640201) (lf 13421544225816) (lf 2285640201) (lf 2285640201)) (node (lf 24608853655) (lf 13215362741278) (lf 24608853655) (lf 24608853655)) (node (lf 32939281045) (lf 16374054809612) (lf 32939281045) (lf 32939281045)) (lf 8883537143515316)) (node (node (lf 48053911) (lf 14183643782220) (lf 48053911) (lf 48053911)) (node (lf 25954184863) (lf 14596225149006) (lf 25954184863) (lf 25954184863)) (node (lf 108187) (lf 17615046595622) (lf 108187) (lf 108187)) (lf 34021432029))) (node (node (node (lf 51718789) (lf 199979) (lf 51718789) (lf 51718789)) (node (lf 60901512) (lf 24469072926) (lf 60901512) (lf 60901512)) (node (lf 29178038921) (lf 15972892200996) (lf 29178038921) (lf 29178038921)) (lf 8671741968485542)) (node (node (lf 18427023725572) (lf 218465) (lf 18427023725572) (lf 18427023725572)) (node (lf 24081) (lf 66123834) (lf 24081) (lf 24081)) (node (lf 32132402831) (lf 16247781644368) (lf 32132402831) (lf 32132402831)) (lf 16455422287022)) (node (node (lf 28089589385) (lf 50366016) (lf 28089589385) (lf 28089589385)) (node (lf 8202774059) (lf 12531149597742) (lf 8202774059) (lf 8202774059)) (node (lf 111303) (lf 7328538956933134) (lf 111303) (lf 111303)) (lf 66973415)) (node (node (lf 15482395) (lf 45162512) (lf 15482395) (lf 15482395)) (node (lf 17071677) (lf 17070915895380) (lf 17071677) (lf 17071677)) (node (lf 114271) (lf 17623906048042) (lf 114271) (lf 114271)) (lf 34560929519))) (node (node (node (lf 52252295) (lf 198969) (lf 52252295) (lf 52252295)) (node (lf 23264578189) (lf 52516936) (lf 23264578189) (lf 23264578189)) (node (lf 61710027) (lf 28364533802) (lf 61710027) (lf 61710027)) (lf 120427)) (node (node (lf 6316368399) (lf 202101) (lf 6316368399) (lf 6316368399)) (node (lf 32528492178) (lf 34143796296) (lf 32528492178) (lf 32528492178)) (node (lf 21273161) (lf 7329637663262728) (lf 21273161) (lf 21273161)) (lf 30729779)) (node (node (lf 7400970914441363) (lf 26218158126) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 25953659565) (lf 14042147091502) (lf 25953659565) (lf 25953659565)) (node (lf 31765077) (lf 8388193296097294) (lf 31765077) (lf 31765077)) (lf 17625670871256)) (node (node (lf 17055257) (lf 12530067991568) (lf 17055257) (lf 17055257)) (node (lf 35395) (lf 16385201724424) (lf 35395) (lf 35395)) (node (lf 6381115388755739682) (lf 34423760952) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 17695063011520)))) (node (node (node (node (lf 69253) (lf 204045) (lf 69253) (lf 69253)) (node (lf 60119717) (lf 45166616) (lf 60119717) (lf 60119717)) (node (lf 101959) (lf 15346760698894) (lf 101959) (lf 101959)) (node (lf 30722597) (lf 8177093504442430) (lf 30722597) (lf 30722597))) (node (node (lf 40182409) (lf 214345) (lf 40182409) (lf 40182409)) (node (lf 16539175) (lf 47802422) (lf 16539175) (lf 16539175)) (node (lf 31864494789) (lf 29979867192) (lf 31864494789) (lf 31864494789)) (lf 32823885)) (node (node (lf 27829018251) (lf 213375) (lf 27829018251) (lf 27829018251)) (node (lf 8470687271) (lf 34157427836) (lf 8470687271) (lf 8470687271)) (node (lf 108179) (lf 6694807669316620) (lf 108179) (lf 108179)) (lf 32947153589)) (node (node (lf 77335) (lf 14594749278262) (lf 77335) (lf 77335)) (node (lf 8471211551) (lf 26890768442) (lf 8471211551) (lf 8471211551)) (node (lf 42523) (lf 17617461999652) (lf 42523) (lf 42523)) (lf 13378667733366844))) (node (node (node (lf 9705989) (lf 198949) (lf 9705989) (lf 9705989)) (node (lf 60649127) (lf 17065555587096) (lf 60649127) (lf 60649127)) (node (lf 14114132489) (lf 15972888006676) (lf 14114132489) (lf 14114132489)) (node (lf 29150759) (lf 17624184446032) (lf 29150759) (lf 29150759))) (node (node (lf 44898955) (lf 213335) (lf 44898955) (lf 44898955)) (node (lf 25681548943) (lf 28501911606) (lf 25681548943) (lf 25681548943)) (node (lf 10622897679) (lf 34409070140) (lf 10622897679) (lf 10622897679)) (lf 33349199)) (node (node (lf 8719) (lf 13770107686936) (lf 8719) (lf 8719)) (node (lf 16930540709014) (lf 8950045889560606) (lf 16930540709014) (lf 16930540709014)) (node (lf 8599858840176788) (lf 7331287467587596) (lf 8599858840176788) (lf 8599858840176788)) (lf 8883537139837108)) (node (node (lf 6564361) (lf 17482178690124) (lf 6564361) (lf 6564361)) (node (lf 34276212383) (lf 17479207777334) (lf 34276212383) (lf 34276212383)) (node (lf 8811378329097370) (lf 17617462523942) (lf 8811378329097370) (lf 8811378329097370)) (lf 9024618900863164))) (node (node (node (lf 3936775) (lf 216367) (lf 3936775) (lf 3936775)) (node (lf 10488934797427722) (lf 27421874206) (lf 10488934797427722) (lf 10488934797427722)) (node (lf 7614145052117128) (lf 34418280484) (lf 7614145052117128) (lf 7614145052117128)) (lf 31773285)) (node (node (lf 27560057483) (lf 199017) (lf 27560057483) (lf 27560057483)) (node (lf 7933290003) (lf 27699223616) (lf 7933290003) (lf 7933290003)) (node (lf 8389164252630158) (lf 16798749354088) (lf 8389164252630158) (lf 8389164252630158)) (lf 29153897)) (node (node (lf 14313150027912) (lf 54101582) (lf 14313150027912) (lf 14313150027912)) (node (lf 8471205403) (lf 14042978097198) (lf 8471205403) (lf 8471205403)) (node (lf 126675) (lf 8314938333350926) (lf 126675) (lf 126675)) (lf 127609)) (node (node (lf 21247108234) (lf 37778448) (lf 21247108234) (lf 21247108234)) (node (lf 33343) (lf 15346490689544) (lf 33343) (lf 33343)) (node (lf 48671) (lf 17617734106162) (lf 48671) (lf 48671)) (lf 34291441343))) (node (node (node (lf 9290325648739332) (lf 210235) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 31855040141) (lf 88160) (lf 31855040141) (lf 31855040141)) (node (lf 105037) (lf 15349989276714) (lf 105037) (lf 105037)) (lf 28087851)) (node (node (lf 4866634042318787590) (lf 211321) (lf 4866634042318787590) (lf 4866634042318787590)) (node (lf 24340417173) (lf 33339535436) (lf 24340417173) (lf 24340417173)) (node (lf 13040390673) (lf 7330599735944200) (lf 13040390673) (lf 13040390673)) (lf 65924851)) (node (node (lf 18969802318852) (lf 51206240) (lf 18969802318852) (lf 18969802318852)) (node (lf 25819441324) (lf 17340694557742) (lf 25819441324) (lf 25819441324)) (node (lf 25473561) (lf 8390117441460238) (lf 25473561) (lf 25473561)) (lf 128635)) (node (node (lf 25461279) (lf 23123247120) (lf 25461279) (lf 25461279)) (node (lf 100933) (lf 15346491738124) (lf 100933) (lf 100933)) (node (lf 117443) (lf 8386962519522364) (lf 117443) (lf 117443)) (lf 197891)))) (node (node (node (node (lf 71303) (lf 203023) (lf 71303) (lf 71303)) (node (lf 30783396517) (lf 39875608) (lf 30783396517) (lf 30783396517)) (node (lf 54366919) (lf 15349713500174) (lf 54366919) (lf 54366919)) (node (lf 61196997) (lf 8390123883911230) (lf 61196997) (lf 61196997))) (node (node (lf 7047339141565572) (lf 216397) (lf 7047339141565572) (lf 7047339141565572)) (node (lf 29130287) (lf 53569612) (lf 29130287) (lf 29130287)) (node (lf 31864494733) (lf 15349993995324) (lf 31864494733) (lf 31864494733)) (lf 31871310509)) (node (node (lf 27829026447) (lf 51191824) (lf 27829026447) (lf 27829026447)) (node (lf 8470154775) (lf 12392901139486) (lf 8470154775) (lf 8470154775)) (node (lf 6128138514200037396) (lf 7329638200133644) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 33484557013)) (node (node (lf 14433815) (lf 25795002403) (lf 14433815) (lf 14433815)) (node (lf 17062196767) (lf 17068247281728) (lf 17062196767) (lf 17062196767)) (node (lf 114397) (lf 8387371615160356) (lf 114397) (lf 114397)) (lf 34560407277))) (node (node (node (lf 37032581) (lf 207141) (lf 37032581) (lf 37032581)) (node (lf 43862665) (lf 17066629328920) (lf 43862665) (lf 43862665)) (node (lf 5912387943877871624) (lf 15347303339044) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 64869095) (lf 17624996046952) (lf 64869095) (lf 64869095))) (node (node (lf 53288587) (lf 210267) (lf 53288587) (lf 53288587)) (node (lf 32128196263) (lf 34139077686) (lf 32128196263) (lf 32128196263)) (node (lf 6020685853485732878) (lf 14527776727102) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 34288293583)) (node (node (lf 10876099081) (lf 17480959458328) (lf 10876099081) (lf 10876099081)) (node (lf 16257413687) (lf 23399022638) (lf 16257413687) (lf 16257413687)) (node (lf 61017) (lf 7331424906542092) (lf 61017) (lf 61017)) (lf 33353271)) (node (node (lf 5047131659050690568) (lf 33337176160) (lf 5047131659050690568) (lf 5047131659050690568)) (node (lf 34275679903) (lf 13769690353728) (lf 34275679903) (lf 34275679903)) (node (lf 32817757) (lf 8386135469876266) (lf 32817757) (lf 32817757)) (lf 130687))) (node (node (node (lf 18632199) (lf 207153) (lf 18632199) (lf 18632199)) (node (lf 31587130027) (lf 33327476766) (lf 31587130027) (lf 31587130027)) (node (lf 8177645701662856) (lf 15349719791654) (lf 8177645701662856) (lf 8177645701662856)) (lf 33481412297)) (node (node (lf 27560057477) (lf 209261) (lf 27560057477) (lf 27560057477)) (node (lf 10774259677545490) (lf 33873262656) (lf 10774259677545490) (lf 10774259677545490)) (node (lf 13040393805) (lf 16799554660462) (lf 13040393805) (lf 13040393805)) (lf 56937)) (node (node (lf 75283) (lf 99936) (lf 75283) (lf 75283)) (node (lf 5660817894048293914) (lf 17341513005102) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114327) (lf 8386131711779854) (lf 114327) (lf 114327)) (lf 13237654827085880)) (node (node (lf 25677346447) (lf 27686640656) (lf 25677346447) (lf 25677346447)) (node (lf 33337) (lf 15349711927304) (lf 33337) (lf 33337)) (node (lf 12391577405141072) (lf 16243057784888) (lf 12391577405141072) (lf 12391577405141072)) (lf 9024756338244798))) (node (node (node (lf 9293625259201028) (lf 205117) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 31859235469) (lf 47275054) (lf 31859235469) (lf 31859235469)) (node (lf 14654151237) (lf 15352405205034) (lf 14654151237) (lf 14654151237)) (lf 62248651)) (node (node (lf 4866635143709463558) (lf 217465) (lf 4866635143709463558) (lf 4866635143709463558)) (node (lf 32932981413) (lf 54050894) (lf 32932981413) (lf 32932981413)) (node (lf 28105874065) (lf 17617454659592) (lf 28105874065) (lf 28105874065)) (lf 125557)) (node (node (lf 28628560531) (lf 13424771230766) (lf 28628560531) (lf 28628560531)) (node (lf 33872505004) (lf 8950597792862254) (lf 33872505004) (lf 33872505004)) (node (lf 56994505) (lf 17617726241812) (lf 56994505) (lf 56994505)) (lf 32298555)) (node (node (lf 25461265) (lf 8878438315219984) (lf 25461265) (lf 25461265)) (node (lf 5840189336935760900) (lf 29967282188) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 124651) (lf 8177093236006972) (lf 124651) (lf 124651)) (lf 201987))))) (node (node (node (node (node (lf 5637) (lf 198921) (lf 5637) (lf 5637)) (node (lf 26147) (lf 7191375148781584) (lf 26147) (lf 26147)) (node (lf 30791801541) (lf 15352397340684) (lf 30791801541) (lf 30791801541)) (node (lf 30724709) (lf 8389848737566780) (lf 30724709) (lf 30724709))) (node (node (lf 27017941639) (lf 198981) (lf 27017941639) (lf 27017941639)) (node (lf 8316454338906252) (lf 27426068526) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 5984586550283113484) (lf 16385210637354) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 65918635)) (node (node (lf 23526186631) (lf 212349) (lf 23526186631) (lf 23526186631)) (node (lf 16792832795796) (lf 33878505556) (lf 16792832795796) (lf 16792832795796)) (node (lf 28105609360) (lf 8317823746088968) (lf 28105609360) (lf 28105609360)) (lf 13096848487663700)) (node (node (lf 28635900549) (lf 14182430317614) (lf 28635900549) (lf 28635900549)) (node (lf 17062723131) (lf 17065815621678) (lf 17062723131) (lf 17062723131)) (node (lf 65385113) (lf 14315683868708) (lf 65385113) (lf 65385113)) (lf 66975467))) (node (node (node (lf 99987) (lf 202005) (lf 99987) (lf 99987)) (node (lf 10351222040579618) (lf 28494047256) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 8106588688450694) (lf 16247764342798) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 64342725) (lf 17623375990852) (lf 64342725) (lf 64342725))) (node (node (lf 7085579) (lf 216399) (lf 7085579) (lf 7085579)) (node (lf 14914706987) (lf 66152572) (lf 14914706987) (lf 14914706987)) (node (lf 7754883078391948) (lf 15972898492476) (lf 7754883078391948) (lf 7754883078391948)) (lf 17349179197644)) (node (node (lf 7259959083474566) (lf 13770105589776) (lf 7259959083474566) (lf 7259959083474566)) (node (lf 25683650215) (lf 12528166399006) (lf 25683650215) (lf 25683650215)) (node (lf 32941386437) (lf 7329775639088140) (lf 32941386437) (lf 32941386437)) (lf 34021419701)) (node (node (lf 41758355) (lf 26894712904) (lf 41758355) (lf 41758355)) (node (lf 5733016363415923758) (lf 14183639850060) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 128735) (lf 8601364067310628) (lf 128735) (lf 128735)) (lf 34560404157))) (node (node (node (lf 43326085) (lf 204071) (lf 43326085) (lf 43326085)) (node (lf 60902564) (lf 45169694) (lf 60902564) (lf 60902564)) (node (lf 31327621829) (lf 15349987703844) (lf 31327621829) (lf 31327621829)) (lf 62770855)) (node (node (lf 18418970661892) (lf 213345) (lf 18418970661892) (lf 18418970661892)) (node (lf 16380782793870) (lf 55617594) (lf 16380782793870) (lf 16380782793870)) (node (lf 32132404935) (lf 16247778498628) (lf 32132404935) (lf 32132404935)) (lf 34288279215)) (node (node (lf 41489) (lf 51211318) (lf 41489) (lf 41489)) (node (lf 21456599675416) (lf 25817077824) (lf 21456599675416) (lf 21456599675416)) (node (lf 6165082517612825622) (lf 17623898183692) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 65400503)) (node (node (lf 29031214216) (lf 11840188854288) (lf 29031214216) (lf 29031214216)) (node (lf 8950050333482142) (lf 7473269960645704) (lf 8950050333482142) (lf 8950050333482142)) (node (lf 66435797) (lf 17617732009002) (lf 66435797) (lf 66435797)) (lf 6885977045520137278))) (node (node (node (lf 43851399) (lf 213303) (lf 43851399) (lf 43851399)) (node (lf 31452124810) (lf 47798326) (lf 31452124810) (lf 31452124810)) (node (lf 54368971) (lf 16247770634278) (lf 54368971) (lf 54368971)) (lf 61197001)) (node (node (lf 14041895736452) (lf 218023) (lf 14041895736452) (lf 14041895736452)) (node (lf 24474904210) (lf 52478024) (lf 24474904210) (lf 24474904210)) (node (lf 13040393745) (lf 6694807132445704) (lf 13040393745) (lf 13040393745)) (lf 53841)) (node (node (lf 47000211) (lf 13426109218846) (lf 47000211) (lf 47000211)) (node (lf 42429610554) (lf 8949360842271790) (lf 42429610554) (lf 42429610554)) (node (lf 111193) (lf 17617456232462) (lf 111193) (lf 111193)) (lf 34559349465)) (node (node (lf 15281266961550) (lf 34129116176) (lf 15281266961550) (lf 15281266961550)) (node (lf 34410429628) (lf 15352396292104) (lf 34410429628) (lf 34410429628)) (node (lf 58983) (lf 34420609080) (lf 58983) (lf 58983)) (lf 34560930497)))) (node (node (node (node (lf 9739) (lf 198925) (lf 9739) (lf 9739)) (node (lf 20079518696452) (lf 14175564766224) (lf 20079518696452) (lf 20079518696452)) (node (lf 8036082504795268) (lf 34415122444) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 28625477) (lf 17623910766652) (lf 28625477) (lf 28625477))) (node (node (lf 27015844485) (lf 209221) (lf 27015844485) (lf 27015844485)) (node (lf 16539179) (lf 33331671086) (lf 16539179) (lf 16539179)) (node (lf 31863445189) (lf 34418283562) (lf 31863445189) (lf 31863445189)) (lf 32823915)) (node (node (lf 27829019279) (lf 219517) (lf 27829019279) (lf 27829019279)) (node (lf 93751) (lf 66649184) (lf 93751) (lf 93751)) (node (lf 109267) (lf 17623897135112) (lf 109267) (lf 109267)) (lf 33484564149)) (node (node (lf 7471476828873860) (lf 13426115510326) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 17062723119) (lf 24474842166) (lf 17062723119) (lf 17062723119)) (node (lf 47643) (lf 8175715625236516) (lf 47643) (lf 47643)) (lf 16807942717))) (node (node (node (lf 9703941) (lf 217375) (lf 9703941) (lf 9703941)) (node (lf 45960839) (lf 34131213336) (lf 45960839) (lf 45960839)) (node (lf 10890807817) (lf 14522665423892) (lf 10890807817) (lf 10890807817)) (node (lf 118375) (lf 17623379136592) (lf 118375) (lf 118375))) (node (node (lf 19682827) (lf 217429) (lf 19682827) (lf 19682827)) (node (lf 25681548967) (lf 26891292726) (lf 25681548967) (lf 25681548967)) (node (lf 8318658068973708) (lf 16385215355964) (lf 8318658068973708) (lf 8318658068973708)) (lf 17349177612460)) (node (node (lf 4464141) (lf 26217623576) (lf 4464141) (lf 4464141)) (node (lf 33199842983) (lf 17475986551838) (lf 33199842983) (lf 33199842983)) (node (lf 8600134121530564) (lf 34396467212) (lf 8600134121530564) (lf 8600134121530564)) (lf 8883537143507124)) (node (node (lf 48049799) (lf 14595960645708) (lf 48049799) (lf 48049799)) (node (lf 34276212407) (lf 17483248499796) (lf 34276212407) (lf 34276212407)) (node (lf 128715) (lf 8386134933005350) (lf 128715) (lf 128715)) (lf 34021423805))) (node (node (node (lf 51726981) (lf 203051) (lf 51726981) (lf 51726981)) (node (lf 87595) (lf 41448478) (lf 87595) (lf 87595)) (node (lf 31325522569) (lf 16247770109988) (lf 31325522569) (lf 31325522569)) (lf 119401)) (node (node (lf 18427024513540) (lf 220075) (lf 18427024513540) (lf 18427024513540)) (node (lf 33297) (lf 66649146) (lf 33297) (lf 33297)) (node (lf 8389164252632262) (lf 16385220598864) (lf 8389164252632262) (lf 8389164252632262)) (lf 17486886575278)) (node (node (lf 28089588361) (lf 51216448) (lf 28089588361) (lf 28089588361)) (node (lf 8202769947) (lf 24204833838) (lf 8202769947) (lf 8202769947)) (node (lf 126681) (lf 7329638468569102) (lf 126681) (lf 126681)) (lf 66973367)) (node (node (lf 15480339) (lf 23391656976) (lf 15480339) (lf 15480339)) (node (lf 17071677) (lf 15343269451784) (lf 17071677) (lf 17071677)) (node (lf 49759) (lf 17624174484522) (lf 49759) (lf 49759)) (lf 34560929471))) (node (node (node (lf 6977933276680327) (lf 201017) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 31855040165) (lf 53565516) (lf 31855040165) (lf 31855040165)) (node (lf 54367883) (lf 14525087119402) (lf 54367883) (lf 54367883)) (lf 32299627)) (node (node (lf 10615529999) (lf 205173) (lf 10615529999) (lf 10615529999)) (node (lf 25414690469) (lf 27702369356) (lf 25414690469) (lf 25414690469)) (node (lf 25469517) (lf 17614233421832) (lf 25469517) (lf 25469517)) (lf 64875251)) (node (node (lf 76309) (lf 47274051) (lf 76309) (lf 76309)) (node (lf 34007775925) (lf 14179586569262) (lf 34007775925) (lf 34007775925)) (node (lf 23374361) (lf 8599299530203150) (lf 23374361) (lf 23374361)) (lf 17144231350488)) (node (node (lf 25443865) (lf 13217262764048) (lf 25443865) (lf 25443865)) (node (lf 101059) (lf 16797518587912) (lf 101059) (lf 101059)) (node (lf 118501) (lf 7331431348993084) (lf 118501) (lf 118501)) (lf 34560669888)))) (node (node (node (node (lf 71301) (lf 206093) (lf 71301) (lf 71301)) (node (lf 47532677) (lf 23393754136) (lf 47532677) (lf 47532677)) (node (lf 20746823) (lf 14522663851022) (lf 20746823) (lf 20746823)) (node (lf 26511909) (lf 17620153180222) (lf 26511909) (lf 26511909))) (node (node (lf 27017945737) (lf 216393) (lf 27017945737) (lf 27017945737)) (node (lf 12340751) (lf 92218) (lf 12340751) (lf 12340751)) (node (lf 28105345677) (lf 29980392504) (lf 28105345677) (lf 28105345677)) (lf 12815647313021004)) (node (node (lf 23529856647) (lf 215423) (lf 23529856647) (lf 23529856647)) (node (lf 7664848407) (lf 11980315843614) (lf 7664848407) (lf 7664848407)) (node (lf 109141) (lf 7328126371634188) (lf 109141) (lf 109141)) (lf 34022484709)) (node (node (lf 8139287) (lf 26220216374) (lf 8139287) (lf 8139287)) (node (lf 17062196791) (lf 27427641402) (lf 17062196791) (lf 17062196791)) (node (lf 63051) (lf 7331428127767588) (lf 63051) (lf 63051)) (lf 13378667731269692))) (node (node (node (lf 18094597) (lf 199973) (lf 18094597) (lf 18094597)) (node (lf 24607805063) (lf 11977615236120) (lf 24607805063) (lf 24607805063)) (node (lf 5912387943877872708) (lf 16247765915668) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 31247911) (lf 8390129521055848) (lf 31247911) (lf 31247911))) (node (node (lf 53287563) (lf 214359) (lf 53287563) (lf 53287563)) (node (lf 32128196267) (lf 47759414) (lf 32128196267) (lf 32128196267)) (node (lf 14918913551) (lf 34418292796) (lf 14918913551) (lf 14918913551)) (lf 33349167)) (node (node (lf 21242383) (lf 14594741413912) (lf 21242383) (lf 21242383)) (node (lf 16929599868054) (lf 24204892206) (lf 16929599868054) (lf 16929599868054)) (node (lf 8600133718083732) (lf 8316449893414924) (lf 8600133718083732) (lf 8600133718083732)) (lf 126583)) (node (node (lf 14955029) (lf 27700019278) (lf 14955029) (lf 14955029)) (node (lf 25683648159) (lf 8950049110786102) (lf 25683648159) (lf 25683648159)) (node (lf 113245) (lf 17617730960422) (lf 113245) (lf 113245)) (lf 9024618898766012))) (node (node (node (lf 10228231) (lf 198961) (lf 10228231) (lf 10228231)) (node (lf 10492234943714850) (lf 27690310686) (lf 10492234943714850) (lf 10492234943714850)) (node (lf 8177095005538440) (lf 14522670142502) (lf 8177095005538440) (lf 8177095005538440)) (lf 27576905)) (node (node (lf 23257750149) (lf 209257) (lf 23257750149) (lf 23257750149)) (node (lf 15450533427) (lf 28504533056) (lf 15450533427) (lf 15450533427)) (node (lf 8389164117101710) (lf 16386969361516) (lf 8389164117101710) (lf 8389164117101710)) (lf 29153873)) (node (node (lf 27955371148) (lf 55674452) (lf 27955371148) (lf 27955371148)) (node (lf 16525325867) (lf 14180417051694) (lf 16525325867) (lf 16525325867)) (node (lf 108183) (lf 8385307078052878) (lf 108183) (lf 108183)) (lf 16271069753)) (node (node (lf 81439) (lf 25807585296) (lf 81439) (lf 81439)) (node (lf 17070649) (lf 15346759126024) (lf 17070649) (lf 17070649)) (node (lf 114383) (lf 17624176581682) (lf 114383) (lf 114383)) (lf 34290392767))) (node (node (node (lf 9293624183622660) (lf 212283) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 25412586125) (lf 65099896) (lf 25412586125) (lf 25412586125)) (node (lf 14651005509) (lf 14526160865322) (lf 14651005509) (lf 14651005509)) (lf 6525512327493358634)) (node (node (lf 4866635141830415366) (lf 213369) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 32930883237) (lf 33876408396) (lf 32930883237) (lf 32930883237)) (node (lf 21271057) (lf 14311925772296) (lf 21271057) (lf 21271057)) (lf 64874163)) (node (node (lf 18977855382532) (lf 33337202808) (lf 18977855382532) (lf 18977855382532)) (node (lf 17343127578796) (lf 8950048037044270) (lf 17343127578796) (lf 17343127578796)) (node (lf 31765065) (lf 17623898707982) (lf 31765065) (lf 31765065)) (lf 33356411)) (node (node (lf 17052177) (lf 12392897469456) (lf 17052177) (lf 17052177)) (node (lf 11428729413) (lf 14522126453772) (lf 11428729413) (lf 11428729413)) (node (lf 120551) (lf 17617736727612) (lf 120551) (lf 120551)) (lf 199555)))) (node (node (node (node (lf 75399) (lf 204047) (lf 75399) (lf 75399)) (node (lf 15692245060228) (lf 25809682456) (lf 15692245060228) (lf 15692245060228)) (node (lf 60658375) (lf 15349981936654) (lf 60658375) (lf 60658375)) (node (lf 61196965) (lf 17624179727422) (lf 61196965) (lf 61196965))) (node (node (lf 71179) (lf 218445) (lf 71179) (lf 71179)) (node (lf 29122063) (lf 54093902) (lf 29122063) (lf 29122063)) (node (lf 31867640517) (lf 14526165583932) (lf 31867640517) (lf 31867640517)) (lf 34019330765)) (node (node (lf 6132957785691270) (lf 13423689620496) (lf 6132957785691270) (lf 6132957785691270)) (node (lf 5586648824694721558) (lf 6767377853209630) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 6128983214411523092) (lf 8385169370662924) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 33484556981)) (node (node (lf 40185491) (lf 26222837824) (lf 40185491) (lf 40185491)) (node (lf 17062194735) (lf 14045664024648) (lf 17062194735) (lf 17062194735)) (node (lf 113363) (lf 8317827504185380) (lf 113363) (lf 113363)) (lf 34023009005))) (node (node (node (lf 39129733) (lf 208165) (lf 39129733) (lf 39129733)) (node (lf 61165221) (lf 8738938850148376) (lf 61165221) (lf 61165221)) (node (lf 28104298181) (lf 15348377084964) (lf 28104298181) (lf 28104298181)) (node (lf 61198023) (lf 17624191786092) (lf 61198023) (lf 61198023))) (node (node (lf 44906123) (lf 212315) (lf 44906123) (lf 44906123)) (node (lf 32123997839) (lf 50364474) (lf 32123997839) (lf 32123997839)) (node (lf 6020685853485730830) (lf 15352410447934) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 34288293551)) (node (node (lf 8717) (lf 51199006) (lf 8717) (lf 8717)) (node (lf 16255315481) (lf 17065829265454) (lf 16255315481) (lf 16255315481)) (node (lf 61011) (lf 7331837223405580) (lf 61011) (lf 61011)) (lf 31247927)) (node (node (lf 20574709896) (lf 33874049120) (lf 20574709896) (lf 20574709896)) (node (lf 13219822918814) (lf 14044568262720) (lf 13219822918814) (lf 13219822918814)) (node (lf 24422989) (lf 16378081341482) (lf 24422989) (lf 24422989)) (lf 13449173917031518))) (node (node (node (lf 37556871) (lf 197939) (lf 37556871) (lf 37556871)) (node (lf 31586604683) (lf 33864349726) (lf 31586604683) (lf 31586604683)) (node (lf 104011) (lf 15349988228134) (lf 104011) (lf 104011)) (lf 65393383)) (node (node (lf 11839114384516) (lf 205711) (lf 11839114384516) (lf 11839114384516)) (node (lf 24609384083) (lf 34141699136) (lf 24609384083) (lf 24609384083)) (node (lf 21274189) (lf 34422242926) (lf 21274189) (lf 21274189)) (lf 56913)) (node (node (lf 13380115) (lf 65111672) (lf 13380115) (lf 13380115)) (node (lf 5660817894048289818) (lf 12530313882670) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126663) (lf 16374323245070) (lf 126663) (lf 126663)) (lf 34559356661)) (node (node (lf 25677344399) (lf 28491950096) (lf 25677344399) (lf 25677344399)) (node (lf 34544647869) (lf 15349980363784) (lf 34544647869) (lf 34544647869)) (node (lf 52837) (lf 34409052216) (lf 52837) (lf 52837)) (lf 9024755801373886))) (node (node (node (lf 20573393543) (lf 208189) (lf 20573393543) (lf 20573393543)) (node (lf 12942525941900) (lf 24473267246) (lf 12942525941900) (lf 12942525941900)) (node (lf 14649952781) (lf 15971283161130) (lf 14649952781) (lf 14649952781)) (lf 62248619)) (node (node (lf 21378702987) (lf 219513) (lf 21378702987) (lf 21378702987)) (node (lf 32932981397) (lf 33340059726) (lf 32932981397) (lf 32932981397)) (node (lf 28105872017) (lf 7331424369671176) (lf 28105872017) (lf 28105872017)) (lf 16271074901)) (node (node (lf 28635900563) (lf 26218099758) (lf 28635900563) (lf 28635900563)) (node (lf 97855) (lf 8950872670771246) (lf 97855) (lf 97855)) (node (lf 65385173) (lf 17624168717332) (lf 65385173) (lf 65385173)) (lf 66976507)) (node (node (lf 19799807111184) (lf 13218336505872) (lf 19799807111184) (lf 19799807111184)) (node (lf 28642218693) (lf 14525079255052) (lf 28642218693) (lf 28642218693)) (node (lf 120515) (lf 8317830725410876) (lf 120515) (lf 120515)) (lf 203659))))) (node (node (node (node (node (lf 9733) (lf 200969) (lf 9733) (lf 9733)) (node (lf 84517) (lf 13763247902736) (lf 84517) (lf 84517)) (node (lf 28642216581) (lf 15972885909516) (lf 28642216581) (lf 28642216581)) (node (lf 27576901) (lf 17623373893692) (lf 27576901) (lf 27576901))) (node (node (lf 52761223) (lf 200005) (lf 52761223) (lf 52761223)) (node (lf 16243074877580) (lf 27694505006) (lf 16243074877580) (lf 16243074877580)) (node (lf 5984586550283110412) (lf 16795916888106) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 61707947)) (node (node (lf 27821153927) (lf 213919) (lf 27821153927) (lf 27821153927)) (node (lf 16791892478100) (lf 34146942036) (lf 16791892478100) (lf 16791892478100)) (node (lf 28105085072) (lf 8388192490790920) (lf 28105085072) (lf 28105085072)) (lf 13097123365570644)) (node (node (lf 12389946041476) (lf 14594747181102) (lf 12389946041476) (lf 12389946041476)) (node (lf 8740695599) (lf 17340694577198) (lf 8740695599) (lf 8740695599)) (node (lf 17071611154584) (lf 16377276035108) (lf 17071611154584) (lf 17071611154584)) (lf 17488635880682))) (node (node (node (lf 13351210519684) (lf 205077) (lf 13351210519684) (lf 13351210519684)) (node (lf 10351220965000198) (lf 39895064) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 102985) (lf 16385203297294) (lf 102985) (lf 102985)) (node (lf 64342693) (lf 17623912863812) (lf 64342693) (lf 64342693))) (node (node (lf 11279883) (lf 218447) (lf 11279883) (lf 11279883)) (node (lf 14910510607) (lf 66676862) (lf 14910510607) (lf 14910510607)) (node (lf 8317833031813260) (lf 16246165788732) (lf 8317833031813260) (lf 8317833031813260)) (lf 17349179197612)) (node (node (lf 7259959083209862) (lf 14044983498768) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 25683650199) (lf 6767927609027614) (lf 25683650199) (lf 25683650199)) (node (lf 29718055573) (lf 17614502906892) (lf 29718055573) (lf 29718055573)) (lf 32943483573)) (node (node (lf 48049811) (lf 17069324955720) (lf 48049811) (lf 48049811)) (node (lf 5733016363414871070) (lf 14595956713548) (lf 5733016363414871070) (lf 5733016363414871070)) (node (lf 108235) (lf 17624172911652) (lf 108235) (lf 108235)) (lf 34560400093))) (node (node (node (lf 51714693) (lf 207143) (lf 51714693) (lf 51714693)) (node (lf 31182112904) (lf 23395327006) (lf 31182112904) (lf 31182112904)) (node (lf 28104297097) (lf 15350793013284) (lf 28104297097) (lf 28104297097)) (lf 64868007)) (node (node (lf 9434636550935556) (lf 215393) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 16380782791822) (lf 49210) (lf 16380782791822) (lf 16380782791822)) (node (lf 27836386959) (lf 16797534316612) (lf 27836386959) (lf 27836386959)) (lf 17486886587598)) (node (node (lf 19499129481) (lf 99898) (lf 19499129481) (lf 19499129481)) (node (lf 8471737907) (lf 34136456250) (lf 8471737907) (lf 8471737907)) (node (lf 111315) (lf 17624166620172) (lf 111315) (lf 111315)) (lf 66973427)) (node (node (lf 29031213192) (lf 6132545443344400) (lf 29031213192) (lf 29031213192)) (node (lf 17480430476446) (lf 14595397822536) (lf 17480430476446) (lf 17480430476446)) (node (lf 66435789) (lf 17620147937322) (lf 66435789) (lf 66435789)) (lf 34560931567))) (node (node (node (lf 52240007) (lf 214327) (lf 52240007) (lf 52240007)) (node (lf 31452649098) (lf 88122) (lf 31452649098) (lf 31452649098)) (node (lf 61709003) (lf 16385209588774) (lf 61709003) (lf 61709003)) (lf 65393353)) (node (node (lf 14041896524420) (lf 219505) (lf 14041896524420) (lf 14041896524420)) (node (lf 32528492723) (lf 33338486856) (lf 32528492723) (lf 32528492723)) (node (lf 21274129) (lf 7328125834763272) (lf 21274129) (lf 21274129)) (lf 25303559753808)) (node (node (lf 47001235) (lf 14044987168798) (lf 47001235) (lf 47001235)) (node (lf 21732014455354) (lf 13217510224942) (lf 21732014455354) (lf 21732014455354)) (node (lf 25473621) (lf 7331837491841038) (lf 25473621) (lf 25473621)) (lf 9024343486091480)) (node (node (lf 7824008685366414) (lf 11980312173584) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 67207870) (lf 15972884860936) (lf 67207870) (lf 67207870)) (node (lf 52803) (lf 34421659704) (lf 52803) (lf 52803)) (lf 34560406209)))) (node (node (node (node (lf 34315) (lf 199949) (lf 34315) (lf 34315)) (node (lf 47536805) (lf 8951006083193872) (lf 47536805) (lf 47536805)) (node (lf 8036632260609156) (lf 34418268172) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 28625445) (lf 17624179203132) (lf 28625445) (lf 28625445))) (node (node (lf 40178309) (lf 211273) (lf 40178309) (lf 40178309)) (node (lf 12342799) (lf 33868544046) (lf 12342799) (lf 12342799)) (node (lf 27567950477) (lf 15350796683314) (lf 27567950477) (lf 27567950477)) (lf 28628557)) (node (node (lf 23529856651) (lf 210303) (lf 23529856651) (lf 23529856651)) (node (lf 8470687283) (lf 33887942776) (lf 8470687283) (lf 8470687283)) (node (lf 108227) (lf 17624970881032) (lf 108227) (lf 108227)) (lf 34021435093)) (node (node (lf 14592727393412) (lf 13770115551286) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062723103) (lf 13218614378550) (lf 17062723103) (lf 17062723103)) (node (lf 42571) (lf 8316453114640420) (lf 42571) (lf 42571)) (lf 13378667733375068))) (node (node (node (lf 18092549) (lf 218399) (lf 18092549) (lf 18092549)) (node (lf 60645031) (lf 13767020679192) (lf 60645031) (lf 60645031)) (node (lf 11964549641) (lf 15347299144724) (lf 11964549641) (lf 11964549641)) (node (lf 29151847) (lf 8390126299830352) (lf 29151847) (lf 29151847))) (node (node (lf 37558923) (lf 218453) (lf 37558923) (lf 37558923)) (node (lf 23533014671) (lf 27428165686) (lf 23533014671) (lf 23533014671)) (node (lf 106063) (lf 34409063996) (lf 106063) (lf 106063)) (lf 122479)) (node (node (lf 4464141) (lf 26219720728) (lf 4464141) (lf 4464141)) (node (lf 13081309170838) (lf 7261196016713758) (lf 13081309170838) (lf 13081309170838)) (node (lf 7755433910044820) (lf 6697968765270028) (lf 7755433910044820) (lf 7755433910044820)) (lf 8742593090398388)) (node (node (lf 6414433838244998) (lf 27431583820) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 25954180767) (lf 13218583966774) (lf 25954180767) (lf 25954180767)) (node (lf 104091) (lf 8316453383075878) (lf 104091) (lf 104091)) (lf 9024618900871388))) (node (node (node (lf 6907426824589445) (lf 204075) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 14376787499) (lf 25811255326) (lf 14376787499) (lf 14376787499)) (node (lf 31327621769) (lf 16385209064484) (lf 31327621769) (lf 31327621769)) (lf 31773287)) (node (node (lf 23257750155) (lf 197987) (lf 23257750155) (lf 23257750155)) (node (lf 40818990096) (lf 26893914176) (lf 40818990096) (lf 40818990096)) (node (lf 7825252091006094) (lf 16248993536104) (lf 7825252091006094) (lf 7825252091006094)) (lf 17486885526702)) (node (node (lf 19498866824) (lf 52528712) (lf 19498866824) (lf 19498866824)) (node (lf 16524801579) (lf 13218344370222) (lf 16524801579) (lf 16524801579)) (node (lf 111255) (lf 8385169639098382) (lf 111255) (lf 111255)) (lf 64868023)) (node (node (lf 41760403) (lf 47259664) (lf 41760403) (lf 41760403)) (node (lf 17071673) (lf 15343537888264) (lf 17071673) (lf 17071673)) (node (lf 48719) (lf 16791473516594) (lf 48719) (lf 48719)) (lf 34560925375))) (node (node (node (lf 70153) (lf 202041) (lf 70153) (lf 70153)) (node (lf 25412589197) (lf 54089806) (lf 25412589197) (lf 25412589197)) (node (lf 61707915) (lf 15349720840234) (lf 61707915) (lf 61707915)) (lf 28628523)) (node (node (lf 10615537167) (lf 209269) (lf 10615537167) (lf 10615537167)) (node (lf 25414690453) (lf 28507678796) (lf 25414690453) (lf 25414690453)) (node (lf 21273105) (lf 7329775102217224) (lf 21273105) (lf 21273105)) (lf 65923827)) (node (node (lf 11415071251) (lf 26222876736) (lf 11415071251) (lf 11415071251)) (node (lf 34007775917) (lf 14591905002542) (lf 34007775917) (lf 34007775917)) (node (lf 25473609) (lf 17620140597262) (lf 25473609) (lf 25473609)) (lf 17625670865112)) (node (node (lf 17055249) (lf 14041896491024) (lf 17055249) (lf 17055249)) (node (lf 102083) (lf 34418266120) (lf 102083) (lf 102083)) (node (lf 120549) (lf 8175856285416508) (lf 120549) (lf 120549)) (lf 34560667840)))) (node (node (node (node (lf 75397) (lf 208141) (lf 75397) (lf 75397)) (node (lf 60123813) (lf 47263768) (lf 60123813) (lf 60123813)) (node (lf 27041351) (lf 15347297571854) (lf 27041351) (lf 27041351)) (node (lf 62247653) (lf 8319480261300286) (lf 62247653) (lf 62247653))) (node (node (lf 52765321) (lf 211277) (lf 52765321) (lf 52765321)) (node (lf 29122087) (lf 50423872) (lf 29122087) (lf 29122087)) (node (lf 31867642573) (lf 32002333752) (lf 31867642573) (lf 31867642573)) (lf 34019333837)) (node (node (lf 27824823943) (lf 217471) (lf 27824823943) (lf 27824823943)) (node (lf 15986880039) (lf 23126897694) (lf 15986880039) (lf 15986880039)) (node (lf 15725791765) (lf 8383657542163468) (lf 15725791765) (lf 15725791765)) (lf 34022484693)) (node (node (lf 14430743) (lf 17343528368182) (lf 14430743) (lf 14430743)) (node (lf 8471207455) (lf 28501387322) (lf 8471207455) (lf 8471207455)) (node (lf 63003) (lf 8386959298296868) (lf 63003) (lf 63003)) (lf 13378666925963324))) (node (node (node (lf 9710085) (lf 202021) (lf 9710085) (lf 9710085)) (node (lf 31052357287) (lf 12531143830552) (lf 31052357287) (lf 31052357287)) (node (lf 5911824443228325896) (lf 15346766466084) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 27037223) (lf 17623922301032) (lf 27037223) (lf 27037223))) (node (node (lf 40705675) (lf 217431) (lf 40705675) (lf 40705675)) (node (lf 32123999887) (lf 33333768246) (lf 32123999887) (lf 32123999887)) (node (lf 6020685853485732934) (lf 15350799829054) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 29138479)) (node (node (lf 4463113) (lf 26212352024) (lf 4463113) (lf 4463113)) (node (lf 16930540702870) (lf 12530343767086) (lf 16930540702870) (lf 16930540702870)) (node (lf 45651) (lf 8386818638116876) (lf 45651) (lf 45651)) (lf 33354359)) (node (node (lf 7656974857) (lf 28505325652) (lf 7656974857) (lf 7656974857)) (node (lf 34275684015) (lf 17480549957690) (lf 34275684015) (lf 34275684015)) (node (lf 25475669) (lf 8390120662685734) (lf 25475669) (lf 25475669)) (lf 8918858818762940))) (node (node (node (lf 10231303) (lf 201009) (lf 10231303) (lf 10231303)) (node (lf 10492233332311050) (lf 28495620126) (lf 10492233332311050) (lf 10492233332311050)) (node (lf 8177644761352328) (lf 15347303863334) (lf 8177644761352328) (lf 8177644761352328)) (lf 31773257)) (node (node (lf 27552717445) (lf 212331) (lf 27552717445) (lf 27552717445)) (node (lf 10774259678340642) (lf 50380864) (lf 10774259678340642) (lf 10774259678340642)) (node (lf 107089) (lf 16799286225004) (lf 107089) (lf 107089)) (lf 56941)) (node (node (lf 27955371144) (lf 49187) (lf 27955371144) (lf 27955371144)) (node (lf 5658706694147429402) (lf 14592733915182) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 114375) (lf 6626363338413070) (lf 114375) (lf 114375)) (lf 13237654830239832)) (node (node (lf 16530959) (lf 26881331216) (lf 16530959) (lf 16530959)) (node (lf 17070649) (lf 14522662278152) (lf 17070649) (lf 17070649)) (node (lf 130783) (lf 13081949796408) (lf 130783) (lf 130783)) (lf 9024756340350174))) (node (node (node (lf 9293625257364484) (lf 198973) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 31859235493) (lf 66148476) (lf 31859235493) (lf 31859235493)) (node (lf 10891856397) (lf 15350794586154) (lf 10891856397) (lf 10891856397)) (lf 62773995)) (node (node (lf 4866635143709728266) (lf 214393) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 32930883221) (lf 34144844876) (lf 32930883221) (lf 32930883221)) (node (lf 25469457) (lf 7331286930716680) (lf 25469457) (lf 25469457)) (lf 65922739)) (node (node (lf 18977856170500) (lf 33874073724) (lf 18977856170500) (lf 18977856170500)) (node (lf 33873296052) (lf 7261747920015406) (lf 33873296052) (lf 33873296052)) (node (lf 23368217) (lf 8316450967156756) (lf 23368217) (lf 23368217)) (lf 32831035)) (node (node (lf 25440785) (lf 7048850952969232) (lf 25440785) (lf 25440785)) (node (lf 5840188786643076100) (lf 15346760174604) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 124647) (lf 8317006091683900) (lf 124647) (lf 124647)) (lf 199939)))) (node (node (node (node (lf 99975) (lf 206095) (lf 99975) (lf 99975)) (node (lf 85543) (lf 26883428376) (lf 85543) (lf 85543)) (node (lf 52792967) (lf 15350787246094) (lf 52792967) (lf 52792967)) (node (lf 64346853) (lf 8177094309748804) (lf 64346853) (lf 64346853))) (node (node (lf 3938827) (lf 210255) (lf 3938827) (lf 3938827)) (node (lf 6319525391) (lf 55666772) (lf 6319525391) (lf 6319525391)) (node (lf 31863442061) (lf 15350799304764) (lf 31863442061) (lf 31863442061)) (lf 34019330733)) (node (node (lf 7258857692533894) (lf 24196957712) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 5588619561984091174) (lf 24200639518) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 32940337861) (lf 17614234470412) (lf 32940337861) (lf 32940337861)) (lf 33484548789)) (node (node (lf 41759383) (lf 14045667956808) (lf 41759383) (lf 41759383)) (node (lf 17062194719) (lf 14183102979144) (lf 17062194719) (lf 17062194719)) (node (lf 113355) (lf 8388196248887332) (lf 113355) (lf 113355)) (lf 34023008957))) (node (node (node (lf 43324037) (lf 197927) (lf 43324037) (lf 43324037)) (node (lf 61165193) (lf 14588955371544) (lf 61165193) (lf 61165193)) (node (lf 31325523653) (lf 29973573668) (lf 31325523653) (lf 31325523653)) (node (lf 61197991) (lf 17624997095532) (lf 61197991) (lf 61197991))) (node (node (lf 53302923) (lf 215387) (lf 53302923) (lf 53302923)) (node (lf 32128196239) (lf 52465722) (lf 32128196239) (lf 32128196239)) (node (lf 32132931271) (lf 16247776925758) (lf 32132931271) (lf 32132931271)) (lf 34288291535)) (node (node (lf 21242381) (lf 100012) (lf 21242381) (lf 21242381)) (node (lf 16257413657) (lf 17478146128942) (lf 16257413657) (lf 16257413657)) (node (lf 60999) (lf 17618529454092) (lf 60999) (lf 60999)) (lf 65400563)) (node (node (lf 14863981684872) (lf 17350645315704) (lf 14863981684872) (lf 14863981684872)) (node (lf 17480567057582) (lf 14182007217216) (lf 17480567057582) (lf 17480567057582)) (node (lf 32815701) (lf 8316453919946794) (lf 32815701) (lf 32815701)) (lf 13449173917023294))) (node (node (node (lf 39654023) (lf 199987) (lf 39654023) (lf 39654023)) (node (lf 23399061130) (lf 34132786206) (lf 23399061130) (lf 23399061130)) (node (lf 20748875) (lf 15350793537574) (lf 20748875) (lf 20748875)) (lf 61198025)) (node (node (lf 14038137640068) (lf 211313) (lf 14038137640068) (lf 14038137640068)) (node (lf 32662973107) (lf 27432884296) (lf 32662973107) (lf 32662973107)) (node (lf 13040393801) (lf 5005819820644360) (lf 13040393801) (lf 13040393801)) (lf 28627537)) (node (node (lf 4938833749578622995) (lf 66160252) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 5660817893911712794) (lf 7260510969424942) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 102039) (lf 34396991502) (lf 102039) (lf 102039)) (lf 34559356649)) (node (node (lf 15277104901262) (lf 37797904) (lf 15277104901262) (lf 15277104901262)) (node (lf 50691260) (lf 14311926571016) (lf 50691260) (lf 50691260)) (node (lf 54885) (lf 16380765699128) (lf 54885) (lf 54885)) (lf 8989227831901374))) (node (node (node (lf 38081159) (lf 197951) (lf 38081159) (lf 38081159)) (node (lf 16243074880676) (lf 45642798) (lf 16243074880676) (lf 16243074880676)) (node (lf 5984586550283113540) (lf 15972893773866) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 65920747)) (node (node (lf 23526186635) (lf 199555) (lf 23526186635) (lf 23526186635)) (node (lf 32930876053) (lf 34145369166) (lf 32930876053) (lf 32930876053)) (node (lf 28105347729) (lf 17617723096072) (lf 28105347729) (lf 28105347729)) (lf 16807945813)) (node (node (lf 24333593221) (lf 13426113413166) (lf 24333593221) (lf 24333593221)) (node (lf 8740697655) (lf 14179591298094) (lf 8740697655) (lf 8740697655)) (node (lf 56994457) (lf 7329778860313636) (lf 56994457) (lf 56994457)) (lf 66451187)) (node (node (lf 18979) (lf 8949356815739920) (lf 18979) (lf 18979)) (node (lf 27567426181) (lf 15349712975884) (lf 27567426181) (lf 27567426181)) (node (lf 124611) (lf 8388199470112828) (lf 124611) (lf 124611)) (lf 209815))))) (node (node (node (node (node (lf 5639) (lf 201993) (lf 5639) (lf 5639)) (node (lf 39201293316) (lf 7262018771392528) (lf 39201293316) (lf 39201293316)) (node (lf 8036632798268098) (lf 16385202773004) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 27576869) (lf 8390123615475772) (lf 27576869) (lf 27576869))) (node (node (lf 20573393541) (lf 202053) (lf 20573393541) (lf 20573393541)) (node (lf 89647) (lf 28499814446) (lf 89647) (lf 89647)) (node (lf 31864494795) (lf 16797527500842) (lf 31864494795) (lf 31864494795)) (lf 8812479994762410)) (node (node (lf 23529857679) (lf 215421) (lf 23529857679) (lf 23529857679)) (node (lf 8597930391455892) (lf 65073248) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 43603) (lf 8599298724896776) (lf 43603) (lf 43603)) (lf 34022484723)) (node (node (lf 14588969297028) (lf 26218119214) (lf 14588969297028) (lf 14588969297028)) (node (lf 8740695583) (lf 8953896327770158) (lf 8740695583) (lf 8740695583)) (node (lf 47691) (lf 34402758692) (lf 47691) (lf 47691)) (lf 129661))) (node (node (node (lf 68101) (lf 214297) (lf 68101) (lf 68101)) (node (lf 10351222038742022) (lf 33325903896) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 9816541705) (lf 34418269198) (lf 9816541705) (lf 9816541705)) (node (lf 60132005) (lf 8319482677219408) (lf 60132005) (lf 60132005))) (node (node (lf 19668491) (lf 212309) (lf 19668491) (lf 19668491)) (node (lf 14910508559) (lf 47739958) (lf 14910508559) (lf 14910508559)) (node (lf 8318658068976780) (lf 16247776401468) (lf 8318658068976780) (lf 8318658068976780)) (lf 16317982808236)) (node (node (lf 74257) (lf 51195928) (lf 74257) (lf 74257)) (node (lf 33201942195) (lf 8949358694788126) (lf 33201942195) (lf 33201942195)) (node (lf 32941386389) (lf 13075507343372) (lf 32941386389) (lf 32941386389)) (lf 8883537143515348)) (node (node (lf 41758343) (lf 17481641819208) (lf 41758343) (lf 41758343)) (node (lf 25954184879) (lf 17482174757964) (lf 25954184879) (lf 25954184879)) (node (lf 128723) (lf 8385585177187366) (lf 128723) (lf 128723)) (lf 34560400061))) (node (node (node (lf 43330181) (lf 197931) (lf 43330181) (lf 43330181)) (node (lf 60902536) (lf 47266846) (lf 60902536) (lf 60902536)) (node (lf 31329718981) (lf 15352403632164) (lf 31329718981) (lf 31329718981)) (lf 60657319)) (node (node (lf 18427024513546) (lf 217441) (lf 18427024513546) (lf 18427024513546)) (node (lf 33327) (lf 65073210) (lf 33327) (lf 33327)) (node (lf 32132404879) (lf 16246171031632) (lf 32132404879) (lf 32132404879)) (lf 17486886587566)) (node (node (lf 28089589389) (lf 50364451) (lf 28089589389) (lf 28089589389)) (node (lf 8471737899) (lf 17069318926408) (lf 8471737899) (lf 8471737899)) (node (lf 114393) (lf 17624971929612) (lf 114393) (lf 114393)) (lf 64874167)) (node (node (lf 79387) (lf 21244165136) (lf 79387) (lf 79387)) (node (lf 98881) (lf 14183617829964) (lf 98881) (lf 98881)) (node (lf 33880910028) (lf 17623369175082) (lf 33880910028) (lf 33880910028)) (lf 34560931519))) (node (node (node (lf 43855495) (lf 219447) (lf 43855495) (lf 43855495)) (node (lf 25412589221) (lf 50419776) (lf 25412589221) (lf 25412589221)) (node (lf 53843595) (lf 14523744937002) (lf 53843595) (lf 53843595)) (lf 17073763371208)) (node (node (lf 73231) (lf 199029) (lf 73231) (lf 73231)) (node (lf 32527967890) (lf 33875359816) (lf 32527967890) (lf 32527967890)) (node (lf 13040392777) (lf 7328538151626760) (lf 13040392777) (lf 13040392777)) (lf 124531)) (node (node (lf 47003283) (lf 26213924894) (lf 47003283) (lf 47003283)) (node (lf 42445340733) (lf 13767268135982) (lf 42445340733) (lf 42445340733)) (node (lf 23374409) (lf 8387368662370318) (lf 23374409) (lf 23374409)) (lf 17625670871272)) (node (node (lf 8139281) (lf 24204353552) (lf 8139281) (lf 8139281)) (node (lf 67207868) (lf 16247762769928) (lf 67207868) (lf 67207868)) (node (lf 58987) (lf 34422185016) (lf 58987) (lf 58987)) (lf 34560669944)))) (node (node (node (node (lf 4650039322884967428) (lf 203021) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 45435525) (lf 21246262296) (lf 45435525) (lf 45435525)) (node (lf 8036632797480068) (lf 15346492262414) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 30722629) (lf 17624984512572) (lf 30722629) (lf 30722629))) (node (node (lf 27017941637) (lf 213321) (lf 27017941637) (lf 27017941637)) (node (lf 29122091) (lf 34136980526) (lf 29122091) (lf 29122091)) (node (lf 31863445133) (lf 16385212734514) (lf 31863445133) (lf 31863445133)) (lf 28625485)) (node (node (lf 27824823947) (lf 211867) (lf 27824823947) (lf 27824823947)) (node (lf 7664854567) (lf 34156379256) (lf 7664854567) (lf 7664854567)) (node (lf 124627) (lf 6624438924614668) (lf 124627) (lf 124627)) (lf 34021435061)) (node (node (lf 14592728181380) (lf 14044993460278) (lf 14592728181380) (lf 14592728181380)) (node (lf 8471211567) (lf 17066905104438) (lf 8471211567) (lf 8471211567)) (node (lf 63059) (lf 8386821859342372) (lf 63059) (lf 63059)) (lf 13378667733375036))) (node (node (node (lf 5511685) (lf 205089) (lf 5511685) (lf 5511685)) (node (lf 48057991) (lf 14041898588184) (lf 48057991) (lf 48057991)) (node (lf 14112033289) (lf 15350788818964) (lf 14112033289) (lf 14112033289)) (node (lf 27577895) (lf 17623916009552) (lf 27577895) (lf 27577895))) (node (node (lf 40704651) (lf 210263) (lf 40704651) (lf 40704651)) (node (lf 32123999911) (lf 27696602166) (lf 32123999911) (lf 32123999911)) (node (lf 14919441935) (lf 34415147068) (lf 14919441935) (lf 14919441935)) (lf 29152847)) (node (node (lf 4464137) (lf 13424765463576) (lf 4464137) (lf 4464137)) (node (lf 16930540709030) (lf 13215371132958) (lf 16930540709030) (lf 16930540709030)) (node (lf 8600134121530516) (lf 6909074999375884) (lf 8600134121530516) (lf 8600134121530516)) (lf 8883330578753716)) (node (node (lf 78361) (lf 17069861826636) (lf 78361) (lf 78361)) (node (lf 34276212399) (lf 17341768299574) (lf 34276212399) (lf 34276212399)) (node (lf 128667) (lf 8386822127777830) (lf 128667) (lf 128667)) (lf 9024618900871356))) (node (node (node (lf 69127) (lf 207147) (lf 69127) (lf 69127)) (node (lf 14376785419) (lf 26885001246) (lf 14376785419) (lf 14376785419)) (node (lf 8177645701663940) (lf 16797525927972) (lf 8177645701663940) (lf 8177645701663940)) (lf 16267923017)) (node (node (lf 27552717451) (lf 200035) (lf 27552717451) (lf 27552717451)) (node (lf 91699) (lf 27430787136) (lf 91699) (lf 91699)) (node (lf 8389164252632206) (lf 16386432490600) (lf 8389164252632206) (lf 8389164252632206)) (lf 8953285932850350)) (node (node (lf 14313150027912) (lf 53577292) (lf 14313150027912) (lf 14313150027912)) (node (lf 8471209515) (lf 13768100188206) (lf 8471209515) (lf 8471209515)) (node (lf 108231) (lf 6626088460504078) (lf 108231) (lf 108231)) (lf 8953906156129462)) (node (node (lf 41760395) (lf 24465402896) (lf 41760395) (lf 41760395)) (node (lf 17071673) (lf 15344343197704) (lf 17071673) (lf 17071673)) (node (lf 65119) (lf 8316454993688626) (lf 65119) (lf 65119)) (lf 34291445439))) (node (node (node (lf 9804456457) (lf 205113) (lf 9804456457) (lf 9804456457)) (node (lf 31859235499) (lf 55662676) (lf 31859235499) (lf 31859235499)) (node (lf 8247326714725514) (lf 14525355555882) (lf 8247326714725514) (lf 8247326714725514)) (lf 29152811)) (node (node (lf 4865508142411944966) (lf 203659) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 32932981427) (lf 53526604) (lf 32932981427) (lf 32932981427)) (node (lf 25469513) (lf 7330049980126216) (lf 25469513) (lf 25469513)) (lf 64349875)) (node (node (lf 11415071237) (lf 27431622732) (lf 11415071237) (lf 11415071237)) (node (lf 34006723245) (lf 23379080238) (lf 34006723245) (lf 34006723245)) (node (lf 31769177) (lf 17623361835022) (lf 31769177) (lf 31769177)) (lf 17625670340824)) (node (node (lf 25443857) (lf 14179335445520) (lf 25443857) (lf 25443857)) (node (lf 104131) (lf 15343538936844) (lf 104131) (lf 104131)) (node (lf 124645) (lf 8316593774820412) (lf 124645) (lf 124645)) (lf 34560143552)))) (node (node (node (node (lf 99973) (lf 197903) (lf 99973) (lf 99973)) (node (lf 24338844293) (lf 24467500056) (lf 24338844293) (lf 24338844293)) (node (lf 20745735) (lf 29967806478) (lf 20745735) (lf 20745735)) (node (lf 64344805) (lf 8389849006002238) (lf 64344805) (lf 64344805))) (node (node (lf 52769417) (lf 212301) (lf 52769417) (lf 52769417)) (node (lf 16539151) (lf 52521032) (lf 16539151) (lf 16539151)) (node (lf 29717011085) (lf 67223096) (lf 29717011085) (lf 29717011085)) (lf 34019333805)) (node (node (lf 27829018247) (lf 219519) (lf 27829018247) (lf 27829018247)) (node (lf 8470160935) (lf 17477874023454) (lf 8470160935) (lf 8470160935)) (node (lf 6128983214411523140) (lf 17611281669132) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 34022484661)) (node (node (lf 14429715) (lf 17480967322678) (lf 14429715) (lf 14429715)) (node (lf 17062196783) (lf 14044590282816) (lf 17062196783) (lf 17062196783)) (node (lf 6237280849675981850) (lf 7331840444631076) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 34560407285))) (node (node (node (lf 18106885) (lf 204069) (lf 18106885) (lf 18106885)) (node (lf 15829952974470) (lf 13218338603032) (lf 15829952974470) (lf 15829952974470)) (node (lf 5912387943877872648) (lf 14522669618212) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62771943) (lf 17624190737512) (lf 62771943) (lf 62771943))) (node (node (lf 44899979) (lf 218455) (lf 44899979) (lf 44899979)) (node (lf 25681546895) (lf 33870641206) (lf 25681546895) (lf 25681546895)) (node (lf 6020121941324106766) (lf 14319174328382) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 17074789935)) (node (node (lf 4463113) (lf 17343520503832) (lf 4463113) (lf 4463113)) (node (lf 8739122713) (lf 13217538539566) (lf 8739122713) (lf 8739122713)) (node (lf 45639) (lf 17617455708172) (lf 45639) (lf 45639)) (lf 31780407)) (node (node (lf 14955017) (lf 17483252431956) (lf 14955017) (lf 14955017)) (node (lf 34275683999) (lf 7191381591232576) (lf 34275683999) (lf 34275683999)) (node (lf 25475661) (lf 17623904999462) (lf 25475661) (lf 25475661)) (lf 9024618093459644))) (node (node (node (lf 18619911) (lf 203057) (lf 18619911) (lf 18619911)) (node (lf 23533541003) (lf 41467934) (lf 23533541003) (lf 23533541003)) (node (lf 8177645701663880) (lf 29974097958) (lf 8177645701663880) (lf 8177645701663880)) (lf 12674634408839240)) (node (node (lf 27560059533) (lf 199021) (lf 27560059533) (lf 27560059533)) (node (lf 10774259140674578) (lf 33336389696) (lf 10774259140674578) (lf 10774259140674578)) (node (lf 10892384841) (lf 34421718636) (lf 10892384841) (lf 10892384841)) (lf 29151825)) (node (node (lf 27955370120) (lf 49219) (lf 27955370120) (lf 27955370120)) (node (lf 5660817894048293930) (lf 24204853294) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126687) (lf 7330600541250574) (lf 126687) (lf 126687)) (lf 13237654830231608)) (node (node (lf 5155429569463331854) (lf 27418204176) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 33341) (lf 15347295998984) (lf 33341) (lf 33341)) (node (lf 114335) (lf 14318905096248) (lf 114335) (lf 114335)) (lf 9024756340341950))) (node (node (node (lf 9293625259201030) (lf 203069) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 31855037069) (lf 66672766) (lf 31855037069) (lf 31855037069)) (node (lf 14651005453) (lf 14527771484202) (lf 14651005453) (lf 14651005453)) (lf 65919723)) (node (node (lf 4866635143709728262) (lf 215971) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 25414683285) (lf 28508203086) (lf 25414683285) (lf 25414683285)) (node (lf 28105874121) (lf 8316449356544008) (lf 28105874121) (lf 28105874121)) (lf 8813030826419378)) (node (node (lf 24333593235) (lf 34142509182) (lf 24333593235) (lf 24333593235)) (node (lf 33873296044) (lf 13767274434606) (lf 33873296044) (lf 33873296044)) (node (lf 31765017) (lf 8386957150813204) (lf 31765017) (lf 31765017)) (lf 33355323)) (node (node (lf 25461273) (lf 11976541494288) (lf 25461273) (lf 25461273)) (node (lf 5840189336398889988) (lf 14522663326732) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 118467) (lf 17618542037052) (lf 118467) (lf 118467)) (lf 201607)))) (node (node (node (node (lf 75403) (lf 210195) (lf 75403) (lf 75403)) (node (lf 13838863879) (lf 27420301336) (lf 13838863879) (lf 13838863879)) (node (lf 60661447) (lf 15352397864974) (lf 60661447) (lf 60661447)) (node (lf 62245573) (lf 8317831799152708) (lf 62245573) (lf 62245573))) (node (node (lf 11278859) (lf 213327) (lf 11278859) (lf 11278859)) (node (lf 14910510631) (lf 92256) (lf 14910510631) (lf 14910510631)) (node (lf 31867640461) (lf 14527776202812) (lf 31867640461) (lf 31867640461)) (lf 31869737645)) (node (node (lf 7259957204161670) (lf 13424763366416) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 5588619561984091158) (lf 14042973902878) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 29181184661) (lf 6626088192068620) (lf 29181184661) (lf 29181184661)) (lf 34021427925)) (node (node (lf 40185479) (lf 14183106911304) (lf 40185479) (lf 40185479)) (node (lf 17062190623) (lf 14595419842632) (lf 17062190623) (lf 17062190623)) (node (lf 128733) (lf 8599302482993188) (lf 128733) (lf 128733)) (lf 34560404205))) (node (node (node (lf 51712645) (lf 200999) (lf 51712645) (lf 51712645)) (node (lf 61164169) (lf 8740313239693336) (lf 61164169) (lf 61164169)) (node (lf 27030030985) (lf 14525085546532) (lf 27030030985) (lf 27030030985)) (lf 64872167)) (node (node (lf 7118946179815563) (lf 207763) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 16380782793894) (lf 53516346) (lf 16380782793894) (lf 16380782793894)) (node (lf 28105870991) (lf 16385215880254) (lf 28105870991) (lf 28105870991)) (lf 34288291503)) (node (node (lf 8713) (lf 51207214) (lf 8713) (lf 8713)) (node (lf 21449081646104) (lf 24474900534) (lf 21449081646104) (lf 21449081646104)) (node (lf 36375) (lf 17620140072972) (lf 36375) (lf 36375)) (lf 66974455)) (node (node (lf 29031214228) (lf 17488621141116) (lf 29031214228) (lf 29031214228)) (node (lf 17480567057566) (lf 8740318608402496) (lf 17480567057566) (lf 17480567057566)) (node (lf 32815693) (lf 8386822664648746) (lf 32815693) (lf 32815693)) (lf 13449173914926142))) (node (node (node (lf 43848327) (lf 202035) (lf 43848327) (lf 43848327)) (node (lf 31452649643) (lf 45701166) (lf 31452649643) (lf 31452649643)) (node (lf 20223499) (lf 15352404156454) (lf 20223499) (lf 20223499)) (lf 33481411273)) (node (node (lf 7189451020506244) (lf 215409) (lf 7189451020506244) (lf 7189451020506244)) (node (lf 32662447763) (lf 27701320776) (lf 32662447763) (lf 32662447763)) (node (lf 21274185) (lf 6694669693491208) (lf 21274185) (lf 21274185)) (lf 55913)) (node (node (lf 39660179) (lf 66684542) (lf 39660179) (lf 39660179)) (node (lf 96829) (lf 12530323844142) (lf 96829) (lf 96829)) (node (lf 126615) (lf 8316450161850382) (lf 126615) (lf 126615)) (lf 34559355625)) (node (node (lf 15281266963606) (lf 33323806736) (lf 15281266963606) (lf 15281266963606)) (node (lf 34410429628) (lf 14527762571272) (lf 34410429628) (lf 34410429628)) (node (lf 58981) (lf 16793084132408) (lf 58981) (lf 58981)) (lf 34560932601))) (node (node (node (lf 27015844487) (lf 201023) (lf 27015844487) (lf 27015844487)) (node (lf 16241060825228) (lf 25815449646) (lf 16241060825228) (lf 16241060825228)) (node (lf 5984022775292528652) (lf 16246161070122) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 62772939)) (node (node (lf 27821153931) (lf 201607) (lf 27821153931) (lf 27821153931)) (node (lf 12943601780884) (lf 55623764) (lf 12943601780884) (lf 12943601780884)) (node (lf 28105611464) (lf 7331836686534664) (lf 28105611464) (lf 28105611464)) (lf 16808995413)) (node (node (lf 28628560517) (lf 13770113454126) (lf 28628560517) (lf 28628560517)) (node (lf 8740697647) (lf 14591908161582) (lf 8740697647) (lf 8740697647)) (node (lf 65385161) (lf 8385310030842916) (lf 65385161) (lf 65385161)) (lf 66451179)) (node (node (lf 20003) (lf 7050087903559696) (lf 20003) (lf 20003)) (node (lf 30791799493) (lf 15349981412364) (lf 30791799493) (lf 30791799493)) (node (lf 16661580728514) (lf 17620152655932) (lf 16661580728514) (lf 16661580728514)) (lf 213919))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x67699de10084e613a99c26818cda12a908e4248fe63fb90a641f9696185844611099e631880aa68299ca15e99f61e68276166569710685c54f9d9e64f9841a04d923a73099da677840274899e2187969667a84ea6818cda12a90924258fee3fd907e42f84461108bc674756971a49695748d3e6106813600f923a73099da67784027489df667a85c617386162fa844641f8fee4249d9a12a8cde6825df7106813600f923a73099da677840213a9a0633684aa4248fee41f9df311186161715d234f9841a04d803e48e9cc267784022f084aa4238fe643485c674886161ec9da7722867d766c03e48e99de1e9969a5a585c6173868e2fc99f61d58d8d74ccbf23635d2b3c59a0573dc5e274599e14f9d23a73094bd4f4c5ae74a84413f8cfe2007523b679923a4f9842a4f487a61e699ea67d9dd217c85d66739a0e67882b6374840673d99da769861e16b90ba3fb907e111844231880aa68299ca1599d9d73dd9e64f4879a67d923a1559e0212f53d348e9cf667d93d2676855674c816205b99c20a899ca09693ca14d9a0a34084bd4f4dcf667d923a4f484ba13185664f5ccf672153d367993d218799e276986160ff923a00f816205b85d267099ca2fc825a12f859a75a9df54f4dcf667d923a74c816205b99c20a899ca09685264f293d61d393d174cdcf667d9d9a1599d327215d9b48e84b973dd23a6799d9a3f9907a78199da0ff85221889df2111844231880aa73d5e07785816205b9e05785c476680923a36f8db26819a0a33d855e1305e076708476680923a67282a214b825a78193c9766d0a6766816205b99c2672852e76cc25a1665d9b74c9d9a42993e6109923a130850e1669c86093856a06d99ca09699c174cd23a74c53e748e93e67858c3610d80864f3856a7218cf676c53cf67099ca0a8825a4f35e174f99a021239e071579cfb36c9a094f9d23a73e99da11d9a024f984c2780ccf6766cd0272153e7781923b134841a670923a78584b605b99ca78082a209699da4f9852e14d9d9a67d9d7e6825e1748e84d6784cd9a7215e0f31b9db516ac3fe18785a948ec4d648e856a721523b14399e613399ea1e984d2670841a13599ca0a8825a48e859a4298fe641e9df6676855e7215df71439df202a99f677d8449782d07a47e90a61665e070099d053facfea0075e0373e84d277fd9c267282a209685264f950ef47790ed73edcfa5995dfb0ff850e111844a18b80aa67d85626725df731885666825df314383fe18884461108c6202a9a0a15a99c977bcf0e3525deb3418b61779c15a778c2626725ddf2898a2a67f9ddb1f5881f24e881d775c7d23078a2a1fc5dd302385ee10d504741191de4075dcf24d89162d850b73f990b616b5dcb47e90b5771c7921a386c53dbcf9a1de4f5f3d78b3e3db5dc3670813e01782760615dbf1f5881d76ec0d22b05db73e68d8d475d1b64755db300984c576bd01a76ad1fe42a5da7143852a1499da368299ca767c16e3665d9b1438be632184ca682816e14d99c973fdd2e73f51b33fe91b1765d1fa41e5d933fd9081763c08610d5d8b13a9d01417d1b64175d870238c4a10d40cb1f680ca2648c822115d8333684a575fcd8e3e69a1175ecd4675dccee33c8b6175cc7ee67f5d6f43f874636f8db23dc9a066828cea3635d230b185c60239d2175ad07a47e90a5759c35619a5d6375884a66708cda13b9a05758c13e1285d5f33a9a05756d1fe4245d571a3869e67885d667a5d5304f86c61289d2e43a5d4f47e90d1752dd2e4055d471759ced750c7d60258c4e2055d3f3e68fd974eca2628a99fe74dc7d60258c4e2065d3333d84c574bd1fa4235d2b41f9d2747f90b9748c31a0c283422be8385747c01216b49572a68669252c9562ce8949409d17e4095d1b407910f477910d745c61e6795d134779069743cdde1735d0b3128dde173802a10d5d0710d8c42740cdbe6815cff405819173ec52614a9cf76729a0a05b9cf334084c173bc5c6172802a2f78435355c4f2354cd522f68d5573ac40202a853a11250534879051739cc6e3335ce330c8ccd091cc3e3d6424309080320914e5b37785e63965cdf0298c5e1125cdb123848230d8ccd735cdde30b8e4d734c16e733ccf61325ccb3218cea3675cc747c91274719125730d9da14499dd727cba6727488f1579cbd21ec88e21e8ac172fcd023645cbb33e8d8972ddc960f29cb30e7804922cc83620e846d229c8b22a488a533fc7d62948c462074cfb33f8cfa2d85caf2c0838572ad186729d20a453514b482918523fc8ba23f4f9f2ea8ac23e78b61400d0024525ca32e9883223189ee2665c9f20c89a1366cd021324d973668be63655c9b2c183850e2d05a465922d0ddc38a2a68375725c3460e683c9724c57611b4d3730b8ccd34acd2a34d8bfd723cd2e34e8bfd5c7caee19d8ead369cdae3699c0151cd4725cc866e5c75c8b67383666795c876828daa681416705781662d8454710085461a384a5720c3fa1055c7f02081b9) (ReplayFast.packedGroup 6 0x1d39ced2f2c5d675196661d396851b9c78e1e999ea68485d61b98f4e721449f10f99e648e9cc267699de100849e6828cde2f2844a00384aa4238fe642987b248e9cc21669c8613b82766704bcb48e99de6828cde100907e3fb909212a813e67084ee721449f106843e12399e648e9cc267699de1008c6e1278616111907a41f8fe63fb90a64248bca672814a12a8cda68184ea13b99ea6709dfe0a887a6096874e4fd4bcb185841a48e9cc215e8e5a1ec969a00d875674c85cd127c48e48e9cc267784022f29d62382849e5894e0b106923a73099de1008bca17182c6673848e31b99e612a8cda68184ea13b99ea670805e1e98e0a46bc59a76b8185406d1fe4064e0b088923a730824e09691ae6724bcb123843e48e99da67790923fb907e73a99ca15e841a1728bf21a5de0e684443f12399e648e9cc267699de1008bc22f28c6268286963828616187843e18899e267d962642390963f98ff64298ff24f487a667a84e65a599c20ac82c604f801e01799cd589c41a48e99de10084aa04f814a17299c26728bf237784e613b857a68399ea6819e0e3c58f5e5ac53d367999da382862267d861e67886161a5841a3189a0a315822248e9cc2166824e77891af15e969a171803608d87623638bf21724e0b1a5841a6768c626828bc612399e648e9cc26778402382800e005813e052844267099ca41e907e1398fe63fb99ea429909242e9d6216b868e67899f6684857a3969e0e00d8bf21734e0b1a5841a10799da3189a0a3158bca2f08bb6679822248e9cc2677840274784aa678908e4248fe63fb90a6434910641f8442000809e02a99ca39699f61e68e0a1a0867e6738ea20d782c60c59cda0128a2621287d675c4e5b088923a730857a5a487b2166969a093875208d4e0b0b5923a73099de1008bc212a908e3f990d2679879a76946976768c626828c562f28bc22ed848e30d99e648e9cc267784021a5804e0218096023842667093ce67f99ce599813e15e9d1e12a99f6678908e1e686223f990d244186823a89cda21287ee2898a2a3969a0d1a5cbc61238c3648e9cc267699de10084361a58e0a67a85d677499e26739d1e0ad800e4f44e0b1a5848e30d84366768c626828bc2679923a73099de10087a638284a612a9d56003814a67d8442672857a41e966e59a8fe61d490a643496261668fff0f3867d382d9e61e986961238c3610d99da48e9cc2677840242390923f98fee434907e19f84420039d1e67885e272246971238c3610d99da3189a0a3198c562f18bc22ed99e648e9cc267784025ef97c6187862273d99e267385d617999ea68387a6382869a1a591ae01185be0b38bfe33a8cfa6818b663c58ffe12a908e4f9cfe643a86cd3ffd9f66829a123e6923a67797c25ee81560528b2e672917615e8ffe59e92223e051af48e9cc2679848e30d8bc26768c62682843618799e217599ea1e9862267d861667784021748bf246b8fe642384aa05299ca15e9e0e1f3966d46bd9e61238c3610d99da18799e217599ea1799a0e18590ea7794e0b1e9923a677840275484a6670908e3f990ea47386ca3829d29088dd222f19d1667882224f9802648e9cc267699e61238c3610d85e217585e667399ea68387a6766908e3f990a643a91ae473859a0939df27488bb63189a0a77199ca09699c207288e23829a063c58d25382ccea7779dee3825de71e986ce3c585d26818bf277b5dc748e99de15e9dc667d5d2374599e200982221238c3610d923a766908e3f9901617899ce74899da77999dd77cc026088848e30d8436766908e3f9901674599e217899ce748923a67699de2f09de773a99ca0569dc1766dd224f9813648e9cc267699de10084a212a9d562f08cde67d9cea682857a6725d2374599e20888136009923a73099de100907a41f8fe63fb9016473909212a8bba2f38cd23369a06310843617885e66739a0e77b9dc27778e09745c22204d923a73099da6778402745907e3fb909242e84a212a86922f38cda67a9a063109dd267399e60ad861e16b5d1704d9d1e48e9cc27455d1f48e9cc267699de1008bc22f184aa42490963fb8ff6679907e42f9d1d088c13648e9cc267699de1008222678874642490963fb8ff641f90be7488bc66799d1f1879d1e1105d2348e9cc204d822267887464248fee41f9d1767699de1009d16111474748e99de1009d6212a869233699ea13a9a05088c13648e9cc267699de1009d2208887466818502336815a12a99ca43fd0967649ce91d1c22274899ea10693e604d803e48e9cc267699de10084ee6709df248e99de100907a41f8fe63fb90a64249d6212a868e33799f6682857a67999ca1e99db1088dd2267a93e604d923a73099da67784022f08c5631884aa682908e4248fe63fb99e642990fe1e9859a7669a0613b8cea670825a672822215e8d8a67d8f721a386221d15d9b48e9cc2677840204d8bc212a908e3f990a674899ea67987a61668d127798501748d3e604d803e48e9cc2)) (q (ReplayFast.packedGroup 6 0x3638f720f387494b5d9e61e692d64f399ca4f4816267093e709693d71d192da16653d336693d613253cf05b9cd278452db76a90654b5c53214b9da1441cc7a441523b3218d8d476c1762d841cb77599fd070c1c200981c943bd0ee41a51cf2c18381468c2c617690ba1738bf23798d4a3d38ed1441c0c611b50f72c18e7e3b5453f337853d43cda0a672854b337854a05284a91d1c1f267483fa1d1509302a853a0fe90921128bb62f084123fe8e59424c3fa41e907e47e91fe41890921048bba396474710486e61038c1a683874668150eb46d90f1434cc6e36350bb0b185ea7434e5b052853a12a453f14f8c6239650b73a190832bf8cca3b54ffb74b90613fdd17e4444fef76590613f9c91e24f8b613b7d48e50a8ecf0f5953d382ccda3494cff31c8bfd316c83a01244a3146814a1284bcf2f98bf211b803617445473378545178c50e178881f00c803e11b8bea17445e3143881e11b803603185d26728bf214685e1207c50e2f98c861329a0a14799dd1d1cc3a07c99d2013806e01a806267f99ce67087d6294881d1b9c3fa308841117cc13a17bc25a06144a30fe84a1178c4ca67745ab2bc8ac1127c092294831910fc09233f41f348e99de10081f211d99e6680843e12785aa67a87a617899f61a39d6242390923f98fee429859a36c8dbe6829a0632184ee670825a67280c615d9c921859d6d178c1f210f847668085e267084ee74045e307c85aa10f8476680923a060850236c9a0a321857233a9d7d16ac43e07c84767629a01127d23a16a99dd10fc1f248e99de10f8cda3379a066828c42127843602193ce15d96661269681127c1f248e99de10f8cde6828c863348bc267985e267a85d667885ee186849e67d45e348e99de10f8cda6818c423348bce2ee81f211d9a0267987a617899f61a38d4a6848f0e3cf86ca68390f63a98e023fe91d9178c1f248e99de10f8cde6828c86334849f15c9d7d10fc1f211d9a0210f8c5a68285f267a86e612785e267d45f307c8476680843e3169a0a17c874659985764f38086741474717c99e648e99de1458e0a67d45f348e99de16a81f2679847668085f26838ea617599e210f8c5a682874667d857259d8bca1ed87b259b4bcb3b38a963b74747679923a67784021e69d5618684a61a09d4e423443f48e99de1d199ea10f99f61458bca1758ff66784bcb07c99e610f99f648e99de1459666114967e1869cee678443f1d199ea07c99e62f299e2420843e18585ee382c7b242e45ef48e99de10085ee17c99ce68382b637490b638250bb5a187b6684508307c874667a8bca67884766808ff6599857273e4ff707c8476680923a677840217b85f26739a0e3748c063828fe6423919a12a801a2f44e0b07c99e611d9a023a98c0646891ce32b8e062129d392f2c646751474707c847668086e612799f673e85e307c864615c8c8611b80361748bf275f443f07c923a10f99dd127c49e48e99de1459d5617846e748e99de678869217885ab14585aa67d45e3127842a07c99e61e98476680923a6778402129908e3f990ea1b28db236f8f0e6829a0633a8d4916ac1f248e99de1479a0a321850e11d9a0236f9d5e75f449f48e99de12799e21a49681127c1f267987a611d9a0248e99de100849e67d85161a384a64238fe643a86ca36c8dbe6829a063108cea77b449f07c923a67785e2191843f147851a68299ca088cc860319c9107cd23a73099da6778402679848e30d843e07c99e2187844641f8fee42490ba08899ea1a485aa2f384a5088c22248e99de1009dd267382b616b8bce37484aa683813e17c9d8e670422348e99de1009d621d1869204f99ea13999c107cc43e679923a73099da677840207c99f6188844641f8fee4248222758868e67a84e613a99c2681813e33684a9088d23a67784026769cc210f99e607c99f6188844641f8fee424907a3f990ea1e6848e30d82221759d5667a84a676086ca3349dee681422367999da07c99f6188879a48e99de1009cc210f844641e8fe643486823a8907e3fb9092441848e30d92d6599843615f804e02180960238c6e67099fe6739cda04f884a12a8bba74287ee28a9a0d07cc48e30d99e648e9cc2127822207c87a667a85d6599843615e80864f341f3127843e48e9cc267699de2f299ea17885e668381f26818cda3c593e639645e3382968507cd7c61238c360888c6e33a849e35286e63538b8a48e9cc22f281f21788f611b9cb563be8fa22ff8d8e36287da15e8999178c48e31b8f9a7838fca362857a7289cd907cc49e123822230d8cea3538d4a2e2923a7308bca31b843e67699de5a192da59b8bfe15e85ba37a99ca3d8814a02a9cea3e690821df8d8a3fd83a6256903207c4223127843e679822248e9cc267699de6828cde1b98e5a3f99016429859a09393d217896854f4da0a48e9cc2679849e1b999de676843e3378e5a3f990a6166824e405822238285e310985e267381b67704e5b100907a423844a00384a9382d666) (ReplayFast.packedGroup 6 0x34496995f0cbae20c89f65f05def39b8eb1722cafa722453f2eb876e14f5de70608905778c1aa0124a332838a31777c82621b59e72bd99e5775cfbe774ce7e3b45dc71f98865722ce467224a5f2858b862975dc328382d628d5dab2ae8379456d196456513b4879139769ccfa768cc6e36259e728599e55acca165ac469f285869d470d1c64705d9b2a68abe3b45d8f2e28f59295c7fe2955d8b2ea8fbe39f8fad679ce2a6795c8b2858b867225d7f0ce8bae0ee83860df81f60bb9d21428d1c64285d732859c89481ceae197c65e4814e4b74a8ead388dd6e1818e223928bfd75bc3060bd8049758ccaa21b5d5f2318b61755cb5a254465f48291e5196c65a2af865d680da023aa5cf33a59cf1754c342753cafa0df5cf32ea8fc273c5d472838dfe28d566b2d08b3259a5d3b0499cad74adca64795d2304380f6012511339a9111747cb020df50e748290e5745ca0e1f98a2d4f3cee64f350c348790c1742cd7673e5d074f591e1740c826457d21e4578a8573ece8a3a48bfd297cafa2975cf748a9147471914573ccef63eb5cef3918b863d85cc3167832a18f5c931b587cd722c3022975c872b99a1332a8eb159dcb9e1cf9675683cada2778bb1682c2127285a070598049680ca7a21b59ff3a18ed167dcbae1d499ea02d83c567acbae1d4966e1d0839a01259e72e18a5d678c21672859df2d78f61432d1ee43259db462904f47b904d674ce8239e8bfd474d1de47459cf2ea87623eb8b5e0ef59cb3c18f022ff59c32878f0237b57c308489995efca162e08a5d5eeca1629756b31fd8a555a6c8b625456972858a55464d196464465733a86555a4c2c6171568735d8d7e2ff56833858e362ff567f3ba86c23c847c33f187621f0567b2c1837d59dcd663df566f2eb875259ac3520ef56672c19079589c39e07d83b94fdccf613053e746093d748792194f4cb9e39c87123de53cf2e78e721ce8f794b5ce721c49111468d20a48151534548f2247b920d453c872447d14e482911d43ecb0643e514b47b9151444cb9e3b9891e3de9107481920a48850fb0ce837d43ccc6e3ea508f452920541ec3420df506b2858e3233e8bfd416ce0e3898bfd3ffd1964164c8f464919647d4c8b0d08e96198491f3b98f2123cce7e1d2ce3a1d1caf63b447430e783bd105c06e105469f2e087f62964697058855e73c465341e91fa401462f3238c8a2b0461b3408d8d14fce963eb41f32fc82ce173401b18b81f214f99f6143801a67899e6186879a1d1906241991fa47f90fa4358ffe1d0462f14f99f61e8850e4f541f31d1853e67d801a678869e677862e15699ca19499c2096813a07c99d2018855e682868a67a906a477901e0629c8636c88e233d84de680865730a8d4d194c53e67d801a678869e677865618bc53e67d801a678869e677850e07c99d20fe99da18b8696672856a6828c6219484451a5c1f267499da00699e214f99f618b850e0fe80aa194844114fc1f267483fa14f99da155857215b99de68299ca1529096477906a1d1453f1a599de07c99d21d1909241899ca47e857a14f9a091a5c01a67885666828c6277e865341e91fa4188745006c1f20068481178cafe3b4401b1d1906247e908e07c99d20fe801a67d86461788bce20781ca13299ca677854a682869612445e300699f61d1906247e908e07c99d20fe855615c856e43c99dd006c74641991fe42a906247e908e67981f267483fa1e6865218585e2166801a670825a67281ca15d855a68299de337813e12a41cb4418491006d9e607c865218585e21e6874641991fe42a859a00684924419de1006c65218585e2679879a07c99d20fe8746418906641c91fa47f917e42390aa444859a19599de09899ca15d9a0a721801a337854636c84aa67a9a02684800613c8c2a3af8f4e3b19a0e35591a2238893a07299cd195c55e1d24653679879a194850e19599de156855e67293e6670874b72186a333d816213884c5195c65214399e61e68746418906641c91fa47f917e42390d642a91121a0859a3a8801a15d9de1006c1f267483fa6829c86337854636c84aa67a9a026848006006813e31e8c2a3d399c23338d5621288e224e99fe30987e9194d9e61e681f267483fa5f192d667785161d1906241991fa47f908e43590aa1a0859a3a8824e4f486526829c8633785461528db212a99ea6729a02684813e031823e31e8c2a3d399c23338d5620c891e26546534f499e607c99d24b599de145879a1d1906647f90aa166824e43586823a8907245f911241891fa43e908e0fe97c25ef97ba5f18d5a32193ce6818c1a36f8cda7609a0212a86a21a98006006815605299ca031910608d865219583a61d28f7239a8d8e3dd8bda4888cce482884a21e917667f8b2e23c87e94f3cc864b599de14599e61e6874641991fe42a90d6166867e41891fa43e8cea4f353d34b599de14599e61e681f2674874641991fe42a859a435867e41891fa43e908e0fe813612a8cd23379a0a32193cf))) (q (q (ReplayFast.packedGroup 6 0x806c72e7c960171148485804ccba3318bfd803c456120600b1d78fad774cfc6774600715d8d91800dd1a1fa5fff3328ed9445d11641d5ffb35e8d722ff5ff75ee96963d682fe7fccc3e2055fef0e7821e0ee5feb2118ac17f9d2023c6513744d922d28bca2e74add2a3aa5fe33ba91697f3d122458886e0c89fcd410d04247d5fdf39c91624895fdb2fa8e517f5c8ce2545fd33768e517f3c0da0e15fcb20c89957f1c3420e15fc35899199789cb825ef8a5a37c87e27895fbf15a9cbd7eec12e0dd5fb704983757ecc8ba45a5faf2d6894d7eac8267605ecf2da8aca27387e67b35fa70828049086c21a08980497e8df3e3da5f9f07396757e6c1220dd5f973ef8ef67e4ce7e3ea5a036809f8f0b580da0dd5f8b048838576aca9276a5f8739c9ebd7e0d0aa1665f7f3308bfd680d12245c9a017decc4e76f5cd717f9cd61845f772af83857dcd1464635f6f0ce83857dac9b27605f6722887e228c5f6335f8d764165f5f33a8d4d7d6c76e0ef5f57451922a3e0514f1f98b764538a31392ce4a28d5f5302288157d3de2e3c65f4b2e7832a39c904248b8f757d1c96a73d8f757d0c3523a5876e1985f3f2d589517cec07e04c5f373a5876e3ee5f3302d81317c6ce6a7c65f2f00d8309415d1464155f2b7858b61770cdf27705f273598f7d7c8cee63dd5f1f3328bc97c6cd623dd5f171d99e857c4cd2a23289417c3ce8e16e8ded7c2cb263dd5f073b99f0339a8f7540fca0e22b88a620887e240f9ca628b5eff30b8d367becbea3935eb70d29eb57bdceee7bcce6a3de498f33e898e2375def19d9ded7bbc8322665ad30759ad17bac8ce2515ee7209896d7b8c07e2045a0337f8caa68051a705681c50d5c3564695edf72a8a2d7b6c12a2bf8cca79851570f08abe2d78fb923ec7e628c88fa44cd1324555ed725d9cf63df5ed31dc9d897b3ca3272991862ec511f2dd87e64478a317b2c96a37290024725ec70d180497b0ce6a7afcee63de5ebb2d689a57adc5b60b45eb331188157abc8c62655eab2098975398cd6a25d4e573988bde3955ea72da8dfe2ec9caa28d5ea30d182d17a7cc8611b5e9b073896d7a2c7667a25e973a58fad7a4cc322055e8f31b8fb97a2c4521625e871148669759c45e7595e277898ea97a0cd223725e7f32a8871790cd021315e2729e886577ccef63ea5d8322e896972dced61f88c9621959f75a599eb024881559dc8c6266521f35987363e0490f2438b61482cd6225a51ff3b9967547ed072409819547bce863b551eb37c8f19477c07601f8a59471c35646dc0c22b051ab2019695469c34a012519f2e69df141ace1241a519b2be9e41465cb72789517f0d499e945ec35267d51772eb9cb5105cc261054e5b0ff8e5916bc40276044430ff8441101c40616b45b310185b1112c3fe11244470ff844512ac40212a44a710084a51fac7d21fa47ef1f487ed1fcc7d21fc44130fe841125bcb9a25b4a372838a3528bca0e28b4bb32e58bb13decb9e3de43af2e883ad3dfcb9e3df4f772e78f753e1cb9e3e149772e6897525acb9a25a49732e68971103c3fa10350434659041007d1de007500f477900d436d1de436516f47f916d3fad1fe3fa510b47f9109419d1fe41951334719131458d1ee45842bb47b82b945cd1ee47a4ce74828ce5459d20a459512f482912d45ad21e45a4ff34878ff1438d21e438510344091a5445d102445503b45f9039404d17e40450df46d90dd412d1b64124bd347e8bd13f8d1fa3f8502f47e902d339d1aa3394bd34668bd145bd19e2f44b2f45e8b2d45ad1722cb516745d8b2d2a1d16a2a151634598a85410d16e2a1503f4588a850aed0420ae4ff340f82b9007cff20075e7b317844f0ff844d683cb9668356b32bc8b825ac5e770ce83bd3e0cb9e3e0571f39b971d295cb8629550f32ea90f177ecb0677e47432eb8741152c402152488f321888d203c7d6203481b1f5881937bca1e37b42d328882d1299ca162994a5b2858a59298ca1629848df1f788dd204c7d620448171f58815266cba626648471f68845267cba626749972e98995268cba626849a72e989a53eecbaa3ee4fab2ea8fa93eccbaa3ec5e730d09c990f1cbae0f143bb2eb83b90efcbae0ef4faf2ea8fad3edcbaa3ed5d8b3bd9d8973cc75673c59c33a299c1725cbae7255e6f0cd837979ac3521d983cb2eb83c9799c8362b0486b1f98869717c9d63489c5d798c83227d88ad797c8ba23e5e5b58980490f0cbae0f05e577418ead794c76e59a5e4f0368371792c32a1904a572858e3e29550f33a490f1791cabe0df5e430df83860bc9d21589cbae5895e3f1f888a178ec12678dc33a72b5e333258ed944dd19644d5e2f4569215447d11e2195e2b07d82020125e272b792063c85e234798ea9787c3027545e1b26e9ddd785cefe3be8bfd784cb422d78f69448d1ee4485e073ac91e2486d21e2e7921a3de50bf47790bd780ce2e3b45dff3bb8b9e1c98e723de5dfb3a18ed977dc39a72c5df3372896a) (ReplayFast.packedGroup 6 0x31823a0a38db6623509b0db80e11b2e28614398722ea8bae426a26662086ca1a4877e1919875426e286143986a8999099628c24e08e80b609f97a1426cc622ea8bae620a29a1df8616111987a42190de1a08ea23f698a11b2d87233784a642690ea6208baa8a686ca3c3a29d8a6c7a661e62872ea8bae8a6a2a2620a2861e4a2958a8cbaa1b7a29f3f598a18a6c78e1b4a28761c8ba62eb84fa625989a337851e8a18242607814a818a293099a1b262362871478cde2e98bae093819a818859a003814a42b981e764824a031986a89ecc6211258972e98baa3655893106a2728a198966248ba62eaa27a61c8baa2eba2928a5c782621629314587a25b96287106a272625a28661c8baa2eb987a1e098861ec85165b2873258d62876248ba62eaa27b1b4848613e9cca8a4589710697e289e98968a184f262484861ee85728a4cdb2626628f34c8bfd8a1c41a5f8a286625628b1df98858a1c4f2620987a1e998921218492115a28a0a5a2858a2cbae2e993a6098981e05682398a1cdc662362831ec987989fc79a61e627310697e2138989689c84b289f8ba62ea8daa768989989cc4e2625a27289fc4e289e989589dcba62eaa27589ecdbe62462773408c86367627389c8ba62ea8d0231b8d9d89ccdaa62661ef38ea1ed89bc0b608e626b052851a818e06216662671b7a25d898c062103625f2ea8daa3f599ae13c84de13a981a64598a2018851e337813e1038ffa12a625b2e98bae05b80c609262572c18ed958ac72e1cf9629894d486508863b0f594e118dc63a2a08635130c16e15684c1893c056720600733a8c86260a005892c06272062472229d41818e06212a5d6b75a8449890c13e14484a9831c75a8315e033f29e0188fcd6e3df623b20989ba25b623735aa23327089714d5d356012600b2fda1628028d8985bc0720a2a16d88bccea351622b0a48a09889caf62e18e2a5a55f2b2e29f29888c89630c807e20661ef2c183025efa1ee298621f30a8c3a3b2621b2b689ba2ec62170b0816a01262132b6a15b2dc8bb1806ceee80656d7031a1595aed6ba77f96d5883c3521d483c5882c9c2358a2063dd8a7229e8bb27dc8969881d22a48b9146464896a880ca6e2ec61ff358920a39c9f5587ecafa04382fe0de61f72b689de0c744bf12f84ca058850987cccc23b561ef3a183423b5838287ac07e30c889620561e733d8c421358d4d878c4d202181c5877ccaa4a661db583a19a52c61d72e18b8a76f61d32128ccd873cc3e3118f5d80ccd0280c61cb184a1c70b185d1870c02600f830d86fc02200d830d86ec04200b81c586dd37232a934586cc93228061af0e88b6186ad36627789d64ce53674d189be4d95e430589e41869c7221c79631091cb8638f82465a5607381c8eb1868d3a20f79495867c11a0408049866c3d6513619700f8319864cfc21f2618f82e8212364618b0208319861cfb23ed8e9267261832db8bb185fcf2e2d8617b1d89e2985dcb6e2758bb185cc22a087804985bc15a06e616b05881b9859c08e0258a59858cbee2fd8d91857cbda364615b11b8e923218fb9855cb1a25a61532c9896944dc8ba358890644d8f75851d69685197b9853dc8e3d9614b5ee96960b1a1470248309850c62e11b613f725a13e0f291762d68842266613f2ae834e266a13b235804984dcb5a0f2469f2bc869d84ccbe6333612f020808a2965e2b83b9e2a84ae0ee0f183c20d39cb1849dcfa3ed612307e8206012611f04480fa0126087021a085846ceea3c861176729d0b3eb9d0a3ec611304a82a9843c9c20c7610b3bb831d841cb5625061032a68aba22a60ff210820a26660fb0f5948d83dcc0e7208fee11260f30f7938183bc39a0d183bd83ace7218f60e744587e97a8c39a7a860e32e2a0df3508f65836c39a2d860d72608a01834c07206e60cf26ca0cb22e89717b1c34e7b1520b27488ba2099209831c20e0f0605f39ba05d830c32a0c9949182fce6e39a957182ec75a08383c5410d0423ac60b71429cd213d60b31d88fad82bc75a0f15d032e69d0182aceea3488f2580ee03a0eb60a739b8e49828cf063ee609f15a84b9826dd124074c772b78c75825c09276f609308582a9810cf8251ed3e62ec4c772b48aee51e4c7331d8c722b057932da8a3551fd47e2b8979143bcc2e810440310084151b3c41243b86cd80ae02a0dc608f2da89ea0c7608b39c831f0c78bb1821cc4213b8435820c2120ee607f2eb8baa1e253fb39a8e6e4fe607b1f98a3178bde2e2475e573b99e563de60773aba0733238bb14fdc4e24fd4e4b2b48dfe2de8e4981bd71e81add0677f60674f59dfd818dd5a42a605f7959dfd816c12e486c34272b431f48691810c4c31e00a8311815df7225d605337f8ead813cc7a11b48fb2b388f9812cd663e0604705b8049810cc2a3d7603f2608a0580ed05625d603710e848d80cc162130602f1f78b6180ac0da22960273308bc9808ce863f19dd21d58eda3eb8fb638d8c6e672601f2af83c9)) (q (ReplayFast.packedGroup 6 0x15840e4189d9641990aa1069d2e12884e212997fa1518b921b280561039062765906642a841a74b907240484a213884a6143906e47590de2d18baa2cc99566698c1a1eb8dbe66799b65e98f6a66c8fce3c5992a18486023a882c61a08e021858dce17457a73af84be2f98d36212992a0db80f1129cb462ea8b3209f859a1e38c0266d8fd63f68e2e3da44a303683fa13e84f65eb97b212897a62e98baa2eb995663280a6110844a1858bc2129868e65f877e1e3859a09382825f244a32e98bae128815a031823a092824e15d856e16699561e4997d128cbaa2eb97ce655984a09784a216686921a3878e647997e191877d5eccba62ea98da64198a263e9cde62a9cca15c8576638982a1e4825e16657af0368ba62eb850e5f4815a09280c65eb85125e999055ebd8ca5e9d8a21224b9315186ca1068ba62eb8b9213e84f65ec850e5f4815a1a9824a5eb80c614497a55f4c50e2e98baa5f49cca5f8982a14498215f8c51a14998a95f4d90614698495ecd7b264199565f486a6612814a604824e1eb859a81890ae2ee97e1604c6a661290926328ba611e999e37197cb86c99951a9cba62eb86a55eccba62eb98a25ec98fa5f298121a99841604d8a242497ce63057b32e98baa30384124189d2e60497ae5ec983a5e6909212897a61a39cca15c97b560ecba62ea8dc6365801a24c828e83558132e98bae5f3983a60486a705686a560ecba624c8296280581337198f260f909262f57cf33a8ba62ea97973218d892e4c5461b28b92138980e5e598a26028c0e104906276597ce5f7d7de5fa855e89d57df2e98bae317844a02780aa5f7816e15a82495f3cba62ea8bae1439cca5fa85265f7816e5f34b9315186ca1068ba614286e641990aa2e497fa5f499a636f8dc26679996226829628158071e999295fec1625fcc50e36657d72e98bae5f3c0b60924b935f3824e16687ae2e457cf2e986e64189d9630097d26698dbe370999e665912b2268a05300cba62ea8d02365888e362856a3158c6e3008dbe6119d6a6314c036309d6a6104b932e98baa653995636f8d023628c6e65145471b297f215184e22e48c0236a912a5f3579f62c855664c4c033008daa5f346e70fe841610384121b9806a3038c1a5fe4c030a58c0144acba636a8db23008a0622699993fec7921e699212e4c4e22e48c0336d8daa6644b93015840e41c901205884e22e4884a3008ffa093828e0398daa02898453fecba62804c030158ba62eb81ae09f80e636a809e028823a6114b932e9912a1a6c1ae28145471b297f2601841a13e9866300906241c9d9674b8ff64048ffa5f58c2601b869a2e49812215854624c9129151cba62eb98f26508cde152854612a983e65d8136003a27a5e798bd604d8662e98bae1fa88e244a9812093825e0a0983e056823a02780c689e98bd604c0e636d800e63c97c733784a944acba627f4b930368ba62aa8a8e21288a224c8a02093828e16680e602887ae60c469b5f5806e3098d122e48db21a64b936198db62e4893206b8ba62eb98f25f18cde15284aa60f813689b4b936198ba62eb8db627f98f25f18cde15284aa60f81361a9c28a89b469b5f5884a1fb87ea2838b766198ba62e49812337854a12984aa04d800e055815289e8db6241912a45a86a61a6993260c98b25ec856e0a280b608f58135eb98fa22698395f5d7d633798e93fecc02022893a30f88163fe8db26044c031038c0210458136198c3e022893a205985a337906274b84aa04d81ba093859a36d98121eb9945604e1ea22197c53fecdb26168cde01598123fe840d604d866015840e41c901236c9811619cba62eb850e147852a14d986362a982a617c0c60568249604d812616d8fa221983b36d98f1604c84a02284aa04d800e039980309381b95f5cba62eb98ea64e851e15284aa151983a04d800e65aa27a62e979f031856e0924c033088c0e3098bbe2ee8c020138006002805601a980214784aa42590be5e7993a617998a17a991a1a485b15e7c93a205979e10f99a287a97d55e7d79e2259861601c3fa42b90a67449d2e105840e1048006015806a3008bba3038c2230697fa138980214784a9600d8ea616990e24e8a5282557fb61999995fcc6ca106850a13da2865fe981210490724198ff642a98021e997f1600cba61668db609398062818a02248884a238980201b87e98a1c50e14a85365faa25a5f758132ea8c0e308980a604981a3af8f3e3f3454f02a854e89e59ab2ea8bae1e0598789d8485619d7ce61999aa6618a5288862733f5991575ac0aa1125893052909212a98c64258c1a5f8dd1210446cb10697e289c98921b2989a62884fa1b4a2a1628cc6e2e98baa33a8d891b2e28614398722e98cde1b2878e1b4988213ea29a62198a2607814a818824e8a458a31e38cde1438ba62eb815a15b986a31898a2818859a0039d698a6cd5a1438ba62eb86f6151858615f9d2e05680c6429823a623c24e16646cb8a186ca3568ba62eb858615f815a) (ReplayFast.packedGroup 6 0x3cb983660e9f9a3d58bee2f8803a0e986da60c87ba3338b028168a8e612846e120841a4a0584b1b6802e2fe804601083a2174984a0c6841a1208602155985b3cf84f9612c7d61f78a1a2e1a17e5a54f2f60d983a7e687d600b87de286804601083a6124984a49e980e0c68b862be83865a58ab23cba1ad614d2b64a192a64af8ade39b984f2da831d612c02e2f89c9260c8435610ceee4a2583f1f587da2c088a93d5c3a63f298363d587cd60ed2b20f792313d5cb063f287d6889802e01180420e88f561b5831a0df4f571f78a1a2ac8abe3b48f3a3d58b6160dd2b20f5924d60cc6da1f3582312f84f94d4ce96608533f4d489b2273933d4d4d35226e933960bc7d61f681262c088a160acb0628687da3a198230d08ac1607c35219a58131d58c89603c41a124580b2bf9ffd601c33a2b0536f38b8b0677553634d8934e1f9936d5ffc41a18057fb07f88d626657eb88b8d4633b8fa95f8caca2ec4b2b2de9f4e28d46af29488191aac6ae2ca86a93caccb67df4f1f3c78b123ca57df2b79ea52a3cab22a3812a0e157db05ba09d5f5cbb25f4d3e63df57cf2bba06a77b57cb0f594215edc08a30f9dd95e9c00a5e994cd58bc72a58b57b30f5a0f14fdc1624fd43ff0ff9cdd5ebc45603557a70028bae52197a30f894e15e7cbaa3f5579b41c9012038579740490715dad02e079575b0f494855b9c3de56a56cb0aa81b9598d562561872658256533f387cd591c74e1ee541b018813a14cc53272046e71b9912b56a83d650d4e031eb87b26484dcf01284ae13d4bbf3f68f611e0d5b61cc9575137c4de59845ef1cc9759150cbbe10142434189d2e152418b33684a9002ce02062878e0028242060841a14284f637385421e0a26241990aa17b984a36c984244a859a14a941a11e982144acba6093826e09e979a44a983d506c1822e98baa5e6826e35a8d660a6941917bc13a1e0a26241c902601885ed094c2520614783626981e14d8781150c54205b97d612047831e39db242a901a09687824e552db09480a20384e03090800a380818242fc41a13d4e03062850e1e3824212b8e0210692da1598556158850e1e390be09d859a42b9d12764a262607854e61a52db2e98bae621a26241990aa76c859a60d824e09b823a02d97b546bdd1289850bf626984a89892da76c4ffb1bd87b9380c6f600287ba062478304e825a17c818e013805201988e25e8988a04a9ff1151c84a27f418b00287823fe8e021e0841a002824206084f61518556159856206291ae1e9988260c90be5e751af61e982e62b90bf8988fee15345471518781380c00a66a87823fe8545373d8a26614c0311484568718bfa0124b9322384891e0cab22a386e656a83d60f794367e293a51b9cbae52646cb52b83f24e346a70f683e24ee45b31c687121c19645151c00a64c87a664945338268185128d026061418b6019955002c41a002818a1b48baa2eb84a2621878215ea26662644a31b486de062800a1288242060853213fa26662698a215d848514cc56a8979899129c73a1c99651128e27e128851614c852261c989a89d9869128cbaa2eb96ca58d87325b9400b090818a106981e04e86d22ea8bae12982761288002002805e614a28217d85da166989e61d90ae4298dd242f902e10185b207786161c8a289129c18a1b48242607813a09d84a28a091ad128cbaa2eb850e14ba295062c4a6090840a1b786d206084fe06284a1150c55a89644f3029a279137c7225da44a7090a2621b786d22e98baa12984de1438b91137d0627658d122eaa25e3008fd666d44db1888445129c242898840a1b786d2060818a12884fe4189d9689799a63008baa2eb850e1e0a27665e852263144a313786a5062c2428989072409906274b806210286de1b48182125813e13f84a60628516128418b060840a12584fe8989072409806209da25e04f997e33a8189129c242060840a12584fe04fa26241c90264189d2e01886de1b48baa2eb878214384a389984aa3348276062cba62ea818a2388fd63518bd636299b5090c6ca09086d21b784a212984f2136854213c84da2ea8bae1518e01150c5421a9cbaa89c45431b9906274b8baa15086a63f597d9150c5422ea8fd661345434248ba62ea85421528cd233699a65e598c5150c54205284a9128c6ca015840e4189d9609086de1b48baa2eb84a212984f21518dce380ce021e0a25e3f599b664599ae15e857233698926134e032ea8fd66604dcf015840e41990aa2ea827e166879a3f5992d2e4e25e3f58d9666d45472e98baa2eb850e1e08546145852e1489861151c50e2e98bae638851a144983661798b5129cbaa3f59819128c4da13784a2897980d128cc022ea8bae143a2761e097ea14897fd090c6ca1068ba62ea85462e4805610390624199d9674b90aa1288242142980e628980a5f7850e365424310686ca1518b92015840e4189d9674b906642a84a22e98bae1388162129850e373824e09782423669849373c5462e486ca)))) (q (q (q (ReplayFast.packedGroup 6 0x59f95898d1c04a66781fa0a66343048838612484820cfa04d8cfc11a8cec2fa0dd633704882a9751c2d675195fd8cccdfe59f632f23189f2253632b3039c81859caba0e148df1069421200c166237409b20091de84ba166026632706082a57eac9ae7ea63235a1a2d98c7c4523a5876a19a5d472de9d458c6c7f62bc8c5a03f88a18c5cae632a882628390418c4c3d20f894498c3c1ae0ab630b2be99317f4cb562cf96b21fd9fd230e89418c1cb7281dcade81d630325e8ac18bfcd868b662fb0f8953d8bdc3e258462f30328ac151ac67219e946917bc73a17b45ab0cf85a98bbca1e3a38ac165ac83227d9969390ce423878bfd8bad0f233362e722d916528bcad228b62e3764901d771c9d27715de713e84f63449de581eccaa2844c5b1f68c595c6c6765c6511f2dd8caa81e911e7298a7a4799c858abde168ab62df40690098b6ce961da8fb98b5c45212062d339b86723ab62cf30a8ccd242c41a24262cb22e99558b1cdfe3c862b38ac80498b0ce4238796858afcfde3eb62bb38f97b98adce3e34e8f698acc35611780fa0828842035505726d81da0eb90563c762af3d98f623869c8d8aac2ae26082997f6cbd67f662a72d289a5871cbd68714e9f2fb8bfa3a79a11619cbfa2fd87de61962a32f88bee33341cb07284814b8cbee1f68bf61f792e18a7c15a02d8235196c66a1968e8e173629b4f58f818a5c88a22184927dec0967de514f0d9836e4534b2f4588b2d203e1ce203629339a8eee1cc9e05824c9f6824628b04a848d8a1c56273462831068611872e1ca180627f056823589dc2c6173417b05e84c916ac83a16a627303ea00d242c0fa1178481240c9022c3890981acfc281a4d37124848231e8d35741dd0672162671068509897c7ce1ee87563f35e932219e91751cad2751625b30f8cf23515d872d88cfa76161e333d8d45871cbe635161bb3c59c6986cca962a6866180aca9a2a5a02a19958933b998917a5c7567a561af13b8d5185fc3666ba5fe7311864f0229dbd192c64e1928ac16f3ce963ed593b3ba993a7f95bc76f38db26f158936249ec184ecbde2fc8d4583cc7561ee593b2e899395e2cad22b9978982ac8ba26c8d6e8818f81828c9b2860609f05881bd826c1fe7e9609721089a581acef63d960632e9883216a602b1178049805cb5a266600b1f88a2a80a5fe31cb831d7e2c6461215f7f10b8509255ca962555f5b37f9e857d3c7327bd5eef106a0157b7c76208483c17a9cee60c75e8727387e67b78bb179bc75e1ee5e4726789a620c8a0977bcc3a776e22e8288d45761cd862375d6b1d7a1915d8c73284256574778379593c70e1c0976145bc5b259396553c7cd6a8324d1f3488f1d346cd1e346916d737caee19e8eb1732c8ba713c8266475bab1068481684c7da2868ac166dd2320fc92b166ccb6e68359af2ea8a162e18ef605959a349d83e24ac599f06681a6012599b2be82f279b46cb1a986c90b4c3360b4598b2a59e45661c33e035598320e97ad65fc7b21eb9bb565ec7b21e887ae6ea597720e80d5593c702593596b22b88a230c9dbd505c9da27589b650559572838b7645959474a98049650d28601240f30c09f9903bc0ee00080f1453c9d232a914d64ec3927f859330d09f892cacad22ca592f1da8e960d09e8564ac61217f8dde17452c34b08049646c9d26465927085992327d9eed647ce6a3bb8d627d1591b2dd87e62bb9c8632a91e647c9ca64498a320d88871645c7061be9571643c3521d983c5641cb7681e564f1be870659358fb0f983ee4ee58f32dfa0a963acada684514f2b3914d447cace44744a71c484a51f1c6d21f1521f39c921d0d1c3460ee547f31d947d284caee77b42bb28482b93fcca123fc58ab2ea98a95f8cb6a5f846af31186ad638cee64f458db058a1e1105c3527d643fb0fe8415632cde62fc8bea3648dea3ee58c717e9d85295caf229558c33bb87067bc58bf358a1523df58bb268899e210a13916aca1616a58b726e882625a498f2d88172263520739a920624758b3030887e21158af0ce83865899d2162aca1a1f68b06628ce7e2b0589f3bba209626c6c282a588b1f587da2bc98894bace2e3d752df4b792e9454caca2de8dfe4548a354b7cd224b7589348891a23c6513726d9135622c12a228588737f9c71620c6d21f3587b1bd87c961dce7e3f1a25561cc75e1f2586b27e982d394c7d62fe8be22be8a5a5a5830239458673c28b612cacdfe2ca4f2f2fb8e7e3f18f2d618cb06774585f3b98b722b78e6a0c7585313284f5612dc4e36a9c51610ce6a84252e336389a53d5cb5e3d94f2f8028fa92a3cd6a358931110dd83a60d812260e98361f5802e1f78a1a01180420e99f9a10d9c921f3831a2e18afa5a583a20e18f3a2ac8b6110dca8e3cb983660e9f9a3d580422fb8be200e83a63f08cce2c0a05a60b89aa27d89fa86e829a09284361b59c8a1ee86f64b8985261092bd10dc7d600b80462f884360c684822e1969615b8f461ee4a8f) (ReplayFast.packedGroup 6 0x2d0a0ee8649726662802e39483195cfd7260ef56a35ce95425a8833a1d883be864973e4a0954654f952254e8b7239b8dfe323952e2c09725323cade32a9a0e3238ea95cfc33a1d883be2d78fba2d48b421d0a0ee2eb8afa5958ac231680c95cec33a3f18e7e67357372a597255cacb065c9c3860df80b601da2155c8ca2228583195aacdb636c9c555a8c7521f2953e59b833a1d4839e0e683c619680c6901a40a012a40e01d9f760e18ac602480820b5917a2d78b5a0e38b429048fc25aa96a22548f4e1ee56a35d297365c9974e2da8e6a3bba1f6683872e46096a24f582327c08d625d156ab2db97225ca973e5d589ce39a8eee87d9cca1cb975208c96a95c8cb6e2839ece5c8974239a8eee2758bb20c791821cb9fb25a782325ce6413904953254b9ece54e641325189528018fba3f3640f59b839e0e6833a1d483c619680c6901a40a012811a0dd640b2fe802e173831a6628661901c33a1d483c659b839a19680c62d096564a0917d595cafa0bf9655900c33a58983ba0aa839a74863ff0e483321c883ad0ffcc0a0ff87ea442907d75ccafa75c5f0b44e93d67c24eaf2bb867a3ab4237265899e21082358fecb063b463f702a852611263f318b9fe951ac78e51a94718fbce721905fb32e68b6e7ec63eb0b083098f9ce963ee5f0b25d897229e9f098d6c33a0f1625b21787e975fc24e4ff89e65dc598375f839a62b59070f894cd45ec34272b811e45e58932dc8ade39a9ec20c798924898dba8d651ab3859ff938cce322bd91a9593c10a6604f1f26d8f1d45bd64e45b57932b297915e2cade5e24d0b245a2592f3cace64143470e6834505ecd0a05e481f19185562078bce1325fcf2b99fcd7fdcb867fd4c030b18c01626cb7e62663e32328d0d360cd8226963b7356a3b58f7c7de1f589518f6cee63c963d709b9a258f4cd868ed63cf3e08a7a62f63cb3ca84915c6caf65ef546f5c6946d8a6d182359a29979fc7e679f63c7073a0cd8f0c8ce05f602f286a02d8efcb723c953ff27789ea4ff63bb32a8dc98edc2168ecc9f28ebc8c626763ab2888a1e17463a71159985757cba6757480b2028a598e8c41a13e639f37f8ea927bc8c627b9fc9373ce961d58fb5059c1668e749678488299059c1662598dce8e494cd74add2a28d639f37395297d9dca67d95a072a9833e681639b20f8ac1259cdce25995297d5cd627d59d8182ac33e74e438b0e283ad7e9cb6e82a496737395aa2599fa60489fa60599c8a37383760b5959e7b395a58e5cc963725f830cd82ee0de596b35895a1259cdce0599fa68e58ad22838ba256681262c09fc656795aa55d95522dd89d60e4833239b87228609182461918a46390524579ca645c91c20eb88222598c9622a9f9a1f882d628c49673739fa60498b027f1955239b8332567928e4a48ad20599c8a0938eaa37da33e65a95a2415896620a8dca3469f818e5dc8a569639335081ae1b7a2658e3c6de8a05f1304a903d646cb8a27e812a5ac87f638688a632e9f12804514f45399198e2c7e27974a672028a655dbc9de275976d814cc3e76f5fa737391295fec0564d6cc1a720511f1f99359410c9aa0a94dcf1eca3120f88166373904232a8ae6814504354f8caa4ac8ae62e89c8a7e6a33e0bb95fe0b58a0e8e295660cc8e6e19c9042447882220995de57c89f223197fa7e989998e2d92e8e1c58e544638366782991abc0921ab637f19c867a50b636755887e6556603780d86417ddca967dd63232969eb25ee62931c0871a5656053585a2925625e0739a9e057f4cb8a06b8d428cb5f5b1b794e178fdf0e789cd2a3da5cc70a682ae27d8249026cb020bf8099373e31268083e254f83a6668816674e833e0cd858e53895128cf86de106999e373564f1c6964d680c3e2571521b386a32140fc9fa8c34aab449918d28bc8667319c85059e05256c9f5a8e081662b48b7a814a36628b959a2779a0e5f79a024624a2f2b48dfe2de8ba227e81262c0921a554833239b903e3259d3a28b8aba78f4167814a3825698ea27d681662bea0528d98ade2dc8aaa4629172448959a32a89de789830254a416727e81652aacbb268389aa56681671a782fe0c08afa2e08a161a787f60499fd20bc88a22aa8c5a05988ce8d46377106a3417d6df5a8d9636f0d09d397d6e052567a36e8dda37e81495a67d6812627597de0b583757d6cb722b795a67d695998e0e36e8dfe05250d63778dda05254a637b66680498dde36e81480f250d6373020830d80ec9be20981da80e636f0f5a3658dacaee19d8e6e410636781495a959dc9f259d636366784f55e1c9de27097858d7d2268d6d1723aa6357464a21980ec72a35aa039398c826398635327e87f6251634f1af87b98d2d2164649a0d447c9d244762f702d8049814d14a8bd5d472b4a051452e31245283e25599d4657f8ad22de8dfe8b491e6468a3498bec6c25625d470e986ca03ca2f9452e2fa8c49e1e0f8914a7e686a5452dd4657f914a2de8dfe483a34b)) (q (ReplayFast.packedGroup 6 0x2c3a201960e01a48b919296594220cea582530659b27797e1965ce72806922643291720ca94c21b587ce3f294e628486763258caa19094d2964c43a8a2658f3bb8b6e2758ae20c7658b531a4e652f657b53a94e295ea4e6961c58e52f658372294de74e8b6a95fda0e534657b80b94c65329dfe48b9192489917239c927a1e3a57a08394c292f9c8a53994de19c9c865f894d226aa11195ec33a49e94be1de8d660f19e2a073821287e94da53789c29096577358a45995cc9c2358a42595bc7fa534656b1c994c9959c3ba2d697c1958d22a4519fa9957ccaa781655b3619f95928ce2a3d8615320989be358a1527c05f0f3879f0d741ce6a19e9d0692865572d68941298c30229865531dca35b083a359953c302932654b0cea54704b9c99950c33a0ef83ba083877994fc3523a19f1594ec76e6f363f376ea3f194dc89a28263eb0cf83853d6c75a1f24aaf2e18a168898e2a6798bca1d187d630c80922ab8e8239ea3ea2ff9e163d665330fa939194bc7521f2652b2fa8e9a173866171fc15a71f65270f793917fedf963839ff9896c05a89665231d887c90d6c03a011835a684651f2bd8ed9946c9fa2535dd339f9dd180bc3ee5085ff32489ff173ac04201183a280b4f5b75d8f5914ec53a02a9cea945c1de40e9089944c9267a4650f30c9f51942cafa5a5650701f9ff1940cab63b24133212813193fc12272664fb086917593de33e01264f330987ee445d1160fe5ed72099ed593bd8ca17364eb1058b5e7cd64e7083990d938dec62b064df3a58669936c1220a65ed735b9ed5935ceee3df642790997e1934caca2daa08988eceee8225ef32b789ba933a23a44e9146460922a2ec8b127bc64cf2b78e6a2c98b0e0c75e5737f8e6a7955f0f3be9f0d477c20e78aa12e4778299932ce3a5c664c775b97b9930cb862d864bf2c1998192ec11a0e060af0cea0ad92dcb0662b5fb30ce96267ec9d21774c75e2c19dd17d8df627e5635327b857a728631b1fe8b5a2d089fa1a7a35202682c28fa819e8c69d6d92ccab622847fb2d68b4227e87fa06a894592bc72e35b8eee3e15fa32e28d427e864ab2608d95220cac22208385896cc0a89664a7005800e18784062f1844d426c26a4264e5b7659d2e73a8bc239664a339a8f81927cc2a351649b1dc82323ee8b562d789a62ae83c9444cb7a37f9111925cfd61d15caf04b9cad924c3360bb9679923c21a158a0ed922c6d6921cfca1f3648375284a991fc33a0ee647b74681914d4cbaa4d448032008b61095c13a0958c1a14c64770d0833a1dd4d5724c8d55681c3366815d872ea8f8a7614da73699bf23689bf591cc212883646f04b9e3591ac39e0ee635f39aa35e7d361bb86e9c71919dc1e3a99c09918e25630b98617ffcb067ff645f306a24970fdc3e6cd8c166cb5c3f3098c1a70f645b44e93d67608a7a3dd645739a8c8d914ce86198644f0d08661661c10211599861628c82736644b5999e7201d8319911c67672164431b487b91cac72a1ac643f1d687b990ed08e86064371d487b95cad72a0f15dd33f18fb67748fae3b68d7e30b99c97c9cee67c9643314fa42f2d7841590ac41a3ca84855cfd73e8d65e4f0b59e4d909df0a46041070cf810672b601f8078fb9908cc2a2f2641f06881b201250ff43f8e59906ce7e3ed48db2368d0e2d7817d905cc3220648e723988561fa464f30c864d5b9e4161a996e64e964171b29499904d39a54f83de5234c1f3079c8228a906e41282e5903cdd2101640b308806a7205643016964203964070d4a3e68f3cb5e0f261ff1cea1fd8ddc7628646297460a1a74f5a01982ad3d644e8d627c283aa8f360733bb87063df5fb30a4839a0ee5f5708c990d7bac33e731c2020ee409b0498b022e087f61a789fa02688a20bc8c5a0679ee9673c2b60b8585b67c885e6fb579723489a55d5cdb236f9c755d4c9b67d5574b17196920b28379331c2c20e843230c881262c0993272b83760cd8cc6069819a0c686d2620841a8dd87ba120875e30085563f3985a1804cc7049903e0c8837672b833e0cd9f7678d8b0264c829a0aba2968408cc65d597965d4848215b855a1f2974a13f57970498b025e55757049829a72b833e0cd9e360dd8b0264c86da1ee97565e5e37673180260c6575715b84825d4c41a10783195d3cb6a2db95d95d2ddda3f343230c880f24a056435e583f90c8c126666832282a999d58fcade81c563305b84c90c8d74a04982ae27d89aa0a681ce6668a1640f9cae0dd9e360c88ab20cf83420c082fe885804a848817259086be58c963e549839286994f254c905654d563f53d97521ca954d58cd4b658c963e58e913e46898f1590d74e07387ba1f386f63e38b622d9954259094925d4d55e53d955a5538392415564354f8ade2ec9182414913a58ca3fe549563358f96323c796415d3cfce1e287c95d2c1260a6999a1b68b86026a12272b9e361ee87ce0d08fc21e2574712484865d0c0be11b56a35a88a965ce833a1d883be) (ReplayFast.packedGroup 6 0x4a892b25ce92be1c98eee2718b062eb833a6848e663cb8d625b4831e48a8a6e451897607381d682b927d352ca6a60e92752ccc78a1ee4a8f298929508eca6a2c18a6208e9336490931659c83de4b1423b29a8b064a88bf628687da2fb823a2cc935260a874e3678d4a2818a8e2709365352c12e332983d2a3ca8e6654b334a8802e2fd80460108bee00e932648f89c60f792c25ce833a1d681c63629cae08f8a8e5b6423b29a92862c192a21f5802e1f78bf62fe8a1a01187da0108bee2f8803a0d0935260a8e8659c866219a8b3208e85ce1149e020028d9e06d8d4a2548a024b799a6611895e6644f2f4cb92b129ad2a249b91824ac89c229a97e24df4a6b4bc926e46092a229892962708bb268397e229a8f2e049986a78d96ce4af929e49d986222e8d2237c99393cbcf2e4d352f349b91824a892b227097e24df9a0e62792f222e931a0d09d3a4a6531b4c6986a4c7537f2dc96cd4bcddfe27097e23589a0e88188ba4a9929e026929949bd2b24a88a624a589c24bc926d4cbcb725bc52f34f58bfa0118eee77f96d2358a01a1bd87327c28f760738e664bc8342599866217385da1ee52f300b8046010803a4bca0ae4b0526f29892964af8f2f2c18a1a1f6804200e8fc6618973a4d48f2e3bd81227e687ca1f3875e17d824a34d86f21398299298d2b2298926d4cac7065b4526f0f89275298d6c25ba96c24a8926e4938eea2eb8b060ce9a1229891824f5932e77f92bd298cb728868a625f889aa4a6982e66d4a632eb982a29852730fc93b5298cb721b087d600b8046010803a4af92a665092d637c8a624a0526f2eb96c249c937e49b982a4ca9dfe48b91925bb56f32da96cd5bbd2a227097e25b352735b092a21f5a2265bb927249987065bc97e246093d65b456f327092a15bbd2a22eb982a00b8046010803a65087d6889802e011804200e99461be8aca2da99b64af8eee82289aa26e982e4a656eb49396e30ce98a95b7c32a7f79dfd5b6ca066b456d33bb8d623df532f3998e864cb87063de56cf1f5802e011804200e994688992b95b1c76e76256c30fb92b15aecaf63a19a115adce3a29856af2be8a595a9c6d28994a632be8a6159cce864fccbae0d49a114fbcb4e2d18ac14facada786411706a81160ab44c333d84c13d5cb423d5538b2e196954c3ce863a58fd94bdccda890460724981b9071c75a544875a1d8951e1d681c64e586061bd875a1d494fa3ba8b7253d8e720faa1f6509a46e540460718192f6071875a4c39c8a53c52f71d69519181c75a1d8951e181875a071939659c8eee1d687521bd89ea543a4d253d4607181875a5c297063f292f61f3460707187521d686f639a93f24fa938a4fb96be5b79dfe0ca86763bb92268179e065ab904e4328df232586d68fb863e10e859e1239e4e18153ef07193ee519c3ea4ed53ef39a81c61d686f62da96723bb831e27a93954e2c75a4e294f94facade2b496fd4e2c75a54386f63bb8e6a071875a51993ee4e28b6a87d833a72b93e9519c6f67bd922e464875a51997e2544546727a89e6519a46e5bb53f339a96e25c293f25c08eee2b7a08d5a7cace32aa39d59cc75a53e53130c09d4d4c3d5124c1d4260fa93954bfc3ea50952f71b69671071d3065a7875a07186d252f41c74bf875a54681c61d694261d8875a5478ae22dc92f61d686f639c8ee67e1831e48b919287da17627095025419a0a54252ff921875a545875a1d8951e2b792f639b81c61d686f650994fa0ca86763bb9dfe78192263258caa432950296486414bdc7521d694f5071c7521d687621bd930e4bf96a607196b65b196c23bb8e6a2b4984e5af41c75a9969e4bf833a4c396261d4875a1bd93062da8aca0718e7288e92f65aea582080a401071c6f61d8875a0ce969e74e92fe5a993064c38b6a2b296ce58993125c39f9a8cf82d60bb97de7b3804a5c496f60809c928e481c55b3d6f288e96cd5a9d69e1d6927e92f569f1d694f14c3c75a543833a589875a49f91994c1c75a54452ff4c3833a589875a74e96d24bf89aa90082024c19d3a4bf828a0dd808201282ee5a989ba5a756d326a833a08483ba2d6839a2668a921f698ad4c3c9aa1d696d2084930e90056d30ce9d3a1d696ee26f96f94c1c9aa0a9875a0ce82125449d3a27089de5ba52ff4bf89ba4c156bb1d698c60ce9d3a58989aa1d486f60c78bb23bb91824bd96ce4f59fb24668f820dd96da35882d67b396ba27c96d1631c33a74e8ac62b683864bf9fb134dc4828138491071cfca0ce812274e9f9a93696260ee83c60aa808207189322d08b5e1ed8f6a6318d35960c12274e9f9a8cf82ee0128bee11b9cd995ec212365656f0cea4fd95acb8a75762378868826815620353b94ea95e94ce538a20295aa58a1cb94c9880d27a880850e083875a831a0ba962a0ae84a94ca2d08a9a39c9dfe5088eee477922e2b894de464a1762da94d687da56d880d4be5328d66806922a48b9146464a582531a20e91c81ce53689c288d8976))) (q (q (ReplayFast.packedGroup 6 0x5e0570f2e98a9e2628b615c2c2720394cff3a38cfd5c1c2c60c3570356a947b63e944a0fc93814bec8524d252432dc8ade51e9f0548dd2364be85924905237163859648d4693056828e26080c61a44c1f01a8c1d095c06209543ff01683fd5bfcee6624537327493714d2c06e4d252db01492d94cfc57a4cf411727e81155bdc1028e956f301ba4f15bbc34293748e730588e55bace7e918423b2db82394d5cc264d556db0a2a29d5b0c56636652e34b881b538ccb8238c537f2e29e3d4decad6802537764ca3414dccad279f536b2b49d294d9c9b673253632be9ff54d7ca1a61948fb2dd88f917bc71a17b535701b87f1033e07e11b80ce76e4e5f2f58bea3a08cb69478e5d4d3c41e124446b11a86694d2cc2683983f94d1cb063f75343146814a062533f3e6a4a94cec5de0b39d0d4cbc1f233e53274f083ea584532354f942a0fa9399202cb82202531f009804205ba1294c6c7264c5ce7287d530b2c0930304783794bcd2f26da85366a852f314a85266b850af098859a42b9d1276492ef7208bb68fd52e715a9d9d196c35219652df0d9867d4b4c20e16252cf212884544ad2ce8c491294b3d49a50783ee52b52cb1c59f254b1cd8692652c3361833a1dc823292683ca2ad9eb94a8cb067db526f0c6804a0cf9199499c41a735525305996e5450d142489a1513ddce6e0ca915d3a7c9b22db8a7229e8bb27dc9d81290c0da3259ddd25ccb6e22ea2069168f764608a722ec41d72db88ba3b9a20906dd28a07581b64ad435b464a17506dd2b24a881d606d89724ae89c22b78b722ec928249e86d246093d649992be2ea8bfa0118be23a7841a872992a1ee87ce3938a420c087623e583593a7d2b24a881d606d89724a0927a2a3c6d289749732708ade49b91822ec97e22d98b122c384364a98a8e49d92be2eb8d627c6991e48a8826451929a25c92522bc81ce0ce83c61d48e9d49bd3d649992be49ae37610d92752a3cbaa2a352673bb9f192a3e3762a352532bc8b861f5802e0118a5a4949695497ce6a447524f0cea0b9447cade3bb9fe1367c76279d49c7367a331131cdfe27141b749781b64a592a200b8046010803a1a692b227084c6650911e8db924d447d6c24a544c7131867239b87d61f68b02049986a22a929e3258b6e58f4d9f1979d451a6d9b64a541b71a681b62fb9c8a4a04bef4a592b2131c3ee49341b706da1aa27f92961a6925e5e281d68a892a21318ef62fb8d5a35a929a1f58caa70e911e499a1761f9918a4c291728b68d9e4c8526700b8046010803a4d593025f8a2da462931e45c8d9f39b867263a4bef0758d9e86a89fe5e2a2a24a887d62fb8caa70e9c523e6a1623e49c221c086fa44792464b2931e4fc992e2c2524785d9f727ea511f44793692fbc1d6367a1aa27fa2a24a893464d0933a5f88b6a22e918244e9f6a8328a7a0738bee714963e3e6879a7084bef4d193425f8918644b8b6a2fb4d9f86a89fe8a892a2715a1b632a93424ce97e22da88ba460918644e912e5aaa0ca0738bef1658dbe491a32624144c786a89fe4a887d62fd8bee3628fda7189c42358936106dd2a64a692961a6925e5e292a24ac8b6a26e8bb2460918e470926206d93d663092a226e8b8a1f587de32a84c625481ae49e44c72fd80423448d4237284c61638d5a4b48d9e4bb41b72e287d600b87de0108a0606d52636689295497c1d64ad469b07592b62fe8be207592963f7869a393a2a2497a1b64dd98864da525f4ae92a207592963f7869a270978a00b8046010803a2dc8bb246191a259f925b37f9945394c3528c7469b07592a21f587de39493724d2937a270a2123ba86c22dc9186468989a3c9935e34492e62e0a3de1a68941394c1d68a88e522e092b2877933e27f9c55394d6c20758e5249352570caa369494ce460c2523f1c19111428c20e91f4d9f1dc820e1614d4b28687da2be93512a3cef673a4a6b0e4a039298c76e90149c73c891a278841b7251894235081b525dc76e14f83528f3469315d823d08ecaca7a141d74ac81d649383ea08e92be2a381d649392b227185533f1a52108eca624a586924ac855208e92a248c802e011804200e92766508bae939835288396ba07389c2358a4264c246931a492b21c98e722b88eee4a88f2e8434693075924d154c1d660d423b3dc81d64a88bf62fb850e35b8d9e25d926a29a8bae08e81ce154835259c96ba2bf926649889ba909455335b872e1438bfa0118bee00e85d2497846e39ca4ae48a90a215492561449b561a4925a1b49b5d154cbf6010850e13285523529b7108ecbf6010850e1328bfa0118bee00ea20e174925e11b823a1469b726d38d4b1879b7529ac1d660d925125dcf722fb8bf61438d9e4a881d625d89c660d92cd271c3d649d497735b872e25d8bae00b80460d487525ae9bba0c383666bb49774a192b239ca4ae48b91921cb8eee1f587da2b88f2e886831e4a689aa2bf8cca22741d729a81d648c423b6ac9ab61879aa5075ca8e352823a) (ReplayFast.packedGroup 6 0x395c68a3e8952a3f18ece52387626f08ece523952639594f21c7a42e5484e573b3948e3e8952a0d78b5e83193211a2c68a54f43cf0f393b91a2cfa254aa0fa90b83d65239542548867639b835e440868a3b887623958df28d39195395cb5e2cf83be83b8a9a851468b5f18f021728ef639591023b89526550953a5488e6e19d8dfe4659bd26e68f8e1a29bbd5f1cb5e0f58416523508f4238f195eac3d652d55573ca9875452cc3230b969541acb5e2cf8af61d18eda31b9069440cef65514fa33bd95463e894f244092de2d7877279d51035c5953d3e8cef61e386ea42191024528fa214392de3c18b5e54f97160ce95563e39c1a0ee96321479b815c5c3e252352df50a83ee54f514b1bf870a5c551032d784164409542452948d440d2de1e38b5e105910244a52df1e38b5e3e384164b791295c8d14a52b570b52583e2562568b50ca56e4e851032ea982a440562f1e3912958ad4ca1bf94bd555cef61e386ea65e52df3c08b060d08c8a89d837d3e8cfa23e29be5440cf023c18f2a77e50af0fc93c1426c35208383c9421c6c25494f6f8fc8669363d62a58b9689355c50e7344cdf09b8195111c52a111468714a868532bd02609d8195308d4c653b873a5214bc78b883fd136c5221364a1b5bd80491a1c61e111cc62111467f1638189188c44219b80e111bc51e5f144071478cde73f84a90c5ca1e28885cd000c4060c5800261b8aa22a2841a11c847e63498f611b85e66428ed63a994e511bd8a66348aa22a998ce199861e53144070c5800261b8aa62a2842611b8386101446f5ea98d20c5800261b8aa62a298560e0836a237444f09a852a782440b2a98a8a0e143172878a22173840a000986e2a88aa6199831611c97a9102ca1e28885ce633800261b83165ea847262998d218795210c5c0da000986e2a98a8a634831661583820da94290c5ca162888aa62a2808e0e18315101ca16288830d0ffcc5e8fd42eb01fa05109ac52a13c400300098d1013c85e0ff400300098a609a98d61e98406102847a5ea804e0db82e9102c40a609827e09d97aa60d97ed102c25e11e97a9101d8f632b826a63598f6303841241990aa1e9800262984065ea846e102983660982621668db2143852e64099126378c86113440b09a8c0e1049072409840a2868a225fb84f609d93920618136847446f285806e01898e65ed97ed101c40a03684910d9ccea364426b00098a61ec826a5fb8276898906642a859a143804e11e98f636f8db237198fe644990263b8c868018cea6098d8e14b8f9a637404f5fb82761eca26241990aa166850e41c901241b90de018800262997aa0db804e19f80e231e8616027846d09ac7b209a97aa0db827e0bad7aa015840a124836663f97fa41c82ea404809e038436700098a631e805628597b630a98e63099c8241b907243790121a180ee3a8a1d10bac40a103906e41990de42a867e16686161438d3509ac002629847a63d8dbe37198fe64498ee3d38d5503ac0a209780e5013c40a1244003285804e41c90120008c263068c2230398e663f990a63d97b688897ee5ea8062029826a03980e2212836a1ab9855000c00218798ce287861660f401314990ad000c0025fb804e4189d9610e840a12080ea11080aa00440eb149801360d9825000c04e03a98e601b9072409906e437904a4189dca7658002102840600482ea63386221858a161ea836619f98560d780765c14623102800201390627659dca41c902603a98e601b840641b904a00482ea8ea98cd113ccea76d43671ea92dd0bac61e10e8aa22a9859e19982ea61580769298a162888192558830e04b87e655542eb1af8a220b5992a54840136358012642862263382ea615836667342eb01d85f65c84013635843a2a88aa60ba98562f18666633861e90380121138442318850e64099121ed8f6d2f1ca1e28885da17342eb0d98a2a0ba46232878a2217785cd101c04e03a98e601b907240486225ea40eb41c901203a97ee28584062f197aa888888a7b898f62488caf36f98fd2f1c062188c0a6426440703a97ee01898ee101807e02497aa61580a609c982d101d8ee5fb9072404840637198f5101ca16888a4165ea884a029970903ad07644090724048a16022862263b840663da22290597aa2128056029836e03a46230228a16944892663d9fe62048c5e642884a3a98cad101ca165ed8dba63f404f1048a161014003285800241f906601384073098c1a63998fe5eda2625fb404f0009086437907e41998de1888a162889c82013806a615879e19f835e0c340036378622285840677290620009e7a11398f62ed9c8201b8056639a2225ea400328580020299c828ca97aa30998f688898e5101d8de18884061488445101d8de1888bc661198ce101801260e58472a88aa610e866a8ea583f28885d160ec522110583701c8a1a288815a8bd582f015836a5e6d79a720578b422903a07957832f58bda36357132b39d15276d71227689d6502571350189ea)) (q (ReplayFast.packedGroup 6 0x6f0d182414a3fe07394de06ba4d96efd272633cfc65c957875819dba5375727537988254e54674a9833a8dd876279d973a0f196062d7960254e97262a58b023ee95c235692e6277a21246391c28ee94de34486d28e841175119ae26f0823e55892724a9a3761d896062dc8a8e580867639b83ea4eda17a045963e27789c257095ee1fe9edd045d2a632a81165704a8f1d887c6537423f08f95a675394662a3823e49c9e3677894dd519d3b608f83f25694a8f793823f49c92a673c823e74594de2a3953908fdae249c9cf258192a60d4823e85e841682ea20e91c87fa54381ce57b97865708d6a209a056884423f0d492721d58e964a993b60fa944679da4ea794a0ee0f187422d6a31e75998ce651823e74ca18a024898225152735829d9e519944649c956239c9dfe48991726ef95a60fc93b695b960219c9c865709f125375bbf58292725989d9e51994460ce9bbe95b960271381ce0849cae79e5bbf58292725589dfe48a914659894665119d9e4ed89ea7ae92a682b875a07382325ca95ee580a4ce6ef52737a195a649c9ed7163950d49cdd9e51994467a195a61d9a35a49c5e87767946651192a61d49e865ca93b676d9e5a7aec5925435e5b59186da53754675199e5a6f09e8776783525828eee4a9875282ea20e91c9e2a0ef950e07395ee1fe872e2709ed65705e5b2b89d9e5828eee558966239c83ee569953a0fa93b6796960292296062dc831e53789aa27081ae63595ed796ddfe48990ca45c832a39c86765f3a4461908c9696495c1767d60a52a9e866b883de4ed9d9e1cc8eee8db95c22779e5a581a21246093d682aa01a3df95ee8ed950d796e36e570873277296027bd922a451953a1b59e5a591950d796dd2a7965e8758294aa1cc8eee5588e7277f922e6b883de0f88ffe4ed95a68ff81ce71396027a096062dca1f65379cd25705c4f04882aa26a89fa27ca4ce5709c4e57b5e833f29e7f724953979ed5c27bc95ed796d5ee7f494dd793d5a60fb944578dc76e0ce9e360f1821206d5e3f2eb982a92f5de33508ef67cd876e0ce8b8a06b9626954a3de1058d9a78a8b5a7785e371db9e2a105810e2d79e723f7853d778c9521fe9de143fe0ee08683c525bd0fe25b5e232cf8b562515e1b0e681aa0125de374d84fd772cb0664c5dbb2e286da350a06976dcfce1f25d9f0f895a5753c3e252a5d330ce874293d5d2b0768e61745c7562c18fc680898ed73fc1b27df5cd726981b5734c9fa049a30d732c9c27c25c5734c84b21405c5339f8fb970ec19e77841170459e296f4c9261425bc30fb95a56efcd6288c5bbb1d898ed6e8c23284d9e456dcd3e6683586f321968261b4b1f2c79b716e6c9aa58f5b870489f6d6dfe35648b5b771b498216dccb1a7d15b6b7d18b1a7d256d31cc96d1445d1164d55b6754a908742195456d7d05a3d75b5739b963d6d4e3768945aab6df85366aa417f2ce8b4205f5b4f6d39b661459b516d3c5121489b85265c7da1f7899606d57132a4a5012ddcb765c45af32e18efa3868f616bbcb9a8b24e8f285a4c1170ce8e17080496b8d44652a83d657f45c31708ded6acdab252e5ad311e86656adc03600883196acc3d65155aa7086a1296a8e47206d9e29684c9d21f9890167fc1760ee59cf2b78bb158ec7261ce963966dc98252059a70b383a1434ccea434599704b8cca12459931cf94f964ec026865591f2c199fd644d60e559951294f94ad642c282097a3d5640cbd67be47c73f187c663b56ef1d596ed63fc37e0cd992963ecb5e2d0a0dd63dcbea74c4faf39f8fad63bce7e1a28fad639cb825a5caf65a558df27e8d42252572b0ce972a79d4f872e09fd50e2c9962668d5a073838a3e141ab2d68b4206a89f2084894601f829d635c2120a958d32759e81633e19e0dd58c71c4a089629c1c679d53737e39371624e3f219957070c4970618058870fc939161ccb868ae586f3ca8bc9194c56a02d89820a4865161acc1601987e9194c16e08f44f3038865213c58672759449615d42635a9441613d59e57783ee50f58473838ded60fcb8a25345bf16f8ded60ecb8275758372bd8ac1520c1b6364a116362547f85b99f131dd47e31d8aca2b5948160bc55a0a658273c08f065a1a1255fbc0227cb57c706b894d5a7c9f22655557275a43a63c5103118866941ac33a7ba9e591a2c68a5494fa30f793a11cac3de4e7468b41a8b5e3e8868a50a8d9e1ca952e5308322904472b3e8953e440906a5508b5e1a2942a367948e2dc9282683918246290524389172530872a5488e6e8ff969e90481ce54e9f9a93682f20bf819a49b472b3e88b5e1a2942a367948e0e48ee21d58c8a64b87ba16794f21af872941acfa21a2942a4a08f023c195553e8cfa254a4ecf4949499397cfc61f24e570f594911a2c68a3e8952a3f1987254fa0fa0d78baa1a28fa254a8fc639f92823958762906906a0c48f023c18ef62d7841653c928254985ca548871e6bc9ba23ca836a1878bca67e9b663979741) (ReplayFast.packedGroup 6 0x5155deb05e9de96bbd61234895dd3c2cd063c244c739a8ee613156d33bb9aee48896d1629cc6e123446b3a684690d2e14a851834a91453734dc8bcd494c3a64944aeb2ba8e726295b6b1cb9f7d629cd622099b69450cfca60c4b1f39a8d6245088262c7514339a8b9e32a91422099fcd4a8c50e43e98a682b92a208c822601d81b68855ebf83b9d0d76ec7522eb9db929cca727af9201440ce9a440608f2a497b9486ce3e486606b10686de81a5ebb39b86723ac57ff1b781226ea97fe7aea38e30082ee12b8c7518dd7fe121859e10e8635822c43a1215dab0b59da94b8c1b608492e1820c2ee16d9ea1286d0a20e6820e0ce96266e1a33e2a48a1981fe1fa8de5d732e09d71126cef212686b5732cd627325c4f0d496267134a670c18b82299606b5c1a38d7c9c8b67c958bb593a4f925cc9b225c46070228605271cb7a271499726598b9819ce3687c58df06b98dd795cad27956057015a32961ac8f661a584739e9845426c76642648e701688e55bacfc65ba604f303a249569ca8e569480b2be8809681c08a94448832c088812accab26814f772bb8f75491cada491453b052853980ec69e17d96b180ac04a0879175808c33a4c4600b1dc9825452d14a3335ff716797fd0e8c84600c83a143fc3421d990fd7facba63a6a39926bc8ba26b5fe36728fb97f0c33a7f05f8f1f687de7355d0b3bd8b8661c921a5ee58276099d097e0df826435ee708387720f08b42477598b2c18e3a0c0a54e5ad83766629f8d67dcd0e8f88b3a67d97b95aec1b62e996b926bc9ae7b95fdf7488965202c2fe2025fb72bd8e3a9315fa767096857e3e1ea3b55f830bc82fe08650b73a1a4953dbce862bd8a1642d8f6d7dfcd6e958a23d466d82a4665f4b26681b57d1caf638a9dd51d2ce861d2585334c98517afd3d67af5f2f06da1212efcb422d78bbd770ddc21805f27073899d7c6cb362d289517c2cb520f258930ce8bae2c198ae624839a8205f073a1a44d7bec1ae7e85ee315584817aec2fa7ae5edf0cf80f60e15ebb1b7842e18457ff1b797fd7a5e46a0125dc377085fd78fc2328eb58930ce8b063a19e3e599a44a78e8a220b1989178bd03a0774a3778b8a357a1c46212152570d0876e0f1821206d92557a0cd3e8a3479b6f9879a6ed5e7f0bea4b974ac9be74a5c4f1989c4e1245e7b8478481607ce961db981d796c772794a0ee06d9aa5794c7724b182322af83c5447ce961db8fb73ed911e3ee5e4f1dc858567fcd9a4b999fd791c0360cd9fe96eecbea6ee568736181b65a15d9f6729f91763c77243f5c870cfa3456eecbf23645ba33509d8d633c2128ec572b008841e0448d3559dca9a0f14e1739f8e3638596863ee858a11699c9598c21259d54673b1a3f14a9cd6a62d52738aa824908adfee08a8049495d9322a49f9a0488342589a33e0bb9e2a80a804a1918202035511f3bd8fdd3b4cb9a39b867632a89be7218826478925644ea1552a3d11e3b494aa2a392a65caa56e4ed917b16481c5447d6023b494aa5619272576917a581a37657f960a2db8ade2758eee39a831e4479662796950d45eca8e3b494aa56192725768b7e3ba917a5588e6e57f94662b789d658296620c7517b49c95da2df8a8e3b494aa56192a645e95fe5709ba21afa4353b4d5863b49e826334ed363395fe49c95da2758b6e5808ade2ec91824f58ed23f09e7d633de4658195863ba8a8e76792725768b7e0e99e4e5588722633960a4f38e7248891a263c86be1ee878a57f81d687d95ee6ee95c1793ca8e7729d9f7679e474ed83de57f5d9f561953a7919d9e5375e47791956279396025818a8e49c95da34895fe2758ade85d918246394de41491c20c8a3fe1ee95c21d7a3ba14d950d793d53a1b494dd791d60679186be8975e472a3a36e57092725768b7e6e895fd780cb0678081227dd5e370cda189778e16a13e5dbb60a9729767cfce6205d172f78ccd728c10e8ce5bc310693756eec1268245ba38d298f16b8da2e0999a7d61bce7e88797e9373de462804c77106a2728d84a8f57f94462b8958631d92725769ae2373956285d8a8e460a0665824dcf6b895fe5118ae25618c763739ba261b4dcf57f8ae24a98dce61bd60a57f9272576a17646093d6806a53e5434dcf1d4835291485ba3a18fc682c8dce3c1986d6e8cfc66ee57271a29e9531dd58657f972631d92725769606580a17646093d67288ed258294aa3bb8e6a77f9ef68069f1a7c095621bd950e57b8d5a6f083526e85ca38dd9ae1713c5b6847572756194465c995fe31d83d652a92725768f0e3f387628d395556f0d272576a47293995ee543872e7e95bbf071972961bc35261b86695e1c74e9145273238811704595fd3b4d60a7d3960108fc3422c19e723a196663f2a2563b490ba6b44117576958649c811608f95a60fc93b60f894aa9549ed508fd2725e1811608f956249c946652a9bbe5808ade0f793b64a98b7254e9bc26838bb257089c22c081267ed95ee7e082fa8269ca1))))) (q (q (q (ReplayFast.packedGroup 6 0x40b83d607841bb41182e5061c1860908271061c18606fa2466fb81ba1009a6e090a1fa702440313b8296070424306f847e06141bf06f9bfe090825109cc2526ff42436c881be6ff8186837840283781be09c9bfd06fdb2206181ba83781be69b8062090889a8819c09090e0de06181ba06fa5068659bed061c1866ff8242094cdc670242430619bfe06e84a267c82420949a6e0619bfe138826e01481ba31084d6195a1b66e090166fb813e74b87d67de846e7068c6e88b9af272344e37509bee23a885656e418767c825269b826e014824206e84e221288e6702a1e66e0813e061a00640748e721289aa69b81ba344a0de32588868799bee6e0813e061901e405910e74b9d1a11b8bba1fb97e2218d18e4708dc9138d9f20949a6e09b805206e82423109d421389c0a616a00640786567d7a21d195c4d6061813e6e044e369b81ba87989fe6e0813e061901674b846e706898211d8c69128c656103cdb6706425309098da6e081ba13b80864699ac6146a0863109f5e86b9c1a36c9c0a11d9c9265f858253f424367c8252090884a6c88056103824e41c901285280ed090c2426ffa0de09cc272277a0dd09cc9d656e424306e82520909a6e67c9b22015840e09390724099012061800e338424309399f27d4828e6b182423539c09090c0a27d49bee6c8824227f84e225683fa6e09062052851a5da425367c9b22837825269b826e4eb886221284a26fb82722759bfd09cc84a2218271218e0de4eb93aa2738a0a6ff425367c81ba837825221288626ff947e27593ad218db224fd8273702a256815425367c8a0a6ff947e21893a906edc1688a827206e9a6e705825267c88e68919bee23d81221f3984d239c27209499f20a49ac606e9a6e7059b22142806253585f223d901e6fb9d1287aa04e702425326a827209381ba69b9c1609488ee212986a23948ef06e9a6e70592da854425369b80520939c166c8850a917907240982520619ac604f9b825f68daa706427306e9a6e70582726ff947e23b93ad09cc27267c81ba69b9c16354850a8919bee8008a09354c27267c81ba69b9c16535a162282427306e9a6e705826e09c93ae4e49bfe23da16a239dbee221a24906ee23a705a0de67c88e663680866e081ba88a824e336828e6b180a24d0814a146909e40e81de0f8a26906ee0de06e81360569ac609780a24d0851a4eb909e40e81e625689b22809bfd239d9f27059b2201597fa41c9012239a232093828e6b180a2338e14a03848e767c9c166c897fa41c90123fd805607084fa05881ba0229bee2399bfe36a9c1a8358a0a6b1884a03a4403212a1ea6fb89d64d241bf6c88072344818226a8296338a09e06f9b8204d815a8939ac6706851a7d78a0a354a1ce2128401338c29626a8d1206084e26e0a24e706a0d62829ac6212888a146814a100dbee10096f24d290622da97e274b918612a912e3388905893e536590cdb27024d4f6c899f20289bee6169641090db2230a9a063539f5e6fb8cf67068c266e082428936257015907240480ea36c9ac68359c194fddb226819bee3098a0a21289aa0158d12060a24e5bc934a41890722da97e27659d2e404918603a912e6b1890683588be706846e09a9b826d8855a4fd623b705a22a705a23a226a24b36f9c0988ec296282540727a940588cdc1688acdc26ff620b01482528b780e987ee20a87e621f36c9c19882c066877c5f24079d920ff84726d86003212a162305986a800a1f20969bfe04f9ac68779b81881e04e41c902617ca1fb36c9ac670682928356003019827a23aa00206561f3019a47a1fa61df22686527028da270660074038db203980ea70680a66b1a0066d861b721299f209b986a70580661f89bfe22988ea065901e405910e74b87ea2ee9d1a8799b81746e24211d9b6161ac06623d986a7468195128da6e09b80666c883fa590907200384a15e2c13a0ff80aa5e261ab6e0813e11b619f0fe9b21865da6e0199b220fe907240985f26b1a19688a9bfd865c27a86581954b6dbfe014826e83788f6065901e405900e40b8daa70689fe25689826b180a204e81e20f592d9501c9d627794057d4cc3e7d448632188856702a50e6fb619723b88ea705a5066fb618b4ea87e64ed616b0609c1614288f6854616323b88f66ff888a6fb427323b8271855dc1a1949ac5094c13a094427309c93ad854dd426fb4c6b6b18e5a6d840b331a80b21125fbf2609fbd852c36e6ed596b65a95b5645e14a64595961c4954d852d57656d8726554470b852870a53e86fa53d614b55d94fe1c79551843e10e85286fe1c59595852d4fa1c1951d84dd85a702470b1bf870a553611784594fe1659395845c59216393a558ce1163588d665424d073419631849c9d2504547f09e82660a0947d845d51e35a95f9476ccf605e91da13247838a48781843d4fe55d872e56d60df1f3a0dd839d25258360df65f95a982ad5ae37f95a5826cb7e8f6547f6b1947e69b5fcf4f18d664e55f7f5098d66) (ReplayFast.packedGroup 5 0x892814e062c47e051415309e806247ea04d053dc1688a9c166c8814e69b81526d8818a892415301881464d6906241c9d2e40992f6054418b11e8145054c5f236aa1566e0414f705814606188e22499bee8929b2201b9c166569962325847a6d8935a4d291164188ace7659d2e36a9c1a0549b82144818a02c800e0539bb5054c9aa036995a65881621949ac614980aa8fd80b21108c6621b911a45786325b09be5051c15205199f20789bfe0948186051815267c81e20909a6e01488e26ff8282065901e764901674b82726e09d1a2f084766d880a6144844909cc152061814667c81e20909a6e01488e26ff8282065901e764901674b827240b84d65f69ac60a88476028813a6d885264f8a20a26e81e509cda6e67c9c1a09a9b6286a9c1a67c9bfe0a084d61309ac60a8a3ae25793dd090d9f20789bfe0a08186238893a13b9bee215824222994d1090c05a11d9b6202980e6401900a765910a09a87ea7068bb6790844a1449b81078c186238892224c9bee69b805a09b819640790164099d92443900e74b90b28969c0a11d9b62029826a70681e26e09d1a1448bc2112415305199f206188e2705815269b805209b81964079016409900e74b90b209c9b82090a22909cccda746a249090cdaa706a24a078d02e09b805231b9fbe6b180a204e84766d88526038859a0f481dd054dc1688a9c1605199f206181528929c1636a9c1a2499bee01684766ed9b620299e426e08cda144827e07882426b1934289a8e5a42590067648621090c28e15e93c9078c79a1ef94cd054c18606b815205181571069399054c27e67c414f3368c16418907241d9d9674b8ff646c844206285ae1fc8d2618a862605481562de8eea2cb414767c81862389b2201581460539a6e09b819606fd1ae407414f6c888e224c893a6ff9bee2159349051d9f26c8805606188e2705935a41c90260518cde69b4147705a22a06188e27059b2230699f2015935a36a9c1a41990aa41c8ff6418902e74b9d96656996226a89266fb87ea216884e05181be6b1825e02893426e0869680c9b6214385668fd84421669be631986321c38a8607781ee451814e25a41bf1a48481051c1862389c166c88c1a015935a36a9c1a41c8ff62499bee8969c0a31b87ea212935640484fa06b8d027ef9ac609780a203893ba48c8186238907646c8daa7068c6e28989aa65699622da97e2281918225681be053814645a8ee2335a0e23498f124e69c1e5a09efd06fd062)) (q (ReplayFast.packedGroup 3 0x659893a01c9bee0fe934a41890662128e5a42aa2ce6b1828a0329f320b9857a1ef879a75f85990b9cb0643496da39f980509cc1e20649bfe053814606188e21a89a6e018827a065901e7449d924b99ac611e92ee6d841e3064840e6ff41530549a6e24e92fa6fb419305381e2051818624c9a6e2489bee01988e209c9c1a11f9c0a30282e66e0813e064a1f2407884a76484726d883fe6b1829280f42e705181e209c9c1a11f9c0a053818624c9a6e2489bee01986528779ac509cc1e2051847e590424304f8405078c14e061893269b89226fb8066238a19e32b9071053dc16) (ReplayFast.packedGroup 2 0x64daaa147851a6b0418b0a19bf5061c52a89e41531f69cd5053c84a20541470649bfe094818a6c8814670281926ff814e06188e205441476c88186051814e078847a6d881926ff88e209c9b820b99a6e018827a065901e4059d1274b9c822eea2410b9c47a6d8851231b9bfe238995e))) (ReplayFast.packedGroup 0 0x2731da9bcd094d4364e983ea56a41e309b9a65)))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,55399466),(2,58550957),(4,4403290709508),(6,14317174956040),(7,7154040715702963204),(19,3699591022661129),(38,14664815948433),(44,39478647847),(50,32130567823),(51,2273100447004600392871),(58,18151609471492),(59,18151611834377),(60,28635902609),(65,52769415),(69,55617612),(76,5357938585176137),(81,67205180),(83,15695472822345),(84,31996872334),(85,23262994448),(89,25807876639),(94,53304491),(95,15209858668683),(97,39489129990),(98,8317830725400593),(100,8386822673037359),(106,7297273896444549),(109,105667),(110,18496819045380),(111,70535693),(112,27425579149),(113,25954172462),(114,12530341715592),(117,8744176229965),(120,4258022345428443657),(124,31588443803),(134,6837815472627332),(136,32125832847),(138,3735817206215810692),(141,2198916836731160961162),(142,7984500742729),(143,17419498516121),(144,7638073743876),(145,9024618896928981),(148,25809723456),(149,14639439373),(154,39489129993),(156,17626474049199),(174,14816060118673427),(180,12252776573075),(186,16315023723145),(196,28501422229),(197,55404723),(199,1173570163732780195902),(200,8739562842305169),(209,41756302),(210,1178123727793693478709400),(213,13356179985540),(214,57604878413),(217,16455824940206),(221,40183944),(226,257992979207228885844251915286),(232,4150573408477329042),(235,10066995192540174),(238,21381065870),(239,25543128214),(240,25543128206),(241,25543126158),(242,13078081645710),(243,19352534553),(254,76581413),(255,39487557135),(258,55390856),(260,76597285),(261,34273574554),(269,34008302111),(271,32936921749),(273,39489137703),(274,20217228447238),(275,7636462084105),(282,15899748556438),(283,40026002954),(294,5660290128466959898),(295,16862759955090),(297,13215379258935),(298,20492643227146),(303,8319617449154212),(305,1173624312962461248060),(310,20217232912935),(311,4582423495455047223),(316,1024624332264245038084),(332,3520981980419076),(334,3591766132924431),(335,17626477194911),(336,21041730053650),(337,28105611337),(338,40026002959),(339,39489129999),(340,34290893471),(362,8670639898833543),(364,12528184492607),(367,8813030826404499),(368,2310247085608601717892),(376,17625670871241),(379,13218600484383),(380,35974289924),(385,14388849351306),(390,17486885510315),(395,8142874722520726),(397,750731021569733837167554615),(398,45104665),(402,4006810751191576243),(403,16040145816205),(404,16452051345033),(406,6697630563909266),(407,195449),(415,20493050861066),(417,20218439296551),(418,66975412),(420,16452050296461),(422,51216528),(423,28642218644),(424,62215821),(425,37782047),(426,11052161512006698),(427,32935873173),(434,41492545),(435,8534653696549),(441,29980962880),(450,25817603135),(458,12526297574431),(464,25543126155),(465,17625670871253),(466,17625662189237),(480,34141666847),(496,17556937472159),(497,17556937473197),(507,11406619797654020),(510,14114511200901),(512,1182753896725525078029453),(514,28642194053),(515,4620602260527876796),(516,14595962014340),(517,15695473642116),(518,15696547383940),(519,25682597543),(529,15833181032070),(536,24272767602768),(538,3026854291336740506632),(542,4439755275991616150),(544,4439755275991593622),(547,32132126375),(553,15970888681608),(556,13839371951271),(566,4295746529001019531),(567,24336740376),(572,17626476948149),(574,1948551218563944980),(575,5984022775561750540),(576,11688643994617868),(578,12600003076743),(579,2310120247737570400922),(583,13378805574973500),(594,16245767637132),(597,29175148198),(601,3500960628496994436),(603,1578249923003204631025191),(604,4476813820862029),(605,17626459618958),(611,2310156276534588028047),(613,8388202029718660),(614,14321487285390),(615,16383207117966),(616,16383207115918),(617,16383071587470),(619,22962928652814),(625,2256065243031828024),(630,14045654590024),(635,31998188233),(644,25854790888985),(646,6838229940384401),(651,572496578926753038764088),(652,11969020535539732),(653,1173624136215429412884),(656,5916930096207273545),(661,34017225417),(662,15147331848340),(663,17418832654996),(664,17555458440846),(665,16796194531973),(666,2784589848002070),(668,26199199101502),(675,55673428),(682,181065),(683,9024618758498456),(684,4511353541383494276),(698,2292126612279553561),(711,3896502030612602441),(714,4406446555965972),(716,8950118650305694),(733,23380213668425),(740,8425035541596296),(748,24202299093072),(751,4584575942776682651),(753,36132113935),(754,34425137384),(755,23376050819604),(756,7011619336587609122),(763,51216536),(768,6310050965820548),(775,8049449511442),(776,17479219887167),(790,13839362495620),(796,8213862748890262),(797,1792727262490129933457),(802,17549015999641),(803,4265433515735113),(817,21247109770),(825,7516304245514867754),(830,8425243860378778),(831,8706651596096695),(833,33734350479),(834,33885099717),(838,7083677136777937954),(839,26130208823868),(842,8918308121844418),(845,12530341712006),(850,17552106155673),(853,31854501423),(864,8141842048179854),(867,17477873991215),(869,34154060974),(870,32123737738),(871,17549412349081),(873,8319482698194492),(883,8388270361223310),(891,17212950832818),(896,58554433),(898,12815647311435819),(901,2356454088155118001806),(904,1107158976465567885104262),(908,33480354509),(912,8918513877615797),(914,4406377427791892),(916,34273582751),(917,12528176622617),(918,52221988367),(919,34290893502),(920,11757088458169870),(931,8918855859934362),(935,8192407150157),(939,13237654830219801),(947,25811284544),(948,4264878787554841),(951,47266968),(962,17488635880619),(967,22962928639502),(970,17143691858626),(971,65373789),(981,17626205091995),(982,34410421919),(983,17626207213756),(987,2301022976008703798934),(989,7444210364093853209),(990,26267917806654),(991,26267917802558),(992,26267916753982),(993,8318176627595403),(999,1206236493492571726492822),(1000,19352810527),(1002,17626477227246),(1003,17626477228734),(1004,17626477223102),(1005,8989090392932542),(1006,17557085609150),(1016,7009925527627107332),(1017,4511953607518925965),(1018,7081983121665035268),(1019,151333),(1020,14534585141962771),(1022,50690111),(1023,219935),(1024,219983),(1027,203529),(1028,207625),(1030,201485),(1033,207629),(1035,199439),(1038,207631),(1039,14114515919496),(1040,19498866769),(1042,204565),(1043,215833),(1044,211743),(1045,1425850945823847446),(1046,8918790232984770),(1047,204577),(1049,201509),(1050,3500398229374706308),(1054,29039080084),(1056,33484826825),(1057,33870086717),(1059,12428689686976604),(1060,5781604879),(1062,12599194104977),(1064,12047289496209),(1067,17336668045889),(1069,4584540827129577655),(1070,64317077),(1071,12943600473228),(1072,211767),(1074,215863),(1076,17486887375534),(1078,203577),(1079,204601),(1080,211771),(1081,213819),(1082,204605),(1083,17626204326588),(1084,17626477220583),(1085,17556950864025),(1086,33461973652),(1087,6838367379337860),(1088,31054196374),(1089,196477),(1091,203589),(1092,4477021452532796),(1095,8989089307127455),(1096,215881),(1097,217929),(1098,50412696),(1099,213837),(1100,174925),(1101,1173570164488692079116),(1102,211791),(1104,34022458029),(1105,217935),(1106,4475784624112511688),(1107,4265429349732889),(1108,2256100635178203156),(1109,8988395661241998),(1110,219989),(1112,7588219999861902358),(1113,7516303143849202714),(1114,7444245549811274778),(1115,17479216169535),(1116,215929),(1117,3501489288103136388),(1118,25954172433),(1119,6839055647837316),(1124,220001),(1125,1155123526658519496760),(1126,2300626340513438048906),(1127,456370537719475767821830495814),(1128,213885),(1130,2356454091252601554101),(1132,208749),(1133,4439367835568378503),(1136,217969),(1137,4439367835577029255),(1139,17131724417160),(1140,203637),(1141,204661),(1142,4511953608862424235),(1143,2033040465814479519377),(1146,13386914474809436),(1147,17143959761079),(1151,26267918556703),(1153,1173624313787094956088),(1154,22969371630153),(1158,2356526325178800107183),(1159,51304492591),(1165,26222877840),(1166,17486886558887),(1167,2292234983697578043),(1168,4477021459104336),(1169,7572182309449),(1171,13286388871825),(1172,50393631),(1173,8984614882062993),(1174,1957989838665104552565),(1175,2292092597885236783),(1176,51216542),(1177,2328765536670261271188),(1178,34291943105),(1179,1792582160349298758788),(1180,1130253307526802099998854),(1192,17137099685529),(1193,11758256689549871),(1200,17551295594137),(1201,17556538482335),(1202,26267918565935),(1203,15833180736585),(1204,8386960789421713),(1205,2292234641039718455),(1207,47263809),(1208,17480965242513),(1209,62740111),(1210,9024618764531893),(1212,8390120671074351),(1215,11977615498257),(1216,7613657560721541),(1217,11977627845166),(1218,13833189533829),(1219,34558804151),(1220,28635902614),(1221,2292127782255492151),(1222,2292127782255490615),(1223,25546276491),(1224,47263888),(1225,33860679705),(1226,26267906507323),(1227,4313724856513947827),(1230,32932980379),(1231,17693038444175),(1232,40025478671),(1233,17694785372313),(1234,10219457061),(1235,31183933573),(1236,8986886527348377),(1239,8954177672808090),(1240,2365749697146938036377),(1241,4476740935389755),(1242,2183901960995908116),(1243,17557489019545),(1244,6136446497611618889),(1245,14866803929745),(1246,678095970094618283689914902),(1247,1197068966794989407399605),(1250,17418833472196),(1267,26267918560799),(1268,26267917779511),(1269,211839),(1273,196449),(1274,11547633910583816),(1275,17281662946454),(1276,16934033518239),(1278,8949356814462480),(1279,7050087910122048),(1281,14045654598225),(1285,27686642253),(1286,6876917931533),(1305,622566013690855245836537494),(1306,8738255421866553),(1307,3465180459479367737),(1308,4474338760936452153),(1310,39919681),(1312,4620111194644126910),(1365,4404724131723323),(1385,55617600),(1417,21380014731),(1418,23399006783),(1419,41496641),(1420,34145393775),(1422,12390745538103),(1423,2183901135422660664),(1425,25953398447),(1427,13836142320775),(1428,17488635069116),(1429,15146913442949),(1432,14252498304657),(1433,33468265108),(1434,29712019103),(1435,25952075418),(1436,17140191948447),(1437,29175135886),(1438,33460399252),(1439,13378666921755195),(1440,8777776389260469),(1441,17556010027183),(1442,17132505542672),(1444,24474904213),(1445,17143956613828),(1446,8318657663932491),(1447,8388133056515217),(1448,8985301942612623),(1449,16243748067980),(1450,34420662383),(1451,15146924716692),(1452,32805067465),(1453,17139789556377),(1454,17139789295254),(1457,17557489020575),(1458,3754182279005016196),(1459,33471395924),(1460,2290824721520672282),(1461,4602480794114018959),(1462,11978432912009),(1463,1173064704009599479321),(1464,17556937981593),(1465,50412688),(1466,17556946911897),(1467,17549418646681),(1469,13629984676999),(1471,4477021460677182),(1472,25809723488),(1473,4402985264509692548),(1474,41452090),(1475,8811239142405263),(1476,17625670340807),(1477,24200659521),(1478,17143954774676),(1479,25854794034713),(1480,10874486308929),(1481,17626462252724),(1482,12530344075909),(1485,8703892328361103),(1486,17556937457305),(1487,7613181492802198),(1488,15829952974473),(1489,15973836479652),(1490,7612355522146952),(1491,28507685469),(1492,4476534776958014),(1493,34422249577),(1494,23126901273),(1496,1173497366922792039967),(1499,7191381596742208),(1504,34154072750),(1505,8774196117724822),(1506,1894259390853160461),(1508,23380216818196),(1509,16386830994574),(1510,1802743324132772868),(1511,34560130752),(1512,45122079),(1513,58556597),(1514,17338547094041),(1515,6978551751970951),(1516,20438893087),(1517,31865277069),(1518,16797136956052),(1519,16796599294612),(1520,14252096437905),(1521,4259152931316128401),(1522,23125344799),(1523,4476744286105113),(1524,24275052977214),(1525,1173569882257803485246),(1527,4406374609231892),(1528,47270111824),(1530,4620675383697983692),(1531,24199113351),(1532,32122934319),(1535,2337915476790515937937),(1536,14037734197265),(1538,34425138377),(1539,31186049672),(1540,17549418652825),(1543,34273578143),(1544,8319617449155236),(1545,9024753373904047),(1546,17140997254809),(1547,6169038598510728),(1548,34426159789),(1549,4494255868762229910),(1550,8810758510844570),(1551,8917891906114700),(1552,1173551410118320487483),(1553,17419647444658),(1554,8390129546743888),(1555,27430826060),(1556,2189638751071430056074),(1557,14179605995032),(1559,4477021455687742),(1560,17556950844057),(1561,20422367768),(1563,4620675384100630732),(1564,17416820206228),(1565,17556947698329),(1566,67207743),(1568,34410425005),(1569,23123247681),(1570,14665218623121),(1571,40840233006),(1572,4493057671925936785),(1573,62766766),(1574,26130198594107),(1575,4475093413303355),(1576,4602447813338041494),(1577,32138677384),(1578,17556937978518),(1579,7613177330476177),(1580,15833180768905),(1581,11759152459977801),(1582,950988426135876999388292),(1583,6893260549031496766),(1584,26267917517371),(1585,1173569424516829970999),(1586,8988741414250158),(1587,16383072353937),(1588,12956453654544973),(1589,14321475986060),(1591,8915760660437649),(1592,26267918565943),(1593,17143954774724),(1594,13237654825243192),(1595,17626476936372),(1596,26130198591547),(1597,34155126446),(1598,9024612846361243),(1599,3897737271282053780),(1600,17350658477780),(1601,25814942239),(1602,14312746787337),(1603,24607800974),(1604,8259236289566),(1605,34141727807),(1606,8916310954443921),(1607,17625670315673),(1608,14252096430734),(1609,14252096446097),(1610,6627193233942674),(1611,34273582745),(1612,29039080081),(1614,28501420683),(1616,6413607321012278),(1617,7469138483677268),(1621,7516303142908367898),(1626,17482446331456),(1629,7083486392946823),(1630,49903681),(1631,67205185),(1632,7613180284842641),(1633,4474620784998161543),(1634,33476143769),(1636,11974251148319),(1637,33472989337),(1638,28628559496),(1639,6837676288580230),(1640,51199041),(1641,24066471562),(1642,29980982958),(1643,17557479561867),(1644,47270107721),(1645,2365496931657793764495),(1648,34289608370),(1650,17557215627458),(1651,24205521631312),(1652,17144362944706),(1654,181017),(1655,9024618089248923),(1656,14252499099281),(1657,34022468244),(1658,15695473642133),(1661,605617366651361624988160170),(1663,16447353732758),(1664,26862453279),(1665,31327619725),(1666,14252499091089),(1667,47270115401),(1668,11688644665709068),(1704,6803665117323908),(1705,6838848415671428),(1708,17475993402465),(1709,28501420679),(1716,8671391780514953),(1720,9021512001528332),(1723,33876400736),(1724,17626206939836),(1747,17617732062255),(1748,17557474334872),(1749,2183408072502833207),(1751,2365749661415635518652),(1753,33873291325),(1754,2292126543291643439),(1756,51430864969),(1757,4259644478504655524),(1759,26332602867273),(1761,29032788625),(1766,3769274720386857016),(1768,9024618900855469),(1770,24338844808),(1774,32677665966),(1775,8774266174386734),(1776,7612285995790993),(1777,34422247480),(1780,4258765695987309220),(1806,7226147490568838),(1807,8317831813843536),(1811,1163845478589424567664273),(1812,17557086395582),(1813,8282440212503180),(1815,9023445001355853),(1823,14038809517709),(1824,39217809924),(1825,917756309667708102054020),(1826,34013014681),(1827,8918308121838765),(1828,34426159797),(1829,25543124622),(1830,33460399240),(1831,16383207117454),(1832,24333591173),(1833,213845),(1834,181077),(1835,52769430),(1836,6836715424124036),(1837,794233480274078956794188358),(1838,2347050046295766572186),(1839,16454879108267),(1840,5590769657777778201),(1841,10947105727111),(1842,28398215011854),(1843,31855302282),(1844,14114515923601),(1846,17073352821896),(1847,13237654827074073),(1848,17073763356869),(1849,17074569464008),(1850,17209723291294),(1851,9024618892720309),(1852,34291942071),(1853,196431),(1854,17556679805122),(1855,8317624586164869),(1856,7444104398663094806),(1857,2292093488684366873),(1858,2356525126708572806804),(1859,32930621074),(1861,17075106335944),(1863,27017948308),(1864,6836301899043977),(1865,201523),(1866,22962927590943),(1867,199467),(1868,3501490801142473862),(1869,28506688165),(1870,27017948305),(1871,17694254268607),(1872,27432946341),(1873,13237930111314488),(1874,153357),(1875,14589760940097),(1876,28636426900),(1877,8318657663940236),(1878,201515),(1879,8811239547181722),(1880,5912986078203382792),(1881,33067462279),(1882,34291942063),(1883,7507627165947014),(1884,16796194531993),(1885,8354875116201114),(1886,2328567203056293877914),(1887,13769686417425),(1888,11759150178277958),(1889,1216004459163160929973386),(1890,34291970750),(1891,8985369990999172),(1892,203559),(1893,199463),(1894,34425137303),(1895,4620675176463976642),(1896,17486886589134),(1897,2347050151848882838682),(1898,26749505557),(1899,156429),(1900,20899322928653),(1901,17488635069118),(1902,17137101782681),(1903,15696548432516),(1904,3139339580075857195093),(1905,5912387944550011462),(1906,33468265105),(1907,4511953607518947994),(1908,8989152121282201),(1909,17557489051864),(1910,4602555018545043646),(1911,5912387943879447048),(1912,2180397364566133119620),(1913,1569562788739218667510346),(1914,4241209726848292506),(1915,4602555019621144766),(1916,17626478013678),(1917,13352959806596),(1918,17625667169945),(1919,51304494647),(1920,8918783239729809),(1921,2292129433137478712),(1922,39611030544),(1923,9058839049895598),(1924,17418838702235),(1925,17419776673986),(1926,1912937800038806262918),(1927,28636441241),(1928,17276559788172),(1929,1197068967218923353507004),(1930,13357121610372),(1931,7297451941192012806),(1932,17625670856809),(1933,7471476963617421),(1934,27019522705),(1935,8388202045202079),(1937,1163827537165161588667027),(1938,5588619561984085017),(1939,8988393650863758),(1940,34279874207),(1941,4477021452532792),(1942,34271477380),(1943,5984586550283639364),(1944,8177645567419016),(1945,4439684908055106198),(1946,12599194104974),(1947,34276210863),(1948,33468265096),(1949,25543128217),(1950,6837197668426378),(1951,14867740568709),(1952,8530935485400237),(1953,31199162020),(1954,16379843264142),(1955,8989227830595262),(1956,16039743163012),(1957,3500397953556221060),(1958,11761417921008710),(1959,16448428265094),(1960,23932512403),(1961,1173624206928308641854),(1962,11759150178275854),(1963,16383207119558),(1964,16863704746628),(1965,12599998097555),(1966,13237652943831607),(1967,16861820446367),(1968,26267918594622),(1969,13352958760068),(1970,1985390905812358214),(1971,6677217972756),(1972,17557489016479),(1973,28499814465),(1974,33474581137),(1975,29031211655),(1976,13148953069704),(1977,4601286107621834385),(1978,10947106513543),(1979,15967527984813),(1980,2292092596138572814),(1981,26267917515835),(1982,4566241923537394321),(1984,26267917808238),(1985,17136699139225),(1986,14525352717454),(1987,34020880053),(1988,27567413905),(1989,16929599078038),(1990,16246170290316),(1991,34425137353),(1992,26267918593134),(1993,16383207052815),(1994,1196884210842746260915354),(1995,7260026192600708),(1997,17557083483807),(1998,7050432593597062),(1999,8847524772546700),(2000,34273584287),(2001,34291970773),(2002,14320815146638),(2003,26267917514271),(2005,27831131807),(2006,34006723168),(2008,8989434394805423),(2009,1009266086808154205163923988),(2010,11759152459979334),(2011,29032788616),(2012,181071),(2013,64828040),(2014,28507736741),(2015,17478140878360),(2016,3843905249899000469),(2017,26267918564407),(2018,15968602252964),(2019,62490254),(2020,17626477228782),(2021,34291970798),(2022,40183953),(2023,14321488071695),(2024,4566241923537394316),(2025,8988814572872879),(2026,22967089928777),(2027,8318658068952716),(2028,7366886725853833),(2029,4493340454054859910),(2030,52769428),(2031,16454879893135),(2032,14663328543377),(2033,29039080072),(2034,16383207118025),(2035,17478138781200),(2036,17413864512145),(2037,8318657663932555),(2038,17350658477748),(2039,1792492088150457390212),(2040,4602343361617167550),(2041,16864779537037),(2042,8142461599575702),(2043,27824827531),(2044,16314620021380),(2045,17418824276531),(2046,4602590410149306050),(2047,17625670849177),(2050,9024753373896351),(2051,23531163783),(2052,16661581501122),(2053,14321486214798),(2054,51304494639),(2055,4602484093718705294),(2056,28635905689),(2057,34425137381),(2058,1912739500917042777220),(2059,23125344833),(2060,16447354001037),(2061,2863429465071018864150),(2062,14664815966901),(2064,1173497824663765557310),(2065,6837538849098884),(2066,26267916729391),(2067,39219120653),(2068,16315023723140),(2069,39219120649),(2070,52784793),(2071,2292093903012917303),(2072,16933634019990),(2073,17144227410101),(2074,4566242402556522628),(2075,4476745896717849),(2076,26267914633787),(2077,2183901960056381496),(2078,25854782762521),(2079,1968078430697255669894),(2080,12599999410835),(2082,60901415),(2083,16797136162452),(2084,14251955397256),(2085,16383071558791),(2086,13378805572868668),(2088,24202298039885),(2089,4406372991004180),(2090,8740318609730112),(2091,13286388871822),(2092,9024756340327071),(2093,6626642404384396),(2094,13286388870289),(2095,34139075191),(2096,24469058071),(2097,13286388872337),(2098,11759150178277902),(2099,11759152459979278),(2100,14038137640073),(2101,16452059996303),(2102,4511425704497856147),(2104,9024618890623149),(2105,33336377375),(2106,5588936221332890646),(2107,49888915),(2108,34276210871),(2109,1895103815788792836),(2110,24200659481),(2111,14321487258247),(2112,15969947823752),(2113,8847524773337796),(2114,1173497366922792041531),(2115,34141723711),(2116,27970052750),(2117,50420880),(2118,13378666921752635),(2119,13351212356745),(2120,6837813727534724),(2121,7187520416944656),(2122,13357121608836),(2123,15147331820165),(2124,17074032593096),(2125,4619862287038059068),(2126,33886689996),(2127,3754291412116249732),(2128,2051487103508289498246),(2129,4403268670215762066),(2131,1211263844870033907480749),(2134,24206058500176),(2135,16454885153966),(2137,29043274376),(2139,27417975433),(2140,7296517979840132),(2141,47270113357),(2142,8985372406915716),(2143,4258022895184278041),(2144,24202298040397),(2145,9024754724996286),(2146,7472850125752848),(2147,2208609391749329658511),(2148,34291942078),(2150,17062862832159),(2152,21244199482),(2153,55465244207),(2155,17349171301005),(2156,29175148210),(2158,4620287254184906813),(2159,28494080647),(2160,28494080651),(2161,33885114060),(2162,8601642183781028),(2164,17073763371081),(2165,17416687291012),(2166,33327493240),(2168,17349177612459),(2170,31326309001),(2171,17139786148505),(2173,2292129226040578622),(2175,4473854447873567),(2176,17477874295420),(2179,25952075406),(2180,24206058496073),(2181,6836439740124292),(2182,24202299088457),(2184,31328406153),(2185,34022468292),(2187,17349448419532),(2189,1985003053085659662),(2191,13449173906783279),(2196,45169816),(2199,17350644824247),(2201,16243076979340),(2203,7258857692533897),(2204,23531168391),(2205,32527967893),(2207,6132957785692806),(2208,16792832793236),(2209,31859758735),(2210,31191288977),(2213,47412180527),(2214,24275051904047),(2216,33347178691),(2217,16383609769102),(2218,16451776092296),(2219,1211263484088794374305965),(2220,3735818854946116740),(2221,4566454682265155757),(2223,4602555294904058046),(2224,4602590134457166511),(2225,6849877880154925628),(2227,17074301029576),(2228,13237654554444343),(2229,24607803528),(2230,17557083483823),(2233,7519155002404807706),(2234,4620675246526417096),(2235,8565087184449174),(2236,2273262788112289967247),(2238,16802415165),(2239,17557075357359),(2240,2273262788112292355734),(2241,2256065247200976952),(2242,28636426897),(2245,1118157028666300985366),(2246,7508385776350865),(2247,34273582742),(2248,3970782161138690180),(2251,8318657934729868),(2253,27957469838),(2255,47526533),(2257,1792492791837898116228),(2260,14252499107503),(2262,13080230441617),(2263,2292093905168004639),(2265,7473130102884918),(2267,27025814161),(2268,14588969297037),(2269,34291942047),(2271,12527377613369),(2272,3500890259753341062),(2273,45662273),(2274,5987719060522049101),(2276,17413589785233),(2277,25320069060688),(2282,55405747),(2283,16383207119502),(2285,14252492268143),(2286,12956178777677897),(2287,13378667731272252),(2288,7224499296082059),(2289,11761421952261709),(2290,8777570221377672),(2292,17551303466641),(2294,13378805572876348),(2295,16247378249356),(2297,17557083487415),(2298,29031207047),(2299,5588936221332884502),(2300,2272956331818542517910),(2302,17625670871193),(2303,19661703626254),(2306,39222266389),(2308,47266960),(2309,16040144767620),(2311,7226151114709638),(2312,17625670343397),(2314,4494115953349843622),(2316,34426678943),(2317,25953398431),(2319,25953394335),(2320,25953921709),(2324,17136699139222),(2325,4476745906698313),(2329,4620286973400348729),(2330,21380013195),(2331,52772505),(2332,14250883759761),(2333,13219820810903),(2335,21381067406),(2336,18499778401802),(2337,34022458044),(2338,34022458037),(2339,6837817086647940),(2340,33467740819),(2343,17349179200204),(2344,4620604877913041596),(2348,8705411282995336),(2349,8774261609407633),(2351,8774264563774097),(2354,17139791915668),(2357,26267914632251),(2358,20573396108),(2360,1163753641890543205946500),(2361,24607800977),(2362,34288004767),(2363,4600932681474989202),(2366,1792763079078311431300),(2367,33460399249),(2369,16313948932745),(2370,16797136160921),(2373,5315868105148994566),(2374,4259152724754768524),(2377,23123247647),(2378,8140671262207122),(2379,34410426015),(2380,23123247641),(2382,17626474049183),(2383,33468276383),(2384,4582425149175313041),(2385,33472983702),(2386,33472986777),(2387,17139791915673),(2388,17546996429457),(2389,8318658068973723),(2390,17557489032879),(2391,2292129430986062904),(2393,7296999017226894),(2394,8918854247750298),(2395,33461973649),(2396,8740414987790),(2397,14539889441807949),(2398,8953277861143183),(2399,24216144495196),(2401,45701185),(2403,2291987042750985753),(2406,47270111817)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s33438,get4 s33438 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s33438 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x105a53a14f89763c185523308f2a520821248d45530d395ad105c0de7d085ba607876e0d491023a58baa3f78cca3308ec64fc99ca3ca9f3635ca3f22d48415126d41e0fa938d037c0de12686d2538449b03795a9117c30e79640df037845e89444975ea9451117c45e1548639117c6ee037c34e1af86d2037850e56c95764a3929256b94365548b723ba8e7e2b883d60ca949a4b195a255589c25678bb2460918646291a2448a11a3c98df23048d16420959a209845e5698a0e37e9d0239d8bd2429988e094445f2bd9cb6639430f0448bc1037c6d20d386be56c957656b94361c28b722b883ea4e980de37ca11a4859192555959e7c49a0e56640df50d83ea4e98e7e03795a60f5949a2b88eea2dc841a420959a6839556460918656790e272991a206b8f2634484fe12586b61aa838e167860a0b5a1be28c8d361f88112252830e0a482be0ee40df0f5949a2b88b7238e8af64208ed65668c966839556277918a567912263987e221c8866037882220993a659895a10d3c45e0d390968e1445f3a8907656a834f425834e53a845e0f883ee0fc94b651493c2495a02255b960639b86722da841a04884920728c966e682a9117cea20d3907656c434f3a890761af834e11796e644a92525258eea1269492787865e52a449b52586be469445f0d390960fb83f21268eea27889c62c6939e48c845d2c6c6be495a0221979561271c67239b89c68089ed5278d0960d3896f0fb869f1639425126d4324e8a02249595865538e6e19c849a392434f3a890763b38ea241d95761a7834d117c76e607a0821179d311a7ceea1af869e4e9a02256988f645492160b591920dd97e204b89e2566469f3ba86be80895a6197d152126c2d67e6434f3a89076425834e5548fde90c434f1af8e6e533957650d867619795a60ca94fe1c786160fa93a63ba92962dc8ade106849a0b583060bd9e2a1a7834e0ed8d3666782a603689aa0dc99da2ec469f4a596264319e79126ceea39b86be50d86764658df219795a62b7849a2a697be45b449b50d83ea4e994ce3ba8e6e1af86764658df219795a61c792962b790c61a7959a12695a208483ba0e69165126c6761c78e6e3ba8b722e5a21a26e8826460963e3dd90c2438913a3278b222c68bb61ad849a25b469f1af869e45bd55661350c719d8b722b7843a2ed90c643390c246891924788f262ec8dba284516758983ba8478b428e0a08e03550973a89166425907649494b5459d16e1dc8ea241da0ee794916606d82260839d3251e516f3a890761dc916e0ce92c206d916679d8b5e5cda2bd45bcea241d91660838251459c7720f083c62d78abe8af509745b909641d91661af94965b9992e52491a719c8e6e19780f252a516f45983e25c8516741d8ecd457c3e252d51170f894b1442ca0e2de9165441d72256a509744a90771af86d218e94ea53894e62ca94c9411e5265214b2b3ba8b2a2b78b7255594d61fea11a48583764649a0e2ec94d227a81264e447fb37c8dfe1fe4fa35258fa25624b2b0b583024548a8d299c2d60c08b2a2a347fb75c8a8d18ec6d253a94e650886d25388b722b894ca49e86be55594d618e9486411939285e8a668469216483919245c9a0e5c794d253187fa1054a6737c8dfe2998a8d411c6d20fa94e118ec6d218e4bbb2ee94a13fdd4a28f494a53e0cd8609c4f130d082fa4c04ee33b98eee5644e130e4957537bc76a609465f37f8b7a751865e846427b096827a6b64d6f45b84a5131d43613195ad25acb7a25a4d533df8f823b98eee39c975d353ceee1ad4d2b55c911255844c755d8aee56d8ee682a95a681b8b7a13188f65548c9648093d67bba10e7b04d270409cb1176ce861764ce32b99d61337c3925b445db41e83421764cd72e796dd32bdc3a2524c7f51b94712cbcc962cb4c7b3bb9b6931ac27e098827666e45ef2f6a131137d1068f644a712984de5d944a717b84a5319c7321ce954d306cae69574b9b2e6a315033cc7a0334c0b83b9aa5129c4a65924bc31dc820e28d81a684a4bbb80e949d2edce6e792466357898f256345db17686612cbcdf247b422b0d4822a0ee4ad3348a0992a1d222468a09928dc20e0a649db511923e50c496b2df95d9257cb7a28d4267099827a66e48f72dea2c523bd5165878d6e57d48eb2de8dfe2b49205112de0a11248e733a9239070dc8e07044c336181b6130485b1dea1291fad47a1fa9435213de1637b9c8d1fcc7da1f79f491fac3ea5c041c334a81c11efcc3a908461b321855e186436b0da9bb11e6c7f6738436b0da9ae91d1cef683846972128a0902ec0ba46d46572d0a55518ccaf62bf9d3518acb3e7cf46270dd9129188cc6e72f45cb2d09fad054cbfa1f7968605445af27989d9147e1ca17245132a5a4b1138ca1660d44c31599825128d5b20fb9451110c3ee571440f3848745101cc6e31f8ed9100cbae9384357134a0310b9dec60f242871218c865d140eb21780e9065cdda3c2418f0d58665001c18e0018195) (ReplayFast.packedGroup 6 0x49e94d60fa917e4e481aa1e7e57253645b316c9395131c17e1058e860d38b7203786be3f594360fa93a693994fe806922248b91a2464891e6838df21789599129e296683445f5ae9fb5105c34e05f80de1af8fce105845e0d084a60f883f2787958e13187161e788ea52a93b6939950d129c17e037834e3f384161179e1e55d8a8e278958d117c88225d9575105c34e05f8b721af845e0f887060fc84160d09e1e13184a652c44c72dc83f23b98e6a444a1f64ed9d3a57044a712993be683a4e6460a1a654544171af8ee61c183ee2dc944e39a8ade87d9556105445f0378fce0d3817e131845e1b49e1e2a394e6278cdfe61e96fd271c7527289aa1117c4c60d3817e037845e7878b7256b929682aa4565bf959a8438b023c490fd131c0de3f3817e13189771b4a52e89446cb3f3a52d16cc2324ec44c750d86ee037834e3b9817e2dc86be2b89556131912a0fa95ae56793a639aa03a939959a843a1f50d3c17e037834e1e38fd656585b20fb945664785f659945b32dc86be5878ade55595ea0fb94560d085b259f83f248593c64649a0e74e95d116ccdf237f9d72582434f03789c656d417f05f834e25d85b255383ee1c483f25a286c916cc78e27885b21b2956a49494911b2cee62dc86be39c93d287d92224688ad20f886ca52894867c4949d278c8825538ee62dc86be39c93d21c4a1f648883f246884a68f68ade37098c5276c3ee50b497703795960d3c17e037834e1e38fd60fb80de25d83f20f8878e1bb89da52492864e7a4be50b49db1af8eea1c18b720f88e724b589da87d8df27c7949d276c7062dc83f23ba83ee39c9dfe87d9222468989a276833a95b9cae4ea49db1e393826139f1250e497725d87062dc83e23ba86be52494b239c8ade444a1f65558bba75349771c186be25d956a34a83ee808942d25dc7061af8b720fc8eea0fb8e7277fa1f648891a2626a3da10584a62b78dc20c744a75729e3a4ef44171e386be513943a613a03a276434f0d383e252e434f4af83f20fb858e4f19456286951d05fc17e1ad957605fc17e10584a60d386d21afa2526628a8e5318aca5558eea2dc8e7277f872687d831e48b89aa2708ffe52194d653494da8ff88327e747fb395942d0d3c6d20d3998a2a394c62b28eea2dc8e721c9831e27a939249ea4bd0d3c6d20d38eea2dc8e7277f872687d922e46494d25088ae20fa8bb24e489c27b694d9129c6d203794ed105c17e0378fd610584a656d912a5548eea2dc86be39c9dfe87d9222468891e37c9d9a5669d3a5b9441703786be56d8eea2dc99165549f8639c922248ba1f6468919256698f2567a03a56997e227a841505fc17e1ad897505fc17e03789761b489c653986d25318ade39a8eea2dc87265bf831e37f8a8e89480f20c087fa7ee9405271c6d253b497705f845f3b395ad05fc17e11786b71b494c9117d57605fc45e05f80de1ad86d23ba8b721af94ee1c98e7277fa1f648891a224798f225d94e62b7831e27a93861fe93d925dc6d21af89768b18a8e808945e80e945925dd68e78e94611adc17e3ba80de2dc86be56d9dfe488922e46891923c98dc22dc8bb25f88ade5dfa02251d417f05f845f554834f1b494c505fc17e0378fce11794ce2dc87ca07194e60d394ed117c6d22dc95b656b94fe0d3d25e37197cd05fc0de3f3817e0d38f5a533434f1b483ea4e9417f0378fce3d686ee55486d205f812a7c4a09256d959e07595a105fceea2dc991656d931656640df25d845e0d3817e037878e51286ee52b92b21a9c41a2c186b61a949770d78976117c45e0d3817e037944a4aca4be21cc5964ee465f38da025117c17e037878e1bb835e51e92b2117a3850d3c17e0d3960d05fc0de1e386ee03789c621c865e4578b061e383e266896e66f086be525998a52a8aca55594a206b8eea9248b722c18e7e3fd89c22ec9186468a11a3c98df23448ed605fa33e25949c721c897758b80dd21cc65e03788720ce96e21e3967a0bea4be763a11521cc0de1e388721bb496f619943d21cc0de51e80de21c896d220c3ee50c48731978e7e4b181b6117465f037834e19786630fc93bd197c0de0d3961a539887222091162dc86be4959e3a5729a0e46191a219881ae106812219748830d380de21ca5524454873037834e154c3ee51340df15486d253880de15486d241d88725ce904521cc0de154907661885f67e6417f06ba2220439d2284888ce12b817e25446b7048a4928cfa4fe7219375154c6b603785522c1a4928cf86ee5b9841a048937680392968d146b71ad80de15496e292fa1151adc55239f80de2c1833a2ea877259e9e760f185f62d48b5e3b58ac23ee8882032465f072829918ec6d289445d72d08a9a47744174e989c268295a1037c0de10587563978639105d12a19780de1058e961db9f4217593367139701197c65e44a46ab38e8af647b465f10580de50d8e967d085d61db83ea4e99296713460b37b8f8206d441744a80de1db83527d08e5244085ba)) (q (ReplayFast.packedGroup 6 0x56241574f2873a3b993ba4e7947e2dc8e724e0a1f64ea8156665550f3458fce54395636209399345cd16349d38e1649489345c3ce3458fc639f980a61898765ba8cb6349950f0f791ab1649511349d2324e793964e893aa767833229a93b246a9399345c3ce349949252c8e6e345948d349d46654383de559953e39b8d171b5841a3498b7b2a38b7a345550f4ee939e2dc939a39b86d61068d16349cafa0c08d25345c41a2a3916637f9746325950e34549c72bf89c5543c2d64da54831cc999151fd38e0f593b951dc75e91054732b28b721bda1a23ba85e239c9f860c7922e46489ea51bc6f687da17612693aa8d493ad51ad27e6ef54674ef83de58354632a4a165517cb6e81d45d7563954e55f928a5658ade85d85d646094fa4f5921d131d86627084c5516d3be81b939d2bbcae22bb960d05fd3f205f472f4e5872e4f154474fc94f61cb95714fdc3ea51453f34fc871e1cd95954fcd4fa1c9951d13bcb5a2d0894613b89414f8c3d64f7c9d652853db83e94294f4cd6654453cb17896154e1dab60de537f2489bd14c9d5ea34896211cfd326514473b1cf873a53d535b0f794b5126c9c227a93b10f3c49a5ec83ce512472b1ca9565126c49a52b53572df8f194cdd6da0a587f2667415306d8216054532f7e681220739ede0bca3814c0e13a3c150ff1d590fd0d2caf60d252fb0d097854bdc75e43f52ef37c8f168e58ed54b6cb8a78941532f8815149bc33e5939985499c1ce95c520f08b920d48fc07a01d861148ec9d68424ff70be8ff5454d1522109df548dcfda718520f21096f5481c30238e96b69539d4218451fb1b59cfd477c2020aa51cf1ba8fde05151b70ce98aa2c1876e1b451af7788509469c3c695e9c35466c2129594bc30ce96262eb8bc260a9891465d7e272a979137bc33a0f1821206d81224659f99008c02200d8ded465c3c678a808e072517f2f6982145bc6f21f351672fa99023c1515f05e8b61271ce8279941f30ce87520f1966e27181f28634f470ce87520f1a0ee19680c659a966e754965688587ba1f5a50a3d187c90d3c75283b9dba0ce924e78e89c60d38b1a94a83860dd808e86c849274585cd454ca1660e50ff3f198ed431d46612450bf1d490af1bc87b9425c6d689950932d099dd41eda563a99a8d41de4666ed4ff71098611175c75a82e85d68314f83116855e7f84f7726da5753d6c25a5e24acf2b39dc53c4c6d64cb4f071b5a1c93b3c6d664a4e771fca13d0aec3960ae4e5f0d49f152edc6762ed4c7f51a8c7d16bc24e16b47eb09387e9395c6d68a04e4b1b590bd103ce7a1034e231b59ced183c6d618346131b58611180c6d618045ff1b585fd1bcc6d61bc46e31b586e11bac6d61ba4dfb3be984537bd26e0c24d531b58e2134acbda67d4d2741e98fd345c6d64994c9f1b5937d037c0de8974c131b59dc12f0c3424664bbb2889e452c8c3164cb45c32fe85c12c6c7526a8421b08c81b60864b171b5842e184808213d4a1b06b8b8247684f5278cd6635449771b587b9247e4361b5c0de1b59f5923dc8c627ca0fe757839e786474b2b28ae251146df0ce9d1e0bb82fa08698b9105ceee10546d703786de1b583e252186d61d283f203786de4e480de23d936e72286de78e925653994c653794d22da8caa27786726d548f703786de4e480de1b78f0e88048eb39aa1f51d2c0de1b7a02e1b5c0de1b586de53346ef0cea4927a546d30ce973d1adc3e252146a70f8949518ed4960f5943117de53250845e352e85df0f793c5117c9aa84882a9095d48a0f7939505fc72e53d40df05f9612037817e09596150aec5a20ae425705f825611794ae839817e4ac845e1bb95aa09585de1a994ad177c2561179129128d3d67d3a1d9095c17e56284a2117825605f833a1af95aa1c1960e444931257f44a30958b06128833a05fa49259e9f6e0be92b20868d260ee45db2d09d55128c25605f84a256295128069222468a0223b986be57f88f658344a305f958a095833a037845e3f584a205f9512359872e1de9c360ce84a20f199fe0889b4d128d91e77e8e8617d85de6b491cd095c17e562845e05f80de3f586ee56a870651286be5c0a386083a4e655998e219b832a488922643991a2432841a2b4a3ee6c39aba577909206b8d4e6958b16095a3d9117c6d2538817f128845e05f94b60f895b1128c0de05f962205f9592117817e12885da56c961a630922e46490ae8089e3a581a59a57345db2c195b24ae998242b44a305f84a2117c17e1b494e9105c9aa0c7434f58992e2748417f05f8416117834e1ad888255d434f05f84160d3845f2c180de59985da17d991e1ed8fd50d3c17e1058e860d38ee603786be117878e1c18fd60fc83ee1d293825118aca555943e178a01a4ca8f7e509a3b651045e32dc922248b91a2464891e6838df21789439117c45e18e9129131d43e509943a6789441117c17e1058e860d386be0d484c61b4875259b966a0f1874219a81ce031845e2a38aca5559422) (ReplayFast.packedGroup 6 0x6678b8e331935d234c2167cb48bf93681551feca8e05587ba1bd80ce1f39dca1fe953e18ecfc65528ee218e47fb049903e423463b2da8497548931654b40af03380ae2d18e3a39541d7515945250f81d651042df50b931650e40af05587ba1bd80ce1f38fc62a38b4628689620f39646125850e283824e58592aa4ab944a58494ae55995de5628b9e3b8a0c22b58cd60e49f86337922248b95f272999563ff821622d88be0eb992202b95c60798bce0b79031125ca8e1d28b6a1259ab23b987fa2348e7250793e20c743cf03387ce3f183ce58596126bb958a5448ee225aa01a48891a23c68df22c543cf1d29ab218e8b7a0f594a20f394892ded43e0f39425258ca1a2a381561ee86f603387ce3f181ae3948f965918a0e585944a58494ae559958a2e78ee28308ad633583927e1922248b910a3ff83ae07389622de4f9705581ae585944a52b958a54483260e4a01a48b8ffe0eb81ce0768b7b2de82a5394c15606b8a1a2d18a8e1ee80ce1f38fc61d28b6a6ac8ee2394878a2c5841a3af9f8a17f4e5305587ba1bd96461fe8e720c789aa27082a608594420f594a52dec9f257c4b473b78a1b7e68155234c3d639c896e0c7473f3b99f863df8d665af40cf03396511cbc9f662240df0558e522349921033c7ce1cfa1da2d180de2868b461cf94ae562956639b944a0c9961205587ba79b8f9a3e595121068b7a033872e5718bd62f98a6a6dd95f2351883e231969d286c73e1258b460378a19394c15604a8e51286c73e1ee9e6e3e38f961fe8b46002815639b841a2de8a16033872e2f58be66dd8a1a35140cf285841a0558af204a8482033980d1cfcb46055832279b80de10680f21cf4b471f38fce83c89ed2ccc9de8ee49ef4a0953e0559546550948e54895262dc83320e48e6e1c883d650a832254b9a0e323918237f90522a383ae2be932d16bc5ae501a12650248b315584f91cdcb868ab46372d38b4631c9e15178e01a56343eb785a14d095d4f28069525074c41a77f92264328eee1c9a05e7818df23258635055c1561b6a48609581561b688b207442570fa825652b43eb074825605586da1cd9d6a1ee875a1ee86f617894b239a8ade27a94968428b6a2a383ea5079c8a5234737074873605586da22cd17a1ee47371cd81d307493b91cacbb6325a089177cdf23c141d309581561b681d21ee875a4e341d309581561b681d290d938d074c5de45982564e393be074939e82f93a22b79ef6489922e45c919285d93ae1ca8a8e22c9382516a07a37c96b24ea48b380893991cac1562b793a27bd922e464a1764eb8d423bb92321b68b6a5f8a1f64e6849a4ea841a5a991fa27b84fa0689ec667f45df45993c50f3c35a8064257055914251983ce09581561b6872a59191a90f3d3ba095c3de1ca815645986da59185de39a83a60f38256520a04a48b919281693aa27797e22a39c8a904472b2cc91660e9872a0f78fa258588b277f4b3345981561b68b321ee83a605594661ca93fa0f393c64e893ba77f8eee2b7922e90491927228a8e2da946e5f84b3305591660e986da2cc516705591033f098310d6c35a48b4a732b48a7255542df0b782da007508f332a546665812e7dea101394e012603473f459872d1cecd22423a175055c73a05593c2584873e4fd9102584473f05596121ce93c2394956e4fd841a66592065738a8e2da98825648fc65888ee24c6473b055873e394988205593c25848fce0f7873a52d510376e9359394c1565514d9f77a84c92c5c41a18487c687097068dc8b1673396a5349c41a5c18b1601d9ee11cbd746333a2ce45f44a7040a3e9074c72e4e8415705581d21d689761298156074875a76d92a24c844a70748156394815651d84a51f1c6120b18601129c156074868a4c8875a82b833a4b0a0ee08981b693e86d2046841e2a584820888fb9074c15612981d2114874e3a1866a0d083cd074c4a60748156904841a0f3a41266592062a387c655994ae4ee961656293ce22cd22e3ff82628ff47c71f183de25d947252447c74e7947225d44a70748fce620a411074c1561d7897690441571f191aa1f1815607484a61b29dba16492fd1f1c15607484a62479399129c7c646a83ce12983de52244a72dca05a0f794ba52584a652747c74e393ba4f1947e4e58b7247f938248ba05a4649a0e4ea41d307491aa05587561f188b2349930616481d1349c7560d491027d08e967598d9e24787ba83ba05a1d08b5e4ce85ce2f785c2333811a4d348b307488b246a4d17106a0b522cc1d21cdc59209541d305587561f180de4e641571cd91aa1cd8156074859251a92fd074c73607481563f3917a1f2473707481564ee93c64e793962dc8ee639c921e1cda1f648b93aa4648d16332a54a4e0939a2b8841a0c7a176121828626a849a4eb88b27ab4d173f39561074c1d246a81d2055873a16493051cec7620ce89765a883c5074c1561d889764e641573498d164f2873a54381560f795665449f86074922e3ffa3fe))) (q (q (ReplayFast.packedGroup 6 0x5fcea20c3800a1b6817e90f8edd05fcea20c3831605595262a39522552942a3bb817e2da85ba7c482dd0c5c00a8dd93d90c3c00a1b6815660c83221ee8fc25498a8e552952e1bd8eee2da83cd0b7cade39a94f254b8d66277a041092c9de84241f305598323f086da1ee8afa2e181ae350880a8f79f9a04899320bc89661e241d72b78e6a3dc943e25b9f7e2dba041054dcf290d9ab1033e1f62da8a8d008d3e6178400b054800a1b59546002802207580ce1b586be0558b7283e9526552948e50a8eea0e487328db952e683a1f64608e6a43893d655086b2095859e4be41d7033802200286d60558bae1d48b1a0d4966e91ca0ee1d0865a1f2802e1b2a4522d4933a8478e86420841e43140cf054800a1b59546002802205580ce1b586be2dc954a54995223b9872677f83ce488922e54b91a24649e3a3c9942a37080ad033c15200286d6551800a00886d61af81562dc93da5499522552948e58e8eea4f383ce488952e4689cd263c9531008c00a1b5815603387560089f4283ba4e691ca4ed008c022054c00a1b5953d008c00a1b580224f640cf008800a1b5868a0338fc639fa0b23b740cf05581d60339e5a054830d075c00a1b58156033972a055928285e40cf00286d627b402300286d61a281560088fc64bd9f922c1986261d973a04883760e183361278b060e183360dd9ede1b58cca4dd84ea139841e8aa82ae0a6831a27f8f86092402300286d61a28baa05580221d5972660496ee8f98316321993207c8afa03381a606b819a2e39cea3c481d61199d860b38049075cc860558d927e682c68ac40cf00286d6055802260499322be868a1d5a3e65bb8c8607c8e9664b81561b59f9a0489d66936993a49c4023055832200286d61a281d6008875e0489f763ee8d8635f89fe73682220aa4023055800a1b59f9a04880ce139819a34d803a00841d7055832200286d61a281ae075875e048a4da7dd8fba35f857673641d705581ae00280cf05583221b5868a048a4da7dd80ce1ed8faa0889cda43c848d033cfba5b598a673640af2b8a159002c00a1f387ba1bd87521d88fce02b849612d800a1ee86f61d4875a075876202b80ce585873e48891a23b9953e5779aee10696a62df8f1a84e85dd075c0ce00281561f387ba1d88fce02b875a12586f607187522dc87fa3b983b60758ae20d68ae23b98b7239c831e26a8d160a941d707582de63543b71fe8ee62dc815600287ba1d880ce1f38fce02b84961bd875219283b60a9863a0b7c2de27d81d51fecb7200287ba1d880ce1f38fce02b84961d494564c995ea565954a2b8a1763ba91864688f1a37c841a4c096a5033c00a1f387ba1d88fce02b84961bd875203384b7584956e514959258895e639ca58d033c15600287ce1ee86f61d4875a03384b61cf922a47092224688ee61d88fce02b84964b881a60669ec6192818255995de6bb93d21068e722df8ad244d8f1a57c8df24668b163c195c62bd8e7a27492ed12dc0ce00287ba1d89615033c15600287ba1d887521bd87ce3f380ae1d684964b881a60669ec619281c62dc87fa3b980ce2b884b60d6d55a0d689e112dcae23b98b7205587ba1d884961d692e21bd9f8639c92220c79ca626a84b610688b238e86121f19d6e84791dd22cc41a05587ce1ee875a1d892e21d48a8e2838cd62088b163048eb63b0a3aa10047fb2dc815600287ba1d887521bd87ce3f380ae1d684964b881a60669ec61928182515932657a95962b889d685d8eea461912e46889022418f1a1f888ba37c95fa08483ba2c58b425a5464b54f95462dc954a3b980ce18ed52216ecae239c831e275953112dc9d655f40cf0b7919a07540af055800a1f387ba1d88fce1d4875a12580ce551841a06b8a1a93280ad033c00a05587ce1ee87623f384961d680ce54f863a055800a1ee87621d487ce3f381ae12580ce54f875a12d449795b8155033c15600287ce1ee87623f3875a4b880ce12585ba18ee4ca1068a1916ec15600287ba1d88b721bd81c61d49f12552952e6dc89e1125d0fa0bca4b5033c15600287ba1d881ae1f38fce1d686f61d48a8e033849612dc41a02b44972dc954a3b99f1212543cf4c59521033c15600287ba1d8875a4b886f61f3875292f9e3a18e40af22f803e8708ecd002c0ce05587ce1ee80ae1fe896a0f39646106a27212d81ae0668cc600282f638e8f062fe999d002c41a0028b8e349a3723af8e36288848675e88b112dc41a39284ae155856215984867e38ebe75b8d250f3c96a00287fa02b80ce05587ce3f187ba1e28e86106890a28683ce2858af60bd8e3a1aaa0661808cb616e864619284821f6933675b8bfe12d84f5286c1ae82d88be0a9a1c24df8e3a639496b1fe8edd258c02a01182c606348bf61485091fec0ae03387fa0c082f20bf89620558b067b788d222f928266749630338b0605587ce3f187ba64c87891fec7fa0338b060559bc205587fa72880ce924800a2c19ede02b87ce3f1815623488be06b819a) (ReplayFast.packedGroup 6 0xc3424b2ea8a163bd8b862d88fbe72282f233199ae743a2769428bde67a9c8a2e1894e2018f4e09294ce0c8832653889de53443276fc94d232a94e50c8d542538952e2778caa1e59c2108dc2460b483423528a162be93520349cf20758fbe210831608d8ef62e18baa75482f2012899666b88d62d881760c7a50a7fc8b8635281d609182d20d08a162be93520349cf23ef88420c5823675482f201299ae2ea8ef62358b6205d831e94289960c88bde67a89f25b9432373c80d22858afa4d482d22108d4a07582460d08fbe0c5823675482f201299ae2ea8ef62e188d62d881760c78f6a1b88d2a9428bfe31384fd0c7ce3e3868f3e2368bfd08dc0d22858afa4d488423bd81d62e18d4a264897e262970e885816a8b6823629798728c88e1a3cf9fd22ff84ba3434317447876e03291750c3dd0e29743070a796e50b4ca162be935207588462ea8e964719fc5091cd4a0758ef673c8b862858afa4d48e962ea824614f9df218282d233e8d728168bba0e842df62c83750b4cd9220c8afa0918bfe6bc8e1a1b89ba24d842572e1a2b5092cb863cf8d42205a50908fc19e233983d07cd6aa71b8dc671841d711883423a68bea722866689d9d51074d84a36d8dc2719415336c8dc671640d32e1834259540cf034815273c800a07494be36394ee53294863bba2520f7823e816939253994d28c28e6a03341d3034800a1d3845225581d264ca251074c00a41180d305480d200281d217d9cf2002a201074e05a0549cf20d381d227a89de4ea41d305481d22a397e246093d607c81d6247825507cc15273c800a53b41d7002a0ae07481ce08c879e2a341d30d493123d14153034800a53a40d300294c2034875625d40d300280d20748a8e53b815291ca20e49994d9074cf0e00290be0029045034c0d23c3800a1bca25d05fcc3673941572b88ada50e40d305587520d4a4520349ebe1d49dba59a8349055c0d243f8153002948605581522dc800a52f94ee47f83de48b9392464a36e95f4157002948600297c9054cf0e00286f259140d32bd8e862858e3a1aa81522eb87520d49672914866a2b085b603484763db86120c1a029054e1ee002a251037c72a284402351193f2553400b0028152922800a008960e56292b205486da05581d25599cf290d9f0e58594ae3bb83921cc9f4e488922e4398ffe05f944a2bb83260eb9646073a39254495de41595f203795c632aa35e1468df27fd86b9074c00a008960e562815205f944a2bb86760c581d2585417f0028022583958a05486da055983272283221ee8fc22a395c61bd96167bd92224899ca644893728e495dd054d53e008c00a1b681f290d815205f802252c417f075a48a00240230088152866402305f81d607c815200286da055a36e72296465728a8e54589de00897e107cc1d6002a48a05f81d607c81520028156563944e55a8ae277f922e464a1768e495e107cc15200286da0559c8a1eea48a2a386f6563832255a8b6a3bb931657241d7054800a60c8fca550417f05f815200298329228fc2587417f00298323f09549054c1d6054824a055800a1b6817e90d8ade07c94967bd922e464a1768e494a107cc15209281f2055800a1b6817e90d8ade3a883d650c84a2460a1760c7415307c817e00286da05441d70758009092c1f200286da05fa4364f641f3055800a1b6817e90d9cf23a883221ee96461bd81f27228a8e0b48e6a2da8ade0b79496092949d0b7e3920d642d32da94ba574951e6839182461918a44e9ca64489d2a4dc95fa7f495e907cc00a1b681561ee86f605f96463a8832290d9cf255282de2db8b6a54c81f22a341d71b68ff905fc496055800a1b6817e0b483160c387ba1bd81c690fa0be2b78ea2812922e464a17612d89c25f88a8e075a3920ed85d5075e39207544b72b784b68e4957e0edc3b655644b70759fd25104497055800a1b6817e0b483161ee86f62b7945655c867612595ea85d89d6460918a43091722ed8b6e6d5a07a10e8c968a295d1125c1568e480090c3e0be2b79ab21258c660f5830e50c850e8e48b79125dab22b79492525941e0edc676074430f2b783d60c38b6e0c7e39250f430f50c8eee842a1f613142d305f8ade3a8800a1b6815660c832272287ba3f08a8e1bda0be2da82d2071830e8e4a29a0c7430f2da95d268391864629ca644893728e495e90b4c00a05f9c8a2a38b6a05598323f0a0be1b687ba1bd9ca23a883222b7878a0c382d20d6949648e94a10b4c1ae2e28d428f782d10d6cb6a2b7831e460918646293d672991227d3957a4dc957d0c7da0e85d95b90b4dc8a06b8b8a350850a1409d3612b9efa2549fde17985fa2d682d10c3c00a05f9c8a2a38b6a05598323f0a0be3a883224af95d23238df25ff417f0c5830e05f800a0558ade5529526548928250a8eee77f872619da55e48b952e646919285d95310c5d102002430f002817e3a886da05598320c88afa1ee8fc21bd9526552952e3bb89de0f38b1e2db95367f49531)) (q (ReplayFast.packedGroup 6 0x1d0c02e767473f00b9c4d1cec02e81f473300ba0091cbc02e8e0472b00b9ee51c9c02e7f0471f00ba4f91bcc02e7a046e300b8c751b6c02e38546d300b9b5d1b2c02e67446bf00b98251aec02e33f46b700ba11d1acc02e8c6469b00b8e4119ac02e7ec466700b9ec5196c02e923464b00b8ab118ec02e90a460b00ba3c917dc02e8b045e700b8c9d178c02e64645d700b999d170c02e3ca45bb00b98ad16dc02e7ca45ab00b9e2915dc02e84a450b00b9f61141c02e785450300b968113ec02e74844eb00b9059139c02e75b44c700b8d5112ec02e73e44b700b99c9128c02e45d449700b9c8d118c02e2ff404b00b8049117c36e6ec443730c8321105c02e32b43db3e697810c2c30a0c480924e243cf1428021094d47a094400b00286e90edd3fe75f94010e8cb063b54383505838227089ca5044383505940e27a978d0d6d8fa008434f13e8021002c00a1bc434b6cd9b3e3cf9b410c9cbd685743232cfa1050c3c02e81141b72a49b85011d522549952e3bb87260f3404300b86d100ed56a5639dfe587402f0b7804200e81b61f6929649d928a1a6966200b929e4ac929a66c91824f598c20c992bd010c03a05992320f6929500bc02e1cb81b500bc2de4a5830e0b7834a3f78be20108bf6351834e163927e2fe8e4e06d87de00b9c7a1658dbe3489c7249299268a840430b792960b781b61f683221a6403b0c392b500bc34a0c3802e011804200e92ba49692b50d3d2ba0d2c34a49d92b210d83de48c830e05992b50d2c2de4ac834a0c381b600b8046010803a4af92b6651929639a8ade2da83f248c82124b8a4e61fc991610592890d2d26a4a5834a0c9c1b679483250d2d26a49843171eb87b26ec430f0b792960c381b60c587da0c8d662668431706d92b20c892964a783169568327163927d0c5c9d63c396ce5f891824f5830e4af831606d802e1f780461f688d22698d5a81c92890c8d2960c88fd62f88bf635192b23cb830e06d87d600b8046010803a4a792be4ae89d63489c5e3b99c4a27d929a2b69a0e1f998c646199464a191a247a90b50c8cbee5b892610c7cf9a26943174b899a10c3c69a0b7c00a00842d314080210a7c3aa14e42471418021071cef63efa4a103ccade61040cf2b28b6a1ce4023008942203394ce5d680ce53380f207194c61be94c9071c0ce53380f2071a4e658a40cf03c86f6091402303c81c60a782d253380220338c21008c6f68d6834e00842d30a794ee03c8706532429f0b494860a797a253340cf03394e10a7c29e03c86f642b42d30a780f2071a55253286f252f871e1bf94c690d94cd0a7c0f21bd81c686494ce0a7948695496290a7d4e203c86f6864990503cd27a0a780f253880ce53182d23f194ca0b79dd25ce98625ba830e52f9486534833229a94da7fe8fc645b42df03c829e0b494e250882de1bc83d61f094850b7c29e6d482d30a794e203394c653b8e720b794222b883d60b494850b7c2de53780f266294c10b7c0f20b794d22bf829e53880ce53194ee39c81c62da8aca0b494860f594220499d3a0dd8aba0b5830e3f294ea4f3824a48889aa7d9430f03c81c60499f767ff42df0a794e203394c653b8e7203c81c62b689de0b4824a52194ea0f5942278094c103cd4e2539830e0c5829e03394c60b7942239b8ade53081c6048829e7e694ee52180ce49e897672880f20bb94de2da94ca5d8845e1e243170b794220a781c65329f9a0b5831e53a8eea0c594c203c8a665378dba5f7431f0a78fc272494c10c5c2de508829e07180ce5319f9a0b594ca39b8b723ba94c203c8b2a29994de3c593690c3d4e60b794220a780ce5318e6e2b781c649382d21d88ded0b7c29e03394c639b8ade0f594860b4876209142d30b481c653b824a880429f538829e53386b60b4c1c627089d627794da5359a0a534429f53383ee533829e53b942207183e2521a552961429f53381c649e8f72530990652183ee508a20292f985e539424b2dc9ea5071d4e262194e253393920f7948616481c6091c976530423739b98e9054c15207441730758b862858afa4d48e960d08236818824a1db81720918cc60b78a59091c24a1db9cf25b98a162be935208d8b8635281d6091817205d824a3e6816a66b831e94288763a5834281898b20a74173091824a3e6876a3a5834208da0622be8d4a0758ef60348b8628593522ea8e8e05e82d231699ae05c831e94298b27f143070c195de26d95f10c1c9c227595d50b4c1d62e183422be82f229698b20e0424b3bda3e63a58baa08d85aa0d0a0622958afa35281d673c80d22e18a164d4824a742921a5a19f8294296b217098b221d99ae0b4898e0c142d30348e962ea823616a8ef635281d60d0a062092921a295a3e65a185c266b8a162be93522e1a50a21d98b27429f8273ca2160c1424b3bda3e60759c8a2e18baa3648b2232242370918fbe2be8d4a0758ef673c80d27228b8628593522ea834245282d2210831608d8f9a25e89862d88c8a09282ce) (ReplayFast.packedGroup 6 0x566943602695a5067c2de00b815656a95b605f924294f95ad055c02e083850e05f83a60178ee606b815606781ba0a989f227e95f2571823e5128aea741991108fc66a28d41bb08381ae410419f1c19589055c02e06b820e41082de05f802e017819e2dc8ee608381ae0a98a3619a81569398bb264597d1067c20e27e81ae04a82a1017c41a552403708382a500bc2de00b951e16395b500bc17e00d82de090802e56a805e36595a2270819e7188ada27e9599017c9f2084a3ae06b805d067cb723b989c20ad8bb100bc17e3b980360b7802e06e819e2ae833a0d496628e18b72163942654294f62b889c263141bb09086ea06e958a1b081ae0179c1906ecee68438f7e48b91921ba8b5a2dc9a0e0fb81ba11b86b250e41bb05186c278e9579067c4ce2dc83ca4609a0e06e9eea0ee96260738212365819e08f83225709c620a4873908fc9fa026823e71841bb0f291820fb8b72683943a27e919a36581ba51043cb3b993d63df92ca1bd83ca07382127329509090c242133e38656a42432e08b662ce8ee6090846e50d82b62d98b3a68380ae56689c25f095a111bc74a11b83ee683a15a50e89c25f0944111bcee60add1824f5a10e3df42432e08b662d08ee60ce9e760ee86f607382123df8d9648b9192683819e57095ee27e81bb2709c61067e57278e95bd05fc02e0b786ea00d802e0b7841a56c908605140970b795b21639519017cd9663d96628cb883e1bc402f00d802e01788da06b87de0258b8a3c388e2107819e05f824e16382426a1800604f901674b84aa11b8cd271d8d8a06e8d95090c24e36a8cda36f82426a2800604fa481090c24e365820e0909a826b780067529341090cd9611f8a3505fdb923708dbe36a9b8a6e39b9627ea41605fa56e2ab419f06b8bae23889522d28b5a090819e6e48dbe36a9b8e7699b95067c24e001901674b813e067867e71242432d68b4a6a18dbe36a9a827699a89067cb5a2d2824e2eb8006019901640a91b2067824271d8d9672e81bb321820e6db8e5a6b9419f3058e09025c2de56a82de56d81ba00d82de00b82b624288da06b87de2e2841e02595ae38a819e1919d365a642b723681ae1f78efa3bf862a31380960b495ae3ce85c218c86ca3b2405f1b587de06b89020178f5d06eceee55d40972b795b665a95a27c089c248a922e45191925f88bb25698b0e17898b6566405f2d58b8a3cd8e46254a51a74d402f017820e2e282de00d87de06b84ce12b8f5e2408f563128b5618a90a2426a51a02586ae74d86660b999e63918a3a00b856631f9bc5017cb8a00d824e23887de06b88da1338f5e365890205e8efa18a8efe94686ae1329d3600f8a2639185ce58c9a8a6e99af600182b601781b900dc2de00d47b75748d6256f403710780351d4c32257c89be571432327789c256f423f27095ed074d61635895f100dcfd600d8fda067c9fa2e28bae1f788d6236898a08f8c4e2d288ca19986ca271887a362815100dc0362e281d23f687de06b88da06789522528b4a2d688ce1998fda2eb83223b18eba31c8ac27318845191d5a655d95aa56d95a22da989d0c8c66695b83120ee8202083829201285aa7a8877a191848d067cb8a1b58e2e3da9e120c8862a0a3819e19bc6660ee430b559866e51242572a28a1e1f041d38898fd900dcbae74d8fd63f68e2a18c971a00d803e06781f60e7a3c21ed84ae0c282561d4403774d8fda3f581d238a86322e08036106a56e85141d374d8fd63f68e2a5c686322858c4e2eb804a0e682c637e85b61f041530548dbe07445b72f988ca16d49933248461263d4260fb95111aad4a257783e256745e739e8e8214184963da425738c8e3a2bd8a160d486aa00b8c7217940230958021262d7c600849875ca80211cdc73600848bf22f802113bc4ee008497f82d80211e7c79e008497746b802125ad37e008496742580211d5c75600847471d18021255e06a008494f39580211cbc72e008491f39280211bcc6f200846e31b88021242dba20084903838802123ddc5600848db7f48021235d8de00848b3779802121ddfa2008463b18e8021216e392008484f6ea8021175c5d600844971258021202cd32008480734b8021107c41e008442f10b8021134c4d200841b306c8021135c4d600844cf133802112cc4b200844af12b8021068c1a2008441b106802113fc4fe00847fb34f80211fccd3a0084423108802110cc43200844f713d8021066c19a00841a706980211f7cd4200843eb0fa802106bc1ae008436b01c80820da99ed1f6c71283a47d77cd876e0cea4e683b83c60849bba1738c891f3c33a79f837e12982ee08687cb91a80491f0c5c21b28ed518dcd02118402f00b86351cdc02e1cd43eb00b83e91eec02e45447b700b90691e7c02e907479700b92d91e2c02e85c46df00b86dd1bbc02e1bb476300b88f51d7c02e3e0475b00b8c0908ac02e08a475700b884d070c02e070475300b88591d3c02e861418f00b818d100c02e10042e700b82e5)))) (q (q (q (ReplayFast.packedGroup 6 0x12a83d233480ee3628bd620540cb06e8165029c1ba70080a667b80ca0d8c296059cdc66fd40cb06e80526af83fe422903a14980aa0939a6604e887a077895a0ea9bde1598d963e69c15029c1ba03680526af83fe41f90660a680a61e89bde15983568159b19029c1ba0149abe0ff9d964298526623405306e824e03282920a399ee0b48aa20149fbe4cf89822238c566f79b5a1e880a61488449014c1ba032829267b828e69980520f3824e703873e11d9b5a11780a614a84f1032c1ba0329bf63719c02059875207f820a084846e7e683222fb416706e80ca6fd8dc670088960ab81ae06e80ca6fd8aa20b78dc670088960ab8db67038cca3f68f8a3f781ba3719c0230c808a8758f6a06e828a67b808a3d0843e7f99aea2bc83621ce846e192837d032c1ba0329bf63719c0236d9c0e2a882de6528cca3f68fde74f8f8a6f787a256b81660f286ea16a43cb0f28b16195a569032c1ba6fd8dc67008db67039bea2a882de652994e0328752082821211b84263b18eba2b083160cd85ce105976e5dd442710981ba215885267b9c020a2847e0f3473b08081f6199873a25b481706e884a21788166fa4bff06e83152fec34611b4aa306e9c151b5caa21b54bf706e997d2fbc0929054be306e83cd2efc1ba0b4464b2bea12e1924bbb773a051286c14a2864bb30b795ad276df7266c449b2ec958901cc0720568499264e0ee89b49874b983c615999fd258d75671b8daa71a495f14b83aa1e8963514cc06214c4957675826e68e41ef3308c5107ac1ea00381ed1eecd02783473f7008db270346e3031a27d00fc03e36f8daa70b403f00f9c291b5ca9e28789911adcf928bc466b0d49f3693999fd188c882562460b2769565173c9d619a442757281c7059949d00fcdb270c400b002842610686d695b8e7e257803e17381c638b96c62618955173c6d61e3a22e927a1c61ef83da1cf974500fc41a1b584261e3a56e06b84f622f8032009803e088981e121863a3b386223c0a1c21ee9661109c41a1dca0ee1b884ae15786b612042237a7876e0d484a1002c00a4b9822210686d6120828a13d400b5b1876e7d0a53e0d485aa002a0ee25883c608498ca17384261e386092ecc3f255d4a2f32a8ae628b4b7b16394f92d9c58e5454b4716394f52cfc3ee5624b2b38494990c8c2fe0c84b23048a0d12c7c20e0d14b1b12e8fb92c5d3de52b4553154960d2bac2de3f646270b786252b5c58e5224ad30b78fdd1bac1a61ba44ff05b815a13f4ab319683452abc9021f786292a3c4f647683cd2a2df0e1254a873af8799010c3f20104a6b17f8241299c4ba3ea40434f080424f14a571808241013dc020139be9257c4be1e3cd0233a834d1e2d3a21b087130b793a5126c0b601240430f8878e094938e2578046010a0224ed40434e798e248b91921c48b7201093be19c9e55010d7e226a833a1e38f722c1967a92480420be849a0ee86ee1de8b5a041822e4eaa21a4ec449b1e28499257cf0e1e38f724e886c21c1804678793b62b291124ef96660b5895e37c8fd66474a270b79575286c51a4d0825e0289e2e42749ff106824127bc2de094487321c95a9278c9d627a93ad272c7c6090460f1838241271c3025ab49b7184824126cc2c6012499783b878a15d449b265849a16bc9ca57c438326a838272785ad08bc84208b8999265c49a4ee498b41e9a8125cc04654a42430118241101c9b2797423f2f3913268441573ef8745011d53e5c592de011815506ad1ba472913a46492a62c39a0d026cfbe7e59dd61018d7213a4047262952254989c65529dfe48b9192011953626d833a466953e06a952d011c98a271954a265939a54f8d62549952277f922e4648eee27089725f8953254e809a011952e2c3823d271e55226d498b26289b74e689970fc953d262e4e605541ab7fb83f266c939a54c821227c88c60ee834683f81aa012496304485a916dcbda16d47d73bd87d5243c03e258490b0b7a54112fc4be0d348d732d9e85233c9be398487b1498f59211c2de059432f37a8f09071cb8607142bb0cb82b91f0cdde11846e31b586e11d5c7f21d547b70b78bbd1d2d9f26868f16685472f02d830d1bac41e0f34267642826600646cb05680c60124267642826518dcc6e18d46b312d8fb919fc2de5b9466b2749771191cba68c0463376b8599178c92a24344cf15e99b511bc2de44a43cb59789c259643230bc80490adc50a77541bb1b5953e06e86d6090c2de54a423f4ca8d6248a914662d41bb06e86d60fb83f250a939a0ce858e04894f208383460aa829a1cb81ae483845665d89fd06ec3e21b5948d067ca8677f417f3e3915d055c58e53c405f568858e5424037584a2fa56a402f05f82de00b8d5a633963265a81d22dc803627e87b668391824f58156358805d055c20e57e98e2643955d00dc02e35698ce58c81ae00d402f0b7802e05595aa06789de270959a67895a1067c17e0b7815656a8b7256d819e5548e727c8922e4649a0e02b97e2) (ReplayFast.packedGroup 6 0x24244430fb8795013c3e21e5402f57183f24ea82de57183e21108ea23dc949e0ce96263f6957a00b95ce1b0881500bcbae2b78f72630922e464a17656e8b8a00b804e181835a2d390a236748571068491214c3f257144431109439205c2de473480f0fc93a91adcb521ad47b358383ee0f8944e78e94b11a4ce7e3e68d7235e8691077c7b207747cf16493a51eec2de53f47b70b795b11e5c2de56644df13798e1140c5022f2478f0b787e91d2c2de6d9474712b80c51cfc55e052473b121855e03147370b7959d1bac3e258346e30b789720b786e256a877209487ce2fd8b063f646e30b784be56a46d30b792511abc5061114693140a3f91a1cbca3b68e8214041bb06e92e9195c1ba2a3465306e8aad192c1ba1e3415706e8155187c1ba1d2435b06e8359181c1ba24045eb06ea135179c1ba17945cf06e8875008c1ba008457306e87350fac1ba0fa454f06e88bd152c1ba25f454306e879514ec1ba25d453706e896914ac1ba424452706e9075051c1ba051451f06e851d064c1ba064452306e8745146c1ba784451706e87b513fc1ba23d44f706e86d113cc1ba5c144db06e88b1134c1ba20344bf06e997912ac1ba380447706e84bd11cc1ba43b445f06e9a3d113c1ba5fd444b06e9b15111c1ba3d8443f06e9bd9109c1ba696441706e9a5d0fdc1ba64d43cf06e8f690f2c1ba3d743b306e8f650eac1ba654436f06e9bf90dac1ba701436306e9a690d5c1ba706434f06e9ac10c5c1ba6f8430f06e987d0b8c1ba6c842d306e9b1d0acc1ba64f429f06e9bd50a0c1ba657426b06e9bf1091c1ba69841e706e9b11078c1ba6a741df06e9bad062c1ba687418706e9a6d05bc1ba6ff416706e9c0903bc1ba6b140a35a180a103ac1ba13d89320d340c706e84f5029c49a4e840a312e8fb5021d196569407306b867d013c7de05240130b781ba0c5804e00493a5015c13a02a852694583fd013c1ba02881ba0159c0e0298012260a0d628188e2212804e6c683ce2498085013c1ba0298056703804e19499ee13481e1013c1ba02980120159c0e705a0d60b489261a49b5a056933e6f79b7a145898223880c601399ee2648071031c1ba11f827e67b40a706e8189028c2626af40874d29be901ac84a281405701582de06e99ee09f80120c593a5015c1ba0158d5a11f873d015c1ba0f3834e01a8056004994a65380a60289b5a03186e202180721e786ca67b808a020836a09f9bea4e0833a0de93ae4c28afa86240871b8a0ee20780867a8892e71f40a306e80a60f3805603a99ee02896d903ac1ba0f3806a6c6826a3fb80e9028c1ba02980560f380a26f784fe0d3806a004994a653808624ba0d1028c1ba1bd87a202899ee01ca0ee5b640a706e83ce0d3806a0159b1a356855a1589b5a6f780a641f90660fe9bea681873d029c1ba31884da6ec40a309f844d021c16e0ec8d9d01ac1ba015808667b9bb202d9b1a00480a26ba806a05280a603ba40a7209c123099bea225a22201f9f3a28e830e0cd837d03bc1ba02199ee0159b1a6ba806a41b904a85f80ee01c83cd03bc1ba6ba82b20b840a706e8da5028c1ba6ec80ee70080a2418834e06e808667b807601580b611e830e6d682b20b19b9e187844641f80a67498541028c1ba03b9c0202199ee765847a6d6824206e80766ec805602885ea1a19b9d052c1ba0d340a306e80b61f180a103bc1ba36b9bf5029c1ba1049b19028c30e01c8245021c1ba0b79bf60a080122ff93a5015c1ba02181ba6af80a667b825e6c680560288be203b835e038900a41980e903bc1ba6af80a667b825e004845e4e040eb06ea0560fe9c026819be9029c1ba02181ba2f8834e0589abe6c680120299b5a02a818641f90660fe86066fa40a706e8d5a03a405321286ad004c0ee014848206e80a60049c0e0a5808736d9bf5014c1ba0149abe0049c0e03b9b5a153907e75680861529b79029c1ba03b80a66d640ef06e80526af80ee67b80a20049c0e0938db61cf9bf611d9b1a0f39bb20159a066fa836e309979903bc1ba00480eb11e873d029c3ce0b4808706e80526af801270385361539d9642984d2699831676c401306e80126d680a611d81ba70081ba02980126d680ee0b4836206e80a60049b5a03b80526af9b7a052851a09399ee028808615c9bde1e883aa07790364179bb20db83f5021c1ba02980126d680ee6de99ee01482aa03a82d20219abe3659c160b78f9a6f7857625740eb06e80526af80a2052851a093895a27d89f20799d4240c9bea403805a03a40ef157888e0d584728aa40a706e80126d6834e0f381621e3855e132401306e80526af80a603b9b1a0d383ce06b8166004805601b99ee87a9be9059c1ba1e89c166f785661ee40ef06e80526af852609380ee0a684d26de8e5a429831616640ef11f80a5032cc2e1f040a706e80526af852602a9c020ff908a40e824e0299b7a05281e62568c5e14e82d20d3808676590a6404907e756829e6f780ca0a599ee7058f9a06b859a)) (q (ReplayFast.packedGroup 6 0x1b0803606da43255b41b732a89de19c83f26d593c22da83ee58187265144193027800a0a78ea220540e32aa93e9002c2de029802e02787b600287ba794875206480e206d95aa0b79e521a788263ba8ada2dc95568568736461918a46891228ef8f223448df225c8dbe21b80da106a00e2f887c61e741b70b78e7e794869e1dc87b63ba80366d98ada2dca15a460918644e9ca646881b60c58c96106848612484560c7923e1f18ed62a6871d0c7cdf21b68f1a0738da27aa43172b6a15a4629122794869e209877221b80da10684923af88262b6a15a462912221987e246391c2460913a39f8f061848f020b58fba3568dca7ea8f161cd98e602141b723c8fae1af95a63c08e3610c851e30441930b780e2554800a1ee877202787b600b8fde56b8e6e20580366d98b7232386be37c8bde10a40e30d4800a8c787b9002c2de25c82de1f380e202787b6002831e004400b0b7850e06d809e03888160028a621c28baa0ef843e63387521a78d6a0c583aa0db8f8e24a91da064443f871a13a1068f063af97450efc00a39f865e0d597ea35a98ce1a743b7554867650d40e30b7850e02787b600b80366d98ada277a15a46391c2845831e03882de356800a2cc95ad038c2de00b80a6027803627787b62b6a15a46191a22dc8eea6d981b6143a1160c78f1a37c841a46391c22988f062fa8bf25d18476325a49e63380e10c7cd12348896606b873506dc2de06d82121f341cb0b795a906dc2de073809e1ed802e1d4869e233913a460a21256a409f00b81c610f87ba027911a44e81ca07381b623382121a741cb0b781c60ed8fbe56b802e32a83be554809e44991f2284943691f82de0ed8fbe07195ae0ef955239b802e2b98caa027912647c8eaa37c8a1250d89723fd833a44891be10f87ba2d6839a0e7851a0128d1204083c6518831e038c7521a78d6a372409f0b781c610f809e03841b70b780e31f387b9027c2de071843e1ee83b63ef95ae0ef802e2b98caa02981b61d4869e2099dde21980da01687d21f8809e072841a25c409f0b7802e56b955235a8ed250d882632aa47e2d0809e47891f244e91c27ea84421cd409f0b7802e56b955235a8ed250d834691f833a58988260938e6e2b98caa3aa8df27e689723fd851a0b5804a344809e8ee9eca03891be06a88c240182ba4cc8fe106dc2de0ed8fbe07195ae0ef955200b8caa084852228481b650d45230b781c6236873600b91f646499b256a41b70cea47e0f18b5a3e681b6269443f0b789720b781c600b9e521a783b63ef95ae0ef955210f8d5a3b494360ce8f921dc8ef617d8ff613485be1c7821a49b44d35a1842b10a8f0510fc2de07187720ed8fbe56b83be5548e6e00b8ae632a8ef63ee8e8a10f912647c8eaa37c89721068f0510fc2de794843e07193a600b869e20987520ed8fbe56b827e338443f0b7802e0719e521a788261d487720ed8fbe56b83be5548e6e3bda55250da0ee19da07a0ca8ed228b91f22e68d5a1f891265698fba4b48ce22e18a962af8e9211580da296914a1c7808e12443bf0d4a31e0b781c63bd87ba16493a61db866a16a81a610780c5071c2de00b829e10f84d257f853e55983be51281c621c43bf0b783b63ef84d200b829e10f95fe148853e559911e0d4835e2c28baa0f186b60ef453f39b867214f944a0f9832a4ee8b9a57c88da45395dd14fc58e544a5521b8452313487728e144d310f829e12f876e1dc802e148918a45c84d1148c9de5f89ed5134c02e32a8ae67ae8b45110c1ae467443f1e884421eb84d214883b63ef8ef610f85ee00884ba7a38ccd148c7720fb80461639c8a50944d30b7887216395121dc820e59d8729110c29e32a802d0edc2de3bd83b638889710edc2de3c3852211095ae1d783b605587350edc2de0ed802e23884d2282880e71045233bd853e00b860632a8ea21f5802e2b985221349c468d99eba47d919221495de5d39a0d214c7e666c95fd181cea21f58ef600b8caa181802e1348736711880f1f995a51f5cef611ca2e91d7c2de3bd8f0e11095ae7e4800a25c40a70b780a6289875e9548b791d7c622289469f0b795a116ec2de50d442f10b8be10a7c7d60a7869e08385ba94f877239f858a7939c521d7868a3c0842238d8f051f5c69e0a7a56e163898d1e5cbbe031878b3108d45126c2de3c389de00d429f1a7829e46d94790a7c2de110829e1e286c2126429f1e5939e4e882de1a793ba00b89de1be829e84547970b783f221c429f39f87724b18a060a7469f110869e0b78f0e473469f1b0958d110c44258396121a793ba0f9944a4db80451a7df9616ec00a01144430fb83f211085ba514a56e4f045bb0b783ee7b4a1167b4a56e1a7444351393be9548b65071d2561f5404f348801100bc02e4ea88521e5402f1e5802e57295c6013949e0fba56e50e404f680879500bc2de07195c600b844250e402f00b8796574a552163950100bd5c61e583ee013943a527879600b95ca3dc880e2c18bc216e839a) (ReplayFast.packedGroup 6 0xb0c23e19282be79381c22f98bf205280c606686f20b08b2211b42c307082aa0afcbe608f80c6052877e2fc849633b864a0af856e12042bf3ec9c522b4423f08f80821e08bf21748a690a3d99a11b423f05280c62f98bf212581c21e0864a0af893e2c7813e19785860a3821608f42bf28887820528cee33c82be04f8bae83642bf05280c62f98bf212581c21e0864a161828e085820e197874e08fc3720c19c25020c14a2fc8be61758a220b0808208f9d76125853e1de872508fcbf20528be603185d624f849602087262e382f61de408317580c60528cee0b08a220b581c233c864a2fc8be62f681823448baa2d88fe612587b202085867769c521df828e083851200e87a200b8846528823e52a40832f98bf205280c617582c22888cee2ea8fe61258cf22d88772020877e0af40831dc814a03185d60b08cee2888cf22ea8b620708be62fc8fe61258082192858214982960afc2be2e387a30bd877a20542bf0af9c9a11b45270b08cee2888cf22ea8b620af864a26787a214947b329297b51e8cbaa39f8b8e2bda1128fc45270b08cee2888cf22ea8b628cd8bf22f6803a0aa847a1e882f6293877a2b485251e8ce4e13c474f06b80c5175c0c602081c219288d2160845617541c3052880a07043831dc9c51070c14a0318bf22f981c233b864a0e083722b49c521dc867d0e0c14a0028cf2192874e37383821e1474f03187821e8814a1928bda1df856e1d3800a184827e67e47a3090814a031864a160877e21347870989ad91e0c14a8b5864a031877e11485811dfc80a85b477b2fc8be612587491ddc4b205247672fe85d51d8c51a19b846d1d7c666261475332a80391cac6d200e46ef1bb80111c9c372051471f22a802d1c5c5062e283cd1c4cf8a0dc470b3bd83cd1bbcdaa36f83691bacbe230e81091b9cbe28a180c51b7dc520dc429b0a686dd1b8d82e15686df31a80091b6cc5e83d46bf3708daa0db468f0ce854116cd51252283e21ee455319985430d187c911ac69e27081c90accc2614c400300099721a382b1087cb061548ac1042cbe287880c5041c10a00b404720c802d010dcae00b400b00287124ee80421c4804600287124f193a23bb87064ee86be4ed8b6a041821e00b846a23a803911ac21e00b800a1c493ba1af93b62b28b6a19f93c63bb870638b89de683a1f6631918229e939e44e93d662f83527c38f7e8069fce16c876679a846a2d78541087c67e91b89ed041c00a1c493ba4e886be4ed8b6a19f93c61c189ee1b6810600e89e203c410700293c64ee8e2e9248ff604186ee01281ce087a5724ec46db00287124eb93ba2b28b6a4f18eee1c1802e5019ece03c98c60b5803a599939d1afc7127229479002c67e1afa46e00246bf51e871115ac56a03142df0b787091adc2de66a40a30b780a11aac2de2ca46770b786a9017c2de01740370b7803519ac2de44146630b79969197c2de35b461f0b7a0a9184c2de645460b0b78781181c2de3ed45f70b7911d17bc2de74f45bf0b7984d16ac2de4d145730b7930d154c2de91d453f0b797a5148c2de1b9451f0b7979d137c2de5cb44770b79779111c2de55444430b7929110fc2de4a343b70b797310dcc2de3f542bb0b78779094c2de1e141d70b7877504fc2de1df40e76dfa23d016c2de46093d6016800a039405b0b791824f5805a039c3b60ef405b0b7943619d8e6e2b7918a45c8eb2325971e30191860948c9a04a805a1a7919a2a69e61016c2de0948ef637c912e50d86760ca8e6e1fa8ade2e589c210f95a62838df6458882e016952a28a80e6216984d039c9c223f840606081d5016c2de212904e729912e0ca928e4a4837228c937a01689fa0398736401900a55d88ba2f48d1a0ae8ef23578ce6241813e3fa443f2e18af25ac83ce4e28736344a38910cc2de52643bf0b795b50edddfe55d43ab049802d0e3de3a002431f229802d0c5c4ea11141d7344896503bc12e00b403b03b95f600e8bb2545960e0fc83e20fb93be52c944e084833a91f919a5638b422d48b5e00b800a1d8961e578a29666c41730b781720758fda15c40ef2ec86ea03b41c726ea23503bc03a03b94b225688ee58381c6002429f0b78d9648d40ef52c80ee58381c70a78bb103bd60e00e8bb2545802e00289ba2b6961e1c580ee62d8b262c397d503bd13a451918248aa21a2c4a23d00ec2de563960e071961a2dc831e2ec86c20ea94b20c5956a1be83b65878fd200e84de4b592223448df243983be428820e0e3839a0e780ee35384fa286861d0efc04258343b709083aa52c831e00287721b743172ec960e0ea831652c43ab1ba8bb10c7c2de15495ad0c5e4e619841c70b781c656b960e0a7c7b219841c70b7960e0718fda587829e2da8b6e58095e21f783ca39195410a7c2de563802e27795ae0f894b21c18eee2b698c6842956a3998e5d071c2de56b81c644541b723181937f2802d029c2de1829551027c2de8df83b5002c2de02780a600b800a0a78ea23f78192))) (q (q (ReplayFast.packedGroup 6 0x2086f6114845a184869712e86b1183cc3e30c8151013c6c201345d31ee8d6a1a7415f0229802057880114dccea5e544672918a4a26d414b05297b603140931b880c500ac02a1ec87a227f849100ac9fe00a80922138149024c02a27f808a031402b1bb89fe024802a11987e200a884e27f85362f888a21f382960a344671328bda14d814d024c09201f808a1bb89fe14d8be20a68696151821673340931bb809227f884e01285360588be20539e920a58bda2f78c4612284ca11985d218340330098032229878d1bbc0261bb48a71a3823d1bbc84e27f86ee0668be11bbc84e2284093024884e1bb88a327f853605846ef27f88a268186ed228c092213889f27f8be1213cc3e213489b18284310d6c35a3918241058cbe2052808a058450386e85021d446ef0a584910dacbe205286ee0a58b9109ac26a3718db60da436f2b08b623e7836d225c74a05148932f290f60dc40ff21b820e06683460aa80fe012437b00c837916bc9ea16b488b0dd878d221c06617c48831b484310dbcde23c2426b09a8db20db46df1b78ad121fc4222f843870708385164c59616487b921ec0ee1e345234b38ac109bc26e2ba83c912ac4aa1484877048846d21cc0ee21546bf1af801110bc1a610b486f08382a521ac4ae60047471e78745219c33e03d9c990bee49201282fa0438375217c1ae0a942bb2ce8b560f341fb66682ba0a681fa012485b12b891d214cc824b3484f248814d212c3aa79c48470b086e520ec14a24e80c5058c16260048371b0812d20cc8c6093481b397877e08c8ab680547d7083990d1edc41a02046a7083881a1dc915504bd58a04b83f22894623011871626845cb069829904bc12e53e858e289449f06b800904bc49e525820e289990e04b954d145c33a206449f56283e2289449b06b87d50dec1f6150435b31187d10aec2060a64157208886a011412f56283f22cf94320558096562812e56186220ae803a0f8867239b8dfe525a0a68c1833a0b5849a0bc42bb2cf943256288321a941575628882055812e561958a0f894960ce82ba55f82f208e8df225395250bcc1c20ea83790aed58a0f894960ce8156185883a0ce82ba0d6967a2ba4157562812e5618aca18582d60fb94320bc87de06b83e2525849e37c979272991e6461a2d25f8803a26a815617282b9127c7de09b851a0ae42f356286a604b958655f82d65629ece0a8c3aa0709f6d04bc622185958a20d8b860fb83e21ea94325258afa722833a595883200e8ade39b812e37ca2d247d91920df82f212782a255f945e82899b226a95820ea80461ed42a31f781ae7f589520128b5a080a47d04bcb860ce96567228afa2858a5e94296921458ef609b99c2008814e04b82a1145c5160ae483756286221d283ee0f894328089495188d70a188833a56283f220d81462ba883b2068b7920dc6225c2958a0fc88330ce88270489c990aec33a79d83ba08382b9206c77208383c5204c1220dd47cb01187c9203c1227f147ff14e82ea47b47f701189a11fac66601286065eb477f08c9e6904bc5d604b424f011899904cc24e04c4697093869501ac24e01a42af0938a01002c2ae00242a70a980090aac2aa002477b1df80091c5c77a002412b04a800903fc0fe00243ab0ea800906bc1ae00246b727c80090a4c29200242970a58009044c11200242170858009083c20e00240fb03e8009080c20200242070818009082c20a0024213084800907dc1f6002419b0668009069c1a600240f703d8009043c10e00241ff07f800907ec1fa002421f1ad821d05fc77205f425b1f78715015c25a01544072db84051f8c02a2ac47d71f7983d1f4c84a20647cf212881100bc8ae00b47cb227802d1edc8a200b47b3221802d1e8c88a00b47831fd802d1dfc9fa00b477b27d802d1d9c87e00b412b04a802d1d8ccba00b474f1ff802d1c2ccb200b46f332f802d19fc89600b465f226802d192c89200b40ff03f802d047c11e00b460720e802d175c83600b453b2bf802d05fcbaa05f452720f8d81144ca9e8a945072b4a43113ecd960dc83550baccca00b4123048800909bcb8a1f78709026cb06026425f0ba825e09b9a210bad9be09699c50a8c50612583cd0a2c2a2002412f2ea8e922b041270a2812604b9d41049c28a01f824272288120ba812614e428b13e807e1498512066828a1759eb203f8765175c07e1d8451314484fa2f8452713e851201f853913ec4fa941451375084fb04a89ed12ccaa67c243af1818ae90e3c3a611b42f741493d63df8f7a3568a8229d83ae7c99169025d6120bd951a02595e62758b6e1ed83f200283e252d83ee51495921bf838e0ce96220dc8d6649791a600e8bc20ae42f702595e62758b6e1ed83f200283e252d83ee514a4e69549622564861203ca56e00e40971ed83e252d83f200283ee514833a5898096083834613e81ae28d42c31068749020c4b202042bf0e9823f093867d070cb0200b4083031864a070808208f82be79382c20a58625) (ReplayFast.packedGroup 6 0x1d2863a1d4810502ec2c22f8408f02d800a238896224c9a8a1eb86320014073025800a1ad877a01c963213e805e01e87ae2dc83be1ee81c63b9852e039407300280b627f86b603a808e0da892224c849204481220a4892a2ea88e2733813602e91da03f80720618f8e06540ff11282e236c87120b440bb0c383f60ac844d023c09620d89fe002877a1ad809603a80b626a869e07287ba1748b7206a81c607381da10c874a06b8be20a6854e344892a20281120e7931e0dea3ba2a68aa600e817e1a1405339f8baa02d800a1de812272683a21028b0612983760cd805202385fa1e7831a012868a0a68f8605a85e102dc14e02d81ae13f800a1ad877a02580fe31b9da227f8be203a8c2a12b84c2157a1d23af848226d811202e414f06b815d03fc0b606b84fe002802a1ad80fe18a8be22ef8c3605384ba3ee856211f8299056c8660be414f3c383720b0814d03fcf0e325800a1ad877a26a8d1203f8372041814f0d581332fd8661041c12e3c380361b0a212198886103fcc2a02d81ae13f800a1de8baa03f81063af8cb617082561a584b667085e21dc876a0b399a621685c5041cc2a32d874103fcc2a3448f0e26a803a2b4a1d2299873209c8bea1a2841a19a812e3baa2122dc918646885de3c640b7325800a1ad877a26a810634487de025807a884918e4708dca17480b620d881502dc00a1ad81063448c9626a877a1f7809601ea21246391c237296322ea880a30a892a32d85c228784b647689fe03a407b8e181c9002c00a06b815a04c818e02d807a8eb81fe27f854d02dc00a06b813222789fe23990d2121407b58c80fe718400b06b814e01e82a6002807e02d89fe1b9407b06b807a04c854a0a9407b06b894a135807a21781ae057800a06d8f9a211847e09a407b06b84ee25284d6053849e01e80b68f082e502dc0b607da0ee012414f11b81ae05341b706b815e031841a225415f1f7889d056c1be27f883a06b81320568d06057415b06b889e1f787fa202815a06d8a662b489fe04a82ea12441b727f815a06d81ae04c88e258c818e6a280726d241bf05681b606b889e1fe880a1f7813278881be0ba8ad229996320a7805e11a89c28e141bf04a831d056c1ae04c815a20c89fe152415b06b8132056812a0c789fe2e48839065c57611b418f0dc8aea12682421f78e2e0ae416331b8365056c3266ee8c6e18d83662ef413304c81ae05689fe05841670598dc605b41630588269056c18e06581ae00c9e2204187de04c81f205686dd065c1ae04c873a063c1061f782c1058c56a0a9415b1b982a5053c122002413306b813205381220a38481053c86e11b414b2cd8b4a251413306b847e002410b13c89b5041c1ae22740ff26f89de11d858e5be40bb76884c23af80fa26c9fa5022c842082899901cc1be001403300a860e27f808200c807215f858a022848201fa1ea19fa2221cb82662728a16294835a02e8cb67f6853e0b285fd02ec4621e68a86103408b00c80b901cc07200c89fe120802a18389fe022810604980fe0424107285807e2eb802a18389fe020883a78f84ae19980ba0998c7262c84621008dd63798a5502ec9fe121408b01f8bae00a860e27f8082052a2221f49dbe12b81521b5864a1d9810624d89161f78666012839a0db407300c802a183808a01c807e1f4813101cc9fe12280ba01c864d02ec02a27f8be205380c5022c03200a89fe02e808a20e856201c825d022c9fe02e802a022856205381620aa408b0318582022815a600820611b999a012414f1a8856209740bb00a860e01f80ba053813303b846d02ec9fe04c80c612b8be200a860e02084861f789162e0807e28582660658cc602e813e1ae818e243832e0128b62040853e5fb40bb2858baa12e80ba77384e61a241970998b8201f8a165ee819604f8baa12e80ba0128a6a0b2c2ca31c87c1065c7de1da86ba063819666987c277388d614f9fd904cc02a18389fe02080fe20e893a2468562054899e04c826728e8a3e26d41331e081a201f8a1604c813e1ae818e66982661e7810212a80b9099c90e7ad824104cc1ae2ea84ba02e879e04c833631c852103fc07e00a860e053a16e04a886a160403300a860e27f8452099856e15580c620e814e03f812a00c980103fc9fe00a845209980fe15b802a27f8452155802a27f80c6115823e066445720e96ca0314453022807e0a3c0c6156825d099c0fe00a860e27f8082116845611886b211484660a384ae099807276f84e6090428f05285860a386c9119c02a11e815224e86a285b8585114c9fe020845a1188a1e1158be203184ae0998cc6300824214f84c62ee426726d87c229a425f0998289057c12a0a240ff114802a18389fe020845a118825e15580c620e80fe066815e37686e1057c56e15580c6022860e20e814e1fd814a11684622878bae119815d1b8c45a1188dea29540ff022814e00a980203f425f00a89fe1d6808a01f80c6156825e0a246b327f8dea3768a55114c02a18389fe)) (q (ReplayFast.packedGroup 6 0x1598f9a366989605e88e60dc81765f98f323d28b61018da4669c8f9a18640171e4852e166400f303941a0738c0e104906642a906e4378db2325829a04a87ae6948caa1b3859a1a08f0e14386160479745001c0be3038db21a88cf6001802a07c82920039ace68a834e1eb83fa14c906604d90aa166850e132400f07c800602f829230386a2003801668ba04e14c87ae419813642a80e1003c00607c829202f8c0e1a8818a018853204d800e366850e15786da0784017044812200540e35fc8599005c41241990aa33d87ae16686ce1438f0e03a83260f6899611b400707c80be1a884d633d8dc604980fa04a811200180e20919a7600583f9038c0be325a04e00592e609a401741990aa1eb8d56166400732a8c0e3449a266b69aca8138532076906e41c813600581426b591d6409804a30780066a488fa0b18e063749aad02fc1f204a8cf607c812636c86a21358dc632a80e26d09b3a68c9b2e02f9afa07981ee6a541e737184d60388db24b99b3902fccf604984d66cb86a268c806607980be186855e7a78f9a1859b266c187921a090d640685f21529a95038ccaa3298cf607c812636c86a2135829207d9b320b49b4a6a69a361eb81da2219b4640790224099d9243691d243a90b20ff9db26bf852e6ca9b0a20786026c086821b180e216987e638141f707d84d6325848507dc1f204480fa0488292186855e088846d07ccc9606f41ef0198bc617c41db3cf81a106fc4d612441b7093816d06cc9de274809102ac0aa1b641270498c3e03a408b06c808a1bc870a1ab41b306c871d064cc3e34280fe06441b35c485d63898e0e0fa4003000854506bc0020ab4127000812506ac00255641a300086e9065c002541418f000879505fc00219d416f000830505ac0021e2415f0008b21054c0025d3414f000986d052c00216f41470009ded04cc00257a411f000a1c5046c0027764107000a139040c00286b40ff000a22d03ac00235140e300084dd032c00250f40c300095d5028c0021cd409300095dd022c472383870a0fa40873bb812d00cc032111407f2d6808901cc3aa7db406b59982f27bc8039014cada0a9818266c918a448918644b918244e89ce2db88ba0069faa24181ce3568d120aa8a42054403377f812d006c9da26b400b2208039000c09200080a2002803227f856a01a883a09784ae01f875d002c0a2014807201a80020dc9e221dc86de35f9e522b48e7e0528bae002878e16a833a2b0801a4b38226030825d006c06a002878e00680ee0c7405327f801a01a81f2028800215a800201a800a0219ae1000c00202481b2002875a1644003000807201a800a00d805216b859215e8785014c00202481a206c806a00288c6164857a08b855100dcf9a0dc4003002859201a800a0009e3e08f4003006806a054807207c851e20286a21fe800a0dc85ae04b823e1e3833a1dc85aa2c684b615f800218b401b01a800a00d805207289ea028827e0064053165800900dc00a1e3847e00285920208072090803614785aa04681020148a220cd87c60bb8c7203285fd014c7460124037036812e325800a165859221e807201a800a279816e0258eea0248036014881a2dc9e5211186124c583bd021c06a09e800901cc7de090806a0288072054841a1cf848501cc0a2090807231b80861ed8699021c7de2e2806a0f38436096407301a82421f78b8a028803225088ca0ae869a1068df21af8f0e00287622799c3e16586ce6ce8daa0d2406b01c80e2025892e00a89aa002806a0b580ea1e38242271881604b86c200d861e02140eb01a807206c81a2002878e2c184a601282ee090406b002823e01c81b2068800a19980ea1e380ee040806a150823216440eb2228009038c0ea090841a01c8932002859201a8776038876203f40eb090841a01c8932244800a164877603a80e103fc8721e340eb03a8525038c242106807224c802a1a6826e07b825902dcbaa628407301c87fa21f407301c80a3164800901cc02a00280721f7824217386521769f1a14f8e2e38785b62ba80a21dc823d024c23e002407300a800a02480b60a680e2197807203f40b700280b603ac23208f40b703a809200a800a238823e04180fe01a80b6197934a25540eb13f800a08f878e041877279d856a2d78b19024c00a08f800a041809203a814601a811e796865a04c4147794823204cc372038411f047878d041c00a106841e79683721d2827606140ff0dc8aea0908e2e17340e7924891e12b8049038c2760989a2d02dc27669e408f08687e901cc06a794823d002c14e00240531a781ca038a211002c07206b8052023800a02d8d7e35d80fe0398ad20a684ce1fe80b902dc08e01c86a611b81ae048805201c80b60b08091014c08e01c80b606b81061a98146039846e2b48052024c092122410706b808e01c81462b480ff039829a083856a014846d039c1220449e5a11b408f1c98072025800a0dc81ae14386b61de89aa04c808e13f8d8a2fa845a02e8d12) (ReplayFast.packedGroup 6 0x389d6860918e47091864688b6e02598d255580160378c961d28df214040db00380ca00b80220ef9e5201181ca2758b6e5e589a6144817a22d8b562d6a01e0368e7e7e5821e02585ba34880ae461912e241818206340db003804603289a600b8b5a07289d62db844600e806e673809601680cf91f802d026c09a00e40cb00b80220ef80a379480a1011c02e00883be0339e5201180a31648211011c00e0728b6e00b80ce0119a0e46391c2462912245c91867298ada00883be2ea88422a78a922ae9e5285087ba20f89d611183c60ee85422d08b5e03685ba1e3a07a00e80ca25e8d723e6831602840db00380462ae965656981562f380da76a40cf003812e034882207289d61a780ce22e9e99034c00e07289d62db80220ef913e44e91a246097e2673a176569803a2b89f4616e8096662874a63c40cf003869e2088aba07289d600883be0f183ba1dc8b421749d82491913a181918215097e285d95a62b8965616e40a30038d5a2ae8a9202580a26348f9a32584a2044848d032c00e46191a204b9f960258d2200598f237c874a4bc841a0418f0500bc23e00b80c32ae843211b86d2034402f00b812d028c00e0539c5d021c1c203b808900bc4321ca8432072823e0f585ba00b812210c81ca0f585ba2c180220ef8e7e028936e3ef9f9676280865d281d60f28d7e1d540a300381ca2b6809655586261d282d66629ece569402f003843207284461c883d616e8b0608f86aa0cc8ba200883be0ea808a1bc802e1a788ba41587ba03080963ba862672680a20cf95a60c882fe06681f9030cb064db9f96142974a7e9402f08f871610c81ca0f585ba2c1823e0ea82ea00b40230038b9e3dc802204b8eee16e81ca2db89d6024869e0308046032843222686aa0f780f21c583aa00e9e72111813e39c9dfe0cc996e488a2e60e240cb003812e07280921a780c20118ba62758b6e032802216e8f720ce80ce111861239c80f2842803a2b295a62e18e2a88984e21d385e5033c02216e833a04b81ca024869e03080460708ba6032a2ee03387ba1df8b422d48b5e7fa8ac212585720ec40cf003812e07280921a780c20118ba62758b6e806925e48b803a4648e8613897e256940c3003812e07280921a78b6e68391824f5a01a77f87ba11180ce003812e0728b6e68391824f59dfe111918a44891867298ada024869e27580ca00885ba3bb8f722e7860a0e497620bd9f4e29e802a00ea2262c180c256940cf7d58431032cf720dc800e025806e0038096348802216e812e3dc81ca27580ca111861239c819e092874a2b2998a56940cb003809600885ba04b8eee599991e42e8df27c180ce1bd95a629c9e1e1d240c30038b762cb8acd028c00e27597e26559185024c00e2db88ba627408b00b802a1c740870038df238a823a5694023008835e11b402300381ca2758ae286091824f580321ee80860088f761a74033806812d008df5600c400f028800e05f811e032833a009808a08080222be83220df402305f808a083819608480c235a816e04780ca00881ce06a833a024811605497e2071918a0ea917204980d32098039022c17e00881aa04780ca0ce809203e809691f812e2d08b522d68b5e0348136460918a4f5917277f8132050868e04381a6049828a00e802a2c18e7e3ef9f9202d86462148089050c0f6049803a2c1936e4e1412719c82360e140d304780ca03e809601adc8a090402305f811e032833a02480fa02587d604b81961bf812604ca01a48b919201aa47e2d68b5e04d8022034817215080f679c4137024811605497e268389aa06d406b009833a073820208480c201aa5720c88115049c76e12f411f0fb809103ec0fa0d78149039c15a8cf819a03940fb02880fa16580ca090815a05f8027009833a0de40fb3c38ad22fd80a1037c5361ef80e902fc12a215406f01b80be07240ab6f287aa004406f00e86d204b80de2df89d600e99ce462917246191a246093d602a8f0e2b48d223ba989a3c68df21ee824218780fa16e878e1f584460279dfe2849bca0ef806e04184d103ec302038c9fe26d40df10c80bf3c38ad22fd40ab00e812e3c389d62df99ce462917246191a246090c21438016497989a37c861e0ef824210c841a26d830216e850611182de037406f3258b7e27599ce46191a23488eea3c68ea66f140631eb85e9005e11a3ba86c20288d224d5400f16580a1001c12e02f8c0e001941a36c86a237180160038362091818600a84160fe90624199d9640b90aa0ff845e038888e109895a14b81ea1c08599005c0be30380065068db21a884d637181a23cd8f520769a7e6a29816606802a1959a7a143855e01b80aa692400f02f8c0e001941a1a884d632580161e986ce104800e3c3906e2628bca04190de1a083b61858f05005c0be303800650686a2695800f13586a200180be3038dc6325941a104906241b906676590de42a83fe003801601880e2690888e321855e1c58caa06f974218587ae1a09a4d038c6a2))))) (q (q (ReplayFast.packedGroup 6 0x72294aa5f8918a45c808200b83aa0709fc6524800a0109b562ae8015018c02e0a8405752e809252940471c58035007c0120e98062016838e015951257c872a2c1807255982b658581d2011802e007812e0369cf693540731ca8b0657c802e01c809658580fe39c83aa03788220ba8089025c0124db8241018c38e018809614386d200e8b0600b83a6203825202e40971b4803a0e985b2004802e085803600aa226048920e20986260a680e678d406300486d2026400b0498009006c062002400f006800d004c01202541170c28009044c7da002410b66c800d041cc7a00341037ae800903fe1fe00340fb619800d03cce9e00340ef491800d03ac4da00340e33ab8009037d75200340db7ea800d034d36600340cf760800d032cd1a00340c72fd8009030dcde00240bb12f800902dd8c200240af482800d02ae0ca00340a37b3800d021c8ba00340832db800d01fc67a00240771be800901cc70e002406f0f98009019c3ee002405b1638009015c3e200240531c18009011c71a002404319c800900dc00a16580360aa887600d80420a9403700d82120858ad60024043069819a0d1804a01f866d00dc00a0af804206683a611b815e00d82a9010c00a0af82a600dc2160f88079008c3d2002401300280120108f0e008800a0038012010806e077800e27482e9008c26a059803612f40130028596004805601e4013003802234880420048f0e01180ea33d806e0208052040829a08580020ba40570038022010806e04b95562b682e9014c29611f80c5008c00e01b8022014853a11b83aa5188089014c00e3c38d22010801201180ea33c80fe01b8022000804e11b889237c8d1e485919245699b22dd95fe0488626518832207f9795013c20a82540470038d22010801201b80223c38c3a30a889211b404320d800900bc59600240230038f0e01b8042011837200d802200b4047003800a3488f0e02a87be03f40430028f0e011800a16580421a9a38500bc00e0028d222ff40230038f0e01b8e7e008814600b8c2a2248ed626d8af60c4810a01d8855010c00a3c38042011c3722fd4043002800e0108f0e04b86c2013989a555920248483ee2b18a6e2b6913a47080720119f6a6349442325871606487c9011cd5a1a998560848621010c3f2002402f3108119008ce7e7628119005cc96022400b0088016002802e0d0846d002c022002402f008802e164882611b402300381ca00580220ef812e1dba4ea0d483c60348d5a073a0ce028869d00bc00e072801600883be1da802e10c812e93a835279483c60348d5a8f1869d00bc01600883be1da802e0259d8a1ca402f003806e0e981ca005802e1a783de00883be005a2fe2d58d8608580c2269402f003895a08f801e00680020738051007c84a11b4017003802e00883be2ea81ca2758046032801e025806e39f804200597e202b95a616e833a1384043003801e00b8046032804204180220ef809601b8e7e1a781ca2b69246174812e1dc95561d2814610a8119010c00e00883be025806e348869e22e81ca2758b6e004804216e80ae461912e241818202e401700381ca461918e47091a200883be01b8e7e2db853a01580163b5405700380220ef8c961c286f263484b6356838217440430ce8b0602d998e00081ae01c401f003804607289d62db8446007805600e8ade39b99ce4629172016804237c8eaa3238c960214043003802e016833a072801e00883be3bd83ce2e195a6090894e0b59ece010405b0038446072802e007805600e89d62db805a673405700883be3ef81ba090401f00380ca1a781ca00b80220ef87f220184ba007803a7b49f963ef85d2058924614e8ed9007c00e34480ca1a788ba01181ca2758b6e00b83a611180220ef99ce460918646390c244e912e470890600786f61dc87ba1748f1e4a98dca0158c962ed808616e401f003844607289d62db99ce34480ca1a788ba461912e2418406019918e470918244e80220ef88061fc84ba3bd8046110843e3ee8d5a760a0ca4918dca29f882e221813a3258ca2407808604b910e00785ba1fb82da0e585a23fc40cb00381ca2758b6e00b80220ef9e5203280da35680de00e99ce46391c203380e23448b32164812a1c58e760698289038c00e00883be0368d7235e80de01b809603880ce032802e14683c1038c69a09040cf00381ca2758b6e037803a673918243080220ef806e025844639b80da35e8d7203286f63e98f9a090869a14a83ca033875616e809e73040df00883be0368d7a35c80ca011802e39f80de0ce8b064fb80b62cd84b23e686920a083161d240df00380220ef80da35c8d5a032802e794804607289d616e8ae2860918e47080de762809634898d2325828605a841a1d28011005cdf2005812d037c00e27585ba2b8a18246391c200883be39f8d7a35c8d5a04b8f9a037853a038809678c98d1038c4ea13d8eca344a395037c00e27585ba2b8a1824619ca600883be03784ea7d195a62f382d603840df) (ReplayFast.packedGroup 5 0x1800200380660458002001800a003812e00580a60ca9dfe09092264328112167801238b89fe180400b00180660029615005c00a2ba80c5003c006019812e090800600296163bb805200b800e2bb803a01f8c1a7818c9602f400f004841a00b800a58580160e986163a88e2e23599121ff87c62a28106146842e08a95f1002c00601b8002003800a01e877211b400f00180660048006031800e00683ae3a28e92399801e00e807e559807a125832a009803e32580c247890c2190843a162802208394ad006c05a007801a003803a356802a32a803601e8d8600c40370018caa356807e0209b5603b94f6361955d00ac006356801e006800e00e807e011802a00c80826d5963e03c955d00cc006016801e006800e00e807e2bb92aa4ab956657c832a39b802604091e247c90c244e91c218f86420338dca20a80b204b907e16980c900ac00604a801e003803a01f8c9600295660ca8e6e009802a03891e2430a03500ac006002801e559802601195f2003803a39b832a01e812a3258d5a01f8df200a90ce18f8642167843a7e98422122402b000801a40080aa11b81ce1728759009c07604b401f000846e00287d601e401b26a803605b4017000846d003c0123ef80c5002c066001c0020038012000802e00280465108086512808203e801e507812e08380925159ed21dc803a72599ce461912e005809e50b82426d588de03a812a12b800610b808d005c002007941e00b87d5002c002512801e507802e042918244e93d6002945602b94420848016509812e014a4d677f8d5a7a2942d005c002512810a460800a51593d600c400b004800a00e8002007941e7b4800f0169425002c002512810a46291722b6801e5078ea232a810250b800a51585f635680ee01694427949425002c002512810a46093d602d812d000c01e04b802e00280160ce800200695f2003803a034805a5858516544401b00b80260ce821291f83460f18b5a004803600a802e00381220a681a6012884201380d617b8c860068472874400f00b8825000c33a00b80020849fee91f83460f18b422d68b5e2098012042918e470918a45c8ada06c802e00e812232a81020a681a60038d5a17ba3ba34483b1003c02e01389a66508a927f1400300b800201081ce083800e017404300ba47e0d182aa0e780f60438049005c01200294ae005806a52a401702882d600b8811002c01200b804605b824201894ae015936e00e8012)) (ReplayFast.packedGroup 0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z174:=zu 3 1 [2,7,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z268:=zl 5 0 [4,7,1,13,21] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z276:=zu 5 1 [4,7,21] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z283:=zu 5 1 [4,21,37] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z292:=zu 5 1 [1,21,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z322:=zl 6 0 [7,4,2,14,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z326:=zl 6 0 [4,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z342:=zu 6 1 [4,22,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z345:=zu 6 1 [2,22,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z361:=zu 7 0 [6,15,23] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z367:=zu 7 0 [5,15,23] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z370:=zu 7 0 [3,15,23] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z373:=zu 7 0 [15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z784:=zu 15 0 [14,11,47] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z795:=zu 15 0 [11,7,47] (by decide)
  have Z796:=zu 15 0 [11,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z920:=zu 17 1 [19,21,25] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z926:=zu 17 1 [21,25,1] (by decide)
  have Z927:=zu 17 1 [21,25,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z979:=zu 18 1 [22,26,2] (by decide)
  have Z980:=zu 18 1 [22,26,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1036:=zl 19 1 [18,17,23,27,3] (by decide)
  have Z1037:=zl 19 1 [18,17,23,27,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1040:=zl 19 1 [18,23,27,3,51] (by decide)
  have Z1041:=zl 19 1 [17,23,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1057:=zu 20 0 [22,28,52] (by decide)
  have Z1062:=zu 20 0 [28,4,52] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1071:=zu 20 1 [21,22,4] (by decide)
  have Z1072:=zu 20 1 [21,22,52] (by decide)
  have Z1078:=zu 20 1 [21,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1144:=zl 21 1 [20,23,17,5,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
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
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1174:=zl 22 0 [20,18,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1192:=zu 22 1 [18,30,54] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1210:=zu 23 0 [22,31,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1221:=zu 23 0 [31,7,55] (by decide)
  have Z1222:=zl 23 0 [22,21,19,31,7] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1290:=zu 24 1 [25,8,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1338:=zu 25 1 [24,29,17] (by decide)
  have Z1339:=zu 25 1 [24,29,9] (by decide)
  have Z1340:=zu 25 1 [24,29,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1352:=zu 25 1 [29,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1357:=zl 25 1 [24,27,17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1377:=zu 26 0 [30,18,10] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1398:=zu 26 1 [24,30,10] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1400:=zu 26 1 [24,18,10] (by decide)
  have Z1401:=zu 26 1 [24,18,58] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1474:=zu 28 0 [29,20,12] (by decide)
  have Z1475:=zu 28 0 [29,20,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1480:=zu 28 0 [30,20,12] (by decide)
  have Z1481:=zu 28 0 [30,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1545:=zl 29 0 [31,25,21,13,61] (by decide)
  have Z1556:=zu 29 1 [31,25,21] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1560:=zu 29 1 [31,21,61] (by decide)
  have Z1563:=zu 29 1 [25,21,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1597:=zl 30 0 [31,26,22,14,62] (by decide)
  have Z1603:=zu 30 1 [31,26,22] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1627:=zu 31 0 [30,29,23] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1630:=zu 31 0 [30,27,23] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1633:=zu 31 0 [30,23,15] (by decide)
  have Z1636:=zu 31 0 [29,27,23] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1639:=zu 31 0 [29,23,15] (by decide)
  have Z1642:=zu 31 0 [27,23,15] (by decide)
  have Z1655:=zu 31 1 [30,29,63] (by decide)
  have Z1672:=zl 31 1 [30,29,27,23,15] (by decide)
  have Z1673:=zl 31 1 [30,29,27,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1676:=zl 31 1 [30,27,23,15,63] (by decide)
  have Z1677:=zl 31 1 [29,27,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1852:=zu 35 0 [33,43,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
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
  have Z1960:=zu 37 0 [33,45,53] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2015:=zu 38 0 [34,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2195:=zu 41 1 [43,33,57] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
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
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2382:=m.sepC 46 (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  intro h14 h16 h22 h24 h26 h56 h64 h78 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u120 := (R u56 (m.sepC 55 (by decide)) 56)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s33438 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 10 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1772,(zp false [5,33] [46] 0 1 (by decide)),Z1772,Z1772⟩,⟨Z2522,(zp false [29,51,53] [] 0 0 (by decide)),Z2522,Z2522⟩⟩,⟨⟨(R u84 Z175 84),(m.conC 5 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R Z1145 u88 88),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z1966,(zp false [20,54] [40] 1 0 (by decide)),Z1966,Z1966⟩,bk113.2.2.1.2.2.1⟩,⟨⟨Z331,(zb 61 0 (by decide)),Z331,Z331⟩,⟨(R Z1355 u92 92),(R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R (R Z2099 u112 112) u120 120),(zp false [3,39,51] [] 0 0 (by decide)),(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,(R (zl 57 0 [56,59,61,49,25] (by decide)) u26 26)⟩,⟨⟨Z501,(zp true [22,37] [32] 0 1 (by decide)),Z501,Z501⟩,⟨Z1575,(zp true [22,41,61] [] 0 0 (by decide)),Z1575,Z1575⟩,⟨bk107.2.1.1.2.2.1,(zp false [17,24,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,bk109.2.2.2.2.2.2⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 8 2 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z957 u20 20),(R (R (zp true [11,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨bk107.1.1.2.2.2.1,(zp false [6,51] [46] 0 1 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.2,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨bk1.2.2.1.2.1.1,(zb 38 2 (by decide)),bk1.2.2.1.2.1.1,bk1.2.2.1.2.1.1⟩,⟨Z1162,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u26 26) u78 78),Z1162,Z1162⟩,⟨Z1990,(zp false [29,39] [46] 0 1 (by decide)),Z1990,Z1990⟩,(zu 53 1 [61,37,21] (by decide))⟩,⟨⟨Z350,(zp true [7,31] [32] 0 1 (by decide)),Z350,Z350⟩,⟨Z1385,(R (zp true [14,25,38] [] 0 0 (by decide)) u26 26),Z1385,Z1385⟩,⟨Z2197,(zp false [5,18,30] [] 0 0 (by decide)),Z2197,Z2197⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.2,(zp true [35,41] [32] 0 1 (by decide)),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨Z1593,(R (zp true [25,35,62] [] 0 0 (by decide)) u26 26),Z1593,Z1593⟩,⟨bk109.1.2.2.1.2,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 61 1 [63,57,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 18 2 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R (R (R u84 Z1036 84) u88 88) u92 92),(R (zp true [11,47,59] [] 0 0 (by decide)) u112 112),(R (R (R u84 Z1036 84) u88 88) u92 92),(R (R (R u84 Z1036 84) u88 88) u92 92)⟩,⟨Z1873,(zp false [17,29] [46] 0 1 (by decide)),Z1873,Z1873⟩,bk113.2.1.1.2.1⟩,⟨⟨Z247,(zb 47 0 (by decide)),Z247,Z247⟩,⟨(R Z1197 u88 88),(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2032,(R (zp false [30,63] [46] 0 1 (by decide)) u64 64),Z2032,Z2032⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨(R u24 Z372 24),(R (R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u26 26) u78 78),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1435 u20 20) u26 26),(R (R (R (zp true [21,25,28] [] 0 0 (by decide)) u22 22) u26 26) u93 93),(R (R Z1435 u20 20) u26 26),(R (R Z1435 u20 20) u26 26)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk107.2.2.2.1.2.2⟩,⟨⟨(R Z615 u92 92),(R (R (zp true [7,11,13] [] 0 0 (by decide)) u14 14) u78 78),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1622 u93 93),(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨bk109.2.1.2.2.1,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 26 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨(R Z1091 u81 81),(R (R (R (R (zp true [13,21,25] [] 0 0 (by decide)) u14 14) u22 22) u26 26) u78 78),(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨bk45.1.2.1.1.1,(zp false [18,51] [46] 0 1 (by decide)),bk45.1.2.1.1.1,bk45.1.2.1.1.1⟩,(R u84 (zu 51 1 [49,59,19] (by decide)) 84)⟩,⟨⟨(R Z297 u78 78),(zb 55 3 (by decide)),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1296,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1296,Z1296⟩,⟨(R u56 Z2057 56),(zp false [3,5,39] [] 0 0 (by decide)),(R u56 Z2057 56),(R u56 Z2057 56)⟩,(R u56 (R u24 (zu 55 0 [53,39,23] (by decide)) 24) 56)⟩,⟨⟨bk65.2.2.2.2.2.2,(zp true [14,26] [32] 0 1 (by decide)),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1523,(zp true [22,26,59] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨(R u107 Z2241 107),(zp false [6,29,54] [] 0 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(zu 59 1 [57,63,43] (by decide))⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R (R Z1674 u80 80) u92 92),(zp false [3,39] [46] 0 0 (by decide)),(R (R Z1674 u80 80) u92 92),(R (R Z1674 u80 80) u92 92)⟩,⟨bk49.1.1.2.1.2.1,(R (R (zp false [27,30,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,(zu 63 1 [62,61,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 3 4 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R (R (R Z905 u20 20) u22 22) u26 26),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R (R (R Z905 u20 20) u22 22) u26 26),(R (R (R Z905 u20 20) u22 22) u26 26)⟩,⟨Z1779,(zp false [5,57] [46] 0 1 (by decide)),Z1779,Z1779⟩,⟨bk49.1.2.2.2.1,(zp false [29,53,57] [] 0 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 33 4 (by decide)),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u24 Z1149 24),(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u24 Z1149 24),(R u24 Z1149 24)⟩,⟨Z1973,(R (zp false [20,63] [40] 1 0 (by decide)) u64 64),Z1973,Z1973⟩,(m.sepC 53 (by decide))⟩,⟨⟨Z335,(zb 61 3 (by decide)),Z335,Z335⟩,⟨(R Z1359 u92 92),(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(R (zp false [3,39,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,(zu 57 1 [56,59,41] (by decide))⟩,⟨⟨(R Z508 u78 78),(zp true [22,62] [32] 0 1 (by decide)),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1579,(zp true [22,61,62] [] 0 0 (by decide)),Z1579,Z1579⟩,⟨bk45.2.1.1.1.1,(zp false [17,29,39] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 61 0 [60,57,53] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 14 0 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨(R u84 Z967 84),(R (R (zp true [11,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z967 84),(R u84 Z967 84)⟩,⟨Z1849,(zp false [9,17] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨Z2574,(zp false [39,51,54] [] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨bk1.2.1.2.2.2.2,(zb 41 2 (by decide)),bk1.2.1.2.2.2.2,bk1.2.1.2.2.2.2⟩,⟨Z1174,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),Z1174,Z1174⟩,⟨Z1994,(zp false [29,54] [40] 1 0 (by decide)),Z1994,Z1994⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u120 120)⟩,⟨⟨Z354,(zp true [11,14] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1400,(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),Z1400,Z1400⟩,⟨Z2201,(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),Z2201,Z2201⟩,(zl 57 1 [56,59,61,49,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [37,38] [32] 0 1 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1604,(R (zp true [25,38,41] [] 0 0 (by decide)) u26 26),Z1604,Z1604⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zu 61 1 [57,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 20 1 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),(R (R (R u84 Z1041 84) u88 88) u92 92),(R (R (R u84 Z1041 84) u88 88) u92 92)⟩,⟨Z1878,(zp false [17,51] [46] 0 1 (by decide)),Z1878,Z1878⟩,(zl 50 1 [51,54,58,34,18] (by decide))⟩,⟨⟨(R (R Z272 u14 14) u22 22),(zb 47 4 (by decide)),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u56 (R u24 Z1211 24) 56),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,⟨Z2041,(zp false [39,53] [46] 0 1 (by decide)),Z2041,Z2041⟩,(R (zl 54 1 [55,52,50,38,22] (by decide)) u120 120)⟩,⟨⟨Z386,(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),Z386,Z386⟩,⟨Z1471,(R (zp true [22,25,26] [] 0 0 (by decide)) u26 26),Z1471,Z1471⟩,⟨bk107.1.2.2.2.1.2,(zp false [6,9,39] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [7,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u24 Z1627 24),(R (zp true [41,47,59] [] 0 0 (by decide)) u112 112),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨Z2382,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),Z2382,Z2382⟩,(zu 62 1 [63,58,54] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 27 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1127,(R (R (R (zp true [13,21,35] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1127,Z1127⟩,⟨bk109.1.1.2.2.2.2,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,(m.sepC 52 (by decide))⟩,⟨⟨Z308,(zb 57 2 (by decide)),Z308,Z308⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨(R u56 Z2061 56),(zp false [3,17,39] [] 0 0 (by decide)),(R u56 Z2061 56),(R u56 Z2061 56)⟩,bk49.2.2.2.1.1⟩,⟨⟨Z455,(R (zp true [21,22] [32] 0 1 (by decide)) u22 22),Z455,Z455⟩,⟨Z1556,(R (zp true [22,28,37] [] 0 0 (by decide)) u93 93),Z1556,Z1556⟩,⟨bk43.2.1.2.2.1.1,(zp false [6,39,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,(R (zl 59 1 [58,57,63,43,27] (by decide)) u92 92)⟩,⟨⟨(R u16 Z783 16),(R (zp true [7,21,26] [] 0 0 (by decide)) u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [3,54] [46] 0 1 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u49 Z2505 49),(R (R (zp false [27,57,63] [] 0 0 (by decide)) u64 64) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 5 3 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨(R u84 Z922 84),(R (R (R (zp true [11,13,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1784,(zp false [6,18] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨bk49.1.2.2.2.2.1,(zp false [30,39,51] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨(R u84 Z184 84),(zb 35 2 (by decide)),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u24 Z1153 24),(R (R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u26 26) u78 78),(R u24 Z1153 24),(R u24 Z1153 24)⟩,⟨Z1981,(R (zp false [27,29] [46] 0 1 (by decide)) u92 92),Z1981,Z1981⟩,(R u56 (zu 53 0 [55,61,37] (by decide)) 56)⟩,⟨⟨Z342,(zb 62 1 (by decide)),Z342,Z342⟩,⟨Z1365,(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),Z1365,Z1365⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [5,6,30] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨Z512,(zp true [26,41] [32] 0 1 (by decide)),Z512,Z512⟩,⟨Z1584,(R (R (zp true [25,28,35] [] 0 0 (by decide)) u26 26) u93 93),Z1584,Z1584⟩,⟨bk45.1.2.1.2.2.2,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 17 0 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨(R u84 Z971 84),(R (zp true [11,21,59] [] 0 0 (by decide)) u22 22),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1856,(zp false [9,51] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk49.2.1.1.1.2.1,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 42 1 (by decide)),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1188,(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),Z1188,Z1188⟩,⟨Z2009,(R (zp false [29,63] [46] 0 0 (by decide)) u64 64),Z2009,Z2009⟩,(R u56 (zu 54 0 [55,62,38] (by decide)) 56)⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(zp true [11,35] [32] 0 1 (by decide)),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R Z1409 u92 92),(zp true [14,31,62] [] 0 0 (by decide)),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨Z2205,(zp false [5,29,39] [] 0 0 (by decide)),Z2205,Z2205⟩,(zl 57 1 [59,61,49,41,25] (by decide))⟩,⟨⟨(R u16 Z576 16),(zp true [37,62] [32] 0 1 (by decide)),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1608,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1608,Z1608⟩,⟨(R u109 Z2328 109),(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 22 3 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨(R Z1063 u22 22),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨Z1885,(R (zp false [17,63] [46] 0 1 (by decide)) u64 64),Z1885,Z1885⟩,(R u56 (zu 51 0 [49,55,59] (by decide)) 56)⟩,⟨⟨Z283,(zb 51 0 (by decide)),Z283,Z283⟩,⟨Z1266,(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),Z1266,Z1266⟩,⟨Z2047,(zp false [51,57] [46] 0 1 (by decide)),Z2047,Z2047⟩,(R u56 (zu 55 0 [54,53,51] (by decide)) 56)⟩,⟨⟨(R Z402 u88 88),(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1480,(R (zp true [22,25,37] [] 0 0 (by decide)) u26 26),Z1480,Z1480⟩,⟨bk107.1.2.2.1.2.2,(zp false [6,18,53] [] 0 0 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(m.sepC 59 (by decide))⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u24 (R u16 Z1633 16) 24),(zp false [3,17] [46] 0 1 (by decide)),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zu 62 1 [60,54,30] (by decide))⟩⟩,⟨⟨⟨(R Z162 u20 20),(zb 28 0 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1131,(R (R (R (R (zp true [13,21,47] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u112 112),Z1131,Z1131⟩,⟨Z1943,(zp false [20,30] [46] 0 1 (by decide)),Z1943,Z1943⟩,bk49.2.1.2.2.1⟩,⟨⟨Z322,(zb 59 0 (by decide)),Z322,Z322⟩,⟨Z1341,(R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78),Z1341,Z1341⟩,⟨Z2067,(zp false [3,24,39] [] 0 0 (by decide)),Z2067,Z2067⟩,bk113.2.2.2.2.2.1⟩,⟨⟨(R (R Z480 u14 14) u26 26),(R (R (zp true [21,47] [32] 0 1 (by decide)) u22 22) u112 112),(R (R Z480 u14 14) u26 26),(R (R Z480 u14 14) u26 26)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (zp true [22,28,61] [] 0 0 (by decide)) u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨bk43.2.1.2.2.1.2,(zp false [6,53,54] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,(m.sepC 60 (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [7,21,47] [] 0 0 (by decide)) u22 22) u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨Z1731,(zp false [5,17] [46] 0 1 (by decide)),Z1731,Z1731⟩,⟨bk113.1.1.1.1.2.2,(zp false [29,30,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(zb 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 6 2 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z927,(R (R (R (zp true [11,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z927,Z927⟩,⟨bk107.1.1.2.1.2.2,(zp false [6,29] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨bk113.1.2.1.2.2.2,(zp false [30,53,54] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z189,(zb 37 3 (by decide)),Z189,Z189⟩,⟨(R u24 Z1157 24),(R (R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u26 26) u78 78),(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨Z1985,(zp false [29,30] [46] 0 1 (by decide)),Z1985,Z1985⟩,(zu 53 1 [52,37,21] (by decide))⟩,⟨⟨Z346,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),Z346,Z346⟩,⟨Z1377,(R (zp true [14,22,25] [] 0 0 (by decide)) u26 26),Z1377,Z1377⟩,⟨Z2177,(zp false [5,17,39] [] 0 0 (by decide)),Z2177,Z2177⟩,(zu 57 1 [59,49,41] (by decide))⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [31,47] [16] 0 0 (by decide)) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1588,(R (zp true [25,31,59] [] 0 0 (by decide)) u26 26),Z1588,Z1588⟩,⟨bk109.1.2.2.2.2.2,(zp false [17,33,54] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zu 61 1 [60,63,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 17 4 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R u84 Z1018 84),(R (zp true [11,25,59] [] 0 0 (by decide)) u26 26),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1863,(zp false [17,20] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨bk113.2.1.2.2.1,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 44 0 (by decide)),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨Z1192,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1192,Z1192⟩,⟨Z2020,(zp false [30,39] [40] 1 0 (by decide)),Z2020,Z2020⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨Z366,(zp true [11,62] [32] 0 1 (by decide)),Z366,Z366⟩,⟨Z1420,(R (R (zp true [21,22,47] [] 0 0 (by decide)) u22 22) u112 112),Z1420,Z1420⟩,⟨bk43.2.1.1.1.1,(zp false [5,30,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,bk43.2.2.2.2.2.1⟩,⟨⟨Z589,(R (zp true [47,59] [32] 0 1 (by decide)) u112 112),Z589,Z589⟩,⟨Z1618,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1618,Z1618⟩,⟨bk45.2.2.1.1.2.2,(zp false [20,24,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(m.sepC 62 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 23 4 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1072,(R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78),Z1072,Z1072⟩,⟨Z1889,(zp false [18,29] [46] 0 1 (by decide)),Z1889,Z1889⟩,(zu 51 1 [50,59,35] (by decide))⟩,⟨⟨Z292,(zb 53 5 (by decide)),Z292,Z292⟩,⟨(R Z1279 u26 26),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2051,(zp false [54,57] [46] 0 1 (by decide)),Z2051,Z2051⟩,(R u56 (R u24 (zu 55 0 [54,51,23] (by decide)) 24) 56)⟩,⟨⟨Z406,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),Z406,Z406⟩,⟨Z1489,(R (zp true [22,25,61] [] 0 0 (by decide)) u26 26),Z1489,Z1489⟩,⟨bk107.2.1.1.1.2.1,(zp false [6,24,54] [] 0 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R (zl 59 0 [58,63,51,43,27] (by decide)) u64 64)⟩,⟨⟨Z764,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),Z764,Z764⟩,⟨(R u24 (R u16 Z1642 16) 24),(zp false [3,29] [46] 0 1 (by decide)),(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,⟨(R Z2456 u64 64),(R (zp false [27,29,53] [] 0 0 (by decide)) u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩⟩,⟨⟨⟨(R Z167 u20 20),(zb 29 3 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1141,(R (R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u26 26) u78 78),Z1141,Z1141⟩,⟨Z1960,(zp false [20,39] [46] 0 1 (by decide)),Z1960,Z1960⟩,bk113.2.2.1.1.2.1⟩,⟨⟨Z326,(zb 59 3 (by decide)),Z326,Z326⟩,⟨Z1351,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1351,Z1351⟩,⟨Z2079,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z2079,Z2079⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z489,(zp true [22,26] [32] 0 1 (by decide)),Z489,Z489⟩,⟨(R (R Z1570 u78 78) u93 93),(zp true [22,35,62] [] 0 0 (by decide)),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨bk107.2.1.2.1.2.1,(R (zp false [9,30,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R u16 Z797 16),(zp true [7,22,61] [] 0 0 (by decide)),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1756,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1756,Z1756⟩,⟨bk113.1.2.1.1.1,(zp false [29,39,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 3 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u49 bk1.2.1.1.1.1 49),(zp true [7,35,37] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1774,(zp false [5,39] [46] 0 1 (by decide)),Z1774,Z1774⟩,⟨bk49.1.2.2.1.1,(zp false [29,51,54] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨Z176,(zb 33 0 (by decide)),Z176,Z176⟩,⟨Z1146,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z1146,Z1146⟩,⟨Z1967,(zp false [20,54] [46] 0 1 (by decide)),Z1967,Z1967⟩,bk113.2.1.2.2.2.2⟩,⟨⟨Z332,(zb 61 1 (by decide)),Z332,Z332⟩,⟨(R Z1356 u92 92),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R (R Z2100 u112 112) u120 120),(zp false [3,39,53] [] 0 0 (by decide)),(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,(R (zl 57 0 [56,59,49,41,25] (by decide)) u26 26)⟩,⟨⟨Z505,(zp true [22,38] [32] 0 1 (by decide)),Z505,Z505⟩,⟨Z1576,(R (zp true [22,47,59] [] 0 0 (by decide)) u112 112),Z1576,Z1576⟩,⟨bk107.2.2.1.1.1,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,bk109.2.2.2.2.2.1⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 9 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R Z958 u20 20),(R (R (zp true [11,13,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1833,(zp false [6,53] [46] 0 1 (by decide)),Z1833,Z1833⟩,⟨bk113.2.1.1.1.1,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.2.2.1,(zb 38 3 (by decide)),bk1.2.2.1.2.2.1,bk1.2.2.1.2.2.1⟩,⟨Z1163,(R (R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u26 26) u78 78),Z1163,Z1163⟩,⟨Z1991,(zp false [29,51] [46] 0 1 (by decide)),Z1991,Z1991⟩,(R (zl 53 1 [52,55,49,61,37] (by decide)) u120 120)⟩,⟨⟨Z351,(zp true [7,35] [32] 0 1 (by decide)),Z351,Z351⟩,⟨Z1397,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1397,Z1397⟩,⟨Z2198,(zp false [5,18,39] [] 0 0 (by decide)),Z2198,Z2198⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1594,(R (zp true [25,37,38] [] 0 0 (by decide)) u26 26),Z1594,Z1594⟩,⟨bk109.2.1.1.2.2.2,(zp false [17,54,57] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 61 1 [63,57,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 18 3 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R (zp true [13,14,21] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R (R u84 Z1037 84) u88 88) u92 92),(R (R (R u84 Z1037 84) u88 88) u92 92)⟩,⟨Z1875,(zp false [17,30] [46] 0 1 (by decide)),Z1875,Z1875⟩,bk113.2.1.1.1.2.2⟩,⟨⟨(R (R Z268 u14 14) u22 22),(zb 47 1 (by decide)),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨(R Z1198 u88 88),(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2034,(zp false [33,53] [46] 0 1 (by decide)),Z2034,Z2034⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨(R u24 (R u16 Z373 16) 24),(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R (R Z1439 u20 20) u26 26),(R (R (zp true [21,25,31] [] 0 0 (by decide)) u22 22) u26 26),(R (R Z1439 u20 20) u26 26),(R (R Z1439 u20 20) u26 26)⟩,⟨(R u43 Z2225 43),(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk107.2.2.2.1.2.1⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [7,11,21] [] 0 0 (by decide)) u22 22),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1623,(zp true [35,38,41] [] 0 0 (by decide)),Z1623,Z1623⟩,⟨bk109.2.1.2.2.2.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zl 62 0 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 26 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R (R (zp true [13,21,26] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨bk109.1.1.2.1.1,(zp false [18,53] [46] 0 1 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R u84 (zu 51 1 [49,35,19] (by decide)) 84)⟩,⟨⟨(R Z298 u78 78),(m.conC 9 (by decide)),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2058,(zp false [3,6,30] [] 0 0 (by decide)),Z2058,Z2058⟩,(R u56 (R u24 (zu 55 0 [51,39,23] (by decide)) 24) 56)⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,31] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R (R (R Z1540 u14 14) u22 22) u26 26),(zp true [22,26,62] [] 0 0 (by decide)),(R (R (R Z1540 u14 14) u22 22) u26 26),(R (R (R Z1540 u14 14) u22 22) u26 26)⟩,⟨Z2242,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z2242,Z2242⟩,(zu 59 1 [63,51,43] (by decide))⟩,⟨⟨(R Z775 u80 80),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1675 u80 80) u88 88),(zp false [3,39] [46] 0 1 (by decide)),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk49.1.1.2.1.2.2,(R (R (zp false [27,51,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,(zu 63 1 [62,59,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.2.1,(zb 5 0 (by decide)),bk1.1.1.2.2.2.1,bk1.1.1.2.2.2.1⟩,⟨(R (R Z906 u20 20) u22 22),(R (zp true [7,38,47] [] 0 0 (by decide)) u112 112),(R (R Z906 u20 20) u22 22),(R (R Z906 u20 20) u22 22)⟩,⟨Z1780,(R (zp false [5,63] [40] 1 0 (by decide)) u64 64),Z1780,Z1780⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨Z180,(zb 33 5 (by decide)),Z180,Z180⟩,⟨(R u24 Z1150 24),(R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1150 24),(R u24 Z1150 24)⟩,⟨Z1975,(R (zp false [20,63] [46] 0 1 (by decide)) u64 64),Z1975,Z1975⟩,(R u56 (zu 53 0 [52,55,61] (by decide)) 56)⟩,⟨⟨Z336,(zb 61 4 (by decide)),Z336,Z336⟩,⟨Z1360,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (zp false [3,53,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 1 [56,59,25] (by decide))⟩,⟨⟨Z509,(zp true [26,31] [32] 0 1 (by decide)),Z509,Z509⟩,⟨Z1581,(R (R (zp true [25,26,28] [] 0 0 (by decide)) u26 26) u93 93),Z1581,Z1581⟩,⟨bk45.1.2.2.1.2.2,(zp false [17,29,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(zu 61 0 [57,53,29] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 14 3 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨(R u84 Z968 84),(R (R (zp true [11,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z968 84),(R u84 Z968 84)⟩,⟨Z1850,(zp false [9,20] [40] 1 0 (by decide)),Z1850,Z1850⟩,⟨Z2575,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),Z2575,Z2575⟩⟩,⟨⟨bk1.2.2.1.1.1,(zb 41 3 (by decide)),bk1.2.2.1.1.1,bk1.2.2.1.1.1⟩,⟨Z1185,(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),Z1185,Z1185⟩,⟨Z1995,(zp false [29,54] [46] 0 1 (by decide)),Z1995,Z1995⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u120 120)⟩,⟨⟨(R u16 Z355 16),(R (zp true [11,21] [32] 0 1 (by decide)) u22 22),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1401,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1401,Z1401⟩,⟨Z2202,(R (R (zp false [5,27,63] [] 0 0 (by decide)) u64 64) u92 92),Z2202,Z2202⟩,(zl 57 1 [56,59,61,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [37,41] [32] 0 1 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1605,(R (zp true [25,41,62] [] 0 0 (by decide)) u26 26),Z1605,Z1605⟩,⟨bk109.1.2.1.2.1,(zp false [18,24,54] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zu 61 1 [57,45,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 20 2 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1042,(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1042,Z1042⟩,⟨Z1879,(zp false [17,53] [46] 0 1 (by decide)),Z1879,Z1879⟩,(m.sepC 51 (by decide))⟩,⟨⟨(R (R Z273 u14 14) u22 22),(m.conC 10 (by decide)),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R u56 (R u24 Z1221 24) 56),(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,⟨Z2043,(zp false [39,54] [46] 0 1 (by decide)),Z2043,Z2043⟩,(R (zl 54 1 [55,52,62,38,22] (by decide)) u120 120)⟩,⟨⟨Z392,(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),Z392,Z392⟩,⟨Z1474,(R (R (zp true [22,25,28] [] 0 0 (by decide)) u26 26) u93 93),Z1474,Z1474⟩,⟨bk107.2.1.1.1.1,(zp false [6,17,39] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk45.1.1.2.1.2.2,(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),bk45.1.1.2.1.2.2,bk45.1.1.2.1.2.2⟩,⟨(R u16 Z1628 16),(zp false [3,5] [46] 0 1 (by decide)),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [20,54,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 62 1 [63,58,30] (by decide))⟩⟩,⟨⟨⟨Z139,(zb 27 1 (by decide)),Z139,Z139⟩,⟨Z1128,(R (R (R (zp true [13,21,37] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1128,Z1128⟩,⟨bk109.1.1.2.2.2.1,(zp false [20,29] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk49.2.2.1.1.2.1⟩,⟨⟨Z310,(zb 57 3 (by decide)),Z310,Z310⟩,⟨Z1338,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),Z1338,Z1338⟩,⟨(R u56 Z2063 56),(R (zp false [3,17,63] [] 0 0 (by decide)) u64 64),(R u56 Z2063 56),(R u56 Z2063 56)⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z459,(R (R (zp true [21,25] [32] 0 0 (by decide)) u22 22) u26 26),Z459,Z459⟩,⟨Z1558,(R (zp true [22,28,38] [] 0 0 (by decide)) u93 93),Z1558,Z1558⟩,⟨bk43.2.1.2.1.1,(zp false [6,39,57] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,(R (zl 59 1 [58,57,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u16 Z784 16),(R (zp true [7,21,31] [] 0 0 (by decide)) u22 22),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(zp false [3,57] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.2.1,(zp false [29,30,39] [] 0 0 (by decide)),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(R (R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 5 4 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨(R u84 Z923 84),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨bk43.1.1.2.1.2.2,(zp false [6,20] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.2.1.1.2.2,(R (zp false [30,39,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨Z185,(zb 35 3 (by decide)),Z185,Z185⟩,⟨(R u24 Z1154 24),(R (R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u26 26) u78 78) u93 93),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨Z1982,(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),Z1982,Z1982⟩,(R (zl 53 0 [52,49,61,37,21] (by decide)) u22 22)⟩,⟨⟨Z343,(zb 62 2 (by decide)),Z343,Z343⟩,⟨Z1368,(R (zp true [14,21,22] [] 0 0 (by decide)) u22 22),Z1368,Z1368⟩,⟨Z2155,(zp false [5,6,39] [] 0 0 (by decide)),Z2155,Z2155⟩,(zu 57 1 [59,61,49] (by decide))⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [26,47] [32] 0 1 (by decide)) u112 112),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1585,(R (R (zp true [25,28,37] [] 0 0 (by decide)) u26 26) u93 93),Z1585,Z1585⟩,⟨bk45.1.2.1.2.2.1,(zp false [17,30,39] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 17 1 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z979,(R (zp true [11,22,47] [] 0 0 (by decide)) u112 112),Z979,Z979⟩,⟨Z1858,(zp false [9,53] [46] 0 1 (by decide)),Z1858,Z1858⟩,⟨bk49.2.1.1.2.2.1,(zp false [51,53,54] [] 0 0 (by decide)),bk49.2.1.1.2.2.1,bk49.2.1.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 42 2 (by decide)),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1189,(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1189,Z1189⟩,⟨Z2015,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z2015,Z2015⟩,(R u56 (zu 54 0 [55,62,22] (by decide)) 56)⟩,⟨⟨(R u24 Z363 24),(zp true [11,41] [32] 0 1 (by decide)),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R Z1410 u92 92),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u22 22) u26 26),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨Z2206,(zp false [5,29,53] [] 0 0 (by decide)),Z2206,Z2206⟩,(m.sepC 58 (by decide))⟩,⟨⟨(R u16 Z577 16),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1615,(zp true [26,31,62] [] 0 0 (by decide)),Z1615,Z1615⟩,⟨Z2329,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z2329,Z2329⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 23 0 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1064 u22 22),(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨Z1886,(zp false [18,20] [40] 1 0 (by decide)),Z1886,Z1886⟩,(R u56 (zu 51 0 [49,55,35] (by decide)) 56)⟩,⟨⟨Z285,(zb 51 5 (by decide)),Z285,Z285⟩,⟨Z1267,(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),Z1267,Z1267⟩,⟨Z2048,(zp false [53,54] [46] 0 1 (by decide)),Z2048,Z2048⟩,(R u56 (zu 55 0 [54,53,39] (by decide)) 56)⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1481,(R (zp true [22,25,38] [] 0 0 (by decide)) u26 26),Z1481,Z1481⟩,⟨bk107.1.2.2.1.1,(zp false [6,18,54] [] 0 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(zu 59 0 [57,51,27] (by decide))⟩,⟨⟨Z724,(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),Z724,Z724⟩,⟨(R u24 Z1636 24),(zp false [3,18] [46] 0 1 (by decide)),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [24,54,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zu 62 1 [58,54,30] (by decide))⟩⟩,⟨⟨⟨(R Z164 u20 20),(zb 28 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1138,(R (R (R (zp true [13,21,59] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1138,Z1138⟩,⟨Z1955,(zp false [20,33] [40] 1 0 (by decide)),Z1955,Z1955⟩,(zl 52 0 [53,54,60,36,20] (by decide))⟩,⟨⟨Z323,(zb 59 1 (by decide)),Z323,Z323⟩,⟨Z1342,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),Z1342,Z1342⟩,⟨(R u56 Z2068 56),(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),(R u56 Z2068 56),(R u56 Z2068 56)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (zp true [21,59] [32] 0 1 (by decide)) u22 22),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1567 u93 93),(zp true [22,31,62] [] 0 0 (by decide)),(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨bk43.2.1.1.2.2.2,(R (zp false [6,53,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u16 Z794 16),(R (zp true [7,22,25] [] 0 0 (by decide)) u26 26),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1742,(zp false [5,18] [40] 1 0 (by decide)),Z1742,Z1742⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(m.conC 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 6 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨(R Z934 u81 81),(R (R (zp true [11,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z934 u81 81),(R Z934 u81 81)⟩,⟨bk107.1.1.2.2.1.2,(zp false [6,30] [46] 0 1 (by decide)),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.2.1.2.2.1,(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z194,(zb 37 4 (by decide)),Z194,Z194⟩,⟨(R u24 Z1158 24),(R (R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u26 26) u78 78),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨Z1986,(zp false [29,33] [40] 1 0 (by decide)),Z1986,Z1986⟩,(zu 53 1 [49,61,37] (by decide))⟩,⟨⟨Z347,(zp true [7,22] [32] 0 1 (by decide)),Z347,Z347⟩,⟨Z1381,(zp true [14,22,31] [] 0 0 (by decide)),Z1381,Z1381⟩,⟨Z2178,(zp false [5,17,54] [] 0 0 (by decide)),Z2178,Z2178⟩,(zu 57 1 [59,49,25] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.1,(R (zp true [31,47] [32] 0 1 (by decide)) u112 112),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1590,(R (zp true [25,35,37] [] 0 0 (by decide)) u26 26),Z1590,Z1590⟩,⟨bk109.1.2.2.2.2.1,(zp false [17,39,53] [] 0 0 (by decide)),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 17 5 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R u84 Z1019 84),(zp true [11,31,59] [] 0 0 (by decide)),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1864,(zp false [17,24] [46] 0 1 (by decide)),Z1864,Z1864⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [53,54,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 44 1 (by decide)),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨Z1193,(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1193,Z1193⟩,⟨Z2021,(zp false [30,39] [46] 0 1 (by decide)),Z2021,Z2021⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨Z1423,(R (zp true [21,22,59] [] 0 0 (by decide)) u22 22),Z1423,Z1423⟩,⟨bk43.1.2.2.1.2.2,(zp false [5,33,39] [] 0 0 (by decide)),bk43.1.2.2.1.2.2,bk43.1.2.2.1.2.2⟩,bk43.2.2.1.2.2.1⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R Z1619 u93 93),(R (zp true [31,37,47] [] 0 0 (by decide)) u112 112),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨bk45.2.1.2.2.1,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 24 0 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1078,(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),Z1078,Z1078⟩,⟨Z1890,(zp false [18,30] [46] 0 1 (by decide)),Z1890,Z1890⟩,(R u84 (zu 51 1 [50,59,19] (by decide)) 84)⟩,⟨⟨(R Z294 u78 78),(m.conC 3 (by decide)),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1283,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1283,Z1283⟩,⟨(R u56 Z2052 56),(R (zp false [54,63] [46] 0 1 (by decide)) u64 64),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u56 (R u24 (zu 55 0 [54,39,23] (by decide)) 24) 56)⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1490,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.2,(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(zu 59 1 [58,57,63] (by decide))⟩,⟨⟨Z767,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z767,Z767⟩,⟨Z1655,(zp false [3,30] [46] 0 1 (by decide)),Z1655,Z1655⟩,⟨bk49.1.1.1.1.2.2,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨Z172,(zb 29 5 (by decide)),Z172,Z172⟩,⟨(R Z1142 u88 88),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1962,(zp false [20,51] [40] 1 0 (by decide)),Z1962,Z1962⟩,bk113.2.2.1.1.1⟩,⟨⟨Z328,(zb 59 4 (by decide)),Z328,Z328⟩,⟨Z1352,(R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78),Z1352,Z1352⟩,⟨Z2082,(zp false [3,30,39] [] 0 0 (by decide)),Z2082,Z2082⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨Z495,(R (zp true [22,28] [32] 0 1 (by decide)) u93 93),Z495,Z495⟩,⟨Z1572,(zp true [22,37,62] [] 0 0 (by decide)),Z1572,Z1572⟩,⟨bk107.2.1.2.2.1.1,(R (zp false [9,54,63] [] 0 0 (by decide)) u64 64),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,bk109.2.2.2.1.2.2⟩,⟨⟨(R u16 (R Z798 u14 14) 16),(R (zp true [7,25,31] [] 0 0 (by decide)) u26 26),(R u16 (R Z798 u14 14) 16),(R u16 (R Z798 u14 14) 16)⟩,⟨Z1768,(zp false [5,29] [40] 1 0 (by decide)),Z1768,Z1768⟩,⟨bk113.1.1.2.2.2.2,(zp false [29,39,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(m.conC 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.2.1,(zb 3 1 (by decide)),bk1.1.1.1.2.2.1,bk1.1.1.1.2.2.1⟩,⟨Z883,(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),Z883,Z883⟩,⟨Z1775,(zp false [5,51] [46] 0 1 (by decide)),Z1775,Z1775⟩,⟨bk49.1.2.1.2.2.1,(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 33 1 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1147 u88 88),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z1969,(zp false [20,57] [40] 1 0 (by decide)),Z1969,Z1969⟩,bk113.2.1.2.2.2.1⟩,⟨⟨Z333,(m.conC 7 (by decide)),Z333,Z333⟩,⟨(R Z1357 u92 92),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R (R Z2101 u112 112) u120 120),(zp false [3,39,54] [] 0 0 (by decide)),(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,(R (zl 57 0 [56,61,49,41,25] (by decide)) u26 26)⟩,⟨⟨(R Z506 u78 78),(zp true [22,41] [32] 0 1 (by decide)),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1577,(R (zp true [22,47,61] [] 0 0 (by decide)) u112 112),Z1577,Z1577⟩,⟨(R Z2294 u112 112),(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),(R Z2294 u112 112),(R Z2294 u112 112)⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(zb 9 3 (by decide)),(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨(R Z959 u20 20),(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1837,(zp false [6,54] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [33,53,63] [] 0 0 (by decide)) u64 64),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 38 4 (by decide)),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1164,(R (R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u26 26) u78 78),Z1164,Z1164⟩,⟨Z1992,(zp false [29,53] [40] 1 0 (by decide)),Z1992,Z1992⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u120 120)⟩,⟨⟨Z352,(zp true [7,37] [32] 0 1 (by decide)),Z352,Z352⟩,⟨Z1398,(zp true [14,26,31] [] 0 0 (by decide)),Z1398,Z1398⟩,⟨Z2199,(R (zp false [5,18,63] [] 0 0 (by decide)) u64 64),Z2199,Z2199⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [35,59] [32] 0 1 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨Z1597,(R (zp true [25,37,41] [] 0 0 (by decide)) u26 26),Z1597,Z1597⟩,⟨bk109.1.2.1.2.2.2,(R (zp false [17,54,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 61 1 [63,53,45] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 18 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨(R (R u84 Z1038 84) u88 88),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),(R (R u84 Z1038 84) u88 88),(R (R u84 Z1038 84) u88 88)⟩,⟨Z1876,(zp false [17,33] [46] 0 1 (by decide)),Z1876,Z1876⟩,bk113.2.1.1.2.2.2⟩,⟨⟨(R Z270 u22 22),(zb 47 2 (by decide)),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R Z1199 u88 88),(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2035,(zp false [33,57] [46] 0 1 (by decide)),Z2035,Z2035⟩,(R (zl 54 1 [55,52,50,62,38] (by decide)) u120 120)⟩,⟨⟨Z380,(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),Z380,Z380⟩,⟨Z1467,(R (R (zp true [21,28,62] [] 0 0 (by decide)) u22 22) u93 93),Z1467,Z1467⟩,⟨bk107.1.2.2.2.2.1,(R (zp false [5,54,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk107.2.2.2.1.1⟩,⟨⟨(R (R Z617 u80 80) u92 92),(zp true [7,11,22] [] 0 0 (by decide)),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R Z1624 u93 93),(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨bk109.2.1.2.1.2,(R (zp false [20,39,63] [] 0 0 (by decide)) u64 64),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 62 1 [63,60,54] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 26 2 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R (R (R (zp true [13,21,28] [] 0 0 (by decide)) u14 14) u22 22) u78 78) u93 93),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨bk109.1.1.2.2.1,(zp false [18,54] [46] 0 1 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(R u84 (zu 51 1 [59,35,19] (by decide)) 84)⟩,⟨⟨(R Z299 u78 78),(zb 55 4 (by decide)),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R u56 Z2059 56),(zp false [3,6,39] [] 0 0 (by decide)),(R u56 Z2059 56),(R u56 Z2059 56)⟩,(R (R u56 (zl 55 0 [54,53,51,63,39] (by decide)) 56) u64 64)⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨(R (R Z1541 u22 22) u26 26),(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),(R (R Z1541 u22 22) u26 26),(R (R Z1541 u22 22) u26 26)⟩,⟨bk43.2.1.2.1.2.2,(zp false [6,33,39] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,(zl 59 1 [58,57,63,51,43] (by decide))⟩,⟨⟨Z776,(R (zp true [7,21,22] [] 0 0 (by decide)) u22 22),Z776,Z776⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(zp false [3,51] [46] 0 1 (by decide)),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨bk49.1.1.2.1.1,(R (R (zp false [27,53,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.1.2.1.1,bk49.1.1.2.1.1⟩,(zu 63 1 [61,59,31] (by decide))⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.2.1.2,(zb 5 1 (by decide)),bk1.1.1.2.2.1.2,bk1.1.1.2.2.1.2⟩,⟨(R u84 Z920 84),(zp true [7,38,62] [] 0 0 (by decide)),(R u84 Z920 84),(R u84 Z920 84)⟩,⟨Z1781,(R (zp false [5,63] [46] 0 1 (by decide)) u64 64),Z1781,Z1781⟩,⟨bk49.1.2.2.1.2.1,(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z181 84),(zb 35 0 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u24 Z1151 24),(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1151 24),(R u24 Z1151 24)⟩,⟨Z1976,(zp false [24,33] [46] 0 1 (by decide)),Z1976,Z1976⟩,(R u56 (zu 53 0 [52,55,37] (by decide)) 56)⟩,⟨⟨Z340,(zb 62 0 (by decide)),Z340,Z340⟩,⟨Z1361,(R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78),Z1361,Z1361⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp false [3,57,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨(R Z510 u78 78),(zp true [26,35] [32] 0 1 (by decide)),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1582,(R (zp true [25,26,31] [] 0 0 (by decide)) u26 26),Z1582,Z1582⟩,⟨bk45.1.2.2.1.1,(zp false [17,29,53] [] 0 0 (by decide)),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 14 4 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨(R u84 Z969 84),(R (zp true [11,21,35] [] 0 0 (by decide)) u22 22),(R u84 Z969 84),(R u84 Z969 84)⟩,⟨Z1852,(zp false [9,20] [46] 0 1 (by decide)),Z1852,Z1852⟩,⟨bk49.2.1.2.1.2.1,(zp false [39,53,54] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 41 4 (by decide)),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1186,(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨Z1996,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),Z1996,Z1996⟩,(m.sepC 54 (by decide))⟩,⟨⟨(R u24 Z356 24),(R (zp true [11,25] [32] 0 1 (by decide)) u26 26),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R Z1407 u92 92),(zp true [14,31,38] [] 0 0 (by decide)),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨Z2203,(zp false [5,29,30] [] 0 0 (by decide)),Z2203,Z2203⟩,(zl 57 1 [56,59,49,41,25] (by decide))⟩,⟨⟨Z559,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z559,Z559⟩,⟨Z1606,(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),Z1606,Z1606⟩,⟨bk109.1.2.1.1.2,(zp false [18,29,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩⟩,⟨⟨⟨Z87,(zb 20 3 (by decide)),Z87,Z87⟩,⟨Z1057,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),Z1057,Z1057⟩,⟨Z1882,(zp false [17,54] [46] 0 1 (by decide)),Z1882,Z1882⟩,(R u56 (zu 51 0 [50,55,59] (by decide)) 56)⟩,⟨⟨Z276,(zb 48 0 (by decide)),Z276,Z276⟩,⟨(R u24 (R (R Z1222 u20 20) u22 22) 24),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),(R u24 (R (R Z1222 u20 20) u22 22) 24),(R u24 (R (R Z1222 u20 20) u22 22) 24)⟩,⟨Z2044,(zp false [51,53] [46] 0 1 (by decide)),Z2044,Z2044⟩,(R (zl 54 1 [55,50,62,38,22] (by decide)) u120 120)⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1475,(R (zp true [22,25,31] [] 0 0 (by decide)) u26 26),Z1475,Z1475⟩,⟨bk107.1.2.2.2.1.1,(zp false [6,17,54] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u26 26) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨(R u24 Z1630 24),(zp false [3,6] [46] 0 1 (by decide)),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 62 1 [63,54,30] (by decide))⟩⟩,⟨⟨⟨Z141,(zb 27 2 (by decide)),Z141,Z141⟩,⟨Z1129,(R (R (R (zp true [13,21,38] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1129,Z1129⟩,⟨bk109.1.2.1.1.1,(zp false [20,29] [46] 0 1 (by decide)),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,bk49.2.1.2.2.2.2⟩,⟨⟨Z320,(zb 57 5 (by decide)),Z320,Z320⟩,⟨Z1339,(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),Z1339,Z1339⟩,⟨(R u56 Z2065 56),(zp false [3,18,39] [] 0 0 (by decide)),(R u56 Z2065 56),(R u56 Z2065 56)⟩,bk113.2.2.2.2.1.1⟩,⟨⟨Z463,(R (zp true [21,31] [32] 0 1 (by decide)) u22 22),Z463,Z463⟩,⟨Z1560,(R (zp true [22,28,41] [] 0 0 (by decide)) u93 93),Z1560,Z1560⟩,⟨bk43.2.1.2.2.2.1,(R (zp false [6,39,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,(R (zl 59 1 [58,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u16 Z785 16),(R (zp true [7,21,37] [] 0 0 (by decide)) u22 22),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp false [3,63] [46] 0 1 (by decide)) u64 64),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.1.2.2.1,(zp false [29,30,51] [] 0 0 (by decide)),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 5 5 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨(R u84 Z924 84),(R (R (R (zp true [11,13,25] [] 0 0 (by decide)) u14 14) u26 26) u78 78),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨bk43.1.1.2.2.2.2,(zp false [6,20] [46] 0 1 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk113.1.2.2.1.1,(zp false [30,51,53] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨(R u84 Z186 84),(zb 37 0 (by decide)),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u24 Z1155 24),(R (R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u26 26) u78 78),(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨Z1983,(R (zp false [27,54] [46] 0 1 (by decide)) u92 92),Z1983,Z1983⟩,(zu 53 1 [52,61,37] (by decide))⟩,⟨⟨Z344,(zb 62 3 (by decide)),Z344,Z344⟩,⟨Z1369,(R (R (zp true [14,21,28] [] 0 0 (by decide)) u22 22) u93 93),Z1369,Z1369⟩,⟨Z2175,(zp false [5,6,54] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 57 1 [59,61,41] (by decide))⟩,⟨⟨bk43.1.1.1.1.2.2,(zp true [26,61] [32] 0 1 (by decide)),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1586,(R (R (zp true [25,28,41] [] 0 0 (by decide)) u26 26) u93 93),Z1586,Z1586⟩,⟨bk45.2.1.1.2.2.2,(zp false [17,30,54] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(R (zl 61 0 [63,57,53,45,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 17 2 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z980,(R (zp true [11,25,26] [] 0 0 (by decide)) u26 26),Z980,Z980⟩,⟨Z1859,(zp false [17,18] [46] 0 1 (by decide)),Z1859,Z1859⟩,⟨bk49.2.1.1.1.1,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 42 3 (by decide)),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨Z1190,(R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z2017,(zp false [30,33] [46] 0 1 (by decide)),Z2017,Z2017⟩,(R u56 (zu 54 0 [55,38,22] (by decide)) 56)⟩,⟨⟨(R u16 Z364 16),(R (zp true [11,47] [32] 0 1 (by decide)) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1411 u92 92),(R (zp true [21,22,26] [] 0 0 (by decide)) u22 22),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk43.1.2.2.2.2.1,(zp false [5,29,54] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,bk43.2.2.2.2.1.2⟩,⟨⟨Z579,(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),Z579,Z579⟩,⟨Z1616,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1616,Z1616⟩,⟨bk45.2.2.1.1.2.1,(zp false [18,53,54] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 23 1 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1065 u22 22),(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1887,(zp false [18,20] [46] 0 1 (by decide)),Z1887,Z1887⟩,(R u56 (zu 51 0 [55,59,35] (by decide)) 56)⟩,⟨⟨Z286,(zb 52 1 (by decide)),Z286,Z286⟩,⟨(R Z1276 u26 26),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2049,(zp false [53,57] [46] 0 1 (by decide)),Z2049,Z2049⟩,(R u56 (R u24 (zu 55 0 [54,53,23] (by decide)) 24) 56)⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1487,(R (zp true [22,25,41] [] 0 0 (by decide)) u26 26),Z1487,Z1487⟩,⟨bk107.2.1.1.1.2.2,(zp false [6,20,29] [] 0 0 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R u16 Z732 16),(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u16 Z1637 16),(zp false [3,20] [40] 1 0 (by decide)),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(R (zp false [27,29,30] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 29 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1139,(R (R (R (zp true [13,21,61] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1139,Z1139⟩,⟨Z1956,(zp false [20,33] [46] 0 1 (by decide)),Z1956,Z1956⟩,bk113.2.2.1.2.1⟩,⟨⟨Z324,(zb 59 2 (by decide)),Z324,Z324⟩,⟨Z1343,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),Z1343,Z1343⟩,⟨(R u56 Z2069 56),(zp false [3,29,39] [] 0 0 (by decide)),(R u56 Z2069 56),(R u56 Z2069 56)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨(R (R Z485 u14 14) u26 26),(R (zp true [21,61] [32] 0 1 (by decide)) u22 22),(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R (R Z1568 u78 78) u93 93),(zp true [22,35,38] [] 0 0 (by decide)),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk43.2.1.1.2.2.1,(zp false [9,29,53] [] 0 0 (by decide)),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u16 Z795 16),(zp true [7,22,35] [] 0 0 (by decide)),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1754,(zp false [5,18] [46] 0 1 (by decide)),Z1754,Z1754⟩,⟨bk113.1.1.2.2.1,(zp false [29,33,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(zb 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 6 4 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z936,(R (R (zp true [11,13,35] [] 0 0 (by decide)) u14 14) u78 78),Z936,Z936⟩,⟨bk107.1.1.2.2.1.1,(zp false [6,33] [46] 0 1 (by decide)),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.2.2.2.2.1,(zp false [33,39,51] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 38 0 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1160,(R (R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u26 26) u78 78),Z1160,Z1160⟩,⟨Z1988,(zp false [29,33] [46] 0 1 (by decide)),Z1988,Z1988⟩,(zu 53 1 [49,61,21] (by decide))⟩,⟨⟨Z348,(R (zp true [7,25] [16] 0 0 (by decide)) u26 26),Z348,Z348⟩,⟨Z1382,(R (R (zp true [14,25,28] [] 0 0 (by decide)) u26 26) u93 93),Z1382,Z1382⟩,⟨Z2195,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z2195,Z2195⟩,(zu 57 1 [59,41,25] (by decide))⟩,⟨⟨bk107.1.1.1.1.1,(zp true [35,37] [32] 0 1 (by decide)),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1591,(R (zp true [25,35,38] [] 0 0 (by decide)) u26 26),Z1591,Z1591⟩,⟨bk109.1.2.2.2.1,(zp false [17,39,54] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 61 1 [60,57,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 18 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1025 84),(R (zp true [11,41,47] [] 0 0 (by decide)) u112 112),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1866,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1866,Z1866⟩,⟨bk113.2.1.2.1.1,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 44 2 (by decide)),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨Z1194,(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1194,Z1194⟩,⟨Z2028,(zp false [30,53] [46] 0 1 (by decide)),Z2028,Z2028⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R u24 Z369 24),(R (R (R (zp true [13,21] [32] 0 1 (by decide)) u14 14) u22 22) u78 78),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1432,(R (zp true [21,22,62] [] 0 0 (by decide)) u22 22),Z1432,Z1432⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk107.2.2.2.2.1.1⟩,⟨⟨(R Z613 u80 80),(zp true [59,61] [32] 0 1 (by decide)),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1620 u93 93),(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨bk45.2.1.2.2.2.1,(zp false [20,29,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.2,(zb 24 1 (by decide)),bk65.2.1.1.2.2.2,bk65.2.1.1.2.2.2⟩,⟨(R (R Z1089 u81 81) u93 93),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨bk45.1.1.2.2.1,(zp false [18,33] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R u84 (zu 51 1 [50,35,19] (by decide)) 84)⟩,⟨⟨(R Z295 u78 78),(zb 55 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1284,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1284,Z1284⟩,⟨Z2054,(zp false [3,5,6] [] 0 0 (by decide)),Z2054,Z2054⟩,(R u56 (zu 55 0 [53,51,39] (by decide)) 56)⟩,⟨⟨Z429,(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),Z429,Z429⟩,⟨Z1492,(zp true [22,26,38] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [6,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(zu 59 1 [58,63,51] (by decide))⟩,⟨⟨(R Z772 u80 80),(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(zp false [3,39] [40] 0 0 (by decide)),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨bk49.1.1.1.2.1,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩⟩,⟨⟨⟨(R u84 Z173 84),(zb 30 0 (by decide)),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R Z1143 u88 88),(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z1964,(zp false [20,51] [46] 0 1 (by decide)),Z1964,Z1964⟩,bk113.2.2.2.1.1⟩,⟨⟨Z329,(m.conC 0 (by decide)),Z329,Z329⟩,⟨Z1353,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1353,Z1353⟩,⟨Z2088,(R (zp false [3,30,63] [] 0 0 (by decide)) u64 64),Z2088,Z2088⟩,(zu 57 0 [56,61,41] (by decide))⟩,⟨⟨Z499,(zp true [22,31] [32] 0 1 (by decide)),Z499,Z499⟩,⟨Z1573,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1573,Z1573⟩,⟨bk107.2.1.2.1.1,(zp false [17,18,39] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,bk109.2.2.2.1.2.1⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(zp true [7,26,62] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1770,(zp false [5,29] [46] 0 1 (by decide)),Z1770,Z1770⟩,⟨bk113.1.2.1.1.2.2,(zp false [29,39,54] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 3 2 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R (R (R Z904 u20 20) u22 22) u26 26),(zp true [7,37,38] [] 0 0 (by decide)),(R (R (R Z904 u20 20) u22 22) u26 26),(R (R (R Z904 u20 20) u22 22) u26 26)⟩,⟨Z1778,(zp false [5,54] [46] 0 1 (by decide)),Z1778,Z1778⟩,⟨bk49.1.2.1.2.1,(zp false [29,53,54] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨Z178,(zb 33 2 (by decide)),Z178,Z178⟩,⟨Z1148,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),Z1148,Z1148⟩,⟨Z1972,(zp false [20,57] [46] 0 1 (by decide)),Z1972,Z1972⟩,(zl 52 1 [53,54,60,36,20] (by decide))⟩,⟨⟨Z334,(zb 61 2 (by decide)),Z334,Z334⟩,⟨Z1358,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1358,Z1358⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [3,39,57] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 1 [56,59,61] (by decide))⟩,⟨⟨(R Z507 u78 78),(R (zp true [22,47] [32] 0 1 (by decide)) u112 112),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1578,(zp true [22,59,62] [] 0 0 (by decide)),Z1578,Z1578⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [17,27,63] [] 0 0 (by decide)) u64 64) u92 92),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.sepC 61 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 11 2 (by decide)),Z35,Z35⟩,⟨(R Z960 u20 20),(R (R (zp true [11,13,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1841,(R (zp false [6,63] [46] 0 1 (by decide)) u64 64),Z1841,Z1841⟩,⟨bk113.1.2.1.2.1,(zp false [39,51,53] [] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 41 1 (by decide)),bk1.2.2.2.1.1,bk1.2.2.2.1.1⟩,⟨Z1167,(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1167,Z1167⟩,⟨Z1993,(zp false [29,53] [46] 0 1 (by decide)),Z1993,Z1993⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u120 120)⟩,⟨⟨Z353,(R (R (zp true [11,13] [32] 0 1 (by decide)) u14 14) u78 78),Z353,Z353⟩,⟨Z1399,(zp true [14,26,62] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨Z2200,(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),Z2200,Z2200⟩,(zl 57 1 [56,59,61,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.2.1.2,(zp true [35,62] [32] 0 1 (by decide)),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1603,(R (zp true [25,37,62] [] 0 0 (by decide)) u26 26),Z1603,Z1603⟩,⟨bk109.1.2.2.1.1,(zp false [18,20,54] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 1 [63,53,29] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 20 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u26 26) u78 78),(R (R (R u84 Z1040 84) u88 88) u92 92),(R (R (R u84 Z1040 84) u88 88) u92 92)⟩,⟨Z1877,(zp false [17,39] [46] 0 1 (by decide)),Z1877,Z1877⟩,bk113.2.1.1.1.2.1⟩,⟨⟨(R (R Z271 u14 14) u22 22),(zb 47 3 (by decide)),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨(R u56 (R u24 Z1210 24) 56),(R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨Z2038,(zp false [39,53] [40] 1 0 (by decide)),Z2038,Z2038⟩,(R (zl 54 1 [55,52,50,62,22] (by decide)) u120 120)⟩,⟨⟨Z383,(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),Z383,Z383⟩,⟨Z1468,(R (zp true [21,35,59] [] 0 0 (by decide)) u22 22),Z1468,Z1468⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk107.2.2.1.2.2.2⟩,⟨⟨Z618,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),Z618,Z618⟩,⟨Z1625,(R (zp true [37,38,47] [] 0 0 (by decide)) u112 112),Z1625,Z1625⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zu 62 1 [63,60,30] (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zb 26 4 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1126,(R (R (R (zp true [13,21,31] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1126,Z1126⟩,⟨bk109.1.1.2.1.2,(zp false [20,24] [40] 1 0 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u120 120)⟩,⟨⟨Z300,(zb 57 0 (by decide)),Z300,Z300⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2060,(zp false [3,9,39] [] 0 0 (by decide)),Z2060,Z2060⟩,(m.sepC 56 (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [14,47] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R (zp true [22,28,35] [] 0 0 (by decide)) u93 93),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨bk43.2.1.2.1.2.1,(zp false [6,33,54] [] 0 0 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,(R (zl 59 1 [58,57,63,51,27] (by decide)) u92 92)⟩,⟨⟨(R u16 Z782 16),(R (R (zp true [7,21,25] [] 0 0 (by decide)) u22 22) u26 26),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(zp false [3,53] [46] 0 1 (by decide)),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨bk49.1.1.2.2.2.2,(R (R (zp false [27,54,63] [] 0 0 (by decide)) u64 64) u92 92),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 5 2 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z921 84),(R (R (zp true [11,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1782,(zp false [6,17] [46] 0 1 (by decide)),Z1782,Z1782⟩,⟨bk49.1.2.2.2.2.2,(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨Z182,(zb 35 1 (by decide)),Z182,Z182⟩,⟨(R u24 Z1152 24),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),(R u24 Z1152 24),(R u24 Z1152 24)⟩,⟨Z1979,(zp false [24,54] [46] 0 1 (by decide)),Z1979,Z1979⟩,(R u56 (zu 53 0 [55,49,37] (by decide)) 56)⟩,⟨⟨Z341,(m.conC 6 (by decide)),Z341,Z341⟩,⟨Z1362,(R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78),Z1362,Z1362⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(zp false [5,6,29] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨(R Z511 u78 78),(zp true [26,37] [32] 0 1 (by decide)),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1583,(R (zp true [25,26,59] [] 0 0 (by decide)) u26 26),Z1583,Z1583⟩,⟨bk45.1.2.2.1.2.1,(zp false [17,29,54] [] 0 0 (by decide)),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R (zl 61 0 [60,63,57,53,29] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 15 3 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨(R u84 Z970 84),(R (zp true [11,21,37] [] 0 0 (by decide)) u22 22),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1853,(zp false [9,33] [46] 0 1 (by decide)),Z1853,Z1853⟩,⟨bk49.2.1.1.2.2.2,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 42 0 (by decide)),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1187,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨Z2006,(R (zp false [29,63] [40] 1 0 (by decide)) u64 64),Z2006,Z2006⟩,(R u56 (zu 54 0 [55,52,38] (by decide)) 56)⟩,⟨⟨(R u24 Z359 24),(zp true [11,26] [32] 0 1 (by decide)),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R Z1408 u92 92),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨Z2204,(zp false [5,29,33] [] 0 0 (by decide)),Z2204,Z2204⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨Z565,(zp true [37,59] [32] 0 1 (by decide)),Z565,Z565⟩,⟨Z1607,(R (zp true [26,28,61] [] 0 0 (by decide)) u93 93),Z1607,Z1607⟩,⟨bk109.2.1.2.1.1,(zp false [18,29,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩⟩,⟨⟨⟨Z88,(zb 20 4 (by decide)),Z88,Z88⟩,⟨Z1062,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),Z1062,Z1062⟩,⟨Z1884,(zp false [17,57] [46] 0 1 (by decide)),Z1884,Z1884⟩,(zu 51 0 [50,59,35] (by decide))⟩,⟨⟨Z277,(zb 48 1 (by decide)),Z277,Z277⟩,⟨Z1254,(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),Z1254,Z1254⟩,⟨Z2046,(zp false [51,54] [46] 0 1 (by decide)),Z2046,Z2046⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨(R Z401 u80 80),(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1477,(R (zp true [22,25,35] [] 0 0 (by decide)) u26 26),Z1477,Z1477⟩,⟨bk107.1.2.2.1.2.1,(zp false [6,18,29] [] 0 0 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(zl 58 1 [59,56,62,50,26] (by decide))⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨(R u16 Z1631 16),(zp false [3,9] [46] 0 1 (by decide)),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [24,29,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 62 1 [60,58,30] (by decide))⟩⟩,⟨⟨⟨Z159,(zb 27 3 (by decide)),Z159,Z159⟩,⟨Z1130,(R (R (R (zp true [13,21,41] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1130,Z1130⟩,⟨Z1939,(zp false [20,30] [40] 1 0 (by decide)),Z1939,Z1939⟩,bk49.2.2.1.2.1⟩,⟨⟨Z321,(m.conC 2 (by decide)),Z321,Z321⟩,⟨Z1340,(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1340,Z1340⟩,⟨(R u56 Z2066 56),(zp false [3,20,39] [] 0 0 (by decide)),(R u56 Z2066 56),(R u56 Z2066 56)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨Z474,(R (zp true [21,37] [32] 0 1 (by decide)) u22 22),Z474,Z474⟩,⟨Z1563,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1563,Z1563⟩,⟨bk43.2.1.2.2.2.2,(R (zp false [6,51,63] [] 0 0 (by decide)) u64 64),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,(R (zl 59 1 [57,63,51,43,27] (by decide)) u92 92)⟩,⟨⟨(R u16 Z786 16),(R (zp true [7,21,38] [] 0 0 (by decide)) u22 22),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(zp false [5,6] [46] 0 1 (by decide)),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.1.2.2.2,(zp false [29,30,53] [] 0 0 (by decide)),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u120 120)⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 6 0 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z926,(R (R (zp true [11,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z926,Z926⟩,⟨bk43.1.1.2.2.2.1,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),bk43.1.1.2.2.2.1,bk43.1.1.2.2.2.1⟩,⟨bk113.1.2.2.1.2.1,(zp false [30,51,54] [] 0 0 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨(R u84 Z187 84),(zb 37 1 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u24 Z1156 24),(R (R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u26 26) u78 78),(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨Z1984,(R (R (zp false [27,63] [46] 0 1 (by decide)) u64 64) u92 92),Z1984,Z1984⟩,(zu 53 1 [52,61,21] (by decide))⟩,⟨⟨Z345,(zb 62 4 (by decide)),Z345,Z345⟩,⟨Z1371,(R (zp true [14,21,62] [] 0 0 (by decide)) u22 22),Z1371,Z1371⟩,⟨Z2176,(R (zp false [5,6,63] [] 0 0 (by decide)) u64 64),Z2176,Z2176⟩,(zu 57 1 [59,61,25] (by decide))⟩,⟨⟨bk43.1.1.2.1.2.1,(zp true [26,62] [32] 0 1 (by decide)),bk43.1.1.2.1.2.1,bk43.1.1.2.1.2.1⟩,⟨Z1587,(R (zp true [25,31,37] [] 0 0 (by decide)) u26 26),Z1587,Z1587⟩,⟨(R u45 Z2312 45),(zp false [17,33,39] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 61 1 [60,63,57] (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 17 3 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨(R Z988 u81 81),(R (zp true [11,25,31] [] 0 0 (by decide)) u26 26),(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1862,(zp false [17,20] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.1.2.1.2.2,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 42 4 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨Z1191,(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),Z1191,Z1191⟩,⟨Z2018,(zp false [30,39] [40] 0 0 (by decide)),Z2018,Z2018⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨(R u24 Z365 24),(zp true [11,61] [32] 0 1 (by decide)),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1419,(R (zp true [21,22,31] [] 0 0 (by decide)) u22 22),Z1419,Z1419⟩,⟨bk43.1.2.2.2.1.2,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u16 Z582 16),(zp true [41,62] [32] 0 1 (by decide)),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1617,(zp true [31,35,37] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk45.2.2.1.1.1,(R (zp false [18,53,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 23 2 (by decide)),bk1.2.1.1.2.2.1,bk1.2.1.1.2.2.1⟩,⟨Z1071,(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1071,Z1071⟩,⟨Z1888,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z1888,Z1888⟩,(R (zl 51 0 [50,49,59,35,19] (by decide)) u20 20)⟩,⟨⟨Z289,(zb 53 0 (by decide)),Z289,Z289⟩,⟨(R Z1278 u26 26),(R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2050,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z2050,Z2050⟩,(R u56 (zu 55 0 [54,51,39] (by decide)) 56)⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1488,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u26 26) u112 112),Z1488,Z1488⟩,⟨bk107.2.1.1.2.1.1,(zp false [6,24,39] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,(R (zl 59 0 [58,57,63,43,27] (by decide)) u64 64)⟩,⟨⟨Z750,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z750,Z750⟩,⟨(R u24 (R u16 Z1639 16) 24),(zp false [3,20] [46] 0 1 (by decide)),(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [27,29,39] [] 0 0 (by decide)) u92 92),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 29 2 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1140,(R (R (R (zp true [13,21,62] [] 0 0 (by decide)) u14 14) u22 22) u78 78),Z1140,Z1140⟩,⟨Z1959,(zp false [20,39] [40] 1 0 (by decide)),Z1959,Z1959⟩,bk113.2.2.1.1.2.2⟩,⟨⟨Z325,(m.conC 8 (by decide)),Z325,Z325⟩,⟨Z1350,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1350,Z1350⟩,⟨Z2076,(zp false [3,29,53] [] 0 0 (by decide)),Z2076,Z2076⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z488,(R (zp true [21,62] [32] 0 1 (by decide)) u22 22),Z488,Z488⟩,⟨(R (R Z1569 u78 78) u93 93),(R (zp true [22,35,47] [] 0 0 (by decide)) u112 112),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨bk43.2.2.1.1.1,(zp false [9,30,54] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u16 Z796 16),(R (zp true [7,22,47] [] 0 0 (by decide)) u112 112),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1755,(zp false [5,20] [40] 1 0 (by decide)),Z1755,Z1755⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(m.conC 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 8 0 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z956,(R (R (zp true [11,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z956,Z956⟩,⟨bk107.1.1.2.2.2.2,(zp false [6,39] [46] 0 1 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.2.2.2.1,(zp false [33,39,53] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 38 1 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1161,(R (R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u26 26) u78 78) u112 112),Z1161,Z1161⟩,⟨Z1989,(zp false [29,39] [40] 1 0 (by decide)),Z1989,Z1989⟩,(zu 53 1 [49,37,21] (by decide))⟩,⟨⟨Z349,(zp true [7,26] [32] 0 1 (by decide)),Z349,Z349⟩,⟨Z1383,(R (zp true [14,25,37] [] 0 0 (by decide)) u26 26),Z1383,Z1383⟩,⟨Z2196,(zp false [5,18,29] [] 0 0 (by decide)),Z2196,Z2196⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk107.1.1.1.1.2.1,(zp true [35,38] [32] 0 1 (by decide)),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨Z1592,(R (zp true [25,35,41] [] 0 0 (by decide)) u26 26),Z1592,Z1592⟩,⟨bk109.2.1.1.1.1,(zp false [17,39,57] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 1 [63,57,53] (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 18 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R u84 Z1031 84),(zp true [11,41,59] [] 0 0 (by decide)),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1867,(zp false [17,29] [40] 1 0 (by decide)),Z1867,Z1867⟩,bk113.2.1.1.2.2.1⟩,⟨⟨Z244,(m.conC 4 (by decide)),Z244,Z244⟩,⟨(R Z1196 u88 88),(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2029,(zp false [30,54] [46] 0 1 (by decide)),Z2029,Z2029⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨(R u24 (R u16 Z370 16) 24),(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R (R Z1434 u20 20) u26 26),(R (R (zp true [21,25,26] [] 0 0 (by decide)) u22 22) u26 26),(R (R Z1434 u20 20) u26 26),(R (R Z1434 u20 20) u26 26)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk107.2.2.2.2.1.2⟩,⟨⟨(R (R Z614 u80 80) u92 92),(zp true [61,62] [32] 0 1 (by decide)),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1621 u93 93),(zp true [31,41,59] [] 0 0 (by decide)),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨bk45.2.1.2.1.2.1,(zp false [20,29,54] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 24 2 (by decide)),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R (R (zp true [13,21,22] [] 0 0 (by decide)) u14 14) u22 22) u78 78),(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨bk45.1.1.2.2.2.1,(zp false [18,39] [46] 0 1 (by decide)),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,(zu 51 1 [49,59,35] (by decide))⟩,⟨⟨Z296,(zb 55 2 (by decide)),Z296,Z296⟩,⟨Z1290,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1290,Z1290⟩,⟨(R u56 Z2055 56),(zp false [3,5,30] [] 0 0 (by decide)),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u56 (R u24 (zu 55 0 [53,51,23] (by decide)) 24) 56)⟩,⟨⟨bk65.2.2.2.2.2.1,(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1519,(R (zp true [22,26,47] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨bk107.2.1.1.2.1.2,(zp false [6,29,53] [] 0 0 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,(zu 59 1 [57,63,51] (by decide))⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R (R Z1673 u88 88) u92 92),(zp false [3,39] [40] 1 0 (by decide)),(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,⟨bk49.1.1.1.2.2.1,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,(zu 63 1 [62,61,59] (by decide))⟩⟩,⟨⟨⟨Z174,(zb 30 1 (by decide)),Z174,Z174⟩,⟨(R Z1144 u88 88),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z1965,(zp false [20,53] [40] 1 0 (by decide)),Z1965,Z1965⟩,bk113.2.2.1.2.2.2⟩,⟨⟨Z330,(m.conC 1 (by decide)),Z330,Z330⟩,⟨(R Z1354 u92 92),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R (R Z2096 u112 112) u120 120),(zp false [3,33,39] [] 0 0 (by decide)),(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨Z500,(zp true [22,35] [32] 0 1 (by decide)),Z500,Z500⟩,⟨Z1574,(R (zp true [22,41,47] [] 0 0 (by decide)) u112 112),Z1574,Z1574⟩,⟨bk107.2.1.1.2.2.2,(zp false [17,18,54] [] 0 0 (by decide)),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,bk109.2.2.2.1.1⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [7,31,35] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1771,(zp false [5,30] [46] 0 1 (by decide)),Z1771,Z1771⟩,⟨(R u113 (R Z2521 u81 81) 113),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,(m.conC 7 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
