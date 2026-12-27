import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1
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
private def s38379 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539313) (lf 57349) (lf 57349)) (node (lf 128105521160357) (lf 116561655005256) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436383245) (lf 90169349013516) (lf 5436383245) (lf 5436383245)) (node (lf 1135039063399366828) (lf 1933420) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 110512261177481) (lf 16644595832) (lf 110512261177481) (lf 110512261177481)) (node (lf 29140480991253) (lf 1008911876090232860) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327135043605) (lf 8707800029585975410702) (lf 64327135043605) (lf 64327135043605)) (lf 139104933028069)) (node (node (lf 1225023080250851336) (lf 1135017070347386952) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 1116998273120764072) (lf 9150593959243499175976) (lf 1116998273120764072) (lf 1116998273120764072)) (node (lf 6241820701) (lf 6936741473815424745508) (lf 6241820701) (lf 6241820701)) (lf 14020088513050675347516)) (node (node (lf 12819095703) (lf 10603446300) (lf 12819095703) (lf 12819095703)) (node (lf 175926223011896) (lf 9371954909019137376334) (lf 175926223011896) (lf 175926223011896)) (node (lf 15503777959) (lf 101166478721066) (lf 15503777959) (lf 15503777959)) (lf 3506485))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 59926403964965) (lf 139652204838996) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405666967755) (lf 129751768203276) (lf 131405666967755) (lf 131405666967755)) (node (lf 1144046262788374758) (lf 7674692312553558081592) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 11476885643) (lf 123158389325852) (lf 11476885643) (lf 11476885643)) (node (lf 101716973740197) (lf 1135023662652096540) (lf 101716973740197) (lf 101716973740197)) (node (lf 974937) (lf 6567806583544469602324) (lf 974937) (lf 974937)) (lf 2023543)) (node (node (lf 12013707411) (lf 92368640737296) (lf 12013707411) (lf 12013707411)) (node (lf 1126003272882405530) (lf 9372026947921477763116) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 15101272273) (lf 7674647265562168016932) (lf 15101272273) (lf 15101272273)) (lf 1139544861982818492)) (node (node (lf 1351843) (lf 105563719991326) (lf 1351843) (lf 1351843)) (node (lf 125907571875973) (lf 6051198663690790535176) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608430249) (lf 103365502009386) (lf 128108608430249) (lf 128108608430249)) (lf 3227973))) (node (node (node (lf 10000375941) (lf 878307490117713936) (lf 10000375941) (lf 10000375941)) (node (lf 130303739076749) (lf 927828389891653660) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465169) (lf 7674728317161321299980) (lf 5436465169) (lf 5436465169)) (node (lf 132507192107217) (lf 8560172059089269456956) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 774698310208405636) (lf 1144021518340046878) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 6936804533563976614036) (lf 6641602572536254922782) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 8120901717) (lf 9002812830075578630164) (lf 8120901717) (lf 8120901717)) (lf 13872496543862660726840)) (node (node (lf 1237015) (lf 900799095143366672) (lf 1237015) (lf 1237015)) (node (lf 12953559213) (lf 8855392017465150701620) (lf 12953559213) (lf 12953559213)) (node (lf 1990819) (lf 8560172045895129923620) (lf 1990819) (lf 1990819)) (lf 3514795)) (node (node (lf 6641602578041397330052) (lf 131952670539816) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1646665) (lf 129751499767816) (lf 1646665) (lf 1646665)) (node (lf 9150666052578913616040) (lf 114361557975096) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3539279))) (node (node (node (lf 11208351879) (lf 12886237248) (lf 11208351879) (lf 11208351879)) (node (lf 1360147564766511118) (lf 954857684640038940) (lf 1360147564766511118) (lf 1360147564766511118)) (node (lf 123709085573321) (lf 6936714440123032567822) (lf 123709085573321) (lf 123709085573321)) (node (lf 2007157) (lf 127556503011396) (lf 2007157) (lf 2007157))) (node (node (lf 113810124972175) (lf 1116991674574110772) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639541) (lf 9150512888952648220702) (lf 8120639541) (lf 8120639541)) (node (lf 1007643) (lf 104463537258516) (lf 1007643) (lf 1007643)) (lf 8523849851)) (node (node (lf 33537050976269) (lf 9150359758868735950864) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823350956063) (lf 9371873836529263165504) (lf 69823350956063) (lf 69823350956063)) (node (lf 16443547845) (lf 134151559610406) (lf 16443547845) (lf 16443547845)) (lf 3359007)) (node (node (lf 57727112241189) (lf 113261777895476) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595131529) (lf 78074720927756) (lf 128106595131529) (lf 128106595131529)) (node (lf 68727060930605) (lf 1556542) (lf 68727060930605) (lf 68727060930605)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3408249) (lf 1106053) (lf 1106053)) (node (lf 1044936279962468516) (lf 138551887888456) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 12249052440094292082700) (lf 93467883945996) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 8523751535) (lf 8707691962986127622194) (lf 8523751535) (lf 8523751535))) (node (node (lf 900812293645844612) (lf 16913031292) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 33538930286613) (lf 1144019866924613660) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308438262509764628) (lf 134149948997646) (lf 12544308438262509764628) (lf 12544308438262509764628)) (lf 136905641205941)) (node (node (lf 9731956873) (lf 1135023667417153620) (lf 9731956873) (lf 9731956873)) (node (lf 12685041835) (lf 9150395803058917769260) (lf 12685041835) (lf 12685041835)) (node (lf 15101305045) (lf 101166076067876) (lf 15101305045) (lf 15101305045)) (lf 139105067245805)) (node (node (lf 15100797073) (lf 12885426204) (lf 15100797073) (lf 15100797073)) (node (lf 12953559225) (lf 9150666047623862812768) (lf 12953559225) (lf 12953559225)) (node (lf 66528037642281) (lf 114360618450986) (lf 66528037642281) (lf 66528037642281)) (lf 3506487))) (node (node (node (lf 872488965) (lf 3383707) (lf 872488965) (lf 872488965)) (node (lf 33538124849165) (lf 139653010145376) (lf 33538124849165) (lf 33538124849165)) (node (lf 113813078204559) (lf 6789203536828359393292) (lf 113813078204559) (lf 113813078204559)) (node (lf 1144045712696983758) (lf 7674701319752812838968) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 15944059559947) (lf 138551552344092) (lf 15944059559947) (lf 15944059559947)) (node (lf 134702859460787) (lf 1135030259721961500) (lf 134702859460787) (lf 134702859460787)) (node (lf 974871) (lf 97866467393556) (lf 974871) (lf 974871)) (lf 16712130803)) (node (node (lf 1220629) (lf 109960827043856) (lf 1220629) (lf 1220629)) (node (lf 35738221977629) (lf 9150449850652492824628) (lf 35738221977629) (lf 35738221977629)) (node (lf 1892581) (lf 6936804524210208047140) (lf 1892581) (lf 1892581)) (lf 1720444884832075838)) (node (node (lf 1351717) (lf 123155906297886) (lf 1351717) (lf 1351717)) (node (lf 1026930679425286276) (lf 91268592222216) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 136904835899593) (lf 101167015591986) (lf 136904835899593) (lf 136904835899593)) (lf 3408201))) (node (node (node (lf 13221666949) (lf 1135014318145765392) (lf 13221666949) (lf 13221666949)) (node (lf 1062944631225090188) (lf 1116979577059786780) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192783) (lf 114358605185036) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507124990184) (lf 127555966140476) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 94567463469188) (lf 1116985077504344104) (lf 94567463469188) (lf 94567463469188)) (node (lf 9002857885867424645268) (lf 7600869293167915466782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 15101272277) (lf 7231952420594004721684) (lf 15101272277) (lf 15101272277)) (lf 136905775456441)) (node (node (lf 10671546515) (lf 1116971880478375952) (lf 10671546515) (lf 10671546515)) (node (lf 16980091053) (lf 9150666023434607001652) (lf 16980091053) (lf 16980091053)) (node (lf 7315726437) (lf 129753378816036) (lf 7315726437) (lf 7315726437)) (lf 3293453)) (node (node (lf 8412526040113556504708) (lf 98967589650476) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729259970569) (lf 101164197019656) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 134152767569976) (lf 16040960235) (lf 16040960235)) (lf 3473749))) (node (node (node (lf 7305658333200028598407) (lf 13825761358) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12148170899) (lf 864790088797028380) (lf 12148170899) (lf 12148170899)) (node (lf 123709085573265) (lf 107761669537806) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727597867093) (lf 8707908152260916215888) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7600770206283894702214) (lf 1144021519816441908) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 35737953542185) (lf 8855446048566051340318) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810587) (lf 129752305074196) (lf 1810587) (lf 1810587)) (lf 16980599027)) (node (node (lf 10478164998020038606860) (lf 8855247882485865283600) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 8523341855) (lf 9150593972437638709312) (lf 8523341855) (lf 8523341855)) (node (lf 1892455) (lf 101166210285606) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 31338833158153) (lf 136351522422836) (lf 31338833158153) (lf 31338833158153)) (node (lf 7969930299079227113608) (lf 81373255860236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 139104396091627) (lf 130855037943876) (lf 139104396091627) (lf 139104396091627)) (lf 3195235)))) (node (node (node (node (lf 1597573) (lf 3506553) (lf 1597573) (lf 1597573)) (node (lf 1044936279962452104) (lf 131955220676686) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 12249124504285802430476) (lf 93467883945996) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 140203907735787) (lf 9002857882564526833714) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 2885787659) (lf 92369915805724) (lf 2885787659) (lf 2885787659)) (node (lf 64325255864341) (lf 1135017065582231580) (lf 64325255864341) (lf 64325255864341)) (node (lf 134705007206549) (lf 6936714443421567451156) (lf 134705007206549) (lf 134705007206549)) (lf 139104664330421)) (node (node (lf 114908697043081) (lf 1135030264486920288) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819259563) (lf 8855337969871575646252) (lf 12819259563) (lf 12819259563)) (node (lf 1843297) (lf 114360215797796) (lf 1843297) (lf 1843297)) (lf 139104664527037)) (node (node (lf 15033680016) (lf 15033171996) (lf 15033680016) (lf 15033680016)) (node (lf 1614019) (lf 9372081019704308629600) (lf 1614019) (lf 1614019)) (node (lf 108807456308923179341512744) (lf 1392682) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3350935))) (node (node (node (lf 2483134469) (lf 3506559) (lf 2483134469) (lf 2483134469)) (node (lf 103915460059301) (lf 138555109113976) (lf 103915460059301) (lf 103915460059301)) (node (lf 936862535504150670) (lf 7674674273965792755724) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 62129856913489) (lf 107764488110136) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 24740957921293) (lf 900809546275553310) (lf 24740957921293) (lf 24740957921293)) (node (lf 103916265447573) (lf 1144046255204073500) (lf 103916265447573) (lf 103916265447573)) (node (lf 1777815) (lf 114359142055956) (lf 1777815) (lf 1777815)) (lf 17114783975)) (node (node (lf 117110136283283) (lf 131951059927056) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723839311901) (lf 7822320306140008218676) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876131) (lf 101166076067876) (lf 1876131) (lf 1876131)) (lf 140204511772862)) (node (node (lf 88255274414891845003001860) (lf 139648580960286) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 5302198343) (lf 7231889363602151653384) (lf 5302198343) (lf 5302198343)) (node (lf 136905372803241) (lf 127555295051826) (lf 136905372803241) (lf 136905372803241)) (lf 3391821))) (node (node (node (lf 1006706695) (lf 10940039198) (lf 1006706695) (lf 1006706695)) (node (lf 4228210727) (lf 864783491727163420) (lf 4228210727) (lf 4228210727)) (node (lf 7583965257) (lf 130851279847436) (lf 7583965257) (lf 7583965257)) (node (lf 132506990739664) (lf 7674728344649111994430) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 2080514063) (lf 900814494413422636) (lf 2080514063) (lf 2080514063)) (node (lf 11437260579666500304918) (lf 9297969747952281223198) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 16711950553) (lf 101165002326036) (lf 16711950553) (lf 16711950553)) (lf 136904835801273)) (node (node (lf 2080612379) (lf 7084261372214724771856) (lf 2080612379) (lf 2080612379)) (node (lf 139100905971885) (lf 9372080995515052818484) (lf 139100905971885) (lf 139100905971885)) (node (lf 6778560549) (lf 97867675353126) (lf 6778560549) (lf 6778560549)) (lf 3522833)) (node (node (lf 92370185240710) (lf 116559775957036) (lf 92370185240710) (lf 92370185240710)) (node (lf 114912455614661) (lf 103363220307976) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846282987) (lf 114361826410556) (lf 16846282987) (lf 16846282987)) (lf 3424599))) (node (node (node (lf 9740205152083120300038) (lf 15033172003) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 1482805) (lf 1008905279020367900) (lf 1482805) (lf 1482805)) (node (lf 132505178546321) (lf 6936777490517815869454) (lf 132505178546321) (lf 132505178546321)) (node (lf 68727329169461) (lf 134154378182736) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 927828394254614662) (lf 1008913531800387648) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 106115288703145) (lf 9298275992726942973982) (lf 106115288703145) (lf 106115288703145)) (node (lf 137453719077018) (lf 91270471270436) (lf 137453719077018) (lf 137453719077018)) (lf 17114816747)) (node (node (lf 1288046537603203086) (lf 9298023783451228373008) (lf 1288046537603203086) (lf 1288046537603203086)) (node (lf 17114325151) (lf 9298276011418640646208) (lf 17114325151) (lf 17114325151)) (node (lf 16040927463) (lf 103365233573926) (lf 16040927463) (lf 16040927463)) (lf 3260709)) (node (node (lf 10920940896786378440712) (lf 113262583201856) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 8560262142083443753096) (lf 6272631652368769122316) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132507057823917) (lf 130855843250256) (lf 132507057823917) (lf 132507057823917)) (lf 3178861)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 1053936882281627786) (lf 123159530176596) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 12322785372643846045710) (lf 104463000387596) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 140203907735759) (lf 129754318340146) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 11476770955) (lf 113254932439068) (lf 11476770955) (lf 11476770955)) (node (lf 64324987297813) (lf 1117005965339246620) (lf 64324987297813) (lf 64324987297813)) (node (lf 1098999269854716052) (lf 9002749779680795328532) (lf 1098999269854716052) (lf 1098999269854716052)) (lf 9298276040563618382004)) (node (node (lf 3422724115) (lf 1135043458626453624) (lf 3422724115) (lf 3422724115)) (node (lf 855787295240175770) (lf 8855446056262632734764) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 193520556802128) (lf 134151425392676) (lf 193520556802128) (lf 193520556802128)) (lf 1139548161054703804)) (node (node (lf 303139) (lf 17046683676) (lf 303139) (lf 303139)) (node (lf 5704851525) (lf 7674476113383164837896) (lf 5704851525) (lf 5704851525)) (node (lf 132506789404873) (lf 8707691958588081111082) (lf 132506789404873) (lf 132506789404873)) (lf 3473729))) (node (node (node (lf 9463472261) (lf 89619861569552) (lf 9463472261) (lf 9463472261)) (node (lf 130304812884139) (lf 774706000279355420) (lf 130304812884139) (lf 130304812884139)) (node (lf 1712209) (lf 7231970430594467725324) (lf 1712209) (lf 1712209)) (node (lf 1657386792662171728) (lf 129754720993336) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 3020136461) (lf 1008913529518686238) (lf 3020136461) (lf 3020136461)) (node (lf 134702591025301) (lf 6641584558137745408030) (lf 134702591025301) (lf 134702591025301)) (node (lf 135254427353238) (lf 134150351650836) (lf 135254427353238) (lf 135254427353238)) (lf 13872496543863466164312)) (node (node (lf 116560313360530) (lf 711647907975233552) (lf 116560313360530) (lf 116560313360530)) (node (lf 68723570745373) (lf 8265069185507607035956) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 8707709969688055742500) (lf 1990891) (lf 1990891)) (lf 3162371)) (node (node (lf 125905692598437) (lf 109962437656616) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512007) (lf 104462731952136) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052579048063144) (lf 1458226) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3408207))) (node (node (node (lf 10134560903) (lf 11544059948) (lf 10134560903) (lf 10134560903)) (node (lf 7449436175) (lf 1116985074618007580) (lf 7449436175) (lf 7449436175)) (node (lf 7583965201) (lf 7010429358823966933006) (lf 7583965201) (lf 7583965201)) (node (lf 16846332147) (lf 130854635290686) (lf 16846332147) (lf 16846332147))) (node (node (lf 87420906365067) (lf 1135014320024813612) (lf 87420906365067) (lf 87420906365067)) (node (lf 11437512784544167936022) (lf 8265006123018195828766) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1007709) (lf 8781496937186935144468) (lf 1007709) (lf 1007709)) (lf 9187586568371679461560)) (node (node (lf 10671579275) (lf 6641584550441164013584) (lf 10671579275) (lf 10671579275)) (node (lf 4362592287) (lf 9298059838636526469184) (lf 4362592287) (lf 4362592287)) (node (lf 15638241445) (lf 114360350015526) (lf 15638241445) (lf 15638241445)) (lf 3440925)) (node (node (lf 126455045701766) (lf 138550008840236) (lf 126455045701766) (lf 126455045701766)) (node (lf 128106595147913) (lf 8707745983091911983112) (lf 128106595147913) (lf 128106595147913)) (node (lf 15772246187) (lf 134153036005436) (lf 15772246187) (lf 15772246187)) (lf 3375457))) (node (node (node (lf 110512261111943) (lf 16107044899) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325255864371) (lf 1144013269854748700) (lf 64325255864371) (lf 64325255864371)) (node (lf 1080987069898670224) (lf 8781505941087655018510) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 136905641320629) (lf 134156257230956) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 44531361898505) (lf 1144021520621748288) (lf 44531361898505) (lf 44531361898505)) (node (lf 105565532881064) (lf 8264952085320225423400) (lf 105565532881064) (lf 105565532881064)) (node (lf 8389402717) (lf 9002758795676143108132) (lf 8389402717) (lf 8389402717)) (lf 2072701)) (node (node (lf 10551816850382935736334) (lf 8855364976076177129488) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1441187619047702584) (lf 8855446071655795523656) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16577847527) (lf 114360350015526) (lf 16577847527) (lf 16577847527)) (lf 3359023)) (node (node (lf 101716168335497) (lf 136352327729216) (lf 101716168335497) (lf 101716168335497)) (node (lf 13893197963) (lf 6936714439023520940044) (lf 13893197963) (lf 13893197963)) (node (lf 9298240007368016167084) (lf 130857453863016) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3441009))))) (node (node (node (node (node (lf 90119) (lf 3178869) (lf 90119) (lf 90119)) (node (lf 128104447385737) (lf 123158724870216) (lf 128104447385737) (lf 128104447385737)) (node (lf 7315529741) (lf 91268860657676) (lf 7315529741) (lf 7315529741)) (node (lf 1957999) (lf 1949806) (lf 1957999) (lf 1957999))) (node (node (lf 756683911430455428) (lf 16912449571) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 64324987412517) (lf 1080969471201902620) (lf 64324987412517) (lf 64324987412517)) (node (lf 12544308438262711230532) (lf 9002947934765865107470) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 139104933028053)) (node (node (lf 1225023080250834952) (lf 1144024269602144328) (lf 1225023080250834952) (lf 1225023080250834952)) (node (lf 12819341491) (lf 9298167911833444024360) (lf 12819341491) (lf 12819341491)) (node (lf 1024093) (lf 8707628904894762926116) (lf 1024093) (lf 1024093)) (lf 14020088513050675216444)) (node (node (lf 12819095695) (lf 11274616860) (lf 12819095695) (lf 12819095695)) (node (lf 106115691421881) (lf 9372062995410194464846) (lf 106115691421881) (lf 106115691421881)) (node (lf 9076870068535266164902) (lf 103365502009386) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522869))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 33538124898317) (lf 131956428636256) (lf 33538124898317) (lf 33538124898317)) (node (lf 131405666967751) (lf 130851279847436) (lf 131405666967751) (lf 131405666967751)) (node (lf 1080995317913796814) (lf 8781496956978144444472) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 13624500363) (lf 131954482479132) (lf 13624500363) (lf 13624500363)) (node (lf 101716973740181) (lf 1144030862041055260) (lf 101716973740181) (lf 101716973740181)) (node (lf 729111) (lf 6789167512429386874900) (lf 729111) (lf 729111)) (lf 8523817079)) (node (node (lf 12013723795) (lf 94567664025616) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372394033306) (lf 7379562419573154644020) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 123709823844560) (lf 8707664933691781955620) (lf 123709823844560) (lf 123709823844560)) (lf 2089087)) (node (node (lf 1368227) (lf 109961766567966) (lf 1368227) (lf 1368227)) (node (lf 125908377182341) (lf 81372987424776) (lf 125908377182341) (lf 125908377182341)) (node (lf 136905372803301) (lf 114360618450986) (lf 136905372803301) (lf 136905372803301)) (lf 3293509))) (node (node (node (lf 11074117765) (lf 900827137522073616) (lf 11074117765) (lf 11074117765)) (node (lf 130304812884109) (lf 954849988058529820) (lf 130304812884109) (lf 130304812884109)) (node (lf 53331750412361) (lf 107761535320076) (lf 53331750412361) (lf 53331750412361)) (node (lf 132507192074449) (lf 107764756545596) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 79174300680324) (lf 810740302842593320) (lf 79174300680324) (lf 79174300680324)) (node (lf 9002857885867424759972) (lf 8855211861385427648542) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6510288969) (lf 97866467393556) (lf 6510288969) (lf 6510288969)) (lf 13872496542763149099064)) (node (node (lf 188435) (lf 927820693310242832) (lf 188435) (lf 188435)) (node (lf 16980123837) (lf 9150593965840568942644) (lf 16980123837) (lf 16980123837)) (node (lf 1597603) (lf 8560226089090658467876) (lf 1597603) (lf 1597603)) (lf 3293449)) (node (node (lf 8412526040113757855906) (lf 136350717116456) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 44535120453701) (lf 130851011411976) (lf 44535120453701) (lf 44535120453701)) (node (lf 1925227) (lf 127555697705016) (lf 1925227) (lf 1925227)) (lf 3375445))) (node (node (node (lf 13355835527) (lf 13087801408) (lf 13355835527) (lf 13355835527)) (node (lf 1360147564766478350) (lf 1008900880973791260) (lf 1360147564766478350) (lf 1360147564766478350)) (node (lf 132505178595529) (lf 97866064740366) (lf 132505178595529) (lf 132505178595529)) (node (lf 68727597867123) (lf 129755526299716) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 113810124955787) (lf 1116999922052169780) (lf 113810124955787) (lf 113810124955787)) (node (lf 4362543145) (lf 9150539910550412492830) (lf 4362543145) (lf 4362543145)) (node (lf 1558312547454107674) (lf 7674728321559367811092) (lf 1558312547454107674) (lf 1558312547454107674)) (lf 8523833459)) (node (node (lf 10478020865789331144716) (lf 7084360451406527102992) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 516127) (lf 9150539929242110165056) (lf 516127) (lf 516127)) (node (lf 16443547813) (lf 1359910) (lf 16443547813) (lf 16443547813)) (lf 3408159)) (node (node (lf 31338833174537) (lf 116560312827956) (lf 31338833174537) (lf 31338833174537)) (node (lf 128107132035209) (lf 6789041407241773760524) (lf 128107132035209) (lf 128107132035209)) (node (lf 7584194605) (lf 114362363281476) (lf 7584194605) (lf 7584194605)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3424633) (lf 1138821) (lf 1138821)) (node (lf 1044928033423917192) (lf 139651399532616) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 12249124497688330010636) (lf 6789167508031340363788) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7584211023) (lf 9002839868166017318962) (lf 7584211023) (lf 7584211023))) (node (node (lf 900812294115631238) (lf 17046986878) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 64325524332597) (lf 927851479636181020) (lf 64325524332597) (lf 64325524332597)) (node (lf 134704738771141) (lf 90169885884436) (lf 134704738771141) (lf 134704738771141)) (lf 136905641074869)) (node (node (lf 114908697059465) (lf 1144030866671910996) (lf 114908697059465) (lf 114908697059465)) (node (lf 12685041819) (lf 9371756731943835041836) (lf 12685041819) (lf 12685041819)) (node (lf 16980386013) (lf 103365099356196) (lf 16980386013) (lf 16980386013)) (lf 139105067245757)) (node (node (lf 15101075615) (lf 13422362652) (lf 15101075615) (lf 15101075615)) (node (lf 106115624304824) (lf 9298240000213807661152) (lf 106115624304824) (lf 106115624304824)) (node (lf 62129453998121) (lf 127554758180906) (lf 62129453998121) (lf 62129453998121)) (lf 3522871))) (node (node (node (lf 2483101701) (lf 3408255) (lf 2483101701) (lf 2483101701)) (node (lf 59927477723173) (lf 136355548954736) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532717199) (lf 9002812825677532119052) (lf 131405532717199) (lf 131405532717199)) (node (lf 1974385) (lf 104465953177656) (lf 1974385) (lf 1974385))) (node (node (lf 1946263563) (lf 139651063988252) (lf 1946263563) (lf 1946263563)) (node (lf 99517816152213) (lf 1144037459110920220) (lf 99517816152213) (lf 99517816152213)) (node (lf 1540295949652901910) (lf 101165002326036) (lf 1540295949652901910) (lf 1540295949652901910)) (lf 17114800375)) (node (node (lf 46731190509573) (lf 113259361976336) (lf 46731190509573) (lf 46731190509573)) (node (lf 68723839311925) (lf 9298023803242437673012) (lf 68723839311925) (lf 68723839311925)) (node (lf 1925349) (lf 7010591500505180471332) (lf 1925349) (lf 1925349)) (lf 1720444884563640382)) (node (node (lf 29140078370853) (lf 131951999451166) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 6789149491433807593480) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835899561) (lf 103366038880306) (lf 136904835899561) (lf 136904835899561)) (lf 3424585))) (node (node (node (lf 13221798021) (lf 1144021517400522768) (lf 13221798021) (lf 13221798021)) (node (lf 1062952877763674252) (lf 1134993975837704220) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 53331750412305) (lf 8707908114877520871436) (lf 53331750412305) (lf 53331750412305)) (node (lf 1085498367919587536) (lf 129754989428796) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 94567664820356) (lf 1134999476013858856) (lf 94567664820356) (lf 94567664820356)) (node (lf 3825623079) (lf 7822230222052832739358) (lf 3825623079) (lf 3825623079)) (node (lf 14564368585) (lf 8560117993903508357140) (lf 14564368585) (lf 14564368585)) (lf 136905641238745)) (node (node (lf 10671546503) (lf 1134986279256293392) (lf 10671546503) (lf 10671546503)) (node (lf 106115557138605) (lf 9298239976024551850036) (lf 106115557138605) (lf 106115557138605)) (node (lf 7047258149) (lf 130852890460196) (lf 7047258149) (lf 7047258149)) (lf 3375377)) (node (node (lf 1368103) (lf 105564659515436) (lf 1368103) (lf 1368103)) (node (lf 57729796874249) (lf 7231970428395444469768) (lf 57729796874249) (lf 57729796874249)) (node (lf 16846266603) (lf 1507384) (lf 16846266603) (lf 16846266603)) (lf 3490133))) (node (node (node (lf 1122313) (lf 13826023502) (lf 1122313) (lf 1122313)) (node (lf 16308936883) (lf 900818886352863260) (lf 16308936883) (lf 16308936883)) (node (lf 132505178595473) (lf 114358739402766) (lf 132505178595473) (lf 132505178595473)) (node (lf 68727597867061) (lf 129756331606096) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 927820697673220230) (lf 900827140743299136) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 66524816023605) (lf 9150593953745941037086) (lf 66524816023605) (lf 66524816023605)) (node (lf 2056395) (lf 130851816718356) (lf 2056395) (lf 2056395)) (lf 16980599019)) (node (node (lf 85837127663780156267462668) (lf 9150395787665754980368) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953575583) (lf 9298167925027583557696) (lf 12953575583) (lf 12953575583)) (node (lf 7449944167) (lf 7231970444888118886438) (lf 7449944167) (lf 7449944167)) (lf 3522847)) (node (node (lf 57728185999397) (lf 138550545711156) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560226109437932765320) (lf 6936642381429482881036) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507057873069) (lf 1605700) (lf 132507057873069) (lf 132507057873069)) (lf 3211625)))) (node (node (node (node (lf 1138823) (lf 3539321) (lf 1138823) (lf 1138823)) (node (lf 1400875) (lf 136353267253326) (lf 1400875) (lf 1400875)) (node (lf 43435743043599) (lf 97865930522636) (lf 43435743043599) (lf 43435743043599)) (node (lf 132507192090831) (lf 103366038880306) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 80396297311661228071944203) (lf 107213926793244) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 33538661720085) (lf 1144024264971190300) (lf 33538661720085) (lf 33538661720085)) (node (lf 134704470204565) (lf 7231862348601457147924) (lf 134704470204565) (lf 134704470204565)) (lf 134705544077493)) (node (node (lf 14026940557) (lf 1144037463741677664) (lf 14026940557) (lf 14026940557)) (node (lf 12819259547) (lf 9150485875051465343020) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401323098192) (lf 127554355527716) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 139104664395965)) (node (node (lf 15033958558) (lf 16107044892) (lf 15033958558) (lf 15033958558)) (node (lf 1630403) (lf 9372063014101892137072) (lf 1630403) (lf 1630403)) (node (lf 108807751488355205487591464) (lf 6789203553321033809962) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3375425))) (node (node (node (lf 2483200005) (lf 3539327) (lf 2483200005) (lf 2483200005)) (node (lf 95119232770189) (lf 139654620758136) (lf 95119232770189) (lf 95119232770189)) (node (lf 1071971074416656526) (lf 8707691942095406694412) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 62129722695761) (lf 8707800052675719594040) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1946296333) (lf 900827138461597726) (lf 1946296333) (lf 1946296333)) (node (lf 134702859493557) (lf 1135043453861691420) (lf 134702859493557) (lf 134702859493557)) (node (lf 2023623) (lf 127553281785876) (lf 2023623) (lf 2023623)) (lf 1144050661371822310)) (node (node (lf 117110136283269) (lf 136349106503696) (lf 117110136283269) (lf 117110136283269)) (node (lf 33538661785629) (lf 8265042163909842763828) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 7231970443788607258660) (lf 1925351) (lf 1925351)) (lf 140204511707326)) (node (node (lf 88255274414894044026257412) (lf 94569274638376) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98531217785703672605851654) (lf 97865662087176) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789159081) (lf 129754318340146) (lf 132506789159081) (lf 132506789159081)) (lf 3457357))) (node (node (node (lf 2617319431) (lf 13087522846) (lf 2617319431) (lf 2617319431)) (node (lf 2886000655) (lf 927833887449874460) (lf 2886000655) (lf 2886000655)) (node (lf 5436416017) (lf 6051198666989325418510) (lf 5436416017) (lf 5436416017)) (node (lf 1990771) (lf 8560172060188781084734) (lf 1990771) (lf 1990771))) (node (node (lf 43432789811215) (lf 900827139401121836) (lf 43432789811215) (lf 43432789811215)) (node (lf 11437512784544570687526) (lf 7379562407478526738462) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 16711885001) (lf 7231970434992514236436) (lf 16711885001) (lf 16711885001)) (lf 1121531563521933528)) (node (node (lf 2080595987) (lf 9150296708473952649232) (lf 2080595987) (lf 2080595987)) (node (lf 1135012671898681516) (lf 7600959383852160712768) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 15906709733) (lf 101166210285606) (lf 15906709733) (lf 15906709733)) (lf 3277077)) (node (node (lf 126455112851618) (lf 123156845821996) (lf 126455112851618) (lf 126455112851618)) (node (lf 128106595147973) (lf 7231979435594699227144) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 127555966140476) (lf 16040943819) (lf 16040943819)) (lf 3490135))) (node (node (node (lf 9740205152083120300036) (lf 15033720928) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 33538930286643) (lf 1080962874132037660) (lf 33538930286643) (lf 33538930286643)) (node (lf 132506252353681) (lf 101164599672846) (lf 132506252353681) (lf 132506252353681)) (node (lf 112434676557187077582389300) (lf 129757942218856) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1187857) (lf 1080971125838446656) (lf 1187857) (lf 1187857)) (node (lf 136902151184565) (lf 9372062969021915398174) (lf 136902151184565) (lf 136902151184565)) (node (lf 1810525) (lf 6789149506826970382372) (lf 1810525) (lf 1810525)) (lf 2089211)) (node (node (lf 1288063580369010710) (lf 7600959357463881646096) (lf 1288063580369010710) (lf 1288063580369010710)) (node (lf 139650863194270) (lf 9372081002112122585152) (lf 139650863194270) (lf 139650863194270)) (node (lf 16577798375) (lf 8781505954281794551846) (lf 16577798375) (lf 16577798375)) (lf 3309861)) (node (node (lf 101716168335525) (lf 116561118134336) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 90169349013516) (lf 1663051) (lf 1663051)) (node (lf 139104396091565) (lf 134154378182736) (lf 139104396091565) (lf 139104396091565)) (lf 3285391)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (node (lf 12322920481182758551566) (lf 107761535320076) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 140203773485263) (lf 130853829984306) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 13624254603) (lf 113254932701212) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 1135020364117164060) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1098997070629994644) (lf 90169885884436) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 9150688575524852891828)) (node (node (lf 3422740499) (lf 1144052856904466556) (lf 3422740499) (lf 3422740499)) (node (lf 1126004373065187498) (lf 9150593961442522431532) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 193520556769360) (lf 1343524) (lf 193520556769360) (lf 193520556769360)) (lf 1139548161054572732)) (node (node (lf 319523) (lf 92369580261406) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 76974940848136) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 132506789404841) (lf 9002839863767970807850) (lf 132506789404841) (lf 132506789404841)) (lf 3506497))) (node (node (node (lf 10000343173) (lf 107212047613968) (lf 10000343173) (lf 10000343173)) (node (lf 130303739125901) (lf 810734797835190300) (lf 130303739125901) (lf 130303739125901)) (node (lf 5436465225) (lf 8707709956493916209164) (lf 5436465225) (lf 5436465225)) (node (lf 1657386792662138960) (lf 134152767569976) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 80999653353768227677749252) (lf 1080971123556745246) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915996881045) (lf 7600815249972386922526) (lf 103915996881045) (lf 103915996881045)) (node (lf 1777753) (lf 1212436) (lf 1777753) (lf 1777753)) (lf 13872496543863466164280)) (node (node (lf 954862087049461892) (lf 756683904920027152) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11658900736126696718380) (lf 8855364995867386429492) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 1925315) (lf 9002857874867945439268) (lf 1925315) (lf 1925315)) (lf 3260675)) (node (node (lf 99517145063557) (lf 113260972589096) (lf 99517145063557) (lf 99517145063557)) (node (lf 15503843527) (lf 107761266884616) (lf 15503843527) (lf 15503843527)) (node (lf 8855486620552901755048) (lf 103366441533496) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3440975))) (node (node (node (lf 11208302727) (lf 13087637548) (lf 11208302727) (lf 11208302727)) (node (lf 7449600039) (lf 1134999473395925020) (lf 7449600039) (lf 7449600039)) (node (lf 62128917192777) (lf 9002677718788222386190) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662515) (lf 134153170223166) (lf 16443662515) (lf 16443662515))) (node (node (lf 113809185431691) (lf 954870335466537012) (lf 113809185431691) (lf 113809185431691)) (node (lf 1515577) (lf 9150449838557864919070) (lf 1515577) (lf 1515577)) (node (lf 761883) (lf 9002857866071852417044) (lf 761883) (lf 761883)) (lf 1121531562716496056)) (node (node (lf 1302683) (lf 8264898028930557345808) (lf 1302683) (lf 1302683)) (node (lf 8523358271) (lf 8265069192104676802624) (lf 8523358271) (lf 8523358271)) (node (lf 16443613413) (lf 127554489745446) (lf 16443613413) (lf 16443613413)) (lf 3473693)) (node (node (lf 1384489) (lf 139649520484396) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 114358336749576) (lf 128107132035269) (lf 128107132035269)) (node (lf 9224444023324234301610) (lf 1540156) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408225))) (node (node (node (lf 92918464454789) (lf 16107044931) (lf 92918464454789) (lf 92918464454789)) (node (lf 33538661834789) (lf 900825483422728220) (lf 33538661834789) (lf 33538661834789)) (node (lf 1080987069898621072) (lf 9002866869972572291086) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 139104664576213) (lf 134156391448686) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 44531361882121) (lf 927851487487967304) (lf 44531361882121) (lf 44531361882121)) (node (lf 136352328261812) (lf 9298023796645367906344) (lf 136352328261812) (lf 136352328261812)) (node (lf 6510321693) (lf 91270471270436) (lf 6510321693) (lf 6510321693)) (lf 68727732084797)) (node (node (lf 10671579279) (lf 9298086833846011674640) (lf 10671579279) (lf 10671579279)) (node (lf 1441187619047702584) (lf 9372062992111659581512) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 16040911047) (lf 8781695105466144456742) (lf 16040911047) (lf 16040911047)) (lf 3457327)) (node (node (lf 128105521160359) (lf 138551351017536) (lf 128105521160359) (lf 128105521160359)) (node (lf 1053955576127045770) (lf 8560027917512914272268) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080994218402152620) (lf 1900648) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 3457393))))) (node (node (node (node (node (lf 155659) (lf 3252619) (lf 155659) (lf 155659)) (node (lf 128105521160329) (lf 131954818023496) (lf 128105521160329) (lf 128105521160329)) (node (lf 7315431437) (lf 7231871351402665394188) (lf 7315431437) (lf 7315431437)) (node (lf 7584211047) (lf 1998964) (lf 7584211047) (lf 7584211047))) (node (node (lf 900799099506311300) (lf 16912769148) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 64324987412501) (lf 1116998268757737500) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544200349672429617172) (lf 114358739402766) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 139104933028021)) (node (node (lf 79724190736521) (lf 1008922877850550356) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819341483) (lf 9371954888128416448552) (lf 12819341483) (lf 12819341483)) (node (lf 761885) (lf 93469494558756) (lf 761885) (lf 761885)) (lf 14020088513050138345532)) (node (node (lf 855771350710796430) (lf 11543085084) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575613) (lf 9372081009808703979598) (lf 12953575613) (lf 12953575613)) (node (lf 1908841) (lf 104465013653546) (lf 1908841) (lf 1908841)) (lf 3359031))) (node (node (node (lf 7158066364012550996100) (lf 3539325) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723179) (lf 136354475212896) (lf 59927477723179) (lf 59927477723179)) (node (lf 114912858267791) (lf 134149814779916) (lf 114912858267791) (lf 114912858267791)) (node (lf 1144046262788374734) (lf 9002857885863061717048) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 7453250302387237781643) (lf 136352529055772) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 1080987063388209180) (lf 134702591025331) (lf 134702591025331)) (node (lf 974919) (lf 8707628896098669903892) (lf 974919) (lf 974919)) (lf 991351)) (node (node (lf 12013756563) (lf 98965710602256) (lf 12013756563) (lf 12013756563)) (node (lf 1548349) (lf 7822284277342989189172) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 9002812838871671652388) (lf 843877) (lf 843877)) (lf 1720444884832141422)) (node (node (lf 1400995) (lf 113260301500446) (lf 1400995) (lf 1400995)) (node (lf 1026937276696404162) (lf 90169080578056) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 132506789388489) (lf 129753781469226) (lf 132506789388489) (lf 132506789388489)) (lf 3342661))) (node (node (node (lf 13221601413) (lf 1008913528579162128) (lf 13221601413) (lf 13221601413)) (node (lf 846771849111306380) (lf 1008893184392282140) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 62127843434569) (lf 8781587004781436207116) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057856721) (lf 8560226102284798001212) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 774698310208405636) (lf 1008898686447255592) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 9002857885867424759956) (lf 9150359766565317345310) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 8120967257) (lf 6936804515414115024916) (lf 8120967257) (lf 8120967257)) (lf 136905775554793)) (node (node (lf 253975) (lf 1008885487810871312) (lf 253975) (lf 253975)) (node (lf 12685058221) (lf 9298167918430513791028) (lf 12685058221) (lf 12685058221)) (node (lf 8929278100447367282850) (lf 114360215797796) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3391755)) (node (node (lf 8412490009117514285188) (lf 138549740404776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 57729796874309) (lf 134149546344456) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449976939) (lf 129754720993336) (lf 7449976939) (lf 7449976939)) (lf 3391829))) (node (node (node (lf 11208417415) (lf 13423108168) (lf 11208417415) (lf 11208417415)) (node (lf 1466419) (lf 1080958476085461020) (lf 1466419) (lf 1466419)) (node (lf 114912858284177) (lf 101164599672846) (lf 114912858284177) (lf 114912858284177)) (node (lf 66528306159701) (lf 130855037943876) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 113810124955783) (lf 1135014320561684532) (lf 113810124955783) (lf 113810124955783)) (node (lf 8120705081) (lf 9298113863140357341214) (lf 8120705081) (lf 8120705081)) (node (lf 1810635) (lf 107762072190996) (lf 1810635) (lf 1810635)) (lf 8523833451)) (node (node (lf 10478164980977407000588) (lf 7600869285471334072336) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1040447) (lf 9298113881832055013440) (lf 1040447) (lf 1040447)) (node (lf 15369543845) (lf 97867675353126) (lf 15369543845) (lf 15369543845)) (lf 3440927)) (node (node (lf 57728185999399) (lf 123157382692916) (lf 57728185999399) (lf 57728185999399)) (node (lf 128107668906121) (lf 8781289767206029213708) (lf 128107668906121) (lf 128107668906121)) (node (lf 8389500973) (lf 127556503011396) (lf 8389500973) (lf 8389500973)) (lf 3539297)))) (node (node (node (node (lf 1204357) (lf 3449251) (lf 1204357) (lf 1204357)) (node (lf 8560118005452542083208) (lf 116562057658446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 12249124504285802479628) (lf 6936741460621285212172) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 8523735143) (lf 101167015591986) (lf 8523735143) (lf 8523735143))) (node (node (lf 900812294115631236) (lf 17047249022) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 31339638464533) (lf 1008916274136809500) (lf 31339638464533) (lf 31339638464533)) (node (lf 134704738771093) (lf 6567779561946705330196) (lf 134704738771093) (lf 134704738771093)) (lf 139104664461525)) (node (node (lf 14026940559) (lf 1080987068958376032) (lf 14026940559) (lf 14026940559)) (node (lf 12684976283) (lf 7600959372857044434988) (lf 12684976283) (lf 12684976283)) (node (lf 16980353237) (lf 104464611000356) (lf 16980353237) (lf 16980353237)) (lf 139105067180221)) (node (node (lf 15101075601) (lf 13825064988) (lf 15101075601) (lf 15101075601)) (node (lf 565315) (lf 9298276029010826690656) (lf 565315) (lf 565315)) (node (lf 66527500509225) (lf 129753781469226) (lf 66527500509225) (lf 66527500509225)) (lf 3244349))) (node (node (node (lf 4630585349) (lf 3441023) (lf 4630585349) (lf 4630585349)) (node (lf 59926403915789) (lf 138554572243056) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 97865930522636) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129856946281) (lf 7674728341350577111096) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3020005387) (lf 756694358199435294) (lf 3020005387) (lf 3020005387)) (node (lf 134702322573477) (lf 1117024657037197340) (lf 134702322573477) (lf 134702322573477)) (node (lf 1777863) (lf 103364025614356) (lf 1777863) (lf 1777863)) (lf 16712130791)) (node (node (lf 46732801187861) (lf 116557896908816) (lf 46732801187861) (lf 46732801187861)) (node (lf 35738221912093) (lf 9371810779537410097204) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990885) (lf 8707691955289546227748) (lf 1990885) (lf 1990885)) (lf 14093884496544902529086)) (node (node (lf 88255274414894044227608610) (lf 136350046027806) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1026937276495052932) (lf 8781397851398063046664) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108474212521) (lf 104465550524466) (lf 128108474212521) (lf 128108474212521)) (lf 3457353))) (node (node (node (lf 7231862348606289805445) (lf 1335324) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 8707709974640019669132) (lf 1144001175226662940) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434513) (lf 127552744914956) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507124990160) (lf 130854501072956) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1171471) (lf 1144006675268616232) (lf 1171471) (lf 1171471)) (node (lf 4228325415) (lf 8264952079822667284510) (lf 4228325415) (lf 4228325415)) (node (lf 16711885013) (lf 8707691946493453205524) (lf 16711885013) (lf 16711885013)) (lf 136905641238713)) (node (node (lf 86871553228934) (lf 1143993478645252112) (lf 86871553228934) (lf 86871553228934)) (node (lf 139101174472885) (lf 9372026952319524274228) (lf 139101174472885) (lf 139101174472885)) (node (lf 7852564549) (lf 134151425392676) (lf 7852564549) (lf 7852564549)) (lf 3408145)) (node (node (lf 335911) (lf 109962706092076) (lf 335911) (lf 335911)) (node (lf 99135754527527676485877828) (lf 7674692286165279014920) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906726091) (lf 104466221613116) (lf 15906726091) (lf 15906726091)) (lf 3539285))) (node (node (node (lf 40134926016521) (lf 14228414548) (lf 40134926016521) (lf 40134926016521)) (node (lf 16308920467) (lf 927840484519739420) (lf 16308920467) (lf 16308920467)) (node (lf 132506252353737) (lf 127552879132686) (lf 132506252353737) (lf 132506252353737)) (node (lf 66528306045013) (lf 9003083079038570184784) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 927828394321764490) (lf 927847081589628992) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 66524279119913) (lf 9298167906335885885470) (lf 66524279119913) (lf 66524279119913)) (node (lf 1663131) (lf 134150351650836) (lf 1663131) (lf 1663131)) (lf 2072827)) (node (node (lf 10478164998020038557708) (lf 9371756716550672252944) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 17114341567) (lf 9371954901322555981888) (lf 17114341567) (lf 17114341567)) (node (lf 7047274535) (lf 7674692302657953431590) (lf 7047274535) (lf 7047274535)) (lf 3178789)) (node (node (lf 57727112224777) (lf 139650057355316) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262138234951729288) (lf 7231790286609372577804) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639725) (lf 127557308317776) (lf 139104127639725) (lf 139104127639725)) (lf 3309929)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 11611234443) (lf 138552290541646) (lf 11611234443) (lf 11611234443)) (node (lf 61028197523471) (lf 101164465455116) (lf 61028197523471) (lf 61028197523471)) (node (lf 140203907735783) (lf 107764085456946) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9597722763) (lf 107215269134364) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299813) (lf 954876376337989660) (lf 64325524299813) (lf 64325524299813)) (node (lf 1098999269854716100) (lf 7674584206371291693076) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 9298276040563618513108)) (node (node (lf 14026940553) (lf 1135039060579942512) (lf 14026940553) (lf 14026940553)) (node (lf 12819194011) (lf 8265069181109560524844) (lf 12819194011) (lf 12819194011)) (node (lf 1585320401323098192) (lf 129753378816036) (lf 1585320401323098192) (lf 1585320401323098192)) (lf 139104127525053)) (node (node (lf 123158188507280) (lf 16643981340) (lf 123158188507280) (lf 123158188507280)) (node (lf 1663171) (lf 9372081032898448162936) (lf 1663171) (lf 1663171)) (node (lf 108807751488355205353373736) (lf 9002812842170206535722) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3408193))) (node (node (node (lf 4630683653) (lf 10939924496) (lf 4630683653) (lf 4630683653)) (node (lf 130303739125925) (lf 139654889193596) (lf 130303739125925) (lf 130303739125925)) (node (lf 1071971074416623758) (lf 9002839847275296391180) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 13577312605488510992464) (lf 114361557975096) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 3020038157) (lf 927831144039825438) (lf 3020038157) (lf 3020038157)) (node (lf 101716973625493) (lf 1144050653250650140) (lf 101716973625493) (lf 101716973625493)) (node (lf 1630359) (lf 129752305074196) (lf 1630359) (lf 1630359)) (lf 2039929)) (node (node (lf 98966046916740) (lf 138548129792016) (lf 98966046916740) (lf 98966046916740)) (node (lf 68723570810925) (lf 8855337974269622157364) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 7674692301558441803812) (lf 1990887) (lf 1990887)) (lf 140204243271870)) (node (node (lf 99517413531813) (lf 98967321215016) (lf 99517413531813) (lf 99517413531813)) (node (lf 13893181639) (lf 101164197019656) (lf 13893181639) (lf 13893181639)) (node (lf 136904835670185) (lf 130853829984306) (lf 136904835670185) (lf 136904835670185)) (lf 3490125))) (node (node (node (lf 4764852231) (lf 11275624488) (lf 4764852231) (lf 4764852231)) (node (lf 7449436199) (lf 1008898681950502940) (lf 7449436199) (lf 7449436199)) (node (lf 7584096337) (lf 81373390077966) (lf 7584096337) (lf 7584096337)) (node (lf 7852679219) (lf 107764890763326) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301739535) (lf 1008913530458210348) (lf 5301739535) (lf 5301739535)) (node (lf 11437512784544570687510) (lf 7600923336363444011038) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 1117015867454554312) (lf 7674692292762348781588) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 1121531563521933496)) (node (node (lf 2080595979) (lf 9297870661063897497616) (lf 2080595979) (lf 2080595979)) (node (lf 1564735) (lf 8265042170506912530496) (lf 1564735) (lf 1564735)) (node (lf 16443580645) (lf 103365233573926) (lf 16443580645) (lf 16443580645)) (lf 3375389)) (node (node (lf 1035920284480454790) (lf 131952938975276) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 110514274869385) (lf 8560145008904202862600) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040943787) (lf 129754989428796) (lf 16040943787) (lf 16040943787)) (lf 3391835))) (node (node (node (lf 92918464454791) (lf 15033172035) (lf 92918464454791) (lf 92918464454791)) (node (lf 31339638579237) (lf 1116991671687872540) (lf 31339638579237) (lf 31339638579237)) (node (lf 1008921229322158224) (lf 7674701296663068655630) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 139104933028083) (lf 130857453863016) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 9346855575561) (lf 1116999922857476160) (lf 9346855575561) (lf 9346855575561)) (node (lf 136901614280873) (lf 9372080983420424912926) (lf 136901614280873) (lf 136901614280873)) (node (lf 6510321749) (lf 8560036937906308562980) (lf 6510321749) (lf 6510321749)) (lf 2056435)) (node (node (lf 1288063580369010702) (lf 8855337954478412857360) (lf 1288063580369010702) (lf 1288063580369010702)) (node (lf 1581121) (lf 8265069196502723313736) (lf 1581121) (lf 1581121)) (node (lf 15638257863) (lf 104464745218086) (lf 15638257863) (lf 15638257863)) (lf 3326245)) (node (node (lf 92919941079177) (lf 123158187999296) (lf 92919941079177) (lf 92919941079177)) (node (lf 647243) (lf 6567779557548658819084) (lf 647243) (lf 647243)) (node (lf 139104127590573) (lf 1704016) (lf 139104127590573) (lf 139104127590573)) (lf 3375473)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 33538124898341) (lf 136353669906516) (lf 33538124898341) (lf 33538124898341)) (node (lf 12322920481182758518798) (lf 114358605185036) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 140203773452495) (lf 134152364916786) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 11476787339) (lf 116559171977244) (lf 11476787339) (lf 11476787339)) (node (lf 93091568025198314593222676) (lf 1144027563506122780) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1098999269653250196) (lf 91269397528596) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 9298262528114529304756)) (node (node (lf 10134659219) (lf 9663905808) (lf 10134659219) (lf 10134659219)) (node (lf 1126004373065187482) (lf 9371954890327439704108) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 15101305049) (lf 6789203550022498926628) (lf 15101305049) (lf 15101305049)) (lf 1139548160517701820)) (node (node (lf 352291) (lf 94568603549726) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 78074452492296) (lf 125908377215173) (lf 125908377215173)) (node (lf 136904835915977) (lf 101166478721066) (lf 136904835915977) (lf 136904835915977)) (lf 3522881))) (node (node (node (lf 11074084997) (lf 878288798419763216) (lf 11074084997) (lf 11074084997)) (node (lf 103915460010125) (lf 864777994168942620) (lf 103915460010125) (lf 103915460010125)) (node (lf 6510223439) (lf 103363488743436) (lf 6510223439) (lf 6510223439)) (node (lf 1657386792527921232) (lf 104466221613116) (lf 1657386792527921232) (lf 1657386792527921232))) (node (node (lf 95117487743115) (lf 1134996726899245086) (lf 95117487743115) (lf 95117487743115)) (node (lf 134702859460773) (lf 8264898036627138740254) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288981) (lf 6789203541226405904404) (lf 6510288981) (lf 6510288981)) (lf 13872496543863466033208)) (node (node (lf 954862087049461892) (lf 810727101253779472) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11658900734476825231388) (lf 9150512901047276126260) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1925283) (lf 103365099356196) (lf 1925283) (lf 1925283)) (lf 3293443)) (node (node (lf 99517413499013) (lf 116559507521576) (lf 99517413499013) (lf 99517413499013)) (node (lf 13893165191) (lf 114358336749576) (lf 13893165191) (lf 13893165191)) (node (lf 9150634525732254580904) (lf 104465953177656) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3457359))) (node (node (node (lf 13355786375) (lf 12080930868) (lf 13355786375) (lf 13355786375)) (node (lf 7449403407) (lf 1144006672784883740) (lf 7449403407) (lf 7449403407)) (node (lf 62127843385361) (lf 81373390077966) (lf 62127843385361) (lf 62127843385361)) (node (lf 16577880243) (lf 8781587035567761784900) (lf 16577880243) (lf 16577880243))) (node (node (lf 87420906365063) (lf 1008905283517022260) (lf 87420906365063) (lf 87420906365063)) (node (lf 4362543157) (lf 9298023791147809767454) (lf 4362543157) (lf 4362543157)) (node (lf 1007691) (lf 103364025614356) (lf 1007691) (lf 1007691)) (lf 1121530463204868280)) (node (node (lf 1269907) (lf 9297915697060171284496) (lf 1269907) (lf 1269907)) (node (lf 4362592287) (lf 8855365002464456196160) (lf 4362592287) (lf 4362592287)) (node (lf 15906676933) (lf 129753513033766) (lf 15906676933) (lf 15906676933)) (lf 3490077)) (node (node (lf 31338833174565) (lf 105565196386356) (lf 31338833174565) (lf 31338833174565)) (node (lf 114912455598217) (lf 8781695088973470040072) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941613) (lf 127556100358206) (lf 1941613) (lf 1941613)) (lf 3440993))) (node (node (node (lf 110510650499205) (lf 16107724912) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538661834773) (lf 927847081589604380) (lf 33538661834773) (lf 33538661834773)) (node (lf 1744981) (lf 104463134605326) (lf 1744981) (lf 1744981)) (lf 139104664576181)) (node (node (lf 10035389073414974177288) (lf 954873085252239432) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 136351858458792) (lf 9371900844932887904296) (lf 136351858458792) (lf 136351858458792)) (node (lf 761941) (lf 93469494558756) (lf 761941) (lf 761941)) (lf 68727329366077)) (node (node (lf 12819095707) (lf 9150593946049359642640) (lf 12819095707) (lf 12819095707)) (node (lf 175926223028284) (lf 8265096221399022469198) (lf 175926223028284) (lf 175926223028284)) (node (lf 16040911015) (lf 134151559610406) (lf 16040911015) (lf 16040911015)) (lf 3162419)) (node (node (lf 128104447402121) (lf 139650862661696) (lf 128104447402121) (lf 128104447402121)) (node (lf 7315480589) (lf 8707601870102859120652) (lf 7315480589) (lf 7315480589)) (node (lf 1135039063399415980) (lf 130857722298476) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 3482023))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375481) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 828755251310133384) (lf 136352864600136) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12249124504285802479684) (lf 91268860657676) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 69826572574799) (lf 6936804531906789441586) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 7379454313395251101828) (lf 16912449603) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 33538930286629) (lf 1135012667535654940) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544308438262711230484) (lf 130851414065166) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 136905641205973)) (node (node (lf 9731956877) (lf 1117009268907638868) (lf 9731956877) (lf 9731956877)) (node (lf 12819341467) (lf 8264952087519248678956) (lf 12819341467) (lf 12819341467)) (node (lf 8389369885) (lf 97867541135396) (lf 8389369885) (lf 8389369885)) (lf 14020088509751603462204)) (node (node (lf 12953313425) (lf 12080021532) (lf 12953313425) (lf 12953313425)) (node (lf 12953575609) (lf 9372081013107238862932) (lf 12953575609) (lf 12953575609)) (node (lf 66528037642313) (lf 107763548586026) (lf 66528037642313) (lf 66528037642313)) (lf 3424567))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 59926403964941) (lf 138553498501216) (lf 59926403964941) (lf 59926403964941)) (node (lf 131405666967695) (lf 1146892) (lf 131405666967695) (lf 131405666967695)) (node (lf 1144046262788341966) (lf 103366441533496) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 1155085) (lf 138549404860444) (lf 1155085) (lf 1155085)) (node (lf 103915996995749) (lf 1117015860944044060) (lf 103915996995749) (lf 103915996995749)) (node (lf 581655) (lf 9002776801278559600660) (lf 581655) (lf 581655)) (lf 1040503)) (node (node (lf 801725406134829203) (lf 105562780467216) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 35738221977645) (lf 8265006135112823734324) (lf 35738221977645) (lf 35738221977645)) (node (lf 106994141370981130044981282) (lf 97867541135396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 1720444884832141374)) (node (node (lf 1466531) (lf 116558836432926) (lf 1466531) (lf 1466531)) (node (lf 954873085387358340) (lf 8781388844198808289288) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 132506789388457) (lf 134151828045866) (lf 132506789388457) (lf 132506789388457)) (lf 3342663))) (node (node (node (lf 11074183301) (lf 1080971122617221136) (lf 11074183301) (lf 11074183301)) (node (lf 1062952877763674276) (lf 1080950779503951900) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535523123217) (lf 9002947933666353479692) (lf 44535523123217) (lf 44535523123217)) (node (lf 1085498367919587536) (lf 114361826410556) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 94567664820362) (lf 1008913530189774888) (lf 94567664820362) (lf 94567664820362)) (node (lf 9002857884217955877012) (lf 7379508364282998194206) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 8120901705) (lf 7010591491709087449108) (lf 8120901705) (lf 8120901705)) (lf 136905775554745)) (node (node (lf 188423) (lf 1080943082922541072) (lf 188423) (lf 188423)) (node (lf 16980091061) (lf 9371954894725486215220) (lf 16980091061) (lf 16980091061)) (node (lf 1876069) (lf 8781695104366632828964) (lf 1876069) (lf 1876069)) (lf 3244301)) (node (node (lf 8412526037914533249156) (lf 139649252048936) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 44535120437257) (lf 1114120) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449960491) (lf 130854232637496) (lf 7449960491) (lf 7449960491)) (lf 3424597))) (node (node (node (lf 13356032135) (lf 13423370312) (lf 13356032135) (lf 13356032135)) (node (lf 11289920812058490978322) (lf 1116987273641295900) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 132506252353743) (lf 103363622961166) (lf 132506252353743) (lf 132506252353743)) (node (lf 68727597867109) (lf 134153572876356) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 711647915559436422) (lf 1144013272338382900) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 8120639529) (lf 9371900839435329765406) (lf 8120639529) (lf 8120639529)) (node (lf 2056413) (lf 114359142055956) (lf 2056413) (lf 2056413)) (lf 17114833147)) (node (node (lf 10478164998020038606868) (lf 8264952072126085890064) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 8523341855) (lf 8855446067257749012544) (lf 8523341855) (lf 8523341855)) (node (lf 9003074085041038983332) (lf 7010591501604692099110) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473695)) (node (node (lf 57727112241161) (lf 131953475846196) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262142083443769540) (lf 78074720927756) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 110016824881924623630630956) (lf 129755526299716) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (lf 3162467)))) (node (node (node (node (lf 1335429) (lf 3473785) (lf 1335429) (lf 1335429)) (node (lf 1044936279962468488) (lf 123159127523406) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 12249124504285399777292) (lf 8707628891700623392780) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 8523735119) (lf 8560136024794692288562) (lf 8523735119) (lf 8523735119))) (node (node (lf 1006739467) (lf 107212987154460) (lf 1006739467) (lf 1006739467)) (node (lf 64325255864357) (lf 1117002666804314140) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206597) (lf 6789140490831622602772) (lf 134705007206597) (lf 134705007206597)) (lf 139104664461493)) (node (node (lf 9731940489) (lf 1117015865977405536) (lf 9731940489) (lf 9731940489)) (node (lf 16845873323) (lf 8265042159511796252716) (lf 16845873323) (lf 16845873323)) (node (lf 138553499295956) (lf 107763145932836) (lf 138553499295956) (lf 138553499295956)) (lf 139104664527069)) (node (node (lf 12886196368) (lf 14227767324) (lf 12886196368) (lf 12886196368)) (node (lf 581699) (lf 9372063005305799114848) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 134151828045866) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3277117))) (node (node (node (lf 1409392645) (lf 3473791) (lf 1409392645) (lf 1409392645)) (node (lf 59927477723149) (lf 139654083887216) (lf 59927477723149) (lf 59927477723149)) (node (lf 1071971074416656582) (lf 7231952416195958210572) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 62129856946257) (lf 8707746009480191049784) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 15944059559941) (lf 878307491057238046) (lf 15944059559941) (lf 15944059559941)) (node (lf 103916265447589) (lf 1135039055815114780) (lf 103916265447589) (lf 103916265447589)) (node (lf 2023641) (lf 104463537258516) (lf 2023641) (lf 2023641)) (lf 17114783987)) (node (node (lf 83418980840616371454885892) (lf 123154966773776) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 68723839311917) (lf 7600959377255090946100) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876163) (lf 9002839860469435924516) (lf 1876163) (lf 1876163)) (lf 140204511772910)) (node (node (lf 88255274378863047984037892) (lf 138549069316126) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1630279) (lf 93467615510536) (lf 1630279) (lf 1630279)) (node (lf 136905372803273) (lf 114361155321906) (lf 136905372803273) (lf 136905372803273)) (lf 3375437))) (node (node (node (lf 1105927) (lf 1597468) (lf 1105927) (lf 1105927)) (node (lf 1062952877763625100) (lf 810740295393411100) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6510223433) (lf 129751768203276) (lf 6510223433) (lf 6510223433)) (node (lf 132507124957392) (lf 134153036005436) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1140973579) (lf 810742501865848876) (lf 1140973579) (lf 1140973579)) (node (lf 4228276263) (lf 9150395795362336374814) (lf 4228276263) (lf 4228276263)) (node (lf 15101272265) (lf 9002839851673342902292) (lf 15101272265) (lf 15101272265)) (lf 136905641107641)) (node (node (lf 1269787) (lf 6641539514444890226704) (lf 1269787) (lf 1269787)) (node (lf 139101174472877) (lf 9372062981116543303732) (lf 139101174472877) (lf 139101174472877)) (node (lf 7852564517) (lf 93469628776486) (lf 7852564517) (lf 7852564517)) (lf 3457297)) (node (node (lf 127004935774343) (lf 113261241024556) (lf 127004935774343) (lf 127004935774343)) (node (lf 99135164195684672269221896) (lf 8560136001704948105224) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15906726059) (lf 107764756545596) (lf 15906726059) (lf 15906726059)) (lf 3359063))) (node (node (node (lf 79791760605864921497911300) (lf 14228676692) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1089970077883973778) (lf 954862082686615580) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 123709085524113) (lf 1163278) (lf 123709085524113) (lf 123709085524113)) (node (lf 66528305913909) (lf 130855843250256) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 927828394321764486) (lf 954870336271843392) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 66524816023593) (lf 9150666011339979096094) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056347) (lf 6272640672762163413028) (lf 2056347) (lf 2056347)) (lf 17114816755)) (node (node (lf 1302559) (lf 8855301925681393827856) (lf 1302559) (lf 1302559)) (node (lf 140200686117023) (lf 9298239982621621616704) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449927751) (lf 8560136018197622521894) (lf 7449927751) (lf 7449927751)) (lf 3227941)) (node (node (lf 57728185999369) (lf 109964048269376) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443769480) (lf 81373255860236) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 139104396091621) (lf 129756331606096) (lf 139104396091621) (lf 139104396091621)) (lf 3342697)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 15772000427) (lf 139651802185806) (lf 15772000427) (lf 15772000427)) (node (lf 12322920481182758551622) (lf 103363488743436) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192058063) (lf 114361155321906) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10403029131) (lf 109964249595932) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299797) (lf 1008919572671741980) (lf 64325524299797) (lf 64325524299797)) (node (lf 990910679573102740) (lf 8560027921910960783380) (lf 990910679573102740) (lf 990910679573102740)) (lf 9298276040563618513076)) (node (node (lf 936828446616682632) (lf 1144046259834699888) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16845889707) (lf 8855364991469339918380) (lf 16845889707) (lf 16845889707)) (node (lf 193520556802136) (lf 130852890460196) (lf 193520556802136) (lf 193520556802136)) (lf 1139548161054703836)) (node (node (lf 15033958544) (lf 16912449564) (lf 15033958544) (lf 15033958544)) (node (lf 1613893) (lf 76974940848136) (lf 1613893) (lf 1613893)) (node (lf 136905372803303) (lf 97867943788586) (lf 136905372803303) (lf 136905372803303)) (lf 3440961))) (node (node (node (lf 4630814725) (lf 13087408144) (lf 4630814725) (lf 4630814725)) (node (lf 103915460059277) (lf 756691601501437980) (lf 103915460059277) (lf 103915460059277)) (node (lf 1071970524325265550) (lf 101164465455116) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1657386792662171752) (lf 127555697705016) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 3020005381) (lf 954870333990141982) (lf 3020005381) (lf 3020005381)) (node (lf 134702591025317) (lf 1144052852273938460) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023575) (lf 130851816718356) (lf 2023575) (lf 2023575)) (lf 66528306077753)) (node (node (lf 116558232961156) (lf 139647641436176) (lf 116558232961156) (lf 116558232961156)) (node (lf 68723570810909) (lf 9371846808334429126708) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 8560136017098110894116) (lf 1892547) (lf 1892547)) (lf 1148555360443678910)) (node (node (lf 95119098552453) (lf 105564391079976) (lf 95119098552453) (lf 95119098552453)) (node (lf 15503794375) (lf 103363220307976) (lf 15503794375) (lf 15503794375)) (node (lf 9150666052579048063176) (lf 134152364916786) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3359055))) (node (node (node (lf 9597689991) (lf 13087604776) (lf 9597689991) (lf 9597689991)) (node (lf 4228210703) (lf 1080956277062172700) (lf 4228210703) (lf 4228210703)) (node (lf 6510223377) (lf 6936642382528994508814) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 8560226103384309628990) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301854223) (lf 1080971124496269356) (lf 5301854223) (lf 5301854223)) (node (lf 11437512784544570589206) (lf 7822284265248361283614) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 761931) (lf 8560136008302017871892) (lf 761931) (lf 761931)) (lf 1121531563521802424)) (node (node (lf 10671579283) (lf 9371657637358869921808) (lf 10671579283) (lf 10671579283)) (node (lf 532543) (lf 8855337980866691924032) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 104464745218086) (lf 15638241477) (lf 15638241477)) (lf 3391773)) (node (node (lf 1035920284480454790) (lf 136350985551916) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912455614601) (lf 7674728314962298044424) (lf 114912455614601) (lf 114912455614601)) (node (lf 16846250155) (lf 130854501072956) (lf 16846250155) (lf 16846250155)) (lf 3318163))) (node (node (node (lf 110510650499207) (lf 15033983072) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339638579221) (lf 1135006070465789980) (lf 31339638579221) (lf 31339638579221)) (node (lf 1080978823360086160) (lf 8707718964792682594318) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136905641320661) (lf 130857722298476) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 44531361898509) (lf 1135014321366990912) (lf 44531361898509) (lf 44531361898509)) (node (lf 136902151184553) (lf 7600869298665473605672) (lf 136902151184553) (lf 136902151184553)) (node (lf 794717) (lf 8781397866791225835556) (lf 794717) (lf 794717)) (lf 2056427)) (node (node (lf 1288063580368977934) (lf 8265069165716397735952) (lf 1288063580368977934) (lf 1288063580368977934)) (node (lf 1441187619047702584) (lf 8855365006862502707272) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 15638257831) (lf 8560172046994641551398) (lf 15638257831) (lf 15638257831)) (lf 3457321)) (node (node (lf 128104447402149) (lf 131954281152576) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 6789140486433576091660) (lf 15772278987) (lf 15772278987)) (node (lf 1135039063399416036) (lf 129757942218856) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3408241)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 138552693194836) (lf 24741897609229) (lf 24741897609229)) (node (lf 12322920480632667160590) (lf 127552744914956) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 9372026984762366017742) (lf 7010609525898806263864) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13624270987) (lf 116561319460892) (lf 13624270987) (lf 13624270987)) (node (lf 103916265447603) (lf 1008922871206674460) (lf 103916265447603) (lf 103916265447603)) (node (lf 729159) (lf 93468420816916) (lf 729159) (lf 729159)) (lf 9298276040562678857908)) (node (node (lf 10403094675) (lf 86871082516496) (lf 10403094675) (lf 10403094675)) (node (lf 1126004373065121946) (lf 9150666019036560490540) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 15101305041) (lf 6936777502612443775012) (lf 15101305041) (lf 15101305041)) (lf 9335178535360133824700)) (node (node (lf 417827) (lf 98966650126366) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 78074452492296) (lf 117111478853765) (lf 117111478853765)) (node (lf 136904835915945) (lf 8707709972986590625834) (lf 136904835915945) (lf 136904835915945)) (lf 3547567))) (node (node (node (lf 13221568645) (lf 864780748316999696) (lf 13221568645) (lf 13221568645)) (node (lf 130304812884133) (lf 900806791724777500) (lf 130304812884133) (lf 130304812884133)) (node (lf 7583965263) (lf 104463000387596) (lf 7583965263) (lf 7583965263)) (node (lf 132507192107241) (lf 7674728343549600366652) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95117487743109) (lf 1135014319085289502) (lf 95117487743109) (lf 95117487743109)) (node (lf 134702322458773) (lf 9371702681051725103134) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385289) (lf 6936777493816350752788) (lf 5973385289) (lf 5973385289)) (lf 113643491687329514818043960)) (node (node (lf 116560313360516) (lf 864770297587531792) (lf 116560313360516) (lf 116560313360516)) (node (lf 12953559221) (lf 9371873829932193398836) (lf 12953559221) (lf 12953559221)) (node (lf 1990851) (lf 104464611000356) (lf 1990851) (lf 1990851)) (lf 3326211)) (node (node (lf 125906229502117) (lf 123156577386536) (lf 125906229502117) (lf 125906229502117)) (node (lf 8486430125394151096454) (lf 127552476479496) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150666052579047833768) (lf 107764488110136) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3490127))) (node (node (node (lf 10134610055) (lf 13087703092) (lf 10134610055) (lf 10134610055)) (node (lf 7449600015) (lf 810742494416699420) (lf 7449600015) (lf 7449600015)) (node (lf 62128917192721) (lf 90169483231246) (lf 62128917192721) (lf 62128917192721)) (node (lf 1126035163149394098) (lf 114362363281476) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 113809185431687) (lf 1008913530995081268) (lf 113809185431687) (lf 113809185431687)) (node (lf 3825639465) (lf 9371810767442782191646) (lf 3825639465) (lf 3825639465)) (node (lf 614427) (lf 9002866873271107174420) (lf 614427) (lf 614427)) (lf 2056315)) (node (node (lf 1269899) (lf 6641602564839673528336) (lf 1269899) (lf 1269899)) (node (lf 8523358271) (lf 9298086860234290741312) (lf 8523358271) (lf 8523358271)) (node (lf 15906676901) (lf 130853024677926) (lf 15906676901) (lf 15906676901)) (lf 3522845)) (node (node (lf 22542605918217) (lf 109963242962996) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906181) (lf 130851011411976) (lf 128107668906181) (lf 128107668906181)) (node (lf 8389533805) (lf 134153170223166) (lf 8389533805) (lf 8389533805)) (lf 3473761))) (node (node (node (lf 110512261111941) (lf 16644333688) (lf 110512261111941) (lf 110512261111941)) (node (lf 64325524299827) (lf 954868679756480540) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610181) (lf 7674728318260832927758) (lf 64327403610181) (lf 64327403610181)) (lf 134706483601589)) (node (node (lf 1225023080250851340) (lf 1008916280780783688) (lf 1225023080250851340) (lf 1225023080250851340)) (node (lf 136352328261800) (lf 8855446054063609479208) (lf 136352328261800) (lf 136352328261800)) (node (lf 8389369941) (lf 6789167521225479897124) (lf 8389369941) (lf 8389369941)) (lf 14020088513050675347548)) (node (node (lf 10671546511) (lf 9371954874934276915216) (lf 10671546511) (lf 10671546511)) (node (lf 175926223028280) (lf 8855446074954330406990) (lf 175926223028280) (lf 175926223028280)) (node (lf 16577781927) (lf 97867943788586) (lf 16577781927) (lf 16577781927)) (lf 3309875)) (node (node (lf 101716168319113) (lf 113263120072776) (lf 101716168319113) (lf 101716168319113)) (node (lf 7315529797) (lf 9002749775282748817420) (lf 7315529797) (lf 7315529797)) (node (lf 1135037413930598572) (lf 134156257230956) (lf 1135037413930598572) (lf 1135037413930598572)) (lf 3506545))))))
set_option maxRecDepth 524288 in
private def p38379 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3fee27d85169ff31c9c7cb851682370b4c16b811b04cd3fde2638ff58b0e1b027bfc3691efd144e261845b0a253fce23584349f9f0d0c7e74ff18d4e3f8a7d0c5e90dd61c5a79bc1671e6e3e827f7c1671e6e209a7ebc6e11fae3a227f6c50d09313fae41488271f193fa63c9879b10521f8c3b087e11f6605ca7f3c3610c120df43c988290ec2209c0b984a90e553f96304863a8ed71e7c3b54fe386ca1c9a7f0c4ef0e353f7e14a8d269fbb20343c34fdb8bbe39e27ecc6ad0d5215127ebce9d1f113d167a281729fab207440d87049fa71b841988f829fa3142c7e7c6ed0e353f363c9879b10521f8c3b087e102e6136c28b4fcb86523d1a7c1c35b1f063e327a0cf41104d3f2630c842e9f4b3e943b046ef8de21bbc2a24fc7808204d47e2c01b01913e6e377865e8ed31da47cd837c9f871bcc1b887369f8303842184fbf8f363d440ba4fbd8fc61f8278dc5c90c7e3c6a7ddc5011e753ee61498cba811b052c1dc84b88117022c004808c9f6f142c38d4f598b463d62760c5710aa63b027dac0d102ed3ece25185169f6319e434485449f5f1aac33a86810dce3eb63978fab8c2218542a24fa99d1a1f647d3c8290ec23a227d2c8290fb13e8e28b87d910523e863b088271ed13dae2838f6a8f171e7c3c54f9f9d1a0dec7cec7e11f371f8c3cd4f9989a616bc36d4f978fb23e5641488269f2716bc3284f918dc23a343ec8829104e3e227c7c6e11f1b1a9c1ad87269f1704b47b94f898d4e0d9c3934f6b86c23daa7c3c5af0c9d3e163938f83904e20a47c0c79306f53dfe30487289efb1a9c1ad8f6c9ef71a9c7b64f79876a0fba7bbc81d10353dd63e287a9903a1ea23e3c80d0f8d3dce2808f6e9ee302cc0b64f6f897a121c2ca8e8c9edb1b8479e8727103620744154f6b8dc23cf440d881d0ec620ac7b4ceab02e53d9e3b088290fb2145a7b2c6f30d563d8e1b687309ec31f1440e87629ebf121c3e3880d0eb2059a7aec5710e5d3d6e38185171d673acc40d4f598d56165c2a286f10c221cba7abc4e10e053d5633087029ea719d434085449ea31f8c3b44757903a1d5a7a7c4b70dad3d3603581009e971af47a4c7e10fc620427a3c3591d263d161bd8f438ec23d0641487929e7f1aac3984f3d8dc21c0a79dc1511d26059c79cc7611e6f20a43aa4f358d563cce3458f31899a1b5a0d7c037035d3cbe1fc8ea49e5b02643004f2b8b0215fc25c4f298baa1882793cf0d0cb6008c2a241d7834616040eb4f2580820322791c5e70ed93c8615883009e3f154c2dc4f1d8aaa16e278dc5530bf51fc612187f09df715dc77d40cb8e22156c2ff40c7818e002c06548058afa175440281d89e33158434b405f81ce017c25c47ad895a12bc3d6478f8fe61e3a78bc5710c413c5628484989e27134c2da86d89e23027410c47f1808203243f883529e1f3a140644f0d834e0a9432d826e8f471f5c3d14f0b876e0fba784c71106a5171631685c49e0f0e34240839a9e0b18ac2fb4f03899612e2780c5550b753bfe024849302790f4e1e985ba9d8318fc2dd41d780ce075a36ec0491d811b5636a84af0db93bf60af815d00493bee03081d89df314e431047398e72001a77bc15d06391fc638a870d1d091df60d08047057607222f3c8150ef917162e2856b0bce149c3f888150fcd1c6638c84e70e410eb61c883ac9deb019c25c4ef38ae216ea778c5710b713bbe0d0804b0aca071a776c39300c610b42bd83be9dd717dc774c5cb0b9a13c2773c1a10ac6196c0e4800d04dd3b9632d86969dc7173c10c4ee18722012c2b283a887570e44025856507553b7e266849a9dbb173c2fd4805802608623a4c7d70e911e863a388050f413b6e0d0804b0aca07123b7c8050edd18062ea82188bfb17f429586009db31d2c76bc8290ec13b562ab85b69cd3157438b40ef89561d9440687d081db03b400980ee92f3196c156869a92eb0a9417d497392e6114c228843b12f125ce7348975087e25ca734c45908822dda66bc4510b0e39a264bccd7192e0a5c69b4cd7852a0a6466b4ed3841e081c2ac85b69da3028c2784ecf8cb6155434a4ecd8a8a185c2fd4ecb8b9218a2764c6a30d8233be1bf880b101a1e5a3d6c5210e5e13ac21745c18ffa1eb22dfc9a31356161c4d643df8b8214a42df419d899212e20cdc19b0332067467743d387be0f4c25c4ec78baa188a2ebc5d704313b161908ec38dee1bd42a241599d3606140ac802487e30edc1dc81d887d70fc425683ea9d830e442498561075917462e985d109e13afe1fb84f10ba210da75ec0d5134916563ed8593903a1f12292c5950a4a164a75dc15901493ae63e3880d0eb13ade27d81650a2a3ad63ab8eb3903a1f6a758c32905d60dda3dfc3f508111d063a087be9d5f133c2308ea51d5b13942914ea9899e11841da8ea51d520fbc1fb85710b661882755c4a90e4d3aa62308ea7876a10d2752c3b508c210c2751c6f30e653a86376871e8c4f2ea45da81e5177d189631385330c493a7e3938e9d8ed21f8c418431b8bb213c218cc31b09de0c6274dc14902ae061274cc5550b6d3a5e22c8e95816603fa749c1511d1d3a462f685f50a893a3e1ac8e889d1b12f427a85169d1727e416e89e89d1305140b94e8789ee115c2044e85812e026c2784e838a7a14ac02381c89d0304841374e7f833206ba73ec0410185) (ReplayFast.packedGroup 6 0x138a049c81d01251e4640e87b08ef320a43bc43b38f220eca3d3c7910fdd1e963c887a48e871f5c3a147538fe61d4a293c8150a4d1ce640a87388a4f1f9c29347458fd2149a271c7d509c512ae3e884aa8e7f1f4c25543b38f4e0eca049c7450125001e39f80068e771cec00350fb854a196c091826e9df7068c77d4f11834a3c42796c1a51e5925e62b189789dcf0ab477343f183460fc287cc57d1d8d175e0d285d6839306840e441c78342071a1d2c3910749070e0d081c2838b06840e241c1834207020ecc1a303b107560d181d483a7068c0e941d1834607421fdc39507f50e9e1c883a687530e441d443bf87260efa10cc1a5043109be0d3826e9d03069c74050f78dce3cfa7cdc6af1f3543d61db84b8a1e711542ef8e6aa1e305c4877c4df083143b61da846507dd43ae26990e98b5e1b4a815d02b0d792eae0e68baaa1cf04540454f5d8d623d72872c5e920511c862f7868f0e41438e1da84b8a1c30a4414c8d28a1a719c486950df90461ed63f187b4a1bb1f2c41150db8cc21b523d4c3b10f7e0f3c3d487b08f8b12fc28b87db103a1f1481750d98dae1b6c33c8f58a1af3dd41e650d58b124222869c507066e3d7a868c1512001433e17390cd8d4a1af2865c369208143262ef86fea18f054480550458d461b8428383370cd6411438150c590121ae2861c3651ff1430615882f8a17f1a1436b50bd87ae022a85dcf4106fd42e63c9837ca16f1bac3748544a16b07346a947ab901a1eaa848d0910da942ce2a28f530d521b4a856c5ef21591d7e3cf875ea15b17a42a2507586ae0dfa7e5c50b20413f063608807104f20a441387269f470b8c1c04eb19e921b0258fcfa3094612848204b13876a11947e048d1816605a23c2c7851f962344285816f09a2063c2918469021a31bc06b89ce91a712541ce85fa91a323444d989cb215a1e147e5850b02de41d426783df1d622c4c58f858b11a53ac64688fcb0f0a05bc28589cb20ea133c75850758a46063c23789d71d630f7c4d990ad214e2c442c688d385fe370a468c9b3139642b43c28fcb0a1605bc3769021216212bc25d84c921663ac41a3871b0e3a19f434789d713b61cbc17f863f1b86163446988d11f553ac61ae89d713923ac43ca881d0f8a41d44e850b39f961e140b7850b216212ec81089b3139642b44eb83611d9216344e650b18a4642be239818ea15b0bbc4eb50ab8eae1e523c3c765101a1e1c82f50a98b9240a2853c5891bf542960598102a1470e6473050a18f6e1d2a84fc50520993f2e7e589d2a12704a47f6c4cd1fd93f2e3c289cb212626cc7e5909f097a27444e4850d21053c6e78d8718a13f1e1474789caa13b06841614f5f825a3d7a747c4fb02a23a3a84dd09b0da53d9e35586d69d1f3d9c7474fcb85d23f2a84dc63f06061c6284cc12d02cd422e161908b0589425e142827f02cd424e84989d28e7b001c3eb873ca12b0b8c1bf5093a126275a3b0c7d910521d847494601834a1802849c785139626cc177835d204d424631f8718a11f0d9c744508d8252121a845c0470389422635282e70d81421e27d8151200a421626285169ee30ed47e4474d8eae1d325d6c5051ee11e165d687848f971f8c3e550818166309a3a8c79f0ea12eb628589b313964204841908505d227225d3cbdd174e07845d647b790521eda842d0810a16420c17c8dcaa1071bb41a386850e3542064e589b305c60bfc6e5507d8d4641f2771c1a51dc541fe1b2905ea0fb182431d872b1f673e543fa47858f0a26723f0c6d31f363d623c2c785068e1f844e48fb313a541ee8168792a0f3138426c81669f67272c4d982e90dda41e479f8fb313b541e61748fb306e2276a16bc4a309420b5a83bc4c120eb04b43378501090d41ce059844101fd41c63ce83808fc31e144e58347064a26cc4e489d313ae0ba43f04f9d9ffa3e7475847e19ffa1f843f1879b07011fee3fe87fa9e9f12c47a7506f8d5a165c369506989721b4c2d783be8f0b1e14834899ca0db1624360506b83be2ed2834c9cb0dda0dc479f815b063a069c18f82ff13660b8c1ab81cd1ace2014751478593b61e144e5506786be0dfa7f6c6831fd91e164e9878513653ece1ad8fb28f0b13ec171835b0f09419612e8c6e9f6713ec3c2c6a7039a0dfc3c9879b10521f8c3c287e11f660b5a831c36520c1189e6ad81ef0c4d41860e68d56a0bf073416b505d88c63a9a813d0271ff91dee3fe877aa08b1af440dd0451035416e0688fbf9f7e0df282ccf770f29415e81986bca0ab198438d50538dc23d6a828c133026200927adc3370cd63d6a827c50d0e3d41360598164a09719ec2a25049898a3a343378f4aa08f0ca41bd4ff989f21b847fc5045903a2022821c75d0fc6208a820ce9f02e540fe27384e9063940f63348486a07705cc81ccf4306fd40de21380eca06b3d041be50338b262022818c6a31ed93d6e26284f91eb540be1cc8482a05b20a43c2502b9f2a201a3e7c8290f9e12aa814c6af0d621512813cf9d06fd40962708f88a047198435e502188da407e26785228f3b1e7c3ce501d905e1ef63fe87bca03719847e750198bbe02cc20650178dce1cc280ac34d20271a44286871aa0230d5c1bd500f8a163f3a806c1512011402e1b38fd6a01313ec803c517200b1f64801c8290ec240061b18e889fff19ac35e4ffd898a)) (q (ReplayFast.packedGroup 6 0x40662a987189f23272c209898524563e440c389d30a0218ac74687db0b2640942438129025a27241a6868505e60b2438c855f20314096315866112460d0c80c87190abe154c06386d501660bcc61e8c01052a272280cc6ed0686056c1b5831f1dba1c627c8c9d3133a3a343ec8f951dae409492286ab13b5104e4c284131f2227444e589d313b23a343ed8f770f2214044ce89d7030e19a4491845f2192137480c456b8ad6149a7c8d22b1396274c4ec8f652186276a209d22b130a05bc0c88f9113a214044e989d913ae19a489c8e8d072e1f643ed87dd0f22164c7bb87b1090e3b5c0a881450d4a433c0b887cf0d7226cc2c28587139a02041f5843908ca273c20985df081a05843834f9193a2272c4e98f9113b149a61a6838aa1231b9c7d786ab21ee1cbc1c383852121499e04c8218a4cb45943ec5263807e0eb2930c39509e1497e19f838aa4bb0d541c5525b9f7a3a3292ccf491d19495e330902e9f6b0da47da46598cb2196c18e525589ea1452929cfa51d19494674e872aa46b1b9c35590f70e5e0e1c1c28f670db61c7434086750ae248d2861c6a72185493e2c2863a9f233e447b289daa49b0e6471f524b8ae21bba7f8c6e11fe1492625b8184a48f0d8c7da5245a04a276c1b69016a0db41b44d952438bb2028c10c52418f123f747a8923f905a409291ec04303910ece2d085ad0a89001e1d98006a4771c742ad901721521cca91cc55b0d3548de2ad92358b921512919c6f3063920a67ca8828a36f034c8db841aa46316d436d522f82de0642916c0d301f948ae4e884bd13a51e963d28774a45337ac2408cbaa44f187430d8544a44b1cbc398860306aa484e909841ca4470544847522182a205ca90fc3bf097148760968cdca437034c3f55219890644bc208521789fa1efc8978482a42b120c819d0330d71484e3e0876b02e9484634c8671025a483e19b8cdaa41b1d5476b87b7241746f40b852098a16420a903c399188148162aa8e99240714d434b52018ac20e928ffc5b308da0fba8fec7cd0ebe41328fdc76b102547e68f391f79d6a145a8fac81123e73ef428b51f18cb21a5a8f7c7b10d7947b61da842ea19b0b84866511f8eae3ddc88f51eb89ba10328f4c7b10f5643fa8f3c15102cd47967de8518a1cb17bc87251e3808a0e9a8f0c3b121c144ae27a84bd089e0e6489551df81be00928eec06103b1476e2c69088a3b3035420c51d78dda0d1c38f51d58d561b6a86cc6ab21b1474e0838430a3a33e9428a51cf8dce4736355872ea3970e6424251c9816631028e3c6a7224147162d58544a38715941d650498d4a41228e0c2c11d9e0b228dfc7bd0fbd46f62538418a37710f487051b98b0a1ae28dbc4df02e146d61da8478a36717242fd51b180b608228d7c3970cc212528d6c75702c945c60599170a35716c436a51a98f7a20bc39551a7a0ae121a8d2c0450751468e20b901d0e49468604a80c4a33f118c8a6519d8b620bd436a519b881a137437f51998cc2120a8cbc3970252125a8cac0d501f9464e20691918f661d6a8c7c5b50b560ea28c6c6ed0e2d462e02b8084a2ff17f406385df22fd46261b89180a30f02148c2c0150269460e34582f50dad46063798730a2ff02cc627517d8e621cbc1aa860302ee106c8bdc7bd0ecd45e637684f0a11b198484651778dc21c928bac4a90d7945ce2858522a2e314143ab879102ca45be26f8408a2d71edc7ca916aa2db41dc3379056a2d7105c8b4c4dd0e49459e2708726a2cb3b5c7ca9025a04a423a8b1c54522c30fdc309842ea2bf1b848aec6a30e493a7e06883691d3e05da8adc03b01093f8e7ca8fe2a2b3006c09a51578a6a1a527bacf750905455604e8600a1e31d943dd90f0a2a7177431c51518d461c9a8a7c60f0e5510ae2e8842b07f545361da8430a29741bc85b871aa2931a8c7fc47eb876210623a2c7450fd5451e01f83a6a28b12d42185143812a03228a0c4d10a4544fe2568522a27b0764105513b82b6061289cc4f50cd23a342ca8482a26f1c3427851358102134c2da90eca267407420b513187321214203912f8f661f22896c41d203a1ca2895c4850b261f6c28a50d789fa0e6486b8484a253105c31a91278e821ffa892c1490049448e35191218dc21c9a88fd0790e0544762ef86388d3f15841d446998d3e14b434c511b8a9639fa88cc5150b2a121a88bc149024d44562be81d8a227127477082c8a223177438c510f8dce1cca886c6090e55442e2ab83a8a1ff43fc35c51098a12132429150cb8d461b8486551078bbe18d2882c3f50831440e0258565039144067a4851aa1ff12941e650fd8dce1cba870c3f5082d41fe26686d5092a12642d58f6e9ee312cc36d4f6f80920ea27b5c6830da93d7e30483650e553c9e30384169d9b16d41f548298dc23dfa40ec5570749205e3f7864e902b0ed41f3480d807e202e2ae83a8900b00ec01f84968ffb017425c47f3880e105c3db87ae8fdf172476647e98a023d7a3f3c6a720fd1f8e27a8f6e8faf0cc47b547d5834e3c9a3e9c29721c11f462318f70835f15440d7479f84860322133c1a51009067e0cf826687370e341cd41ad833206b20d9c199036506c60cc81b08f071e7c3c1473f8fc61cfa3aec7e30eb91d1640b87448f671ff43d9474f8ffa1d3a3bbc7fd0eed12ae40684aa8f63203440544e3903a) (q (ReplayFast.packedGroup 6 0x1ac43578e910e32145c3308f4aa2db0bdc1789239202e13a435886af0dce17cc38c869b0b4e158c328916d2572091c105811301324b4601c80c2a5230fd420d51a786ea04fc1998ddaa2db076400a826f0639423e822900f0f020bdc17882db254219bc280812d234e33b435090170d31411680782f10d4a4a8416d908f2522287c8228a20a11f1a9495082db211e28644d384fb030e145c49687db0fba1d5c3c887b10d7a198438c85dd08ae02cc20684df1d6e0a5c0b4508f8d4a4a8416d916ca09b1c640068f0ca01f1e0417b82f105b60e241c3818b209a4b64807908f0d4a4b5c4d3508fa09a423c96a869925024b4496dca1f066e393a968c6a525a14b5e260916ca3fb04b48d351ef8be61c72847d04d02a2063496b8a21126e140483b812d23f9403e96c82db05e20bdc3c08389070e41340c592db1302403c37c866b0d3226641b38e5aa01f1a948078997131e266428584c1211e3f3a807c6610cde403a847c6ed0e3a156c34d865b063a053c84791ef0ec94b6e96c82f105ee1e041c48387209a062c96a8699132e260433583631cb547fe26791fea5b30b6c17882f70f020e241c3904d031a062c4cf89250d4a4b6492387650ece3f743bd8ea3028a180c1b180d105aa0984132821306314b664f692d786ce378296ac50b2471483e0ae826ea09b27a40c6818b25a6483c2859239132a28744d689330a02054451992230ec61d5c8265239a02e1b9c357871b24721c72907d2d30d3226549078a1ca5a726540968a1ca24b052c8924f2788a20fd41d88f26a41f28c4338920ea5a31304948c501025a4a42967c4c1098e2802807d00f15414b36267846f07dd4b2e1b78730a5930dbc2578730a58f19a482b52c588de020426783ee966f2d342c38b36a58717cc38c5057a0ae120a960c5390bf54afe1fd84f099bf19c466f521989fa0e6490c478185e204e214dc4870f020a6a3a3c76f0e8d4af62f28704a57716cc23883eaa57317cc12752b7a56e4ae46c1822918114ae610e821f182d4ade6858bf3044633f295ac21d04423752959c11d02994ac66ec8c250446363a957c047255b158c0e44e598c12396283ec58720f94a8626292a0a55717cc12352a989b2145a953c72b254b3e5c28a52a3828a26b2950c4c114314a7e2ba857309714a763c8840ca033155480c5285843a36427efd285253a3f7c709529d84fe0a0c69e52859a9a4a147274827904e145294dc55f0482072294cc66f09fa469a86ed0dd1e794a5e335902b8dc240ac39352958d7a4a4e7a48514a523469c948866f13d54a4633491a6a51f196c740528d80160862945c399242d4a2611d8ee2a50f136c26c9040a50b09ec70e5283842e15123c5c78b10651e063e58780a50319bc3358a1ea4fb117c28c51f789f613148fb527986b205147e6837a827f04fc4e8526f8b5e0bcc7cc86d509661a241f79257a4c60f9a848c7310e661abc8728fab08271a3c38c413f882626144e58501027e06340c589d5133a49bc4ec909124ae276a93ac0b30732310a92bcfcb139a12fc285885b10b214040a292230d4e1d8c3b2859309560ebc1d889cf08ce45044eb907713920d3439092570e361c6427586e924f14246285818b133a0634491885b10b21b9c84889d724ea1984337871b069a2722937c9230a0249bc4eb866924eb1a942608145248e1d8c3b285930f6212ac24183af072e0e644e684cf08da0f9c2c285b30d7e0b9c4d95247828a491a937c14502a214047b289db0dc20d9c91186a70ec61d947a884e310620fcc1fa872d139e180c233842f075e0ed425584bf139948ae3ab8168988f0d8c0688c7c827f261420989cb24de04fc4ea4827904e1f6209fd22b13a60d0c09f89db188e19849299223133a061c491927513921bb41b5815b063a0a941c552758a0204b493a4c47827e276c28087190bba3a343ec87db1dae1d5c3c89223133a061c49180c708ae02cc208840d0732137c1fa89cd02ca273c2408463188d04fe1a1885910b642444eb86e7027e1abc872871924fa18647d589cf0d1e10f44e4925524ff165483b527d86da1cca93dcfa524a904fe37390170e5e0dbc30c899d139e051421e83f501ae45f209cc13f001a04e293cc7ef085d49de1b5838aa4eb121c2c987db08ae1452937d22b24de274c86189d8a4e719a435e527189a616bc1f3526fa45626144e589d313b2276c7b289d70cd23a343ed87dd0b261ec41b6907713921a9419f86bd24db0b6c1c5526b8aee0762922c2db235548ee8d589b2a197054486544138826274291ac6e706860db491d8fce9f23002c04244139396104c4c2818b133a3e444ed917fa4463d44418917ea2231984888517f86ce1a9c8865131897e44c27c8c18b1f2226740c6885b10b243244eb86a5098214048bf89c9025a19bc17091a6a2ff1a9437381511246142c1a6871b0e3a198434785dd22fe273422e85870d72201c4078ed70ff63a2431a83550c061cca8bfc9230c56133c29180c70bf6118405985c9139e182c62850c98a1643227b0c1731ec2121a864c4d124693e460c689231f222762836cf770e053e46315917e882727447c88413245626144e590c913a6275c74686a50fb61f742c987b120ee2724836836b24d144e604e8024a19f01e401250c993a63a343ec8ed721a22672836c2db05e241b2812c6850da9) (ReplayFast.packedGroup 6 0x4cde1f982fca45748ac3b152d3a3a205c235fc4af0dce14343c186be9cd336e46e5827904ee09d47028cbb255e346a3c1c50d0d1a39a424a46bfa5a6007c35f429da0ee04b43e6878305394cc61418ceca5274a4c36052d38a1a1b9c814868d25a61c5a996c1e719e13ac626285891d62145a8eecd7f1b66088468346bf895e408c8ee902900321afa97ad2f5265a34941488c8ca65b0a3c1468cc0a5eb382c65e82991a394b4e25792fb092a15748ee52c99826087c68351dd8042008c81451ad81c2188a842c55f0385408e0078011205105b62be91dc82c7058c26d816c9fc7115c22a89308d7f04d40128391092d0fce35f92f505e20bdc4f484c5235a267c81189eb09f23f8c4f6836f07e6139c27492cb130e061c25b8517124a06143f28457016603343a880fe87e746b4178899f1fc627b41b786bf25ea408c4f584f905ee27a435284c510be21743c082db07e6279c99885a725a614543ec87dd0f6e1ec435e8661210a157424a86f32591421632486510c0618644f0929107ea035420b8925076211c44ef43f389f2131499687db0fba1e443d886bd1fee19844ef84cb092a0e5c22a85df080e10441f983f513c22c4c49280b3130d3f8e17882f713d2408c4f586a50dc242147f187d8a10b0bc481189eb0d7e4bd427c82f7210a27a2811c7810a1a1afc97a82f105ee27a426282db130e13ec8118516a66b14342f7868d0e2d4cce20d84d70a294cc699887330e6a1ac437753318c22185481486ef25954cbe27b932d88aa1452995c0e501c60092994c09501854c9e04c80c28e8b194421386488b231d142c8532589ee145a991c1a30342082a990c04709394c7e023804b092d4c7629b853b0c454c6e298800f0a8204d434b8498a61f14ac311523583b21ac42be8736a35b0bc435f92f5246a13e48d684c50a2e1f6476b930f20014c6606b8176a46b0bc44f5923526314a1e0a286a5098a0d9c9439316a6331e042868145235a1a9435f92f5098a0bc416d89ed06ce408c9438516a0471a948115317a4ca145a91ac7810a1a0bc442e885f2469408e3ee8fcf0f62408a98acdf50226309a880c4c508b644047fa5313a53a1f6a988c33902d146b617882f713d12cd618c831d02be08624afc4f90a291afe17b82f113d2062c178899f05e24c3c3c08509099246b409484990cc2125c1cb9109031a0bc416d86a512be24944c392470ec61d943c887b1166a277c26385870d7d2cd621c846126262782597c1a7034a0c624afc2f10f02063428484c9235a04a424b8397093215848848439071240043b18791165e24f44b4902108ce3b841d489650a0a0fd42048407008a02e42ee824f12bd2cbe3b18791028a1a9459a8b2f098e2cec4f3846713c12cee9888764966b10e4810846114e64c4c59d4b2f88722cd45358467165e4c4e05985050f7d46b60c6818b05e246b2988c3b1095546b64cf8925130e05449238763016614148d6530f82a2261a986c4dd082d4bfe264850925fa196c74092fea617431c4cf53098cb64c1e2ad8696a60b132428492fb892a4bec24c53039d221c72980c15b03214bfe34b8561092d4bf624c849502424bee0248134a5f3139c274831ea4a30d9c9289222a5ef11c42d983eea3e342dc8f852f585e22792979c00901854bc679581d8a5df1ebc3db929098eb110463a41599d364bb40c2815909da0ef421852ed896a052c21892eb87f20092974c435086612d4973c4ed03094b9622c80b318394b8e2e683faa5c3132c1f752df843217542e7864ca5bb01040228496a267183c1d883f522661cb296dd0b70e394b662a9820aa5ab01ec03a8024a537010c94d5259812a03aa7b1c6f31ec5403e3d387748f030bc417b908f0f02403c16d89e913ca278c4f592a10d4a19a492c86bca11f1e0480782f113ca278c4c3908f133e469e0a890051d19423e17882f70f0227a480789e5211e261c4f192a105e20bdc4f489e705b6469c0c38924a34f1a9427a845f1d1a1f6c3ee87910f620d0c35e86610e3217740598eb709021042847c2f10f02261c17b89e90d4a403c4f289e309ea4a8416d908f124a3a343ed87dd06861e443d886bd0cc202cc22b8eb70e3212048d3508f85e21e044c389e3201e279484789ed030e267c929c14502a20d9c9298172a5a710e421e844f13c2277c30c92bb8b66193a8fec36b02b60c72888ced721a1412625884b507d93d2e1de80df08611e067a5878122220b6c82451a78bba10428b6c08125751e063c0898ea22f1a9c7fc51118f020bdc4ca50078ce21f8a0abc157222d400e35e881b0e0d3d2e3c0900f13211e068038f4b0f02403c0a88a1920ee400c3e1508f86da1b9c39986110e621abc17b82f1068648e48b684e9207e0c7c137801b0431401e3c084fb201e3d2c9508151200d3d2e17b87811e964b4c0a88a1d200212f427d87631dae1d5c2c987d902ca121420085149e970bdc8078a248f030bdc7a589ad05ee2874969878105e2423c1a182f7201e289450e92d31d6e061c4994eb7897a140422b80b30a2a3adc3ed84df0f22164c2069111090d423e34c8a310ce233b27a5c2db201e3d2c95086a506d626a44d384fb0cde47f27a5c3891e9541162c8806f0fdb1d0c3f64f4ba01e0bdc1789045211e469c50c84fb1e961a6494092da9e971a94437886d201e286495082db202e)))) (q (q (ReplayFast.packedGroup 6 0x227c44b80b524312e9e5ee8ba703ce07b467b53fd8c4210ba6bdd2f5199e09d464c4d478c4210da277c4ef0e392f765ee8d7b03be351a9a2c4f7268933ee67d890ca7f712a40b953f98b62083a9fbc1a917f208ac5fe53f5862a13c29f9c2211b894fc63af816aa7df1bb438e4f618a023d8247dc43d089e23ea989c4f7087a0fd49899254a7db11ac9f6524d887649329f6c39507263f229f5c5f306a21c62606cc0d177e344c0ef8d5aa4e30e441c99270a7d3133424b527ba4f605ca7b0c12d02a23d827ddc3291f754f9e0da8210a7cb04dc1624fbb825a3eea9f1c39911dd4f86481839912154f7e1a293dd836a0b0a9edc0db07f210c29ecd3650bee172c397511d88b2447240ac46310294f5e30185850c91471628484968e0f167c8e247018e02136438353d589f64c5a58fc151163d4f4e28c8fa502e949969328518a7a31dac419914ea79f01149e6c55d07594f2e0358102a793002400580f0a78f086419053c5834e0694190528981324a229e1c65f0a894f062998218a77f0dfc7a0872aa77b157c2ff476f80861dba9ddc559274f010c0e24655855e4e9a0cfc655033d4eb601893aca7731564101939b807a07120fec1fd27354ede03793b58e861dca9d9c5330bf54ec649c8949129a4a1c4a253af8062023c9d6c74703654eae5b9860f16bd4ea62be81d2a74f0a8418e53a584d6197a9d1c57703a54e8603081d0a73f016c0ea539d80b607429cdc05b0aee07529ccc1150c9d4e5e9438a36957f0d941b18abea72b3a743964abb81aa034455d50bf85e642fa9c9c0f303211d1e3a380baa72313ec2619316963f1b8458f538f8afa07529c6c0f301d94e2e1ba8372a71303cc06153878c564d929c0c5d527014e1636d86d70b2e3ec292ac4bd24a94e0e35384bd1ff14e062be8628a6ff18ac312537d813a0184078537b8b120b9c6e14cdf85120a3469d42d3825a337a168c2d309520b429bcc1ed17694dde2698088a6eb019c0308430a6e700c473f53719dc20ea401f8210a6df0f747704cbda6de32f41498d1ca6df09f413d8c8ea6db183c394536b8762110c20c5369896e445439753298cb609ba082c039020a4ca29b3c5550ae2175474c86770a89382614682771a0d348e704828d04ee348a704cd2d050238225bbc43d089e2dda9b2c5c90bed35166738d45051a38d29b1c4cd0a1a1a0c24a53618c2e0eec217522d888248b290cc4bf24314d7e2a9855b0da54d7626184430a294d6e261895e8b8b130c28d45498a9217129acc46b0c9545ae26183b10886183c28d916b0fb14d5e0309234a687127c25385151f4a05ca8f4c4c70b0e47a220bd1a90e4a12842528515237e105a8d4c82f10621ef47de8417093e1452793c6071e4e1a9c8d4508f982e342c1168dd49d6300fc2ab83e10751359e2e7855f046a17ea680c233008603223eac23521091afe0e683651acd038e37390170d620d0c68080e30d7e1c7438c838b0a5e14ec3ea903e8d7f1afc2868d0101c6004429d801f0a5e0d0c1ba8eb1019204fc9a18219038a4ada758c6bf0a1a3404071850b09e600641a190170d621a84373873321ee17cc1c582db211e075481188811d6224344638589039a356a758c87d1d62215a35fc3431a02038c80b86e70e361afc358838b0a7614bc3ea8db8a6ab1fec3ef534b8a1a0eb2996c00f003a0322854c3c10b6d34060d28343034e0c6267ac55d0ac21c62606d32d03da07845d440e38dce0d0c606852b21ee1ccc80b86af0d620e2c680878119ea12cc25b90a90e361c6427284e90a163a4487286231ade038c9a58f2d26a34d446ed532da65a2e929a9c22903c2300a9a8cd1b0452309a9a6cd1904523092071c191269a06140718218a1530d0c1c5878121ee1a3c17e4cf58d621abc6cf87190b923a4467a4d9f8ac60adc34d4d399ba6344c10e8d8a9a07374c60f82291a2534061a186e70a1a404c8544c0f8c3211d43284c0d8686405c373873326a240a25fccc0f1a0230341108bf89a03089c6804c0f987634e410f8d9e97fb2ff411182291a052ff6607821d17f94d462e485d525f21c729a7c55f0e314d3606392b6a6974adc08991d2a693002c00d8136a68f002400a8136a68b131422a9294a67f078468550238c7e3c7a6bbc01f002203226b7c375027d1afe13283430dce1afc59ad03f0e391afe37387330b920d0c13286bf166933ee487858711fd33d62af902303891dbe2af81c48d7f1afc1a190170d621abc37390f7268a1c7438d85f3268e1e3478f933f034a3a443b782cf1bba215c0f08d0c8edf405c35786b106861b9c9a2871d0d7e1e349a490f70be63c7c38d93470bea1a4439985c920460eb410d82710df20dd467d8d771ade33d401b85510ede0cea67dc6e706864d1438d86bf0e3a4cfc1c582b9202e1ac4357823b0f1a4d249a3821b04e21be41ba8cfb26961dc43c7833b1ae14d2e2a581b3006600c45f453498346075400c8e908f1b0bc41c5476f8f1a1dbc0d95347856e0e2a9a2c34304ca40fa88cc4bd22311afe1328343207e1afa9a1c343211e0e2a9a0c7510fc949ee25e927aa4730b9c75846bf86861b9c39990f724721c742e4933f034a1afc80b533f84ca0d0c18c533d89f63ac299dc56303850a76337829c9a0308b468053398f020bf2854c343202e12bc373873321ee48e438e87832151) (q (ReplayFast.packedGroup 6 0x55162308522aa5b3b84a9683a8a1ff120c3e485930b82202487f4cef99de1af2aa1c6f31da20c7c2ecc5d907f5550622087bea0730b9481c553f85f631ca8bac7b122e954f63018734aa7719a4a4b5539a1be103aa9bd51f081d486e22983f5243554d63cb83809e2b132478a5533894a4382a98c4cf076a11841f4552f8dfe1374207552d8aba091a8cdc7911eee466aa95c45928c554a609491c4aa4f132496e94caaa0742dca81525788c20ed4267925728b146be2ae855307cd1b0e3d887ab0d8646bc1e655258b0a0832a91c459016a178c2064ed99db203fa3d6c61908ce1eb4291552188d23d2aa8fc3970cc24ffaa8ec6a505ca1af2a8dc5530b6d546617281451e89227e1fa889eaa2f0b242ad9402aa2b19a4381551386f63d147eac79509c23f52a88c373063d543e3588736aa1b0da489154658a065192a85c58708a218eaa84c6e723dd517e21f80d728bd541e1de8068aa0b10fc06b817922f6517aa81c71d0e3619ec748550181020fbaa7fc7bd0f9153f629885410d2d53ee0219488a40714a490154f99c4a0a4c6974cbd997a34a47038281198953de297853f0d2d53d60ec83bb0afa10daa79c57d041d53c679581d4a94f14a4a5354ef8a6e14fc3599442a9db081c77d82109a8f14dc1c9853b072a351aa75c05701cd53a64de806d1259470e02591c2a147161c85154e7874e0e94770803f0aae0842a72ccf50749538e29585330b71538615a94df808e071aa6ec3e307bd536e040820ea9b3011c8ef54d7836a0b22a6ac09501cd534e8d880790421534677093fea99f197435954cd83a2074c0328f2aa997132478a869f238953261ee88050751531e05a8c20a98b201ca61cf951ebd4b0629692c0a97b06840d28244882308441d994bc8817102c26b8410a2271a4488954c19b7652fe13e8da8a97b084410385771d3152ee2c4863ca97306d412754b7a966157427886f70bed442e1ed910aa96b0484151826ea07b130481e54b38aba17342fb54b185c227b2a57c5df1c7152b62af81c68f4700dc2a8839b0f461dcc0d78335036152ae2e785f6a953154c2db94a78a6617daa52c5e51641528e29585390d2d52860698418a93f524c983549d80ae020aa4bc6e1292d526e51083991415526612085fca8d70824a358210a90b524ca425497a802448aa4ac65b28dd524e29685390bed46a61fa843d0c1e46a43955491887a146a94bc2e1252d477e2af81c881b7036c8ef548f842a0c7aa46c5e5066a1c02a45c44122f952262b181c6a52f1a8c94b4c7d86c631f2a43c46b086552162ad8694a47f1d9491f548386c63782a40c6e70e39515e1d89456a8ff113c22b8928a8fb0db475151b1a3620842a3dd28113d551e62f58544a8ef50840da91b1a3620212607c557181e1922a3ac1b5041151ce2f280b5081951c61b6838aa36b0fb48da83eaa7b70ed49ed546f8ac61a5aa36c433086e0ed423d4ed18de63b4418f51138932132c889546b80b60762469c4cb11a551a62708174a8cf1fec3cc546586560dec7a2879509c23ddc195866b0e0542ee1af90bb224540e60a29038a0b30de482c8700a8c7182ca2f91270c714efe351860906be4efaa30c4590c16517c893911ca8bf182c948545da0b20df2a2dc0090016039aa2cc4cf08c23de281cc0d106ba40e40bb545787ea034c0b89455a2f61062a29c1290cc20b2283dc37f20f60b52a28c3611e8a13847c2544fa3d61c12a26c7f50fee3e543c8872723d713648f5544b8766433e2678461076a0f9c1f7803f219d512633594478bbe1c0240dc6b910361bfa95acd15256a3632a22d4450cd619a45925445965619bc5b25443872612e2a20c5e30c7150f6a1e843d151550fe05e80bf004950f621d844f152d50ee78f8553276550e66fd86451c0150de7188e39080a30da6c7cd191bfe08846c74c25984a50d62408be8a86730542008dc0a86314ac29985bc9cc30e642c68e60a85f373c6ec8481195950b671d8cd1090238c2a15c3ef07d23dd62ab83ac913f13f4271489d913a227c0124073898e140c1cc866900e33dd41e6400180e2000403946bb8d76128436154298d46181ca13c72b203a4a4245ec8bd117e009282bc4c709fa0e643379056a29b11948a654258d5e09ba561c5df0bca2b0a963c50307324b1a8e5c4fd2395508e2c48587137148e6352923891a314144684ff589863fd2215c4e50855435e25f90d6a0b70d7482d53f985ee4fe2a10c2f127cd507e1a5878ca6f307ac9bc4f5f8d4e3d7a88cc4f522312dde22a8b7699bf0a4466f541da5422872934c2f324d1460e2669182a3cf13ec8f347d782a21f5aa0dc34d11c9408e2b89022a6d301949b44d0181323402a0cc4d11ecd06be0cc81aea38b13248e252af857e4abaa0bc50b228150563769413868e404aa08c26b1f35503e1728f46a81b181c9868728a3f304b48fc52eb886a10cc1de92eaa817144c22d94098fbe1fec31e54078d621abc3778fab0e655016278842b813e10aa3f9c3f50fe5500e16482c10cb61a528fcc4f5097a47e29b5c3f526d52396342871891b3235c46c85e31229236ea0188db0cd22392a01c66f0cd6242246bc5df0bca235aa00c82b1eee1bfa9ffc4c90a1212529fec3950a760e4c29b846927f948661c883930a6e14bc267846f07ce0fa404085b899ef02e490c4bdd9076) (ReplayFast.packedGroup 6 0x135e22593330fb2564c26b501d82ee05d425384a909be138420f901d0e5957762259623236e1f64aee417181a605440b887670e9e41ca6b9c365039a35ca947c6f30e5d3546149829504f632746b0928f1aa158ee11a91de83e707cc0e85609ac123d7ab1cccc5199e0a5464756378a1a1a0c7e7563586b640d47c7558586b205140a887689e23173c788482789f213143519123104e525c41686332b0958ce33c9226ac630d540ba562f85ba0ddaaf4c5a90b3a1bbaaeec17702ea128caee53338f6e3b5caf451b78ece4ccc3de849f0839135e28c851b09ae46dab16c4f90a31528687787d9294157ce00b801d01cd4ce699c82fa885713b42155501897a57ca9b3c4712a01472e25f91caa0d341bc834531b80424c6a937c4d324dd4bb60d293669cd309c47345133887644ca0a4c14925d91ea621d87a8ac5716743695629855a589e32d869cac431f647dac3691f693dc62568f70a8d315f47944fb59dae51a47da54a181a6112cb10851b09b6135c24f817522f652828dbc4a3236d51a60689468ab27136c28c51b781a6564c20d473781a6112cb10851906aa1f6439b8ed70f6e180c8db5625875e107ab11c44b21dd5886225851921de1f62b0fc4d30b5e1b4c36a950105f15876786831ca4f30b7493c506d9e8a0dec270906d0f294aa62d886da9f9b3b5c7ca87290e5613849fd4eab86c21e4c3cd8fcd1f2a3ef49548eaaac371b8419582dd1f05586612594ad04893ed67ca8ed706d23aac7da56178d5a1b6ab0ad2472c273e9428c56118e0e0842b07c55b0d395836376831eaba71b843824803865e0df2339c8030ce5503639584a528193d9e3558f670da616c417c4b3d81ae2cf25abc3bb0861110eae9844316ad574e22d95d2ac1717843825609a3ca20c2b03c36926d9581600c801f0726039c21856038b461b52877c7b71dae034c0bb8175094e43bab00c2f3071554ce21e9532abff0b844ee51fb898a47eaafec2eb13d957ee2bc86b2a7b711949ed55f98b4a16642a255f784463642af7d5ef10614f2e05393caabeb161c31a4eb39d661c12af9c4f5090557c62f08e4aabdf3ef428d55ed8b660f9aaf5c0d712f5579e04583df181946deaf3844b236d57a606991b72bcf129c20e55e58cd21ae2af1d3612bbd578622584f70a2a1f6476b87b72415577e76184f0abbb136c28a520b87ea034c90553338ece3b5c3de87d926653f262358fc8abb7044c32855d987763fcaaebc45b2bab054427d90050a29110e22d8442a817161ca055033a066121aae9c44916a54b5e17086a525ad49fe93f8e8ca533130409682e12531574674e8178ab9f01241f451a989ee46a2ac8d5910fb1573621e9291237e1452ae5c5850c69572635282e720bd571e00780210269571626293d4a9af0d44a6b55c382da083aae0c6e7266a501aadfc499093a132c7705407a80e1cc2221c44316b90bb64db82ed13b947d635282e523e956f67c295b106f53a667ae951b1d321c5aaddc2eb130d55e635e91fb900e55e440851f59d2647ec7fb469f892e1a7c24c51bb876217143ec87b7237547ce8f9879a9f831a8c7e086c109b247d27e0c6a31f8156e602381c0ab6f0bac17789b4ab671314ad955b5828a0d640bb55b38f261e6cabccf951f7a55e2ad8c7950eae41e2ad7d3550c7556b617293beab571a4478a55a98cc23c52ad3c16d041556969438998ab47035c4dd504f8d22413a889c50d222556861938380ab3f0cb4abb559d86d205d2844c2e70b121a948448807205a417a1e7c3b108760f3aacdc72f28223eaa82fc14506c6417aaccc55d0ab612523c3c14506c61e1c8005597898a56568029566ab271f043b58170ab231edca2f481b8dc21a8c40d558f8a0e563aa80c4b3095e16cca80558f86721794abb958da0861c12ac5c6a522015626262956722221f62ac0d5811021561e41695858f621ae2ac1c6a520e156067de9568aaff30541138d80a4e7130493952c7898e4b1a8edc4c723b555f62c3898aaaf70df4855816895432a841cc8a90aaf34aa48a8503b86b2051481d48038a4e200aabbc505017205a23b0c7611ff93b6676c8174a2eb45d41bd54a58bbe5292abac5030bbe544aab9c551036555c60588168a9ff0e64a7f9190aadf4b74061551f880e547c37f556d873e201496e931f00991da63b48172aad71eb430c846709ca139c21784b30e5d513e2ef8507016611640b491e18eb61d7c3d98825289d464621d91e088130fd48c88408aad31314ab3503d89fe40f2ab3c4f90a2d4a5627c9071898a4a52409d0711025559626d8f44a2eb45d47a255358d8654d278cc4971e3212629b5c0d726d5558e281870509ba101aa94c3972a5155862388650a41b034c1fa920d02d1557e1ae9465865619ac175946506f645d63cb84a322e91b0e2c384c70f621b0c2528ff6a0b7054482d47418e821e6aaacc4c509ee145c3f2879d05ca556287fc45121fd464e059919311a155762ef8aa4aab70cc4a07555986b20dfaaa9c4c505ca49e2a7fd4ff2aa5555e1cc9552aaab1d443e650ff89fa0e642c390fea8930caca245553898213f42415543aa8613c2aa8cc27178e03d4637554f8aba0e9287fc4c721fd55363529002aa97140c19792bc8d1f1a3c33e8544aa93119c88451af876a1184267925707ce15848d7871ea42b130490a5547899e))) (q (ReplayFast.packedGroup 6 0x5c4e1a791eeae23449425c56c786c25b1a20ec3b1088e1072896c60f2259597616d965ca8e70fd4a394fe98c1e3fa492a47e18d561f8286dc5af21b556ce17295b306fd40ae26086690d4640aa254c1510ed20df425487930f2a3e543ab90790e4d4af6283833925795c3e1728357204d5c361968378ae1714347f6868326c61c5c024880aae131f0c3db9190ae0f0d54b82c6ab2301437e86f8704aa6f1d6c3af87b3104a1c1438084dd2a6d5c0e36986d70e0e0be2b80c0b324161d2c91655458a121324aa256ff82663892b7ec039010a5bee00980c2adf316d4b6856f78a0a02ccaa056f58dc254cab79d05109315bc628684f0addf3b5c91056ed8eaa1d5c7ca87db0e4e5bae250851691cb3a44472516981aa45a2b74c15106c20cc40b487551dae3e5491084a922414a2e263866925155b9e068959ca17f12dc85f56e586320c7c0ae9328adc74d0428c520d82a202cc220920cadc3482c3aa531181624c4291ac1b524695b7e0588102adbb0d7c8d456db811a00922e9c7b124e50fee2e983faadb3128cab356d7ac9617eab6ac5570da55b4e29485710d3a1b4ab68c4d307dd537e2b194dead9f056c3798371063d41ce1fa907308315b36351872aaa1f074c9d4950ead97154c2fb56c989fe19a481856c78dc20cbc81a9150ad8b19847e8434d869a1a4428695ab27fe1c6438d81330aba1bac1d490210bf55b0e342919cad8314347e74fd1868e3f42b5fc15120752ca61728f8295c7025c06148e395c6238a565c1a7034a0c8a563cac707322b2a1e6c4070c5a0f323a0c74106f12b965718ace91c72ca456848db91b6238a04fc09f01d52b8e5728af10ce22b8a572c66b0cde2b92a22d3e311d52ca63348aca9233089c67e4907a88a2dc45b186711651238e48388e30ce22462b5ec36102a21b841988f8509523d12b5dc6e106623e12b5cc0b317cd5ade1a38720ac7313342869682a9f33ce47d64d71a99a35c23e9d6390fa653e2b5ac2951a39381e13f8e0a9a5334a413c828f1a3d34a669482831c0d5ace1b680e2a46b5084104805b2469523e0128efd291d104e2f78412a1cb184c8f6509986520b747a34fad8a024262390c6e70a16590c38e87210cfa43947d656b18c0e1134370911d0fea5abe3db8f9521c2129439256ad866655dab55c2e70f0d582e28383392c155aa6b4e8516ad4f115428c56a585be417ab51c3392aed5a8605c83390bca30eab4fc34f0715411e16e9046ad3b530c3ec569b86e243dab4cc32520215a5e2f988e4a29313148a45695898647ce8f9837cad270d74ac9c15106621da2899c3b101ae564c899569189561eeaa84c3512a115a3e17d8c36a0230b94808568d85ca41d2b45c6a706b656f2b44c06703a95a1e3559188ad0b0d5c1bb8f432ce1459e355928e9fd345a43ec4eab8f263aac7f48f950942459a7e6c6091f995a0e38d86d50dae15cc85b4da19c9634f41108da0ad03142cb3fc5f32cfb1bb41a4871cacf705bc0c750b986c23f3485c56799f7a3ff2b3bc509100a532ab3ac5530da953a635587349c2353a45004d3b843617ea692c1510f0d021e009800b010d330611a93b897fb34945fe8e11052a09ec6604d25acea349469d82851a3d349613e82971a4959d66468c9104fe3262708cbfd197e0a0c66d4bfd85320a4c1408e1097f3004c005808297e32fe45fe822f044a2fc239dc73b006600dc669473b992200d469947398cae197416340ad87ca022a055c299090206642a6838d015606cc056873b0ea602e409740ab89020e343b687710e721d4c055812eace7153c14c803303614ed601693b500dd59c606b814502ed59be237901ea8c70d9c793545586de038a9a1c5df28c5482e3db8ed702a2482a204c5051e2a4ffc09483970812058a709c0d706ba05d49a194549c1b384c14682811c19384e66882751985077e0ef8d6299bb33747098c9b04fa349a709c29304f6330a66ecd3d19ba0a04709566d97a20f2472140c5803e0044062566b8ac24692b34c4d309a211ea362c5550d8a1a5ab33c015003603aab31c00b2cc550a621f9428a7e34fc43e65665849e3c7ea538f1eacc70274b0c566182a23ea2b2fc6a50f0d4ed69da81aeacbb1614949c4c525254b4e0a884c509f64b4a94ac66b25294f4e0a893d2acb742849a0d34101fd3d567aa8f14acb30dc40ad91811d4612dc8aa8184acaf52b412581c0acab00f4b29c559038d44de38a91368d6f37ec35b8e04a66b37ec3188df4a097143499a904b0e2d537e15f94deaca3112cb16564fa0a23c52b22d077025a1f343af8162aadb002c075508fa11e5912aa1c37102b61bccaa15249a80a49229abd23526ae052c0c24e25899655b2705ce251a4a38441438e0a9c4b593c69d82751c49593e139827b1a5d45a63db8f9522d156a609495a8ac071ab435485451ea6580ab26c619239d54ce7ca87b70c1e54cc392564b8b9e172c18f56498d3a4fa434b402f805e058405d5647856e52220fac05b03ea0222647cc8f050a34ba847d647184208a48475647845608b460b56459a2a2fcc117908ea43f3cac90f56438dce3edab20c37505ca3a2a472c35111c9428627b84570a31106e1fa844101aa106c839d0a120e558fe28686e70e2d58f66768e3b051a3532b11c11f02694cde99b82faa2d3107420d84a522d1564e27080ef02f1) (q (ReplayFast.packedGroup 6 0x4f8426985af07da01ac852516989ee20dc435844b0a321f649fb9168a5eb2204b43935d10d65dec48d491592364bd448a4eb79d6e02cc1928162afa302cc3078c44adeb10146245533889613e428c96f50fb14d76b4384f910d62234370935d2a661f62be7c3412c0146de06b860f06d246dc80e4e1382a2384abe6c44b06c652828a7c35b229d1bee37d9078af97035cace57c98662574a63cc60f06ca31e2be3c26f06455f163348904af87035c64347ab8a1a0e4400880230f56125abe0c5f30c915efe3348900a3b30804a7050c58cd243123d5d1d909290f3622492550fba1eac3ed879109ea130c1d883f507320f348dd57bd8722004401191c527fe476634881349a933524627821f1b4932260698c8888330fd41d891d884b310ec1fa83b12322096420c45d38ba61d9212cc25d04b2353abddd1c5255e4ffabdcc511032543163818f77218931061c8910927c63102af6c3910726133c23695eca463134c17b9230a5eb21ac29d85370c56181c30f84791cdd34be29b801903b1323e69792f504f20a0c647531da63a473abdbc7d929214fde307886a97e34fdc5f84d859b0a3432b5ace0b2f6e5ad469457b79c160a2c69451d1a3a2488245bc3910022008c00f8019116e4d8c45e57b189f25ec2bdac1e31ac55ece3388f7ca6bb4d7428c886708721124938887caf6313ec27a97a4af5f17041e757ad88da49c2bd5c50b2f53134485857a788e249c2485c39112164d8c48d57a587220044011801f003222749b188a8af470e440088023238a4ffc3458134af431344bcdc6ab2f355e7e285979d8dda4982bcdd18928853cee2828f3aa9730d6c88b526182b649826bdc34b297134be97a8d7b04ee0a0469756558406595258fc369163d361660c821f1b09302e5fb8c0b044230ca9a0d3410a2913be27484ee966b1bb459a57998c162d82579caf3241a2e0abcbc1ab1a115e562868494af270d0c1a085fcaf23044c06354798be251e2bc7c4d10da533967218ce502c2310ab14c5632c513a560668e94abcb12fc2c395e4a5e702549799258aadb0024ab642bd857a52228a5d14b07224d8abc6d567094244829a7c5b10c91452e266914aa13b0d5488b508b856e4d3c0e24d23a13a422a666cd2319995e2e17382df16115316a6290d4a4d7081c93582109da7076476957898c0e5ababb4c5b10ca15d96353974186ca46a292dd25b10615c2e1a694678312273aa2bc7bd232148fe17289d6a3eb519c31c49cf818e248c8408984939b1bb4b85434d93b226748fa818d12460d344ea818d2f1210e40a289851f96119c0a889cf28ae27321a6c375027e06341a697890c565d0491f8984ae8306341a6850b06ea04fcbb293630d065ccc02483892e82202c38c523f8872132428589c92ed211844eb82e1139a5acc361923f13b55da60a28171139d47d68fa976381e6063ab62c4592e9547d60c7899d139627644c28e930eca1ec484c850b139247d44ea97692162275c25d96c52a3947d684c89c90a1659bc4e691f52106275a74cc6e71d314c3609c8cd0a2bb0ec42228607261a45721a6c18f069a5d8abc4d1092ec55e1e0ee8dc2af0b3a74b735783873237aabc0c6251c0519ce2a68672aeff0d7c83e577da386082a75ac0b321423ad40b1577b8d4e5b72bbcc2e52d7d542e91c89b2a24f0ec421d860b2a16449c87057779f7a4282954c4d125515dd63458f14a81b3e543db8607089a5032b80c4412e015dce27088d0aee31b84594576f86b20514ac9576d887e177c37095d30c0e5abc40c554d8f5e103281ac4c10cd255327e2d0350e5119b60208fc5026d164633686650b2139de2ef8e76aed7121489796f6aed3248c4ec8473282d5d9e8f386d4aecb3fb4bb156e1adc2427abb1cd6f031d5d6e268902108da16bc7cc85090daa12ccbad5761a63e4ab2bafc1a303420822baec18301d95d6e1f396d124c71584931516389661aa48b1521f9dea487a038c4bf073210ec1d88070aeb31b54099910aaaab5554852574b82a20344ba55757801e571ca6551e7a2123c549ff8049221505ce0a891e71e7205ca18dc31b06455d5635685970db55d4e15e933aaea31ab435492378ca248dc32757338a1a4d8c3418fed0daa3cc41c885570092571c35686a92c46151485b9732a30f00ec8c3574f812a39f216ccfdd05b15d36a82843f094e4892ba5c0b31db1510e00c8023029a510aba4c4cd0db559c61b19670a4971aaca74924b0e615d1e6aa8c6704a6360aba2c6d118195d0e87185baae834d8c3418fed073e1c64b118ee911a5452e9b186830a1a33d48a5573f8d4e3492b9ec46323d9434e0a890d2ae77155434a85350b795ce6842933b0e314836282920ca15f42bc884573788da4422839c0d5076241ca3d6c7ad0c32139c8e64b0f887610f458757358c1e106ab99cee90e2d49361e0954f24995cc62a9863f0bf15cbe02883c900de1fb4292572d8bca27aab95c0451e1d3c1e2ab91a4806b00d4783572980b2020a08cc119033d5c9e354826eae4b02d405c891cae473b9c19057218e22528c2ff571d816a5c72b8fc93d0cd6252ab8ec0b912915c6e29c85feae3302d4496448b8efa0af4b8a869d2c92122c98f57178436031ab8ac2bd25591e96b738e9d1efd154626784611d5a47b21cdc55107361e940d75709ae12472a990c04b2641) (ReplayFast.packedGroup 6 0xd346bb874b031a11cc44a88eb017210ec620474b917e05bc37c861f2d020d347e586ed0a1623ec435801f003203a447e889506863f3c3a5871d2f7a19842ee8bdc91fb5a046bb816f0df20d3405c883701a62f9a47dc8bf02de0dd40c7886b0c3e23ec7e584732212219c1c8843b1cbe0e6443748fb917e05bc3b0c3750325187e07e88bf0c3e1d8447e82e511f6053c81d48fdaef2228230fc61f10c51d8645f80fd0c3e23f44798761114523f630f88bf01fa131443584492ab2575444a461f8a7614dcb59861f10fa223443586070722399445f816f003e0064be180e9020e043462884011cdd22fe45f8c5910ed22fe07e8853117e23f263cce7b18f23992640d1c505724ffa45fc4b702b623ec0c088bf2302222444686a5109e0b941ad96ba91fb214c00f801911fa0dc489d818901d523f607e86b510a653bc26484cf031214840088019010a214c0ad88fb01fa223429f86b50a5e1a5443583910a7614dc314860f17be39ec7378e65078e23f2594c6e106622ca23ddc7bb105a457262cc85318b2061c1b58c8101fa21ac00f801901d644ec25b918910ce1a948b5888c9efb125415f84969903061c6404eb587220e4c1f3810b07d9320664080fd098a21ac0088023003e20dc2258eb510de49543ed8791018604dc42796f7016650d275ac44b0cc20e4463f84cb1112126c42784f902520fd4a4880b31d6a1f6c37e929c990303f426286b510d60e441c98c8118fe132c709884f09f6061c41b844b0a361a943ee87e520e21ec43a882db05ce1ae442b858507da01ac29b801903b25b7ca3a885a9c270e440088023026a53dc24d4c8186d603f4262886b087a52443ed884f10de164c83b885f067e13ec352926d20e1316662c885298ff1434bce4c5998b2223407e886b10c61a8cb6e4c79890233aa47ed7bf11f93166379926109e60dc40ad80fd098a21ac8c48733096e180c0c280cd2b993116307915e92370d0c38c491586be5b2239bc4cf072200441c980192bda11b41f4818d010503f607e873710a5210e1988f7c8e97110421d88428e6f1cdc3a588628e6f213c39b8915122f063441b491580221cdc00c80fd003e0634074886b01a6030cb5c48fb872a23a6285917882eb05440ba40ff89fe03fa3a5c86b01ae0dd4440873709a21d2cbcd80190a6e007c07e80f110d614ec314837318f222aa3a5c86b01ae0d641ba8e930ed620cc4748f8f0e962232474c8810e6e134407e88e92f36007c00c80f110d614ec29b862906e631e448d48e9803214dc00f80fd01e21cdc440886b0722004429d802326c6142c841813d0e9618a41b98c7918b2242c09688e88e971cdcbd0888089af0d9c3539395244503fe19597b281fb03f443b84d7110203fc41b97a30722004400f884f10fa21bcbd680c324ea219a07fc8812f4623ec26b886b0a7614dc31596870c3e223441b86070022008c09b844d19d6213c1ad940d0f261d2c1be80d502c203fa47dc737117f062c43148bb8022007c061473781fa21da26bc0fd031221da07ec88101fa135cb43888c89af5d9443540fd910203f426b873710d610f427b88531eca23cc28c87d91dae035cada473790d610f442984d7236e245a26bc86b087a13dc42995910a31105e21e91b681fb03f4440886b2f4e23ec20b84d70e6e459c30788c0916f1b84aa5473790d6220407e97a711f6105c8b397a70e6e130ca4887d90f6e4daa26bc4d723765e9c8b38737a36e240a26bd7a709ad105ebd388fb10d6180c20b84d7a37622ca20bd7a711f621ac29d8537082e3d9431444178c0646ec27b83f52f4e105c70988ea882f46ec44b43cd898646443db97b681fb22044358837188a03f406a84170c0621ac22583cd0d5646041aa95dd117e4a448df9650879b180c435844b09ae22fc46086e10799105e2258417117e459c8db891a882f54ccbe6916711810f3627b83f5082d06563208df481fb0f3400c801f01d220dc288886b07220e4c0ca847509a616bc1f6806b01aa1be42258737116e13dc25e888f0a2a02cc3f2875101f91cde37c87372e025e9239bd701089649543ec87e526661d44301922d016a5f0444941958722112c938873701a631fc1c893630a2206547b291b727c11cde37c83910022007c45b88b30732030c8e4888e879b21ac41b844b0a220e441c984790e6e1be448a80d3117622dc98e83cd24aa230445987df0c0e134c1f387fb249d245628884790032007c074886b217e20da39bc51108f2006400f80e910d620dc225853b0a5e17dc48a86ab0de6035464090f3117613dc39b50f3889643cca5084d706aa54f2879c5df117d2456297853b0bee144423c8019003e03a4435844b122a43cc64280d3117542fe2258c84988b220429f8023003e00649ae815b188a0dac44486ed06860c74075818504de12c485f5169867e5802622c8812d0e4d744358837089614441c880110726007c8b488f709ee4d8c47780c3112a12f405985150fb61f943c887512dee4f8c47584d3188a16bc1f6806b2329311647c886b0a7614dc23c861f11e6181c622516991025a1c43588370a22004429d801f0a6e13dc061916908f2187c97a844b2fa2582445152f58022007c061844b122e22ac059860b188945a644092f507224d8c41b968726ba21ac225839322d2242c45592550fb61f943c887512dee))))) (q (q (q (ReplayFast.packedGroup 6 0x59466449222ac3f0d948a44487825a121aa03c6f3280d574621784310c060334ae8872cac2311642ef90dea20f11548834eb788ae495409687db0eae3adab02c7db214158068bb95ed9f6618d2af5c6f3064545be059875d0f6a45bc46855e186fa57763c9879b2b9b3e547de978ca0f70d5c83d55b78a0e116405985df21be2342acdc58708ba18ea409c2e510261b02ac8c1391d660b0aac6c2192486057c278558185c654aa67fcc0b044e08b467f557f90ce54ac9194d19a80a0612683d57f1a0e36dc13a8d189a0f0a3c13c8d06aaff372468482831b5143a626986ab21d155c68d597510db5556617b87070da9447e283911e9edf4ffc7b78f149d733ae48e5522d86e248b2aabc2ad291154f604e80eaaa67270c4df9417138954ae4db82e51385549e7cc84d305f20acc36954f78a9607b473f54ef932211544c953b38a524ecaa6fc6750cbd4f0e0d283112785534e26684b8a9a3157c11f877ca1bf137c27090df081950763498498a543507495084bd1449528697d8138a63b132497d5259a63a0f7a8d0d1a100124962a4cc75509465bba8c2c009230951fe09689f2a2b3002c8ac5475a8de5342a30c4cd28c151ce1c980e9232a369c30c8436a8c3155c34386d2a887131433595812199510671583891c79155e2ab8555092950f676b87d91ff545168a28184a86b5174382540d8d561344a0c85550db53c662648f18a7fb15ec1df53fbab8e33729fbc06125e14fd6b37818ea7db091495b89d8a5b3157c96c53e386c24fec890521d827248728a3c3dd228d4f86104886713654f4e1a289ca8a9f0824108805b222906ce2a781b2a72b18aca4c536b821252729aec2012ca54cce0b08986a66300fc9e6531d8aae0fa297bc5c90c4536366c692f71812089460b52f7845e089c6c14d8d984236341118dd4a5eb55fc6e252e19dc2537c24a52d3898e33ba7b6c3311ed91e960a886e10f4949b6294852b0c41369e00c801f01cd35f66d382551af9481e3e98303191d40be25f902e9cc7114c9034e0b9c16310c72f84031cc510a621484f09c17382c7358401189d382e1ff96f499bf02740734c3386fe3d043944c31aad60dca617cc31185e30ca3e9c7d324da337c648828f19b5381e5ac839916c934a67038d291c154a9625f8f60985f0ffc61748fb94ea23ec4b5974b159d4a7600a801b01cd381e70396b4a4db1f4c66f828705163262930c3c11015493e18b93f49d67048409b4c25984a306a28dc51b09f23aca919cc151a12087c6c0522d82b648ca914c0d12bd548661d292012da947be27c84c5254a457a8e8cf9722bd3aae334955681570d847554033806602aa8e4c0952cc5209e37088269f8313147e0434d8a060d328e0c5072f9146fe0b797b880e313f4038439b806e0e6a8dec4c92ced1f1627b87c4a3771aacbc74119850a0462872c5c92e6115361fb90e4815b081405640358a9a00d20fac03d03e91b1632b86c49ab70e546ad4d479a8e03a28d7d3fd01d11dbe120876e8bb3028c2ec5195a7da03a2208d611082141a60749068a32711c4b0f51798de6566a8b5c50b235d40ce2609032a2bb0024a69513181aa5182879c459288142fe06a952a9da3057c768503b8a2250f279cc4fd2261356eb0280e89ab3020497b42edab6e0bb26a6c50b23dd3476284952685770aec023813499133ce44684c598a5214d4356859f2e921a72620c4fb23a12f9e22b965a9043141441084df09ba563446848218a0a02cc20691930f661384410870497cb02cc28187571eee23440b184e102523d525eec1512621245e196957082e705140b94905808e0ad40e048fd808a4f3c970880a91f72d2422c896a91ab0a041428d4c917f48a4702486b9ab234440f08dec8c4f21ac3138d5310d721ac5da81e71b8521ae0f281e3177d219e43588671a120794689486b99e2354c0f58d5a90cf0784bc3484b859e3472424c5cf019521169988c9a8d673f8c49784591445187ea3f892f08a6280a1a6c44128e504ae27d93d281fb0cb41be40af8a0202bc095816481d30d3444480e910c603f445f955b109d03a643580fd117e213c074884b10ed105ebe2891082e306d48e040e9831a14fc1a6852f01fa1ad40748695117e213c4358391238a04a4884843902a25b8441b40e9909e0d3445f80fd0d6a21ac20b8737243203a40b8884881d321ac07e88bf069a213c20b861f003205bc00f86b50e6e4864074852f0cd21acca3e936519123f6c42346b381fa22fc20b816f0d6a133c29f85370d66510a30fc39127fe1ad439b9219125a05c60a28170882f213c1a680fd10d6219c1c893ff259e105c437843b0732485c0598916882f21bc3348888869b22fc43588fb069a105c47e834d11f6187c37688bf01fa21ac29d8537108a2f741a196b317ca244c46a85f32e261c642868661120a18a4326860f08e253fc47f4be590d603f442588be97bb23c4425c4c507ea10f4a4887d90f6e035c8de92d2908b22fc0a8834d11f603f44358bdd117e054407e886b108a1314af0843d2d6646dc42548458022007c06196b3003222fc0b780e9069a21ac29d8537108a244c06980b30c52183c5f248fd869a23ec45f88fd10d52f764788841098a578247ec8fd082f2254b5988a1082e22aa47ec21b1aee1d2e05c8c26869b23ec30f86f9117e05bc4358fcb2d02) (ReplayFast.packedGroup 6 0x280a20ad26b04120454133864e879b0d0c94489ff06ea04fc2f48219001617bcbeb43c393fe17a4b5985ef000e0dd4944821906861bb40c380130016006c050818d070e0c74786871b0a1a1e0409f813703a207144df83c31a0619144ff85e90432002c2f783430dda006c0508387063a3c3438d850d0f0207141ba813f2512001cb598187031a04dc00981d1137e0f0c681809d02aa069408b808924e257e4135933887870f349a983c319150f3699f8d5487874d4c5f98161155629141b48d0c871f09a477b415587260e54074846b02a502de3768343016d001e1a189ff06ea0e3c28683cd0e32001c0aa83c30c92406409f8113211e5ce4bec85b10d350f0e2ea83c282ab27fc1ba864d22aa3cb408b97c31ec1001e1e68719071e13944ff81a5000e193458a85d522aa5e543474007ad66061c288838f0a1a0f34a0d92a10e3219f4330800709f627fc1ba843908e211ac09f8115022614546cf908f0fba0d5499987b11f4a192435391b902a90f0eb598187079a1c641c7850d034a0f0a1e6c9ff071e14341ba813f0bde4a241e6841503924d4220ac3cd071e1c3c2f4850d13fe10541c582190622006c9f24415a51227fc1c7850d06ea04fc1c38f8b26a10f362f489ff25190e3e37689ff016d055635389ad2546281c8998a12816f1c742f4958c800f001c37585e90baa0554324847108d616144c5898d06861c6438e86610a1a01c44c74007871e17bc2ee89ff2d662664353884f130a06941a18187130205141b39287132a452c4c784bd016e001c33a974b087a205c4c6438f93fe213c4c2815508e211ac4c5898d24ce0d0c1e68719211e180c32497d92fb905561a18892816f1a9c1b385e90bde17740d280070872113c05b97e1112e3f645f4871b09ca4d8485694df04ca054c25683af0dae1cfc16d878905a9054ebef842e816f03a481d80559fb243aa003c4f70a2a49ec3ec87db09be13840a981551dae3e543e78791081a05dc39683af071e101c05b80cd00aa180c2b7841507323fcc44c8006afc311c49ed92deafbf45549218430a4e317a42f781a506ea452c2d7927124de04fc3278fd924621f547968d02a04b0bcc812531994924c6454c57dd8e32158c0d285450b365f6e94681c4afb314e433e928d25594cce38c8ee70baa5acc38c8563166a08641c3800b26660712449c9ff034a0dd43268651162a17548aa90191e5a045c9dc908f027e224c5878544afaf07149a843e5834a0f94044859b215a0efc58784d509710f961f283d909713e2e3768f8aaa03166c2a251b78dda09ac33e87390cbd3e2e15b82a1207e1c6a6cfc3750716367c7b0d08f027d27fe0d285f3069e1c640c396812d6659f410b84f30a1a5f4c1e1c3c31332213c4c09287132a5d2c328843908d646dc4c643c3878628844d3886f250e2874ba58651087211ac8db8a0c8787198425e83c313622234aea8363028a3d8421c89ed162a1a3a1e1c661078627fc7c5899e93ff214c35386610d1e2c54238846b2e821f144ff43c38d4e12f43309287028a488c0a883671ec21d8c3b2927b0b2612ac21c95010ca22c541e197d52836220434757d593d216bc4ef57d38cc228a443b8a19132226a41b29223028a1d8c3b285931fba40bc50184711f26558458a92a1144a16cc3478f612b922be2be8c4fd205d2c5632685710ca12c3e28686e90cf61c6a586c0e92bf22c346d18e6f04aa35e2586cb0f162a113c5864d4f9aaa08746a757cdaf2a11ac3f78432af2b0e4cbca80e8af9314349f7c34327dd4fee0d393fb119d524621e8a989f4b26c450b80d729223e940ba4c41889e310240bc46b102d5f162cd90b683cf2e5c60181e7183d5306a608dab195553066d594c0af870454b2a86509b575f0c14482771b555f0e656827319515f064cf89ed13c246dc4f253338baa190ca7986289b07088c6134c099b06327c604829726652fa62759361216d09f65f497c11b0635fc64f827d26652fa660a8c13183a2e5c5f48c1b04ee0f1c4ef57c18446373c2008dd0af47006cbd157bf99fa5ee612a8cf08e8b15642af8744aec314ac314470d8e221c34bb0579588d610c2bb0c65f21594fc6096850127e241da9f9d3f31a11521e07094869b37131428a4d95807a4ee495686d49b27143488197612f29329e286849c994704b45104ca19942328c6cd82851b2532866508ca704ee3652650c29104f23282bdbcbe9044e32d2bd9d1df25e95e86bb084949e2f5e8468d4d498b9218fc78b49199a925ecc1168918af672fcc1108c08af4700340644e0da53e16f2704ce0d1a1238246454e258a1a3892bd0cd91043e309abc7ce01045a309abc6c03b02695e1eb1184f0ae97165c7a95749821e0302b1ed63d2e920a3c1488c9aae93334414c8d308efb15643be57318ac648f2b7bc03d03815bd61108cb4a7e74fcc6c056ef87e608428abc52922ad5ba6884850909922014042954707ba471495fd1592c464afab70c2b726751cd67b2836d0b723bc43588734adbf12f4aea56d58c122c12b64c05717f203aab5dc15b063d49b6312926d24ad57be22a95eead731a9cb5ac6e1028a3a7ab3bc3372ca13be629a8ef8acc715541f6565b9eca0bf29f1c3991379470613883f3011544b614b90cc89c7035489643fd8dc2141c0a893e32dd21d8c7bb84e307fa47029f1c15127c5)) (q (ReplayFast.packedGroup 6 0x18641b892e88e97061c44989ff109a1d2c42c49ff8692218442e888b2c362212449c1a10346043c449820b040e22662d882fa90ab0b8c42a489385f2571c42e81a1034e382242dccff1b32302c10f8d2c902f0bb474547ab8dda1cfc7e746b7839a0b4226ad34d1bb1105696e8f0e843b3624688821d1ba10f3648c93e0814b07744d94007814a001c1a785f3049602fc38c84ef25561bb4b3e83210a1a25e4aab81cf82265da2052c343014903c69648d7e816f17bc9b18fd9009243ac40540a5816e0294078804304a6104c0e28113021e073a129d1df255a1c620e7c0430ca2193c94d82f10192083c0099114826f1dbc178929a81e302dc05280f1026e044c327810f181a15f426a4137800e073c05b80a501e204dc1f285ef1a72043c5d2825308e2469435b8d0e84a7073c05b80a501e2001c67e864f020e317c12993a919e1073e05b8007014a03c409b8d3907ca17bc0e7810f03760f3423891a5082a1ade1e489b8882b373c10e8d86879b001c05b80a501e204dc08781bb005634e40e7854b07ca17bc31580f30c9e10541e693a91a9d13560ea849d8012004c064441587820f2c1e491a51bc50f36029856d2089073e0f081ed1a9e4e740ddcbb7043a2eba09bc9b31a3637ec0f081ed1ac62f1c088805b024b445432740f1816e04dc3c08b0f05e20fcc0528fc719ba5e8c13740a5816e001c05292b701e235bc5878125037652d40e782f107e64fec8ac8fdf0d1a12343d584150e1247c41e68649023a15f496a820a882b029400392b701e202dc6b78b0f037652d40e783f31fbe12343d5868d05e24fec286871d0bd2205c85692bf0012003403d820b1e56061c0a643cd8e1247c4324857b0af212e20e7c0b7014a001c95b81bb1ade0494a0a82fc83774f8409b93a91366193c23890e70f1104964498f6a81e303c400380a5256e02dc6b78b0f282a049409b8dcb2f1626ca09bc2090422016c88a9398824b0e1c99b8cdd04de0494b0640f1800e029495b83751fda04fa052c0b7014a158c09b81c9007a063407880091dce4abc00381872d660c641c3820f222a193c21c846b29825f0209bc0a50ac63b9c07881a1016e001c1ba82f103761a4433e813f1b1a17a43848137041e042403a832109da5e5477e41379a5e15140e78efd0641029607880b70e320294025880b220611c404092bb05e2570c08b40a58e32001c05294d90556011ca0a8137023e09f21e1c6b71b9509f6376832083fb376cafb8c26805b00b4b9740a581e245b438c81a1016e329c3c086d5031a061c26a80a51a5e07f400481cf10b6477a0fec007222a0764327857f08d61bb47e784e9243e0c84091c1230299029638c80f1034202dc107810900f6477c16280a503e70e54bca40a58212001c13492d51f9e139427480a481e302dc1ba97391db6104c0e28009007a011c078827d136607cc0fe427d800e3634320841481e35ce420981c50012074407841f386ea07cc889813e81e302dcb9c8413038a011c01e8edb06ea03c44d981fd8c4e0adc653813e81e3001c6c88c270446375c12a8d54816f001c80c83c303fa06849dc8187016e09f41e68201022e3634b9c81c50c7e0bcc15b8009001600440788be90e3613949b091ed0b7909f61e181fd03424064003827d093a4abc15587191a4618fc2cd856f216e1c6c39fc4e90641127613e81fd03424064003849d2776010c6bb859b0192025c39f871910b70b1413590ac8e7f068485b9722893b09f41e181fd016e001c88991c3082b376c61382231b1210046c3427d878607f405b93b92032001c0e181c9247a440c2d9800d008e09f49588c091b06376a13ed32904f902de0fe81a120320dd409f850d161e216c20a81c3016e166c856871c882b10540d090192026444c09990b70b36071220ac50d04025ce44828edb056e12720fec73f03fa001c1c3841491270bcc9fd914a882b4e8c20a473f83fa001c0fd8387082b36446b182511bc107f60038415256e0dd409f885b0a1a2c3c0ee89b30e7e04240fe8d9118de094c6b141e998e6094c6b441dd9a3607a40fe8dcb03ba358a20ac00706ea10546bb810f0d3604fc2868b0f0e7e1f3e4d987899a3607a65e381e91b951cfe80c859b040e068c85692da882b001c20a869b9bb64a1468d441586ea1054587813e882b105437c970b078617a431f932d0ade406400385450aea15dc0838ff3161915be1c98395085e03a220ac0070e320f9436684152f921e0220ac37505fa1a4409f43c382260f0a1f2cda107ca34541128cfc87cb368411592b4879b08049dd43c38c8a001c6c683752f9204fa05bc1a12f8a070a003c1a5000e02dc1a1818d030e1c6433096b327de13cc28683cd0b0a5f4c2ea864d08e211ac1e143cd93fe0dd405b93ef0a1a04fc1a195db0c921944847846b022a4cca1e1ca19141e01c450142679b7630541178dc4816f27fc133850d016d099e1e1834307160c440c385e913fe086400d8013029a02740059289031a17bc0aa8007034a04dc1e682670c8a18fc2cd85b1022e4bac2a28cc107ca46dc32b8c8f13c9099e2f489ff07860d0c1c5821900164f341e6916d003604dc1ba813f0622004c051809d031a17bc2ee8007034a10540e482c50cc21a1433e97cd04ce083c08a864f0c0628645128a0f29fe280a133c2670c9e10e450c899119ee) (q (ReplayFast.packedGroup 6 0x3f32596c60924a12c363798a9095f716c4ab84aa182a25b9a548c15b06e246249248ea294a3031c0588c3c91cf19842c291ba91c34f8c4dc41dd90b2077246ec24f048a5664a5548cf8bb2493a42ccee11ef91d2e28484c9240a155c7b744298c0e1b8428185df07ea5abc3d788192a3d0c3e304860b17090ba618782bb861a176427841dda63e4b84a4495be82b314c4a7e8f6e824b1324a4f95991edd027e03184f10852027a027c9c90be627aa016c62b01e6062423580e103e604940c3804f03ba076c52882e902b20aec96a81170e9618fc944821110b217cca1f8f4b077a0bec27284eb09da5b4447e86b527d20c8478688dd0b8a233c6768c97052a2e84649802d18a5233e4678cda91bb23744678e4e91bb0ca41958aa915222a842278e5e919f32b414c8d0a90b303840f992d5041611ac08b8893093a07623a5c0e108d6045c44981f308664bac27284eb07ee02fc3a585450bfe1c6c32d8cdc8e9714b42ad826f17f90aee0d28cc10576043c95b824527f50aee007846b2646045c2d894fd0be603220acc46b01c207cc02781dd05d2061c092818905760b6c0ac88dd0e96043c99185850c7e16c49748b2d11c20d547e088e68e97069495b8245119d056623580e103e6013c0ee82e905760b6c528818725aa045c17d91350b62082c070889303e611ac0c481d900123d2c1de849d02b2139447e85f306aa4fa44ee89e519562cc2174c1a125364b5408b42bb83ba0384449804f03e60aec0d192d5042218fc7f983bd03b10aee103885d25a90776070804f030e04940f9846b05760be452881dd0c7e4ea442c874b05d1077623580e114a2061c17c81f325d23fcc0c081d70e96077442c82e9936a0be43e987cf265232f20eec46b01c207cc7f981d70e9612cc256905d05f2154c70686d72652077465e82e90f9d294609a978d0082045a0eec2f903ba26d23a5c1a10e9652b2449c6172bb11d2e842803d18e50aee092804f030e03840f9846b05761d2c4e585f111264ba4219905d1fe6193c0be818109d612b425983bd0776383436b81d526524f1419089dd18e608d4bc68c0b1979224e070863f139617cc60489dd10b2294457d87cf066e36ea42cc8670c4e00f4a56474b824a013c235821b210a4b7c34d42bb830e0be2027c1250576013c235864d10b20384235811719fa061c0f986170c26224c58689b31e5a4fec3c4830103d21d2a67ec0432ca51d2e30b818701c211ac4498b0d093a272c4ec81d50e96272242cc187021e5954847824f05f20292027c2bb024a03840f9804f021e4b54b2a908f049e2162027c125009e33de0d081a507ca091c42c404f81c211ac08b82bb0b4e07cc02781f718e648f2596c0e11659013e070846b022e0aec2d88187024a2c340278b2d8c323fcc1de82fb24d52c3610d83e524863cb4219404f8576169c2d880e103e611ac08b85b303b616140c38125031203cc67b8247017e50fc0ac8135161a0ea402783111c122cb4b2089dc99ef272c4e489d313ae276c175835f1f812c360c3846b161933060d381a117f9302e60587ce995727ac198898697931f3c4da489381c207cc235824f048e043c0d28c0918e51d2e19597468b8b51fc4c442bd889e171215dc46b0ca108f65e88d3d03da39220f4cf530e310496070818711261d2c0f9846b01e604941a9821b03d20aec15e89b525aa045c121823d287e013c58682110b663c1c596ce311c6a2f2469883c727692c36bb482fa857b07a40c3812506a60384449874b03e611ac58692d5022e31cc15e824303f6576a586c9b7138a586c4e342bb83d20494070818711261d2c0f982db05760af496a87cf85ba26da15ec35301c211ac08b823d06a603840f9846b022e02fc0ac813519410aee16d81e9030e04941a980e111261d2c0f9846b031226d496a8117047a02fc10881590b620d54b208e8b16562c9c8a48b2c83d307a4171846b01c207cc0c388930e9604941a981db181231ccbc682f90f9e0aec15e8b0d19430c0c70442bd807a076c0ac8303057a27fa639c0e1022e02fca1f81492a0d0aee0f480e103b630240c382f9024a0d4c15d8baf83ba219a15dc1db11261d2c19280e103e611ac0c482bb047a045c01e802502b20af47a5807706aa1394adf89e516630dec3cd8fbd09ee3e7c28c844f166107a607081db1812061c17c87cf024a0d4c449874b03e611ac5d782bb047a045c01e8159057a0c0c60589dd03d23282605c2df13b92ebe07081db1812061c5d74c09a752075c7f94baf83b60be443381db05f20772586c1db01c207cc235815925d202fc9d482490c7e219a3e7c187024a0d4c07088930e9607cc2358239046e08c418481172f1a4b5417c865103ba1f3a40bc403185d1f3e17c8e0913690496070846b0692049410c92430c2610ca092c349030e224c3a580e103e62c34087849d004a010c2358349093a1f3c93582fb0b62049410547cf869203840f9846b05f22ebc30b861327521f3c40b80cb0c7e3c94606963d1369205e17c86ed27e6194440b974b0b463d3cb01854522760c0ca6f4baf81c207cc2358bae961b0d24070818711261d2c0f9846b022e4b549ce96f7161a2ebe9748ff3060612cc1dd870d0c992c3617c86170c262c3440b9233136607749f04b0d9ea61b5431f8919014927fe6558dc9050a36a2449c0e108d6) (ReplayFast.packedGroup 6 0x1bcc8e686030f5a5d6cb43885d933e268c91289a4802f1eb407484d106ea005c0b790b109ce13a48e686110c2a217443240178f5a03a435591672312184430a88511f62005a432c7ad01d21344bad941923aa4364330858510d201c4432485d802e0acc9e28fb0802f1aac8c487ad01d213448dd94111eb2005c010814d20d1013e37991cd0c3203a4192832d06520cc437d804f10ba3ebc38c54ad82de064aa4cc2dd13c9520e1ca9472a8ff1864074545785c654caa26c2e3137d50d619889aea81f12f44d453fb8d560dd48c48192a44b04b4b8447e982a21fa2226d35f08991fa67d694990fd1113628586810e2d0b36171837684c71bbc8e641cb9b7637341668d54820303542268263020218ec0e5806b2a4945f63c98fa2a087410c3805007825a401a28dc3750a3642e6b43818ea0b726bc1988e8e8a375a1c28d450f8a1e50127f9c4bd0a2e3efe3f2879d1d1f0d5c1be4cab897a3a3a568c32906622b42253c3f501ae4894253917c96533a4c7dd8b2890df035cba6451b90de146a594c76713c2515c4ef486f88fa21bc3b092090272239e4cf88e5825a32ea437d0f706aa05444379417241211a484c814513ce54144f0486f82a243dc1aa8fa902a243dc1aa91cf144621dc4399099028a1da44f29505065a1a14a088a0f13a61874472479988aa18e228dc51b10de26bc3558331135626a4b82928f06aa180c1be86378bbe1e543cc8f770ff6511c4738636943b177ca1a486f8a361aac0a8835d2ede28b44448a27110a4a3c0a290992d7e54144f582db142a5064a0696328a3712f499287d91dae3a4c4d584550a351bee1948caa8a3712f499287db1eee1d5c4d789ab0662177ca23851b1eee1e442ef886f288d146e37d851a90df1204ab14721943a2ca499193271f7e28844d387c1032621bc436940f2ab642641928a1f0e42278a7dfc9a70f82431c50f8193134e0d740a887c10a165a0485889d1095a0cb482d90b91f7e24b4301860f019a3fcc50653e58be2169c32853e38df25a04b854f9d86623d12594ca1d26464c9c436886f165228647fe87e50f3a4f8c51086f306e20d5c8088f9d064a0cc44f19091143d4f8e1af95b2a6b316149ac4b29965228841b8956b1d4628340c48603083624b2594c35f1652287c0c49681125a274419680b101fa1e4c3ca8f950eae454427084d902d147fe2d9808123fe0fc41055399868e424220ec0d508394cce1ab85df0cd641628fad1f506f13f061b48fc0a64f286c9939333264628741729779134e4d4c9df8a20a6a71bb42858a90a69b0bac9df533f848a085c2085333a6462874b878a18a64f28749918a1b2666287caad89a705ca4c9c0c4892ca64f0cc49935333943e4c8caad89a70662286c50c92a108aa177c287851b161a1b84510532787021e543ab95b69a17141c6858916a6471f044f945b9a4b216e22edc3f70bb54ba61a0838aa4e314145c284df2a4549be2d881b528d5478616f9796a1434c9c123503b8bc6276280cd77710613b668f0816a98eb58848504829905220623e0c7c1131d2a861b694828f832a840c589a7154249c40c6892d0166054463a8fcb2d02280406384530f8228342338c1c98eb2a8493889a7031a24b40a88a1f1db211b463a8f6524de2884b3b89e298eb287c4d38aa1031a24b40a88a1d18ea0db480c8a2098eb28745509271134e287c76c846d031a24b40a880d120322884ab580ed141a0d8c63a4ed9954249c40c6892d0166054450084530f82283481d8a1d25d20cdc4f1916906aa034476c52e982a228043e08a0d2ad62884b28892ca07755ac510903b12594b86942926aa5b70f9c964c3b70c514ad62f885a50ca14aae1508246a50b0024b7d527d8c120d9493dd44d0c7149c6550818b24e1482e059850507ea482caa652719542269c50d818d125a484e1b196c49c231e04b2d47c1925a034cb80920d2436384419287c117421dacb18504d876210ec06b9212a0131aac9af93d895432a844c74ba18f020e2a550d0090dda0d0c5d09271000e24b40598aa102b60dac18e904d063d2a8650c900924e2001c49690a10fb23b5c5d08aa1134d49c68048ba114321414924ca1b243f1154b044be781662f9a8f2c365187d41361b28c3f018e026411d80c3209a5a7a23cd46d08f1402628790091432287c5868a21030e24b48dcd0a10fb23fc67ca8ff0a36f0cdc410c5df08b22082804ca19143e269c0a890c714423d94950900895cf4344573514b89d613b418e51339eee1d5cb5184e12579444e27284eb0e35439e36a86a90d3941f650f90c71441411640c8f952a1940ee0a89019adce3a74a864fcd8ae21b6a7e0d78522193e9692c83ee8e9b058c3a681029f2f117483e4f8b88be58527b5c4fb24f93d86058957a9e4b3e5cb164f07a05a0b5a6ecc32906be0df43c9879b1f2a3ef4b75910c9baf3d24a8e4da9844238026d0cf411ebd367e0e687930f3640b47de82d70a2d36668f2879a9b1317542bd86289b074d446b7d2890d3535a621b80e89a9f07341738d689a5f18f437e86b89a5b5d4436a4b1f89f62c7a32ac20f0caa082a691c437096a44ea687d3111a171384b054cffa986206266dc36b06ca38f2660c3571c55324e22f960898e70d04b2c4c539fb212e2605d6592d9d3026058816297435acc5104b8581620ccc0b44b3186d2)))) (q (q (ReplayFast.packedGroup 6 0xd4400b8673282e0dd40c784690c4a482488691538c12380a339cb2d06a2505c00b81890ce6443421c9152a4a333ac27884210c49454e304850b0a0252e47af8925105e3d843fd91532cf94436a3f847d027232ea339c35124122cb21a8d10d002e2cb41a88a2f1d1a1f943ce87d91f2a12f41af86f90a021a9ca5c8c191f1a1cac43d887913ce270437286e30c1a1a1417a86730252535c4ea832d23e544361a88a22a12b1a9c928435186a2005c84a94b90d4e0d6c4f2925b2219425628089ed14520ca47f9435186ea065c59686850df2005c23e93df27ce514c1968f5f106220cc7de90950f3a3a3483a82db06a2515a9f3c439165a005c9ef8501022a514c19686092c123d7c4e9882f10661fec3ce863b20ea161416d93e72899514e7af8f411d1d4f7e342850108fa28a41ab84bd1d1a47cc3f2832d0f3a276c83a8c1905b6271c1a8c1b506a2535c9a38eb3007649aa8d0c32918121d5c3ca91a0a7bb04b44f351a186b658ba88fc6ed0d5209aca6f435186a24f72655ccab136142567de8e8d13a512a61b084a8a0f341e47c64fbf825a3efa846c1b527be42341604fe589723cacb444fbf8652541a663c1ef0c752cb66638a2d198e3efc59680170a0228d449a835b297227ac7b083450c123d7c415882f1066164c3a7877b0ff61e7483a909505b627140da8101142a02cc22c81031fca01ac2c29459141240bca2991ca9ec30d6c84889cf06fa3d847f5c79309c23faa604d0911812273a663c0170662331cb1a8a2e998f0cc47e28fbf165a005c1ab8331126e0df43ca930d198e134428089db13da0d148d082f51c7a06d41a2833106fa1e547bb911f02520b24160866106221c0438185dd09c20934053957aa23f06d41a28f770eae447c83c81630cc21c1405393df0bba0c4412651a1a342271a986c12d261919ce74687db0b2612f43f18673090954ceb4e8e8ca8ff04b44f64fa986b626bc0a88fa9144d503e863940f28fd54961718f82a6db4db444f882a9e031b5c78086daaa47068c0d08206aa0f0d7ca7e95b106f903be3539223028a03baa5cc12d065252e2596c0172a0e28d451686a71f7e062459689aeaa0f3efca869506aa3f1b8419894fcaa1b0cc4b1a5507802e5dbca82c18913613efe00b8fbf066228d45138e8d0fb23e541ad86a70e56182451654b985ba5a2aa3fc9a9136252e44d74fc58c120d7c3708fc4a70727b44f589e506b64e0a7dfcfbf28fd530e1a289d8a8ff0d5c516947f14453efea828fbf29855416a828fbf9f7e3a32a82ca2929fb18241af8fc4a987289c3708a28a8ff12f488b8a2ea5870d249615399a84a48b2882c3b108761edc882530d8ce2447a437c73106aa21ba8ffc61920b946860e68d70a21f12042075091865a0cc4b854c1986ae4252603c113049d21fe848947f221d106e29485a728d5096e1d8843b21ad01ee058807a84a33064611825b180501ee1b88b292cb218648d08c3f182209446034017802e01ec4f4812d06ea0becb20847d261901ee03d8017110221fc9cc841b2d6e28c220dc01700f64e6420d89ad0662530c7498ed70f261d8c3ab81511f4647fc4e154c3935a55ac9fdca13241a24ca8ffc50102d2029cab58a1308fa11ccb5189d7068a06d4127924d23fe281a20dc01700f655ac5098b290312180c20d8932a733005c03d83750a024e644d692a306b23a4c3b185932b2628c42858fd127ea19848178a06a73328ac1b8935314620624499835706623a3c3ca8cc713ae0d1471e4d0b8c062192663c7571eee342a03dc47d00f604e400b83752c820bec4f4812d1f7626b41ab8371198d01ee00b807b27f54246379939880f70dc400b835708fa4a842808a250a2e1f943ce807b0de60df443f8881064a0cc48488a3080f701ec00b93fb86ae16e65129661135901ee00b93fb02b60dc437985b9002e0dd49ab807b29fa530c43281970212083c31389c2a9fb0bfc0ff8654a9870dd40cb8375002e16e4a6189592312052607086b11d8d01ee1b8815b0de60dd400b85b926ae53f417f865500f61bc4084886480f716e41b8815b0de60dd400b935729fa0bfc32a94c315961bc403d81491d8e1ac48c0414981c244ec08a8881029153f61ba8867041254ac66054c386e2056c3799357063e3ebc55c8197053e0a9c9f082092afe041c4ac45b9802e16e49fdc37505f659046e546f186ea065a2dcc375032e2bdc378801727f648947e184af09661ac4084810d0b714fee9fd886590ca3f0a9fdc0170de248962b8930f1de1482e87e85ed205141a6034943e9f5f0d14b674d59a0523f0a378c6f116530dc475146f18de22bde0708959a31221961b884b722751bc62b888650c463b1c3788959054e2ae61b8815b0645256600b857110ca188c29585b701021bc4763837102b64d5caf5829f040d21962b88ec72d9d217655c895915ee1fa6220920a810f00e404380c28f5b13bc9e2451b847a26ca038c24719fa092a027c24729f6092a00bc51b27f613443d6801710ba01c402783750de64734301970506aa3d9c17c86610fd22784b3880d7241a0fd45948767124a1ef4b128d5880e3146c9fd885d002e013cb8283550f5a1344a0c91d50cc216143f497d500e2278242ec01706ea219437991cd0c061eb426886ab08fa462442e886985f216bc0c78d5922da02041f8977c90cb) (q (ReplayFast.packedGroup 6 0x1543ad84a9297225aa254c75b00aa1cf402a875b0f7e1cb4254875891c35a0451547bf825a27a23adc0550eb624cc08d909106622384b4087be91c31d643968055212a182451547ed8e5a01541ba958114563684833475b8eb61cb402a81511fce28ac08d847d0fda0d840a88fd68fdb28c41a38fcb221a281a3adc05512661d6608d8055031226b208dc05502361d6439ec32913d116e62748fe0823716e439687590e7a1f9c376832502b64f141af8e8d0fca1e7408d82db06fd046e3ac87ed0fce2384396835f0e7a3a343f2879d0fb6164c3ec8f95097a1d6419280550a020dd43538c190e56453c44089c30c06284c0da811b04d24ae40cb810702261d6a470c72d0e7a3a343ec8f9500aa3d7c51547ed865a01544eb47e786621efe02a8a308eff118c2a693610d1d1d6e05f92ea8b731cb402a835b0b711d6639e872d097a14041ad91f28e9b02cc242473d80aa2892396c01700aa28ca244c35f1f3d0d4695491ab0d4219847b641479fb24e120a1c6ad0d5251e2057ced722f901561a88055015e0dd40a140af815e015400b814709120b6cb5e81451f763a4c4f5876505ea3f743f389c489130b6c7e989ae828f26c451a83311f763a4c4f68ed705ea1e4c7d189c6815f0d4402a8375015e050ebd58192815f005c02a80af0286051c86389c505c65afa0a3c9af1fa60b8c4cd41439362054451a83590ce605147ce40af80aa02bc067c3752ec502be057801700aa32ac28880ce82370d1484640af86a2005c05783510b620154280835f019e1344bad91ab25525d54baf86610d421aa47b685b1091222242399236819f005ca078fa8815f16c423e80cf200e13448d592a92eaa02bc35497690d3a157ca3540cf945246ac33c86890b621344baa80af2ebe49bcbb485ff0a7648da057c473126d02a625e91f281270734171835b0d4e09c42808c190f261e548168f950eae1f9c1688f8d0286051c13284e109ba1b7c3718917015e046c4ec877f068a1cf419080cf0152084c049448586b655ec7f5837c859b0d7c1be41818d5a49ba000c5250fda000202ac351002e01540c0941708ce10e47e581892d0248244e79725212212143a682cd0e5a277a166c501097e0e648b7879b187204b44f0835b059a485c1bb89b50cc249123a6c50108fa282ca4d8a1728fe12fcbb544858a0224a44958925097e0e6409687bf225e1212396c12d234112263ac872c83030d4402a818909a2005c1ba818111c21bec39682f92eb6122449a8a09138a27ac059845300da04b43a6448986ea0be437d86e10912198433886d7136a1a841ad82e31f091cb637d847d0b62280cbad846d05b635b449a89eb01661a9c1ad812d2342058c3aa875b0ca2193c95a8f950f66177430192570e5a285422091ea9adb1b847c14a038df6280c49a8a0913d602cc0968c399d72058a501c4890cc230e48d548e18312134423e88e12eb611b481085af05ea13946b6893514061a2492b8f73ae6a2852501c5af20de280a6b6d75b18730b6c7e948e1831214043ac88e10cc2122449a8a09138a114c817806d2aa923860c487590116140447089351412271405984bf0732114c03687a9142a119c5ed48e183121b84198847d187202cc7e982db0daa168c1d28d6d05c623826b6ce4318860d140634c39aa4a2482439c3310dc254923acc4d10b62467417a86610d121b6cbaa975f091224d44448a09016612fc1cc8453242e3dcc50a44898a02210a0c0c35100aa062426880170a0228d449b833101660604a3f89ed02c619c43ac875b0f8e1d3c8e5848914160e5c23685af102a0fac50b806b088242920c0c189126e056c268847d1872198434488732eb611b481085af24ae0a9436382f5056e0acc2738a17138e0c740468441030253c47228d3503c235b2439c9370166223444584d108fa282ca4d8873097e114c2d882f5242e1b6cbaa8a171ee7119c8b14c398312134423e906f233a21cc23690210b5e1394501c6d309665b441f3803f26620eb49b586470a56467c3144873938e24dc280847d1416526c229916f0f363e8a3c2c5af09a6205202ac3511fe6005c61c88731d1a1f647ca87db0eae01542c985010f0a04b4353835b1f1a1cac27086032b3e2724b3f92c309ca1984bbd902f13c25cf44ef47859d1a1f6c3ab87d91f2a3dcc33092c320f20ca419689c880ab056c376847d06ea1a14b4b8347233a104c9e287190f0a17a41968e4f20f21204721839100aa0e92439c35b10e652644f28329025a11f409c8a0313a602e40b187570f2a5c32501c349195921ce439887708fa1a14b4b834713a6104c38c832d0bd23f648758a03221b53941cc8dce987330e451484bd13da0ca4a3f847d027214041ba82dd22563adc50589372326198488c829b087a099450b815727b600b261cc15b0dda11f41ba86852d2e0d1c88f919d2106104c38c93c50f0a13942ee85e9065a28a444690ad1fb202e498990eb142e5394a4d93612f2230e2803ca3513da401c5144ff39fe6005c88694b92705443651a8a29200e4e0a7f9c6f1002e0d447f986a706b654345138e8d0fb21f947ca879d229e1cac60c8a150c06271423580e1086616c417a889307ee192c93793bd28d53fce2808a3506623fcc5144b2d865a0cc44ec467385c6271a1a8cb2d06a219cc23e920902724f7465d4673965a) (ReplayFast.packedGroup 6 0x4fd4b99818f263a012417c8115002a0ea48c78ee10a5244f212cc72d04b21efc84c8b4a8f7f3a4c3b588331f1e28ba12cc72d1d261d9c3de850906ea1aacb8286f328c244249fa872f031e11a408993d9119e096409487be84b34714a658ee10012092448c91151622096458b472d8e5a2734749876b106642647af8b50939b431c4f1472d8a120dd4355970528c244249fa818f08d2044c9ec8f6f0cc2233c1ba872d0f7e04a48e28ee104920d4c9f647bf8df63cea396ce930f7e1d8a28dc35110e6028c28d463790e60d4428480a306ea18dc9fa89cc8c6f028c4d5872d10e6028c4e889b10d564a3c30189af15a218dc82d472d81461cb44d5451b8d163c5409993ff0a1213441ba910927ea063c08981152216216440586d505ea0ac4127908f2122146a396c0a310e60d44a1a872d0d163c54094950713611cb63458f1502664ffc8dd910b22110d4600b80a310e60d444d392090e590d4600b8c0906a25612604c0a3002e269a05bc4cd20de14347d08fed016e1bb48254bc9a6c60e447f686830a1a133435590f7239e1b9cb1f94610da61c6c2e48f5d0606537cae38544968f13ec90f4b4188aa4992596c9a9143f45fc511497b8e4625ea50cc4cd0d0e168c3694a0388761faa4f1d09913d927464d7961b133d273e2f280b92b1e4af426f9538937b44cc3ed497b944e25ae0a8900b1451257677e8025042a57aa3dfcf770f7d24ae18c920f063d242e8638b4690e7028c3b0472da132278a1fec50702a25af43eb83fd05223fba254cfb123390d461988a1e81fb1154b098e928147005c051872d01fa0d44204cfed2f7a48242544351925a505cb43920906a2119c510973514190d46376892d0872142c510835f06a20c94194871d168217743538609016649ea1a8d453143503f600b80a30e5a0d4428480fd081221cc8a084671ee624d2439c873145a1beca2948738a125a1c268868b1e2a4ffc099887322824084837910b233a119c7b78ee1011614ac0e986291ee625744bd860f174d21ce34593ff072e3c540948a2d126a21567af882b08b245c2339d6671d351066a9481628813543407e435181fa102450f850506b63f4c43982db06a226f2204ca1f01fa547c50d40fd81fa19cc284968710aa28d437d8507104228bc8a090210872119c50580b3142e102433084190f721d5c7bb8f5711a12156284968709a21a2c78a93ff026621548a09021233a442c42c808b0daa0ac451a89c7066208f242ac6732d0e28d451788438a0e0cc40c047ed899a1a2cb79472d81461bc2339d687126d0e7e1cf849a830302ccb08944e8147062405180170e5a19cc3f68b2d0662242c27d86fb06be06044e282e31b3e30620c0c68b099a0bd48c18181036a1ab4516946b2c1216d422d8a088fdb215448584fb06b6210c49589eb138a0b743f6904690870d6c35384fb108627ac82387930f363e547de914f0a2e285426191351411210e1ad84fb1fa6210cb0d911705b61984261945313be279c9b38f1292570dd47e9887317912156485835f0d1613ec26686a712560b6c171896b138a215442b94532186270426189b91f3216bc23884b30d5a0f9cba0839d22c626ea4b5c35f230658d4a298a2d26ce5a54504492b8d4e13ec1bd8fd32b7a1e4c3cd81291f2a3ef424c914f0e5614642728a150c0610e407084329217242c1988a26921758d4513467398fe19ca046cc7f011923862cb83be8e5b2384396832913c51cb64708a1906b61a9c28289e30e5a411cba087930f3628347ca8fbd01c21cac99286030986417450048e191c2141450c890b065a2744b4b924892172384376815b068e4f1450c86a7223e1a14282872d2dba5a5c2098a0d21061c6407084e52f99238650f835b0a0a28647c78873222e20c42618fbd0a3210f450689bd226a2802051c18901451f9eacc8eea81fb5a1c51040a3802e5a1c05180fc8ce73fb404684a9ab8e0b5e7f686830a1a056c37689cd0e361c5c1a48ee9016e234a051c6f9121628a45108fed0252143404684fb13da0ca416e835706f61e543cd87571f7a058c28c80b908aa276cb3f8a2e811b1bb40ad8347278a14340ad86ed09e23fb49b180490d0613341a3911f23ae04c44058ee92b323f642a2808d0b3a009436c80a3054609f207ed687002e12a43398a290a0a27b41ab82dd208e1e4c3cd902d1f7a145c28c80fd05ae10f40e68a17226a271a339c505144213343458a29146a0cc41ab87e70ce6271c1bd87ed839a1e4c78391f28fcf16c417a81810db2276c9b391330fb603f20c0c5b105ea060436c44a9ad0e14143f38a35145e0cc425447e7ad0e28a23dfc331288d1e6621f93428ef710c4074475b873a126a396ca1b095311546cc8e8e8237177c3cc40fd89f6145c2618a0a80ab5cd457040178eb61be400b84a90e5a046c02a87bf0ef60d7c7df88e101f91dee00b805513d11d660798f60820304a40b140fd81e65c2c60490ab01f9005e02a84a90eb2046c848875b2d020c9439680170a020d6c3f68a2b036a18247af882b105e20cc2c9874f0ef61fec3ce907505b60404509892b02520b2433084591d2e40bc3f390a49257046c02a80170166116474b91cb02061f9e0668a0700d63aa23adc7e70eb31d6425480f30e5a046c02a850128a623847b047598e5a0154b1a8a308e7b12c489d44a98e5a))) (q (ReplayFast.packedGroup 6 0xd7c067430f80020bac1948aef141624dc517845d061d2bbe00082e5002e0dd40518aee95e7461c8de4af18992142496e80c322b23472577c4c90a12148caa490af0df2056c37694152d0213c417d97912e16364c2ec9232855f0abc0e04ae78a065db2572c84315c92b862b792ea8f5b1bb43d64ad186ea5602561d70f00012ae6813800095231bcc55c4a7f805653da37ac6f52749212611c884894430ab4a4a4a0d8f8229fa2a6c4630a99028e35a80a294071854308861901d21512500d1cf0c221854b2680e91ea5278e17892348823548c20849d18a0654da4e6c6832c7126ce1789476855f0abc845491789fe40d2471c6ad22c521ce1388d508917158c245486d8ab65c8242ac43b2515210e35a88e28eb3141c5ee46e38a1213241278247013255ba242d77900010dde742956e802f00041728485002e0dda0b2c35b00020b9435190910eb213647c2401780020b9400b8485146a0d7c0c4893500021a8c441888706fe1e4c3ca87971f2a1d5c3c887b10e4e1cac28280b309c213743718165122e04a48e28f15072e198420785490d751f5e3ab9310890b005c00083312ee21214000955b13611216000833103125dc40008331126e2f943ca9010802f005c379850906ea2a4485743fd8f3a4042187c0010a121324a9a417586ae33ba00bc01702ea0c3c516830f000228d4172839da77e0002187c0010662210cbb88a2e815f28840c7401782ea005c49a8175002e24c41988fc5126d005e884850909920624b3784690226005c42c830f0bfa02bcb85891905d2423a057c0170a12132442c830f0bfa02bc1ce81510fae0cc459094a513c50e765618e00815f0cc400b8509099221641879109087202bc0a887d713b6177c4f1430f8a1213244e64017802e1894516830f1c050e0688197ba802f442421c8331002e279c4d583fd145d005e00080af0fae27b4afe8a171416512400b881e815f02bc4d841758a120dd40ba837d961a063a0bac00103120b941bb818902e90ddeb5f89ae82eb0004aad833113560d5c4d940178a12132422286c28003005c05180010e410406349839d27fd033e059850514020dda02ac0d515c100060678a0d00022b440808fcb2a9205d48848055087221cc4e8410195a2033c506800101460404194837d0d2256ac9ff8129072e0e0442a8a2a8703028c519437d81460dd45a48b4f1ebe20cc3ce8e8b20e904061ab8a0d019e00041be87950eae2eb409495ab014628341ba8e8b10da2b4450680010a12132405183811725033e06783311405033e0678a0d0002142405181010a0a02cc2428b0d1729040650680a315a204045194ad1819e0004510c5091619033e0678a0d941a028c4998189000128360518933014600041ba90af14560dd40518001141a26b484c9585064a2884749876b10663d7c5194a218dce44248098469021a2cf4745953e941b00041ba90af141a028c50192a32d25283600080a315de2bc41ab83311365280e0518a3085630ac45014a078aae16da501c2b31e290e0605984590a0a0e04500c7950f361d5c50047d78662141c0a883610fae1b843308f1502523cda500d16f232e058a4f1c507017254dcabb49d181462e0c8398b7a939b0d1446e49b38a0e28741be84e10f2a1d5c7bb81672b52511a080c6e10a0a000405982cd0f2a1d5c7bb81011ea921b60518a2b10da0b32439c001014655240c48a132e6a24ca0bac175000121b63ca87572ee653f20bac32521221bb46a6405581462bcc1af805502a20344644817480ab028c02a441d8c1e10722edc613042e176a434c505017255ea124d2dd263e0922214c15b0de60dc45658c7f2b8103761fa8a02800310a405180dd144a000451984fb10d227a4194886d13ae0d241ba8e8b05f636ea436c35f09f60df48f987930f2a12847ca87570e4e1384abb4869802e028c390850d0d22475c2f989d701720cb4242442981460004519835f144a28c419895e080030dd40c98375032e03748ca8357085213ec00b80a30e421bcc1b8815b26ae2b2cae08d57000247cc1988a30800303cc31584c3140e07344e180810b662ee40008ddc8f7f0bec715472d86e21bcc0ad8acb232a0d147d7922d042a085c134826b25aa2b2c32a85a72a01146e6de82fb023336f46e68d5705660abc14f82b1039a377c6868dad195e0464791967281fb0e4c1ca8d6881bb10a427d80dd014626b407e8a2a81bb0dd40cb842901ba146c27d80a3146628ac6ec89e88a370dd405180dd05f63a2c1b88cc081bb005c0519327282a028c06e8a331462547c51540dd8de646244ac8b290d62037407081070212188c76385c92d9e3ebc55c829f054e1e249358919136510a60518a24816f1a0c05b42598d56286433b851a815f10a44d240a3802e028c43980af04b118de0a89650815f02bc1ba90af2f56269c391907c8a373eac8b340af86ea42bc51080af0e5a0dd426890b109ce1394857956b2e0e51cc8e686030c22185428d863710d25d6a31bc15114024134506451b90da3ec2057c0af09a20dd485884e909ce5eac857832506624f145c389090c6d02be3968375215e146c3df8ae7015e2bf23dfd41905b63d1a396c375215e269a31bc6ab0da6168c8bc8f668a3716c48dd8a2086a33b0c18d854484b321cc1a8850901460dd431b851b04b2505c3418fed26c6) (q (ReplayFast.packedGroup 6 0x19bc8198cd90b0a161c312916b13dd1d861a4815b0dda5a0400096f113fa27dc30489dd13f20bec1708e230c4a10840c48e2108b2249a28dc51b13a6146c00089cb031626723a6c4592c223b6237dc5071e79146e37d851b068228a466d89a88df7146c378c00113e91b962ef8b668c1b1a9c3064665a43a1f02306c5df08b202cc93e45918a0e40c228dc51b0a930d046ed451b8002268400089fb13ba27f43538365224220ac98689f317ca12160c48926881b28d449b8821145d0ff6283866b1ef50e76283866b06ca3dea1bfcee3045a3802198c1b504150cb60dc841a86531a9417286c0861f4c2470441a99b720a0468d417d898e2cea0bac3991d0d05961a485f31d41052607480e103e6351a051cbb701ea319a00bd4cd1ac500060ba8165002e0cb40b2835f00020b941bc87931f2a45442708868802f0d7c0a480170146274c91f8ab882cb028c000801702ca0cb40d48a2905ca1bcc1b8815b06ea4d5c1ab851a82cb052400b8ac313a505260a481652b5a00020bac0170ec1059656180171446005c0b280010292028c1728fd3144e1bb41a485f302ea413c950817d05ca419a15dc4e5290d05f61af86a30f261e5c7ca87b12d9a453c360860326b2283a0bac01700020b94051837513ca0bec1948dba82cb05241af801710e221d4000821b014624bc172837f21761e4c3ca8a271f2a1d5c37683490be6454427088d102ea0ca4390904f13c9052600b837502ca18ac15d817d032625648c48b291f5e05240cb42bb802e2b0c5144165890a2b0c0b280171452288c4d4801701460dd4373834912b24b0c0ad842906e20c740cb810712f24ae20b2c01700020dd40b283310df6289c51a89af145a3ff4379815b06e21f949ab879d032e306439689c482cb05f40b282bb061e26ac4ac918916523ebc07086b1042e188a187c01700020c3c0d489a8861f1bcc1a280a306ea056c1b893570e5a2b4417f8dba8577005c0008a2903533ff41fe87e482fb0004051837505ca0c3a0b2c6f1002f121400b407b896650aa00bc00105ca005c1ce81a8802f005c0d48165135606a40b2807b1f96268a00bc1a902ca26ac1e0801701461c840d4816500f605f4b4090910732267c1a394e51c85059600082e5073a0aec03d81891262005c05187210df2059410d800110f621e417281748577062420682bb00f63f2c0be89de89bf397c8f18c48857701ec37c96812e164244b9282ba881b01ec0c4801701461c841cc8fcb0a161be437696812e16031c05c8c4304434804aa787168353000420681a900f6028c00b9327098205f44cf8fd106ae198411041a9831206a2206c017014606a403d872108e645cc25781890a161034373956b232a43f430a861109be54248488fcb0a163f441a3868f0e3a22d492688b089bf05f44cf440daa0a06a2130c3492cfa2cbc74842218d4a0b9467741a986ae06a403d893726a6247a0d4c07b0352088437c82612e16424405882bb868e0a6e0638c3c84c3140400084c105ca0dfc13087950f2e137c3c887b100f65a041a3850b0002547433091d72c86177451780b308b21032130c37f0f2e1ec43ca87910eae01ecb40834700021304285951d0cc2475cb2185dd145e02cc84f84590902102a110c17d0002028c1ba82e5266e27b47158371031d01ee242807a82eb02cc1ad8501000213043518cef1d920dfc33287930f2a3e543ab87911f1a5b3427084dd0a92443c84f4093a99a42d203dc07b0442098203dc22100f6024c00095ad1459024e14d832d044226bc49a817d13d6056c00b80a30e4205d400b80a30e420004332807b06be18ac28084c105ca0dfc764888711061e4c3ca80931f2a1e448a896cd09ba1b9430685490b2202cc1cc840e8537088449a801701461c84280874d00f5088603d83310002005c05189150e4101ee242822100f624d4130c189135d01ee242807a842717848218758823302cc731407b83520a6c11089af00f6056c37983711596046419296cf245a28b41329091042a084c00084c10df609a417286a511120d5c83a907b0f261e5c0a087790f6244ec36090d51fee03342c289c514120984867860b142905d600084c102e90466379837102b64d5c000817d05ca27ac1ab811880f72c3428f837102b61bcc565956b01d2501c379837102b64d5c4ac80f30002028c15d93e500f6276215dc37505fe0a761728dca844308840d4429b835228d4110c001098219a40bac6a505ca05d20d4c01701461c820bec17d0df2000400b80a30e421304280812d0cde0ca4175829b04ca0a740d482710272591499c8cc5199e0d24388970b045a33320bec001002e028c390812d0cde0bac138813906ea1a6417d8cce819f1bb461e8c010e22313c11082bb1821005e0679415002d033e1ba8509019e05f49fa467ba5060c7a0bec00105ca19ec2848b0d13da000457793bf13cd033e57784c90a120004067867b13ce277c1ba8523031e11a40be467b80020bac0518375061f0bec6e540cf8312033a0bed12713c1033e0008aef019e279c4ef858708a2005c28480a315e22494059817d2efe27b20bece991899033e0c4975715de005cbde84c90a12033c37385230f0611dc7b7867b244e1cbc39984b3205205f40c18ebe819f033c000934d061d033e1878aef099214244988a0508a624c400082eb0652) (ReplayFast.packedGroup 6 0x3436367871899df086c10c4cdb8132336608792d09883130c6204c11982237424b7c3c108f5251e4a3800112dd33360448cc580b21ff2660c03d291132fe87d84b8995f3bbc34891c28387070c0e0852b251932ae2e289dc994700044c9437f8bca0dfa648c4d32da23de49644c8b8ab23bca02fd71100bd2f3e5e78e4107962f2a5e7c3c5078e2f3a644cc711a3e09dc6484c7184ea0a3465f4c6183a6074429480090389315e2b6854b0b1e403c9b94c4d83a2074c00993c09887044c27385229873034456140a38146305a608c0f918cd300653d8a85141a53fc53e46438c8633f4600414783423f640a38fb10542197a604c01300160222600d655022d2f9633b8f3097bb14d4b694bad840e49ac9b48ef4972b15647784b9398b21b525c5d12503092e1e2bc86289707186407486150c2240a49e19406970315c42ac85bc85033184638828118ad1036206821096f7470c1ed910896eb132c8da4b6f87820ea25b5d1c32026440a5aec02b0e8e29fa5a7c3db1dc12d2e9aa932e969315748d240bb811e03d405d4b3d8d4e514259dc4271d8d2ac6558898e9643262c0368982963b59b47244b198a165202532c60914c92c5e21f845116e92c46304860b17012bf622090ef1f012bbe49389ef00da26da561c9a300da266a55ccebd123d2ac64ca89992056265a4a1c0d101ae250a557ca3f0732290a549d57d13292996558860b153929461cc8a928dcb1b945b54a1f950a19a450649a7934e0e644d14a0f8a06574a4e8c6091331245648a8a650bca2aba48ac5df0bc65c2a3e6c7cd20762e2a43dd55d15511f362f285df16311d7e35186e121891d7664596f5193d05ae280903d0f9a1f1c3af881f02d61384a8a474d8a0e177c059874c8de3086c1c084c90a124424239811307f9103601c91b086ff02e461d42138436346c613837f1e2d033e067821313c90e7648a8acc84270e7437880cf0426103443d86652c6e1d7243dc6f1019e084c20683430ebb289c28385e50c3f1b843ae8704873b187c37880cf042621ec1ce43fd84360ff243dc343144a0b840c389a906ce22c21cec0cf073a084a3c2c52d2e350e76512839d144d1d767f888188c3f103410d80c7019e24bc05886f110f6033c4f286f10426103451386e10eba289449792bd10461ed41a68a0f0bca141405889cf0302563c1cb8a2321be1e1430f475d925e1b8495e88230f6a0d3450787cb10323e54058915f20ee180c3e092bd10461d742f28505139e563c0b1839721be04a421c861f23da132c2728496916b04d4704488786ca3782378c0cf0de1220e1b493d12f95033e20680cf043606340639725184d21ee1a18c3c904b178c2f28a2c853704b467681698ce24a0451840cf8426103406781510a0a02e443d8168819f103414d80ce8813178c2f28b6e853700044d089dd053604e42e280010436062449380b1018e2fba14dc4090312000449380b104360d4c14d40cf881a033c109465987322c8a1fed08f256e566476e40cf800226844fc89dd0d46033c94c89f2819f0ff410d84c91b260624000892701621324285821b02b61bb43c180c7019e27dc2f18c4f1dd217ea067c4c90dda1e0c2858fcb2a92033c7b743fd800227744fc89fb0a0e1b841fe866b0e060d54411875d0f9641dc4f98509000227ec283821b06a6062449380b12622058c0a781291e2a196478c4213881a22d41098a288ef31794627421390f227b444182130ef228d2109c879017227b40a8850704261f046518824842721e444184d113da086c28482130cc24ffc97e9103110d220e43c88830436063449b834314a1220e51989ed10f228d433582130d32328c09c8cec842706344418937042628ba412c671104a05aa4bdc5e513a120963af8825291922d65148879031626c23bcc3430ef1221e7ef88758712341a3b0c50d2e25146e1b188b0881b146c206887514521d844bd4875916a103428d8875163a2c6c583836705c20ff44ec8343116121d645a88750f82103428d88870d4a287a443cb43110e2e3a50fd29913c924564858b4490eb22d4206851b145221d428686ed2e26287a43aca2513ca21d4513478b8d4e3d7c3c596a4916b10343784869850a0a4416a440d8a36054420686f92e1621a41a788b5031a1de44f69651124922d61a781510dda22d44f6965111a3063449248b58a161994264818d06ee30f4059893712660d9c17088b1a8820e1c71348698df25c2c43c8869282e05bc00097ab031e27dc84a84690c0e27c2443c15110f63eb2434c87902de00044ee89f905f60b841a4836706e6387a206c51b10d2103243dd1650ea921a643d818d218e18dc49a440d93da146c43d89db081a063449b440d90d203cc2068883831a24dc8848467241a285a43dc87902a2000480589fa90f300044fe487586ce0ff2438c6090c1e2d7233dcec30cf521a61a086648f2b047497d4761800227d44f289d3069e1de22dfc60f08820354a13451b8a3616fc4e9800113ea0d3c6ed45bf8df25c2c2df8761069e062c4cf8779ac6e19923b0c0011342000443089fd13ba218ca0b850b2d021bb40ad82d713ee04e42e2860924a116fe37c970b00021d844d0834f1362142cb40967d1356182472686251a92551c2df8e488ec3062c00089fd13f21a8c4ee96810dda0d244fb86090ec227cc09c85c50a02)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd0c40e81811326177c1a0834a830303fc40e818113161ea44c0834d131a5524204434da4361ee43c8834d06822612204c0ff0812261c0c0898b103a0c9424187c0869717f47004181913e20a40c080ff031a1444192834306961e0a44fc8290cdf19bc07f48298c6e2074370818101fe0c944c98459139e177c40c9789131a1184bc98e6a903b3d5407f418181fe06041c4975a8f53062c07f4647a5de0d3231bc511064a102406744d7a402207436a4409867e03fe07f818108124824783440981fe00044fe80ff0a220c9406780ff00020604192840909ae27ec4d0882913ed135e00084d1216242bc272863708e622dc4fd89a113de27cc3708151244612fc26b876301de180c44f83af085e27c231bc001064a268431b89268813191c0c480ff0002249c1a280c70811191e07f85050002060426881891c8a191c4f7886110c627cc4938399097e02cc22987a90b62467417a86610d121b6c90b89f108ce238a3d4c9ef124e114c4f984bf0732022c4db806d0f5227c42338b9923c62f5a323c1811c8a0624268846d2eb616bc17a82b32a4e41bc25983e707de00fc9988dad075a191c757976081ff26644c4818101fe3bd4a0b846909a2062428590b12cde0c945738f2706be2b4c7c04f2785ba261a569c35f22ca2b4a573c181241203fa569ca4715a63c9c52040ff933203fc4c448b789a2062485784732eb616bc17a952709660f9c96693312ac103fe1928ef51e8e22dc7ab8ae708d2442407f4f57a15e03fe07f8996916f0d147a38997130226148b28819116d2b9e57389969e8f062477a4f3b82523fb42e24ef5923a3a5c37c8349018e5c2c05a8c2695cf263457389929d2f2624749c999132e0c94b1a44838a06120a743c45308822a2a07fc98701fe263a722c2b119571a2cbb34409939617f420494c68ef302d43bc4a43800227e243cc47d000232aa242c00113dd06062428511064a033c1a38511064a1214067833f030221e424241818a220c9424280cf067e06042428e45148539361a289cb0bfa17947004e458002062474b4a43890a28fe00089fa830314441928485019e0cfc0c047838bfa031c49188252e4a313a0c0c485000206044934485890a2652381c3b10fe5120e1cc84bf0ce243742414485890a0604337c18d123912163818325090a063c722850b2cde19bc857898909921be465186ed06921e0cb858f6f0bc61c44700466f933226243518f47147e0d847c284e122ea261c337898e947f28ec51f905714853916381848506a614441928e4d1d251c0e19f8703156a39145248347068a2a141b08b710dc2299c1928e869c8b1c0c0c0818912911c0e19f8703090a26241a286f91c891c0e1a38996890b06040c4891c830312140c083410e05388652096b114991c0e07981810e06031c77a8f550686142426491091c4211b44c285e5016a313cacc886d1edd388607980c71e7638827aac343132d1c0e242870313293bd619f81808e0706041a18485133206043e0832509fa3bd44cb86e10cd21c0a77ac18103162602710c5fd122a313a242cef50301106648a8f54830338844fc8e2101e6144419289fd1312033c2828347068a27ec4e5818113ee063c20c84849eab17f4a634e21800226541928f550df238827aac0011eaa265c1a48f4701e6031cb8580b52d1d3d561a38f429e8f0004add4f438002265a79dc0b513093cde000898a883b10748bd97ca9e633d0cb1740d381a60ec426381450d4a12ac8784f239d0a28f25b8cab300022dc25afca9b00022d7a56ecadd0002292a789c6ab09a246ec15986da9e0f0c9428880ce999f4ce434c89eb28f63ae40968cce86970d2c0674ef58a220c9419f80ce9de312bc7b14edd8002266240ac001131d1f2e1ac95748f6b13244028059810a016402e819c8ebf5ecc91944858d6a141c71584c10cd227f43af86fb0b0a208c3da87cb09060e5c1cc89ef099e20544f8834d09093b668c58b8a9d930d24b854ebfae32298256bcad70002290a4a8c951000224e2569cad3000228fa381d0450e053af653380c72e3a308275cc2e113d53a2eaff8e8a9d530b8451d487190e25e62750c9070d3204e46674e97a18e2682414c829139d1da61ac81450ed1200e0008a751492140c2ef8359028a0b74a8947698bc2200c3b484db1fa928761ab91f4941f140c1ae8a1d09c21da23ccc0d70f31273e2ef8a0e92f71fe431e44198312249c05985070dc20c941a289cb139e25ec20c4e93819e2622747c367252d3a1ea2e954a9d0b00044c04e63aabe29e2726c001132e26644c0836128ca0d144c34e458002265c4cc89812d8e261207dc0fb17c1390e173952a9c571c845064e2380022472710c001132e5dc44cc4e1f805607b41e593b714fd2f3e10d91b2979b2f3c5e64b7f8a522dfa6efc55f048217fa5bfc5330bfd2de62e782350abe5f6a5bbcb7716f210ec5bf4bcd9c8a2f341e48e3e8cbf42dc32f8e90962f115458b4dad81165274269803f07cd305e6d68c169bbb00f40e34dd980ba0f9a6dec4cd0cee1b4a3bdc393072a1dea6d6cc6701ee37426ccc5cf1b3136860098f909b3f154c2e781a50b62165c7ec87d50a8a3ec437a4d998dda56326b6c5831ea535a62ad96749aa317d49054061820e018268fc65728dd0186030818329a907be6e98dbb03de2eda608cc11176d) (ReplayFast.packedGroup 6 0x1f040c684c10d6a04e41bc8ccf21a6249490689e086f303b435a86990272210c55c899f025a316a0acd73715e605641c48385280e14a4296855728ea08440e9834127c10ac60c0800106f242bc4f9818106f20ac417680ff2ad600041928a432e0a0d544d0863713e205440a280d729f205e21bcc2b1030200044fc968701fd0ac60c0800101fe1ad41bc82b11c550de607f818105da000416989cb0d6a11f409c88790de6000417d8e8b1d42142c7e585f30e2e4804664839913dd0bb619f82d3030200049e942d381fe0de47b2837905da03fc0c083250e1a17443a0836d0c8e1f0434c8139146227a41b182d28e83054405c956b0c8e1f049f889e1241a2342323d47d0c221bcc10d86468ba30de40c585d113591c361a183788ba3060407f837905da0c947b1836d28fa12bc30880b90de6062c10d956b01d221444cf94072c8a1f04284818d07025cdc57895990ba1191e8848509031a0e04b9b8af10c821746ac6891886f303fc176821b06a6142c58697a9030200044fc8181064a03fc176821b06a602e42e88151000218dc9f883788c6f00044ee45d18a162c3420cc001134110564d289af10aa268a176c33f068e0bb21bcc2b113e50bb607f8181017255ac000832505da0544282800113e2035c1b18145245605e2176d56b13f626840c48959165227c449380cd0c06110432342b18a122c3485741818562063415882ed06f2505c2348439030203fc37991cd0c06142cb378bc91316263c4c68399232212fc27e84090f7217742c991990e2d0de607f837905620bb4285966f1d32060417d8415150a29a4aff8a8314f60ba42c381390b8a332a20ac18105620bb4285966f06f20bec1928f2705d2264c4ca86a5259e2a4c40942e9869218dc28580ff0de644242648d93082a11a4174923286f303fcab582ed0562142c0c490b1095e405c0c086f321fa233c30a860308e6505c85791952cde18dc1a4830706064ce427883fb0016007404d870d0e2e19849568c011e4e216a176c2b1030203fc379832506a60bb41bc84d12e0a47348048355060e0c0c18289970832262426882dd049204e44c985df19d23864142905884934424284846f08d217441248483a57e1a7a20cca730bbe38021bcc2ed03123c8c1bc8997132a557c4c44379828a29d45348a7314ee0b943e542ed831255ac4c08989131a3c9cb4242b181fe0de417682b106823d9453342b186f218dc48e80ff03020bb420c86f3064a1d043cb82b10f525c141aa848313111ea65428ab310062ab2158ca3d1496292452382dd239a11642ef82b08f2f29a45398a3b14ee0514507474185da03fc0c084190de60c94ab587a90e82250c0a28363248e3b5c3c9962f150a29f435587968e8303fcab584190de60c9451e8a4914820b748e6844106ae0354301874125211ea63798a75147629b4355814512861e5e1fa948a88335a1c4ca42ed86f20bb420c866f8df20d3cb854419830203fc176818b06f20d041b68a5f05c210642fe8915071238e220cca392ad6250c0768c7c85db0de40c080ff0c6e0bb44a5893f127a0b9435a955f06ae10644a846378df23b22176c0ff03020c9417686370cde2a0c5348a8705c21a94281866b0bbe42fc801891714fa131c506954514f519be81c82e51496291c9998a3a8c6f1ad458682fb0a12147c4c984590c6e0b9471a46378d6a0bec53495ff0b8a3a82176c18106a603fc35a83252ad60bb4076863701a219bc5348a8714fa1a940a2866b08821e5c53d84c707625a4490d479788da5cdc34c8c828cdf0b941ae8afd16be519453646379482035463742ed81fe55ac35a81810de646241b8815b161a2ca417d86af1596147c50193e505da370495a8e8688330dc43df437981fe18dc1bc866f04365accbc98f65122a3af21bec37d01fd0de61bc866f0436031c48e80ff04365acc20c43798cde086c0c080ff064a0d4c2858b0d0f5224e449f894705ca1a940a2835906f21e4c3cb8ed70f623fdc4a09547128605da3d4c0b50f07086c3bcc0c7184d19be33780ff2ad618dc7b296b328fa252454c8ab30c06110406a86468c6f03fc10d81810c6d1c0e88a820e8cdf1ad407f956b04360604337818b06da5acc07687031272252cb8f89430bca0d8c63b886d18f51c0e07f866f2ad602d40c580ed0436031c0c083890e06250c5f0470394823aa406a8be28cdf03fc337956b043606041a9893f14fa142c7e58e8707ea1a9406a8b0d14f61fac51e84c707620514b48466f81fe086c0c083750c6f0d4c1bec50b06f9120e798924688130e6427e870283030d1c0c0434d9bea37ac1a5c401184d0aa625984af1f4906060c083450bfa2454700418181fe55ac074834d031a0aa42688f13109a0602154c0ff2ad60aa41928345081226544c4898506ba51741a5440995662a6c54382e52d090d36154816f067e063a1a5d54b09c25462154c2a9056706244c042a9868e0aa2158c60314390aa607f86f3068a031c1548f132d0e47348728a4b14721de449c42a9867e26241a280c705660cfc19282a9147224e452485e5016a0b9448b8c3705622b5a154c345018e03fcb2c8b0d1522142414f82a9132a0b9461b8e3b0cd23afa159c34501fe0cfc5b8894b15ba27645439659016a0b94548829f186d060686c8f5905660a7c7cd40ff8c6e266431b866f01fe)) (q (ReplayFast.packedGroup 6 0x1614a1181038166215c0ad96e30206033406a806b030a2e2c43289bb20920e849134843906a11ec2e884d9138607341b78421068e48b427d84271aae354c42180a702c23274155824f10ce154c39a484388be58b43ef87fb0fca1d44b71810304be331a41bc9d7015e28c20b3c0ff02ce132c81496da906b11ec411c34718151746411847a89b311ec2e8882306de0d1c26c82f1036a061c4998837106a13147fe815b1f5e1bcc916814b0d4a1f7410b821513c609ac3d883b30b0a1ae433082c9105300ec76c44d988f6208c27d84d88ba311ec1b780e3068e061c49a85d1124513660c384d890470dbcb82447b8a2211ea40ec62b10e120660f08c569027167c5c9416988fa05a2401c3471e111fc6a6491468fdb0d1c3f847eb80023c9a204c43b08111f5e17295fe8f97590474547bf962e2dda143c28718e11bc61a380ce817701543784029805202ea37bcb7b1dc1176e37b85da8f730d1c43647ab8f822b5a3d4c6a91b791e5e3548be488270d1c2094739868e1ce23bbc0551a990b1e1a382c6858b0d1c16242c9868e0b22161c34705850b061a382c086a70d1c1a9476980aa590a3add4bd267d1d562ea93c282e30d1c0b8474d868e54423a5c2f715f50c6e37b831a8e8311f4926473d868e545a054c0a928050b5e63f82d6889b1344226471786861eaa386cc5924051ade5189239138919bea8589d689b324cc91c892088f711ec517818706ca13641b5941f13821636210906089b324c44ea80b106d6031c61f448585ce1ada23fc43d142111ee24284fb068e061c23d84c508fe24dc91c89c70b1a3dac3ef87fb13b613641b5815b0dda0c7c06680d52486285c691860321e511fe26286a309f619ba23dc187090a11ec5198937204a506c22f8f6b0b0a1774a04447b89f61c343048685204a506c2c28d490bba39ec3598e6f0c6a11ec1ed87ff26c639947de87c108fe1452386c4fb192624ca337c60906ca3f8c9534485890a28b424281870a0d16361b5941e8a0f28bc49885072032471a242c58d030e12122c6c1870b1a13ec337836b0e1a28cc4ed9239283e271a386c6090d4e45dc4188fbd2ad23dac499466f868e0bcc93b414b86d606d493594ed0295191e0668f4d29d918ee31d86390b0a177410893cb049d052e0a5913a83df271c0e68d55273a4e8c0f7458d868e191c2c68dda8c8f061c24283470ba30ce46ed458d867228b2283c365145d136627d80b108be4d02242c4fb126a324c51a4427839610869d0873d299910663128a2f138228441fdc60f1ae50d1e1a380a8867f12f44c7422193f20bfc4db937b039a0b9c11040ab86c202aa054c33f000202a44cb433f81520cfc4fd424986ca471c899882a81b3228400088f08153092405480d884930cfc0548248868b29340008ade81530d140548edd01520d1419f89fc868b0d14192835f2bc10d1627c8325068a0cfc4e585e52ba60d941d443cdaf1e346a1d4c8192b9a208a1cfcad900022912055c79301563b5c7ca84db09b23da21becb7300022ada174cca313ed0b4e25e90c2856333fcae9429f80020362054c2b1000202a406cc055132102a606c82b100020dd41699705053e0d544cb8001064a13e4054898e85a70ac4000899705620b4c000899300020c944c0876905d10b4eb4380d8853f1aac8c1829e81b30ac400080d905a60d145334379996a379c2408dfe85db2c4c9ed84e50fd90a7e355868b099a286479a90e921820a7c24d83910752003c3f042d385620154169800101b20d1453141f185ce476c2c6806d101e1ddc0f842d381b20b4ca6142e9868a2612169d5690fca1e74b4c82b1867e03649e9429b88964d0206cc2b101b20a6a158c33f054f01540c9429b867e095e02a8196842744ccb0240d984362564b2c810701b2084c5484249800201544fa4213854e084a110d3a31aa502be28380ae8303141cab487d70fb5059e265839e82b3095c6c84125937a55a207fc4cb0eb502be7b587db0eae3ddc6874055815e03fc7b28055031a02ba02ac0af068603fc057805502ce4424264850907120e140ac86f306ee1cc439984b30d5e3c648c2818108c2109c21094f5024a1d2ca3a84f106820c341e64181a2b211dc1fd84f1023e4becbc68eff2cc61a5a0b3c0af031601540c083250f82056434c813902ce0a6c4f392131249059e4cf89af1356247c096874c82b30cfc057c18101fe0c9415880af044205640c48bc92e0a0d5400085050832059c4f94221815e060407f82b100aa00040ac82211d160bec17442218a1659bc3798001264e04e443c848507323a2c17d8221199105661be80af830203fc1588055064a0d4c057818902b25c1418383052e0a0d5437991cd09a2402428282490832059c00089f282cf054443c81671f4e1d520acc0011d160bec169932722121424237812502b252bc51f40af81fe060405796872cf61062057c1810562015407f80011d160bec16980af264d0b4e000847d10f23a82158c34700aa06040008e4d13f5056600089f680ab174407f82ed05620b4c337956b01d20564158818d03020bb409c82b10f820de42e880ff05a619bc0c5956b064a4fec567812d00a9174615880ff070a5c1202ac0ed0d32254c572805518b50de607f818105da0ac4169866f2ad603a419286b506f205662648509031a05621bcc18b2ad6) (q (ReplayFast.packedGroup 6 0xd945d0858d13690ac61588a3508070dac44342b185760cdc158882108061524207821313b5103e19b836b081e0d941d48e3d28821bec1c482df0cc248ea207c0b70162031c8f24403816e141a158c2bb066e0dac05b8937056224c4861836509860ea4a2089290df60b6c86d42b1816e24dc27d85df05610aee05b808d124a27b48dc89ea853713ec649425f8c2e184c0f440b7816e2bdc05b818700020aec14d89f925ae27cc12f82e90852510c4fd425f830e00044f8815b05760a6c4fc92d713e61a9404687cb016e1bcc27d825f089227bc94a9071099627ec330850d2de24bf42ec8a9085db04541f3429bad0e02da0b4c7c102d2165492a416388aa11fa05bc163030e0a6c046800113ba27f43538365016e27e426292d71ffa47ec4f987d90fb643342868f950eae1984393816509c25ab44e540b78002218c43089dd016e3cec4f987e3225619848c989ee82c70aec0c384fb000227f44fd86e10d4e0cdc1b290c3238e0ea4b7684a3105a20c479e87051fba3ef4434962d0806058a15dc08d030e18da0b4c4fb0a221f049508169090d0a6e000818713ee2d1c4fe425f88b6161c949424986ca3962110ca35066e27b20bac5b501025be41f894da829711c42d787a928f21942046c0e30a22065c0718001011a27e4262886310c2056c0a5834709f605d437686a504420dc491696cf10fe4d5c134821513ee4cbc3ee87b121aa26dc0da92d50caa081c22a965c8443038c000808d13f205d4352814b10c62184a0a89fd05360d942f98ffd2eca1f644f88f9501c2224c2ed872b0d1e180c15d816482eb038c000808d13f2056c0a5834702ea0dc437996cf26ae085c110872d05fe353c4db4221a312256459486b1235905d6071800113f602344fc89fd0dc21a8cab491490fb23e543928c4504be05d44f8408d81c6000404689fb0442249cb4391b913f902360a580e32d2e0234b4d829a84435a1c0718001044227ec27d824913fa218c43090c32eca130c4f889ef01c211ac82e854d0b5e324403b82ec849327f490f89f68443038c00089fb13e612f4b4390c313f905d60708c6e8297208c124800101c627e44fe8221029650544f9414b8dda000407183650d46218c430815b0296272c1a384fb0a223ff43ec87db205a3e543c891510e561374301860f13e202e40ba84e507ee490c13e831f04ca12144db840f0bba475c0cb818311261a3a0bad4872e7a249c0ba89ee881f13748f5840f08ae113c1cb892722da27ba124c15b0296038c1a3800104425b0c34286ed223e104c8898719278a17a443189fd215a3f641b286a72352165c83789f1095a1fbc2c193a1086d088600080e3139627f412489fa8297038c174814b0dda056c110800101c6272c1a385110c765b3c92181972de24c9c74687db0f22000422a85e30172102c989839913e22c4c4f7463b81c6505414d422184425a6c04680e30537000414d89f68443056c11082f50002038c4e5834709f627dc4fd83390bc20ac44fe83710de64d5c0e545d1a39e3c6c36a42218296038c00089f704420234b4d829b93e654cc4fe414b8002038c4e5834713f627dc19c85e10bfa3752071c34701c60bc493b40e381c617441a3863b029651542f9969727d6191c4e38a33039a0b9c1b58b35054a354a0a5c63b01c617440a584fb06d65f3c1a38a350d2628c40c381bf0be213144ac8ea3126a093c0668619014e0a6c50a4693946a2214444836f280d18ee2e880e3068e18ec2f993eb06d62cd4152969e8c8f4ea49d186488ba3052c32385d113b251544ed45d18c8e17440a580e3068e056c1b58c0b146a001c20986ed282a031c05c831d063e1f0415282a30e323b8c00583ad1849191e0a580010c8e2764a0a813e8c8f174407183470c76001c0ad836b0dda031c18e82a126a118ee0a5836b0842418c4e245d186d6497a26cc2e70d7d11ee1b7838a87670d1c1b58b2f0de648b4b6794711ec63a8c15282a3095e2e0c24d85f101fe303a0a5c34706d62cbc071814b030e1bcc91696cf28e2256475182a1054a596430c8b832a7a17c4942824e83e33d24939414b86d60d1c3c6814a82cf035422584fb01625b8a0a5c36b0842052c4e381cd1ac5052eb0f836b22d228cc370818712661a9c1b290190e4d040e22b90a481c711ec1b780e3020628b4081847b068e09c426c922d04d2052c1f982a505460b6cb67836f165e3d9443e8a2b138255a435281cd0fba376c0f887b10672281493989d51436085c10a81668297040c23d815b0de63d9426c80f306de4d5c2e886f306de056c1a3922d04d65b3c5978f6501c621f460589e3042e08541d9814a8ba328ac6a789c089b3040c0c38930820711ec1b780e3068e136422f88350ba2040c31d8647036a3dac3f287df0ea21fec1d0464789f61ada31dc27109f60fcc35b4427a2b649aa1d9c3b310523ebc10b8347245a09ac1d981b5059205c434992ed1ab1040e26c883508f6040c0da82f108be58b43ef87fb0fca1d441a383a18c76191c685410388f6136441a85d10742109c26282db08be58b43f287510fba1ec41b7834709f62cbc7d7922d042a48e413586a51fea1b044dc85850205109e1b789c3039a10846b143a19086131427d84d908f6117c41a962d0fca1d443ef87fb068e48b41358faf042a0dbc59787dd0f6248e435284271a5e) (ReplayFast.packedGroup 6 0x6e460381908c8f01ac31dc9af288626b222fcef10bb50e861d084c51462402c51943a189f63fec3ee87b10742117c3528ffe8b2b1e0417b850d2d661bb4b89859500d618ec7fe89ac8c7701ac2514637ad821e022edd2fd1dee4bea2cac7810a1a1bb4b8996b305ee40342628a2b0b1b45fc5194557aade23721d1c557074601140ba455781860a6c2ae8174890b369c6a342c595c61f9a0f7c341090a04c41a0947082630b140f78557163e510c0988a3283df0d042ab8337163e07ba2abc12b0a9b054480589ec890f07341b18d748257054409582db05e20bcc243836d23021a84ac484288a270d1c1b686f32906543c8c0947d165e0e3c25b84b30d621abc501819128f206fc1278107021e41a2243c151163e271cb2f8a32825704ac1a38485a8e2054458f888b2002223476b87d92ad258b4ab38a330872130c2428a0a82571444035812b03210b1627d8b1f126e3e2c5174163a18e276a095c12b05e20bcc0b1836d0a25058e09582f305e20d1c27d82c502c6121c19c85fd104a392a0b1c2f105e60b6c289815103e215340b191810d421e1a2a6c6f3071e0d1c265807700fa03fc16c839501d23ad48a642d9965e523a162c12b05e20bcc1a384fb058a054409582f105e60d1c0f885130de60b64a8783df02c6303415a82b7054240fc24c84bb2b290b661a384cb230251f407f84b30d620b62289c4fb163e271c5199239145d03fe26582f305e20d1c39a85290aae03fc151903e85b343b41f786231d8e044c2e4824a81ff1cd478e80fe82570544095925f06da2c7cacb8a32858b376c19c848682eb091412782170bed058e4e189b913821314aeb413385563b8424d412b9eca04ac098c15109f62c7c8008a2f1dae1f64289962d141610e40ba412ba4be0d540f8868b05623d941a382d9058a0b0c09981311e661b547a784b30d5a4e8c2ac8549038a3b0c7ec85bb042e0c8477e807700d2033406d816302550b661aa8f6503e2099479986a102a22c7c80089c70eca07340a282d88a93351c086836e8a2f19fca08450788aa441c9aa962c897b130c4d144a38fb23e5423fc47f1361121e33789d483e307c4288806b2725117e98b8a3287434f5451a41f18f82469c0f883a103e204e447287c0874301ac4cf41f18f82128c24383a103e1112e3c389c488531e1c4e141f188be001c1a387c1097a13ec21494711ec60b6c350844b0a2e07c42834429800e1f0425e806b0852112a251d1a700d6247a243c3a1090e1f048d3806b13561f0425184bd00d613ec00085070d4a26c41b686f32d6626bc33485170fb61f743d886b90b0a278c899813e8947141c03584fb0945141e03589ac890f121c92987c0871f0d1c1c744a3a472266a243c7c1097a13ec28b87d91f2a01ac23fcf5f1355112e03589ae87431f04225847f097a469c7b2806b0a22255c86183a112a911fe2258f650f82001c8b4835508fd12167cc85af1a5911feb30806b136201ac4d784bd09f6145c3ec8f95238d112e3e091a70895117e8d387c088971f0425e806b09f63d944d596a9136110a686189b0881f310450443a1800e06421b7c5370a7618842b742d18d4a579215dc44b01aa3fa212dd70927ae096a158c1a703420b0a14dd0a1049d0976289845b0b1656ba109c62d1be102de35690f480d7144405b806b032d02361b792cb0e66186433994250119059e02180c2820746ac2d8946b0ac607246ca8009015f07649fc408d952231cc916406b811a0dac12e94550de602dc035810302ce02bc91696cf04264b2c3998959284a186400a953c8427510c51640af811a02dc12e836b2e0a02bc0b38ffd0fb61d5c081945509f60d040e58b8509c23d6c75c81698712372a0b3c08d016e09741b5970500d602bca2a86f3146228ac9658733042618644eb867306824e62081c08d016e09741b5970500d602bc37989e725961ccc30c89e10ce6059ca1289c9068248b2057d455053501ae046825d06d65c14a2a80b70a2218ac1588f6b08be1f6c3ee87e50f621d44057816905760b442628ddb066e3ae4352912d22021b048b88103141216141cb806b16e90b468db8a3085773dac3ed87910eae0d0441b92710397510c4ec40af85623dac3ef87fb0fca1d443ee87b108be056c046825d0de60dac9ab8acb2e0a515427d885f13d627a499b80af098a1a9491c89c9136a0d04b6783a1039608540db8d2f171616140668f4d041d0ac61b5808d04ba5c14a2a80b7053724d44929443126509760ad808d056209741a186ed053627b451992d7098a3ff43e087dd2de21ec4866866122250a6e15d82b106d60974046829b05a213147fe87db0fba164c3d8840f20ee1f04286901b2199103e1b5815b06861bb418f93372d3e490cb78840e85a31bb41a189e914560d9471e8eb706661f043b089d685770ac4353836b02b609741a186ed063e02dc04684fb124a24cc26292d70f821434b78851124860d94b8989310c121acc953425d85620aec12e8a35288628ca12ec2bb056202dc04686a7085224d45188eb9146213147fe87dd0f6243343ed87570fb23e5481684fb06ca454439584e1212e0b4412e8be6885302dc8dc905312650ac61b5815b011a000415883432c6e1bb43e08139063e10a4332812d06661f8c3308295027e1c6464d92c31acd10a615883432c6e02344f6840f86d6)))) (q (q (ReplayFast.packedGroup 6 0x105607783a304920bf420a81df978e077c68d473786822cbc81087370b321694274903f04d619ea20ac47d070e09241a091c117f24b44810824f207e4cc415182a5117d100e49a840312650e8e034824905fa0b6c1d187c1082a2afc399c9c3138e40ac4e2441580d20b6c154824905fa0e8c3e083410d5e10549ce81d127424a14aa846af856a0adc225d1c3117d10566b18d1b03be07845e38dfb17f24b44b3243a3870e03bc1a084c90a12320435f83a30dc6057c3f3406981de092417e8341070e2cbc16d86f323021ccca8783a10d421ac435787fd00d2520cab594070c2251e407681bf049e1b8c05392d10f821054214c99b2b4631f220acc0d2bf25cec2148415135910a60a8844b085219a470240698ffa0e1c1a080ef049201a40f3c9211382484c4cd4069a30212bc17e86f30e661ac43f186af096612dc1c783a12a1e2cbc3c6903708c2022c1ef8069181a0a840de895d0186079c059848710791ff61c382490de6543c3c547e39d8e188c18c85c925551e3659785231ab61394274903f25f219ec1508ec7086253ac92c8c0c8f17260c3c3c48713011d864c389830ea3264c4c0878b13311c1638289ae8e6b26c44d789ab2d622692154c937055224d2396c9b1135e40ac4d64727a50a05d237dd029230119be8e480e68c6f2cfc5a891311699144e4398cf089f7074c0e88535002a09ba22fd7290ffa020a201c937125a0d9481542a98552247a07fc637019d03be12480ef080603fc1b5842120c626fa07fc40301fe28a2201c0ef080603bc07f806b133103be07f824908be1c9c27d82db0cde0bcc077445f81fe09241a087270a260bcc37d8abf05b6117a37dc72703e2144c26682f301fe09241a082db0e5a1bec4d7472d85b61cb458f8705933e0734382472d8df626c2289c72701fe0924289872701fe0b6c3968735135e4a1c51847358df62bd2396c6b70e4e03fc09589b12c3e26b2393c0ff04920b6c392c9831302265c15489988e0b0cdc6b846fb82a21e1c86884a1287919be16d89a90cde431c5c686c1a4825722337c1512cbe2e3a31bca27066e279222fc8b1136a0cdc4e242a98dc23e24353882d1fba417a077c0cf08be033c69282a9094212940778b908a27266c4e28b1f138d143e19b80ce89f72c1455e8a55218e2c0a1d9d39714b90aa619b890a81ff09241a0836d0de63d9415483a10a26056c916866f030e4d5c17e82a505460a8428783b301fe13ea287c36d0a26056c379850e8a270db48c086b1096612bc379873305520d047b282492a1e18dc0c882fd0a2603fc35f86c1181a270a360c109021e04541228ec70862139446e46bf856a0adc150903f093118de1b686f30492543c8c086a105523d9416d86370d7e07c46928aea8d7f121c52446b784920bf2337cb0100d62962332c455155918de58081f114b10e8600f80130016006c16c42a986da1bcc1d082a902b6143e399850f12b10aa60c883a11eca1bcc1b6824906820b6c31b85130c8e1ccc8c086a10cca429c1ef87350ab248948118465049e043c15446658cca2ba46928aa48ccb07c44c94647937e07c44c146379c220e861a0836d1eca09241d0922d05fa0a9415182a1030e4604257849b07665b3c10a83a289f70d0460691c109960e8c24d445f959a0cdc57643a19eca092417e836d05b6144c8c086a1154226a44c089ab267a266a07fcf6506da03fc1ef424986821e0417883f304921324284818d070e0e8437697bd0316191a1d0c249070e1e041d082f105ee0d0497f8319042e13ec0c589950d4a06344cc891d13025ad44cb424987421e0417b834105b619940ad836b08be1434b5986ed2e260c7431b866121f63464349866f156a0924556466f8d4a19ba349caab04922a92337c4c50d7a20447de9324811b1bcc046466587420bdc4ca845f074226443c0850d0dda5c4c1d082db0d4a1994523901b26891996b5983a12b4919564c884c50bb72664747899688bf117c17b83a11329117e1d083f308be0e844c8445fa886265a1d0c78107e60bc41a085db0a1a1bb41d084c92f7a06340c583870c8d0e8622f83a10caa0dac4d446558bb65acc1d088871451176e1c3834108be0e841f982f10f020bdc32a92ff0632085c27d80cf066e062c4d744fb8992384c2848341165e1bcc2ed91811a3e13ec814408d830e023232ac3a107e60d045138595866e376a22fc38708be1bb43c0850d02de0fcc17883410b2a1324bde818d0c8f176c587967d04c224ac2f682350c8e0c7466e815d230a5e3495992f1253e082a323c4c91e1a43ec00a8f2b253e5ba410545958f02117c28686ed2e265acc1d0851b944645fc514445f870e117a20eca35126a282420e8a1488bf1e040b7845f0a360e841f982f1019e0cdc2ca818d2212119c91480ed18dd165619b8a268a370d045979483280e19542f881b9031a1b8a27dc509031a5664371445f87420fcc178845f019e0cdc110917f1459117e1d083f30f020d0416d845f0a1213ea22fc3a10f020fcc17882f706820b6c768845f09f613240c691811a3e155a27dca27066e146a22fc6f305e2117c3c043a187e60bdc2ca84fb06da0e8432344fb8b2a0fcc17b864706822cbc2ca806b0a220bdc27d8655074305441f982f705b60e8232ad4830ca913ee0a8900509f63ff428c845514551956a0393e50be2) (q (ReplayFast.packedGroup 6 0x6f40058055099214242ab409f803a003c06194bc80d31914371405f80d2017c00396b30492071c04f9637031a26fc27b80b6813f071c04f806900be092417e8691031a191a0e3c05f00d209240e382f304a206340e6425180d20bcc04f82490682591c0068f0d070e1bb4b72823516690736b1b81390f82061c00396b304ba07c406789e5025a288c51481cd0c124ea465b41c780be0634034805f04920bf404f82a50d220adc15c867d0cc20b6c1c381870f82001c37696b3068240fc8a58319071e2cd42a48261047609446ed81c703e20e8c0ef93a92742075c154843716210e8e5c486a51a4a2ba2154cc5102c233aa0e3c1c703be10e49d08116838f4a840e38aab154a531455341c789ee49543ec9583038d027e1c3809e816f02dc4df8a5d243e295a0e6c9e5039a144a12ec751130d027e0348fcf0a1a017c0c682490c8e09241a080691f9e40fc02f825d24d213ec286818d030e1e2c0f8809e84bb0d0403487191f9e4be411a903f0a1a444c02f80072d6615240c68b2f0dda092417e838f04d60a8c74886470f8215240c6834104ba09469ce8115021209441ef886b16ae1efa12ec1df03a200249e688be84a301f403b82d8838f29245568b311569038e4c9898b13a2097204fc4871351017e02f82f300d21bb412482db013e142c7e794130cfa0ae415282b7070e5a040c596b3090a142c7e786612cfa0d048a5831904c208ec0718abf130638f46708161187d038e2ee87c101c64ea49d081d7299a10dc267852112e637d2071c50b2bce077c2679547076e45cc312843929ba160c350878704a2130435e880f0ff652ec20c409f80be0bcc03486ed2d6609241a081c7013e1a4415291fd016e079a04fc1c700be01a437696b30492038c1b5809f282602da071c069258601a43768341038e017c124819102b60c7cb5983411f9e1c64279823b0552038c840895a85770ad4adf41c7870e017c0e382a500d21bb41a093010639071e1c380690dda017c80a805f00d21bb41a0819102b60c7415082a3049210843e081c70e3109464998a130fd226b20e3c1df266222fa05bc1f1137d027e51b893b14ba31d452a405f80d21bb4124834100be17ccb8992c3038e0034786903f06d60d04124806900be17cc96181c700220034004804f042e1eb4b40809f03d21b3436786c7029a2c5405b86490972108c23a41e794b20ecc52a41c7ac8e0a6a04fc0690dda017cb8983410be64b0c286809f070e40fa04fcf0d12f2003414d405f80d21bb4b5982490682017c12891c90d6e071c0ad836b03160c7c9e2821705760e4c04f806309e603ac15484250776079c11d81e8857709440e380690d6e0d041b5817f0dda056c18e805f04920aec36786c7197d0aee1a0836b0dda056c18f8217278a062cb598fcf0e3213cc2fa823b055201ac0f388c72cd2314a154c93b14ba295c6498a5484a3017c03486ed2d6609241a081c702b60dac0c5913b1d360bf418f831d096a58dc87d826f0f82444c38c8ef9086e11e411d81e71276297452a82bb14a5079e035895b25ca2bfa0e3c05f0492079c4c1405f80d21bb4124834104a24e84154815b06d60bf418f831d2c6e04e40bf83a300be00341378f0d0a5a14d432e8719046a08ec60683d30099017e124825105520dac17e80690dda0d040ad831d02fe0e8c9e2831f23924e84061805f038e17d411a8c0d0da21b2494f9742838f1c64b23824e80bf4e8407486732a7a09bc031852d0cba071cba2805e8747022c9b596c909a6438c006972685530d04124825123924e8403496b328b619bc24280630186586410b82fd032257cc28594171f9e40dc36686c71ad9094603486ed2d6609241a082a902b60dac0c584211d360c7c18e826f1e1a3be4889871928da08ec12890631331094603583a3016609421d1c97707f625fa154c38700d25acc6a386ed04920d0459786b72c6e0644285941709a23f3cb3e86810d9a19d436385ed216624ac11a94cd181a0aa4936808a8553303485e8582844359e440840ef93da07744cc406980d2062c077406981de063403441dd8f8204e490840ed933e0cdc4d7406984920d041c380691eca0bcc0768abf130626d415489c481db0924077806905e61344a66838706820884214808b01da142488481dd082a1b8a076c24901de0e1c03482f306820884214808b1eca1344a66878708060e8c0768eef133e269c4d78ac3066e2f2a076c4d1299a1e1c201808b074603b4233914125f208d4328935d28b61aba076d4cd0f0e022c20180ed0d5f1abc61c8c7c885313447b28341165e4084bd6846d0b5e142497c8f93256a193c10b814324ae2f743144403924a24dc48f893506ce0aa619b8dcc84430bcc26894cd1eca0b6c3b082a9080610a404586bf17722edc11083690e091afe0368a0524262b0a357c1cd175110a62a895471d5e3be481f929d04dd100e2438734874753340ef406981de0e1c12482db00d20e8c2018abf0e661f04884846701da10a2201c3a301de092417e83870682100c3e084c90a12442435f94cd20421b8c04584158c8a3032201c24905fa1abc16d80ef00d21cb423e840301a20e8c12482fd0e6e10549d193a118da2e740f68c5e8d5f11f4357472d93620d943964737870e09241a091c117f253ac968846d099e1cdc7578245049e193c10b933125b5) (ReplayFast.packedGroup 6 0x1661f1801700d206d41a3805f00b251c4196809f016e132428481dd00122014935406987c6062c03489af002e0f8c02a805f04920794a388069146a0544268888511121a9c189975b058a1d2a189c93502a23f04516424980d227ac03483e300be0154a38818b03ca28d451889af00aa05440a2838b06aa48843b1876b0b2620cc83b87c10a1244241249021058b119c20e42499ebe28b20f2c069132d07768848509036a015481086e30c8a26ca077c6331ba501a61f1801700be01a426880ef036a05d60ee926f09a20774a3585b500aa09240ba41dd8b3e585a077c3e300d2017c00b84d1102603bc0ee85b1065a4dc408e91c515e646140ec820e83bb03bc1f18069002e017c409818b09a20154a38848503ba1424884879715e62bc483f84772a461d6c3438ec30a8a06dc1fb97870d3d077600b805f07c60154034881309a203bca38818b090a07940ba81b909ae04e43e081dd0496524c34e88be83bb017c00b83e300aa51c4034818b071603bc3e084d1090a0794409817506aa04e426b82c51e520774672854d158d0b1633884252c5236ac45894bf19a105d6a3585ab02e9079640996fd04924a14a9181b9036e08cc77e8ec301860c8400d962904de1aa436b41dd9326454c53c411da1ce1b6a077c3e300d2005c02f881300aa0e2c1aa818b09a251c4bad85b524621214baf946b0daa1a8435481b9036e198434e85451d86142410b83772a8e092c2ee87e70626588ca6084210dc244844158f770a061bfa034c05f07c6015400b947100d206d402c8261065a027c05b85092212119c12488cf048902de07780a8813f16cc1f04059802e06d402f809f023a132428480b71366281c2b9857700b2081a08ec017036a017c08e942122ba10348ad873d1af504760da817101df4d1c213409f802e06d4267809f016e142402a86e3058a237204fc017036a015402f809f036a05c42d693491cfa05d204fd42100fe51ac29491572b2202a2034c05f07c6015400b947103ba027c196806907c207940db80ef0992142408e8e132212480ca5191f108ce120a077c1e500be005c1f1805528e20774196806907c209840c58139075610a44c380ef08ea147c23388cf08f2090422544798c92092cb7e92850e0511d602f83ab0ca209042148139130e03bc225cce5218e2b1a0f2c05f002e0f8c02a947103ba0cb403483e104c2153c0f2864f0a3e119c46743e1a042133c23685092576194492b854f0b92470c96d406987c601540ee826106aa017c00b94710b0a16cc03483e10a124424233864515e2233c12543e18f820eac1f0842982721a643e08671084b50b47278423851233b2034c3e303ba015421180692211108e0ee80170b660f8c02a826100be1f0434c8139240e0924a738139130e33941cc89de84935bf497041e5881a09120eec1e507c6017c00b81dd049206dc211811d240613cc8c294ca88471f0434c8139075622fa124c4fb06aa07740f283e300be015400b9471041251ac108915d081a15fc2c0870d22b6093c23a92070bba1f0421189e909fe54ec59b41dd83ca0f8c0c5805f00aa005ca388585240a13ec1aa8249037216dc2b9857508ea1f0421281dd07c109260f283e300aa0922211c3550f8204e490383e1885227b2124c01700be52a423d824f00125bf493541e587c6062c02f805528e214441f0850909f60d54aa3975d0492033c19b842111f6448c41787bd03ca108a124c249128631ba1f0c7c10d3204e4225801700be0f841f1805528d6084403f848687c3017c1f18055002e51c40c58485099e16842d683e10a124c6c761847909f6551c37b88cf06ee13649ff44fb87c6017c02a838a88f3142400b85ad00aa133c1bb817487c3005c1f082030f82161402f83e300aa51c40c5842503ba13ec23c88fa84db3b0c77e826d004910964ca89870982176c4c043e187c6015400b87c102721a642d684fb0e4e017c02a87d30b0a51c40c5926b07c250b447d8425296113ee02f805524b909b618e826d0cf513ce0428ed2823b13249828f15002a04748c392f1041d1366a4f824a890f529c14d4429885227a223dd4a9053511e63e091c3098254c4110842088eb4c1478a811d033910a69678220884b13041104423929e25a4a2f8964884318dc4b6441586c62b32201d61f13290fee164812105850f8e0c883d380be0dac9744017802e0f8c4c1805504c20ecc1e943e3802e0f8c0c8806b137d0f8e00b898287670d0420140178682005a130c05f071507961fd80ce802f10540c5826100be10847b284d10766372ca668017175e5ed40f28bc71bf6022c5fc94eb007a0f8c63780c31bea03dc6134421882a098402f818b28e2108451a89af0d8228c2210cdcb05ce26b48638a32882b0644130806b082a3d941b5842114520dac831441584c2064420a806b1449105620a819104c201ac02f836b084213645144415882a0642130c4030846062c13044238322106602f9276882b017c23d440380be51c21fdc33713ce1e9407643df80be28a409889b087a70d544e289c7238e20c47a8922306d6266a1ddc9b12d8a28ba1d9c937123e431c49a43a380d6017c4cd81ef1389098648e899713025ae44cc425d864a1bc2128c6a52d5509265238a4b1c4224e2110c6a30cd2561c89141cd8bda3a447ec962a838f131411090cc816f))) (q (ReplayFast.packedGroup 6 0x26140b1813f27fe1a2c20189850002272c7b28162827f04fc4c24163930a10840e381cb083a27640b1850f1612109458541638396261400089cb084e04fc23e818d02c60f8c4b0413f800204fa213c1c713a510760e386f92e16274a0e5c1c7130a00044e581cb083a2c6a0e5c9850002272c21081c703964b5c0b189d283972c1c0c58ac0838f10844c28001139601ac0f889d7084e2b040e5850d0dda0d0c82a81c6884f261484389d6884310844e9898500d610a4213899c885300044e5941503e1109e00089cb02562762210c9850842275a212c14521951086000816308fa04fa20ec18b15891066172902a881f581c74e901c87bf0d7c37084e282c70f7c0b1840f13960634491416382c6519c4ce440f80022612201d70b0a22143c4e44163930a100c0b1970a880740e41f1c9cb06da51f426480f30a12148c0b79037188d0f7e3e089cb000229821e9c1a525050eee99a8e02876708dc93343aba0ca358a1d4c2131bda37dc3178df88427084c31986311bf9084e1098dee873b01ac067434fa3ee55da1a0ca8906d228f219fc017065b001c06343138446327c2408d8685db08bc70041ef8226026496f414b813a490c2eb84f08267089c6c840ff85da0fb2076c2ad0265027e76d8f7c80d3440cbd0405f8986262a00bc069002e027c00383ab144e0f4c076834700be51c407f806907560f7a07fc3ab132201a61e980ed002e027c003805f01fe45a41aa8069029607c434586d50b5e26bc0a2840e8297005c04f8007132e01a602f809f01da0d1c00b80ff22d20d54003806903e207bca38868b1e661b5435085af136212f47fc406981da03fc1a3805f28e226640768347013e005c02f884f109a01a425d84c3067e5d540a5898a81ff03b41a3805f002e027ca3880ff0756001c1d4834e81ff03b41a3805f28e203fc189961f002e027c003805f07750c4e20180ff802e027c003805f07c62662076c0ed0756264407683ab002e027c003805f068251c407f40ed802e027c00380ed065a01ac189432d930e03b60768017013e001c02f832d076616c4409839d2ebe0d3c0f88797111251e21d9c34f0682017c00b809f28e210641d5800707531084518434f802e027c0038996865b0d0420c805f002e027ca3880ed000e0cb42d891ab10264ba4baf866106aa0e742ee83a3069e07c40f78797118251e21d1c4f90dc20ea437f439d80be027c1a080170b6251c4bb495db0c920454235824b27024fe21a7c05f068251c44cc432d865a0d0402f8017013e106400381ef0c750cb61a084191302100c1a0805f002e027ca3880070756195455a40ed81da0eac4f280ed002e027c1d58007069e289a076c09f002e001c1ce89eb013e005c003832d07460e7404f8017000e0cb41a083b31bb601ac51a80ed05be5cfa1cec09f002e001c196806b00be07bc4cf834f865a0d042ca432d87a6260c19682df130d0cb600b809f000e0ecc392409f865a027c1d5834f083226a4196809f2d660eac28d841d065b027c1a78419073a07c4b1b84252d660cb44d64425813e5acc21284c5069e1064943847f2bde26aa212c09f069e1064b59839d210e26c21cec425013e0e74b1b8994873b027c3e084f5067e0d3c20c839d084e5aa452344278f8213d419f931684fb057c10a827c884b005c0c3839d250e26021cec09f2d66266204fc341002e061c04f413188aa295a04fc131002e06345138017031a0e7404f81311eca0f7a098c09f0a0a0e740988f65146a28b45a089ae8263027c1ce8f6500be04c44d58455094658b204fc09f083b005c0c68990813f265c04f839c881b26044cc94ef24c9027e00b818d1eca26044cc899329de027a1efc96b1351038e27c80e313050e761ef841d073a005c0c6840c87bf0eac02f83b307160d5420e83df0843289c51a95c5135d0f7e1ef9149165910764ca8017031a26441d9805f07160d544cb9149133110365128a31025626b21d5c18d002d0e7600b818d07560ecc4c3831307390eae1d583b3132a28c402f850f077707bc4d643ab802e017c1c58355031a0ecc1dd840d0756289a206c05f066e143c335859107c707bc4d843bb932e005c02f838b06aa06343358655148e29344138a448757017c31d81ef210e28c2189c05f13d607bc4cf428780d6261a036c06d13bd09ce65e8287051209cc64642618d5a3f32124c0d101aa29020eec94903e225f20bac50d2a05005e00b81dd1eca58dc124834f0f820f8c285920903165a0409c93ef0bba09841aa817507760c4c4734175831626644c081450d4e05d2124c24902de062c1d5424983ba005c7b281912d02092448f4365a16e4c0a162d31f25ba093a0eec1dd058a0f8c0c589ad002e062c285967f1362247c4d583650c123e5c4d195472f010f86511806b13250eae48f892f06ef01ac48e432d945616344ca42c5858a005cb5986ed245e142c3bb967d0bba24cc51983138d4e0c4a162c1dd0d4a005c37682c5245e142c3bb967d0bba0c4e0a2817502a20c4c1b3909522ca41043d78609016e02cc50891eb2a8e114c5024313a42628ba0bac999132605d474f42c5802e1bb49178777049324dc48e917f126107960c5892e83bb5acc00b417589c23f0205bc3650b7d027e3708f251efd01a602f909d071501661ff9496802f016400b8069036a017c1f184d102e9) (q (ReplayFast.packedGroup 6 0xbcc2e88059056227343e081f109ea14442064059802e0dacb6b402380221c646b4850b09a25a0a00cc0b50bca17f40638c3a80230164008850d0046006401184750022030445096b311564a1c10c4023802211d4b598023018a2232011c02300d6214a062c0232b8a0862011c011018221da00fc333019d0066bce888e802311d40088017014a14ec29785ff1aee006448888a10bca02e4627401980b20e4402a97bb0805004610c84c50022008c00f8019018a22a4035900d1179031642780171aee005c0528339002214ec29785ff049a07241a3837e81835ef402cc0590182000408181550a7e14bc34a8e0480b3030406c88f700b2063406080d911ee005c02c805501d20e5429d83930a5e03f423381530bfe031412540fd81b2030447b80170a7614bc2fc88d9018a07ca06cc0d9020638ac334888081b314bc060853b01b217dc29f81030d2a03f429780c10a7617dc29f81030d2a005c46b8e7881b30364074805908ce14fc081852f01821a541c8853b1cce39c41ff8e790bfe005ca2240d981d20164233856f0ef60e44297953124ae041431f8e0a80b3030408180e9072a04f406c805911ee23d447786690f8a23ac08d87d1086d046e060813d00b223dc08188f511de19a429f852f0d2a14ec2fb80fd9fb623ca02cc001018222a410c800100b2055406c816b098a15bc21c8dd70a29016607e80e90c32030408186030432000406c816b0a7e14bc34a839102aa22ac73391ef06be016207ec0d90432131400080fd0c0605244518b4b02350526000814881fb000406088a901fa15bc0868103018203640b582190a5e14ec2fb80010a7e1a540088023003e006444e83910cd2399c73c80fd019a15bc21c85df080a5b8c4234219820622020b5c0c109ea13e448441558182040c0088023003e006445488a50cd2227206cc0d9027b04f4450813d002e02940aa816b043217844514219802e14ec29780c102d617e400b80a50a7e040c29780c10d2a14ec00f8e7911b60d1c10c83e283e7005c052853f020614bc06086950a76007c6278e7911b60d1c7258223043236920b5c155027a14fc297854302d6280ca3e416b8f820b4c4554155827a052606088a8827b005c05280c103e2244419c8103121e105c3e0853f0a5e1a54008802302920d1c09e88df039241dc09687c7193205ac40f822d0e01052600b80a5018207c448883390206243c20b853f0a5e1a5472740c18206055421380010182243c0f888f48183109c00081550842109406080d9115e23e47fe81510fb23b5c5988fb52b3a23cc21480cd03e5030621381550842109400b80a503e20304003836f121a040c074853b0a6e14bc23285fb1aee16dc67d85e30172312a060c017002214ec00f80c102921212213c1550842109408188ab114a223c94388a082ab10940aa91af084212120aac1550843109c00b801f0a760d0c3768420884f109cbcf80d8884f01ac4274425884e109445080230032004400f889d2d66225474687e50f3a040cb4688a4884f03a4ab5810308f21da433084250022008c00f80191146229444e90ff112d1096b59800111de1094479810311ea1304074842708f2036422a800100d6575445744798a16551a213c8f3020623d41c885370a5e16dc85188ea884b00040748391072a0e4c7e487d1117610a493a88ea829308640a4442184320dacb5d415581d2119c0aa8d5a829303a41ca8393084d040e0818017003e052429d852f0bf635dc212424d802e0f3405241038292040c0748391049a036421086f908f2000445197a508aa37ac6fa839908ca225a23cc421049a03640a488f3112a115403588af07224d8cb6f88ee886f23e444a88f700d62c7c45744218a5e052429d85f7049a036408180e907220e541c981931626038403584370ef6228c44b88a90c0604542ef8507083b2f041e48de6849b052408184d12f3646ba0a4c103029205560c684748293107408191950292055447c4149883a0e4c0748103232a05242358395084222e44788369000e093448888a1028a1b840a895d0884311e420e8103232a052423d8155802e001c0aa80170a7614bc6bb85ff084111ee4579391112911e620e8103232a0524bd388eb11fe22cc481800712022c7c44b441d82065e9c00088970002040c8ca88ab00020dd408191950292036426197b1083911deb4b80a48207040c23ac8630002213a225c3c517a910a641d8001108108ae1158d1a8207040c29d8017003e086429785fb002e004400f80c10841040e00b8011003e030407483950a760e4c10c8103084f356c6d38427086d040e29d8017003e086400880c106d6108400b8f65002214dc2979169039210a417b81028853004429b80190106075422586450851112e00c853703aa0044041856f1a9210a66068856884f190421044258432108600b80a5002214bc1258919068e072220ed317111d100e29d801f0432072a125cd8d049602921f1cddb1b220894700424d8d4e244a0e5c24d17e202920b1c35920d902ae055836106f504fe1958e26814b02944c280011396058c0f8963713b23d94035813e838f0d1c34285d0827f276c863899c814b274c0b189850002272c09f91090a1213440e383e32206072c37986ab1e7e51841c387f10db62eb405243e3a2120bccbba868b2eb1072e2018984838f) (ReplayFast.packedGroup 6 0x2fe05f80a4842b085405242af8dd21c24157401981e6006405241cd8a12132402a8fed0d064d8c58783fd03821c6402486eb10160734469436586ca02921fec05519ea1a349ff437987fa2374052432d80aa1a0c9b18cf51edd0c4e17382e880330ce400c42e79326288c00b80a505ce02c40c6877885cf063449842af8bea0732154c017014a126c189428d89f61b62133c50b0e3d079e7e585fa83c7005c0528343014e07769a880e7851a0d0c1c58017065a158c0e2800b274e4e6c99d86910d0a25e495796b306d631841bc84ef27de092c157850b0baa376c07394e30c4e079c0f882a92daa2bfa073c017065a158c9cd834306f24fbc28593a704960714005933b0d221a144bc84ef055e1754272828d014a099c1c58c6106d65acc00481a1000e192407394310a42078c0ee93b103e20b9c4ad41e3816a2e5c6018be103c62aea1bcc017065a0d0c2b181c500164e9c0528ee303f90cb600b8edb1236157c0e28047194e002c3b78343014a1f0477181ee8387070c6fb43138f8207ce0f9942e855f1bb400b93c6851b005c1a196e1051a421438c428d802e0abc00b96e10686002c38c8ee30542005cb70871683df4ac40f7942e83e70de41178c2483df0c4c61241c3844a362a0d8c017065a087a015c02b0361031e0e180c683634edc0d84175868605d400b80a5068e5cb470041758712005c05281ef02ea4fcc14681f28a93261c4f589ed00d64c2a0bac017014a0d1c0f78174849b17541b641f383e634c20f7c21f049a005c0f7417592323f1c3ae4011802205d21b2c01106c90f4e00883d2839b00440e6426d802209b22a2c0112655150e00886fa85b3004416c425f8022097a29fc0111b3d14ee008865e828f00440a3453780225c42131c01104c512a600884a88a5f004433d435180220d4212cc01104b11486008877e828700440a1451b8022354228ac0110e95144e008938483d300440f4450780225d2a282c01117d113ee0088fd889eb0044aac44f380221d52271c011280d1366008947889af004485644bd8022238a251c0112495036e00880da891f0044347448780224492242c0110fc1120e00896b688ff00444e6447b8022593a23ac0112bd1110e00895de886f0044af1441180221042214c011287d109e008944a884b004438344218022432220bc0111df9103600890b6880700447d843ff80223d4a1f2c01120a10efe0088f58872b0044814439380221bba1c8c0110fdd0e0e0088ec286ff0044762436f80223a421b6c0110a8900960088024866b13fca9d43278672033a187cdf71ba608bc60f42df802e4d4405242d39b76372414a8d08803f09c400f42cf866a0c9c543428f85be1f3a0e9c7cd10f6005c00086e482630f042dd40e388862d545ad844516cd018e16780e3099a018a071c2d3051e087c1a9823f068e0c3a031c01105a6156c1678347004219dc03185c904c21512031c28f043e0d4c11f8ca129d2087c169855b051e0d4c11f82390486529c2fb85cd06da095c02a8e0906160d1c1928193073a038c36281310212018a098ce9b2651018e1a3802100aa01343c481d3096a06140708063021a0efc7668d45026229520e9c01109725c440bf8eba81c71b6c7b884b7030a074c07f810929da1a4c0718a5a86db087c1478353047e382418582d3059e0c1e24794b685a70a3c10f8353047e58f2167c28f043e0d4c11f83472c7a3824165c55b2c4d0a3e1a38139059e0a3c10f8353047e0d1c3d48e8105950b3e10f8353047e0d1ca49949f1d02341a165cd1b1b9609d46dc428fa92600441a38e810aa6087c1a982390042529c761828f0646056c10f82a6851f0d1c740821f06a608fc18383471a0e4c1cb0786cb09221f9a0e9c1db03a6219a139c273186a0a0c614427384ea0a3c615424780225d54a3c422d845a35fc13b8c9e845b5edc11382771825086697a8db304ee086210fd7931c020d0c00b882501490866bdb8ca483e70d1c00b80a5079a3f1c70483091a360a343ae41c180aa3eda0d5c03b2b9d05de10f8d3082d70044b8180218292008443041558be602920a4c001109904f646a8844826b09cc644411b834a0684a5e92b7014903c612383e501490086081834302060e2401080f1118606840d18bae81e300841f980172a4603c4007801d2e9103c60d08017014a069478b4021802e02942a081a50342068c29881a70236008409a8d8501e204f40a482cf05060bdc34b8d60826b046c0818541001e0074298815505ee1a5c3cf813482ab046c00b800f003a5d24a91402182060684010800f034e0e0c45a41498342068c1048017014a150429e81a5001e14c40d3891901e21d7c2fc8275059609e42d8869719f104f60d281a10346069c6c280f1059e33c208dc103002e029409e81490712046a0a4c13d0206015446588c5112201ac4568b1f28862334b8288c8827b040c02a8017014a0e0c09e8149118a0db41b58891119a2c7c45641498342478209ec1a123c2232a09ac017014a06940d08021001e069c8ee8d8f050a04d43ae411b8342068c0d381ab05be34ac4258cf28207005c05281a503421a6a05bc6a7016d03f6294930e81d31e4c3cd8ed71f7a5b640bb40d98022069489c40c7a10a0704021824a818b2c9c0008a708183005c0fe80a480b30044342941b204a154c00b83470b72))))) (q (q (q (ReplayFast.packedGroup 6 0x11045be413d85f6382207dc0f7172d03e607c84c480c703ec635405f80c6017c067c23f01d20232062c08d0e22033a031c30300aa005c0cb816300c60d1c09e87110ab643ec165830b1dca0614b4386cd021a0424070830702e60fac99a8625018904f602f823f027a02320bcc7471cfd058e02a8017032504f668d8cbb0532381208fcd1b1c0a0a0c6dc405f80c60d1c010801702720bec17c84cd00be1c44277856f26c613ec024918f0da5017e1a380630272005c17d84cd027a4614010805f09d2047c20b94a1007605e209ed4932969017e00b834700c60be409c918500be058c11c823f011a529c0ec92d926ca04f40bec17d1afa0a0c6cb82551ac905f670d82831cf505e600b834700c60be417d9185047e1b3410594a703b1017e00b805500be065a0b1c55b09223baa02fc34700c6005c17c82fb0bba0154192808103265a1c1ce805e818b03147374063811a0d24031413d9a0a5ee46a5412584ea38d2074c1a91975033e09e8d27019e3872071ce5b1a7e0a6467040cf8532330a062c0e300021112055c325011a0b7406780ab018a3b72067c0c5011a0b740a2800100aa0c9459e8aaa818b0314000808d00aa033c0748aa72abe0d2455440e9818a0d241929553019e023416e835900020dd45b884f906f649e43cd80e909863ef40668a8f0a3219948ff9490819f0d1c37980c5011a0b740a283590002008402a83251e8a136c1a480cf1552544c0b186610ce22a7c266887b067a3cfa067c359011a0b740a2832506f61e6c7de8793205a3d1426d8001068e008402a92790a3212ec25082d504ca033c12c94ee819f0d6404682dd064a3e7c40a40c5853e023416e8359064a033c7cf80c4819f0c9404682dd053e02ac76e40c5819e0004062898f068e2f22067c08d05ba0a7c1929553019e000419280ab1569033e0678325053e554c04682dd028a0d640b7800124f20dec26187931dae56d40668a8f23fe4c62067c0cf064a0a7caa9808d05ba0004ad0879b1f7a199428c40cf864a023416e814506b25592062c37506a502361a38055024a0314092834700aa0c9453880cf1eca2d0c10f808d02f22b32046c347011905e60b78055024a0d1c00b8343168a51f47b18a710c321a8420a8151028a2ce406b81790ec61d940be87571fba2ccc3ac95c912ce4d9c57c4125824a1ab403582a684b3096424246ad8d5a04961a389870dd63d9400b8343068e27a409289ea8dd70d0c1a385488d5b1ab41a38a6884b70fd479c85dd04b51ab61a3866f8002261a19ec30309090cee19e80010675131663580f51839116e2f996ce88931fac4c4431b863619ba222c449152e1114546444988b6112454543e189f6534a1b7c2030ca1017e4c8805f132e559c27c87db1eee574c4cc43678b3653ca174ca85150e0cd454442bf857e58a40ab4285997636e41428e0485cf1b547654181ab321482095d76905f1006600c89ab05d2062c1f0401985d20064498818d13260d9c51682e7145e288c09589e71eca510c51540198302288c174801700aa0d9c5168019132506061b38a2d05ce28bc4c982e91eca054400b818114550d9e1738a2f19465acc4fb42e78e4605ca157c6a90d5a10341b7871e82e7264c17482e700d626ac17482e7002e05cc19c81f1145e4a1c5169637145505ce17482e703e20abc5178367218e4a1c0b98a2d212628aa157c2e905ce01ac4d5421b8d461314abc40a5855e029200cc21b0031079e10d81e68dcb086cb7040c78436031a371c21b0f09091e12380a484fb09f4052414b8436052a04fc21b013d0b1616280a48023004405243d387a602920e3c21b038d01a610d806884db09b4052429b853602921d0c3a101490b6616c80a4802f005c05246d584362dfa29dc53b01491b2e10d8d988d93086c9cd46c584363132360c21b16d51afe10d95b88cdb086c336438184360e02198c331014914be29780a482cb059405241438286029228dc51b01491af610d8ee28d6f086cbed407180e20292027c04f01491abe95a80a48d3f4f94052469d84363c3a34bc21b2285094e10d82528d27086cbd1468f84364cb224ec21b09391a3610d97de82a7086c0a9467d84364eca33dc21b0ef919ce10d97308cdf086cac6417182e2029232fc21b1209136626c80a48cbb086cbc8465584363c42323c21b2e29122e10d848a8c77086cba946378436200a300c21b0f71032e10d80ca8bff086cb9545fd8436440a2fdc21b267517e610d923c8beb59f405245f3843659622f8c21b248517b610d92ac8bd71ddc05245e3aa5a02922f0c21b23bd176e10d94d88baf086c9604429885202922e8c21b287516ee9f580a48b73086c9dc45b784364eea2d6c21b22a9165610d86008b23086c734458d843642122c1c21b25bd160610d92ae8aff086c7e3457784363cb21c8c21b072115ce10d8ee686df0dbc052456f8bda02922abc21b1d0508fe11f80a48483090405241b7836e02920dec1bd0149072610d81c88487090c052434986920292119c233014908de11b80a4847708ec05242398472029211ac235014908c611880a4842f085c05241b5836a02920e2c21b0389153e2f580a48a9b086c2fe4521843617fa064c21b0191093e12780a489df17d405241b9837202921fec5f1014906fe0df80a4848b0914052435384360d4a05ec0bd0149) (q (ReplayFast.packedGroup 6 0x21344c5898d08a60f3c1d883df132d072e02a8001047e104c0e542b3882608fc00080550566072e23380f9131e262c1cc845309be397c053954f039509160fe82448567104c11f8001083212344c7898b132a0e6425f82b31d551236000898f0826000402a898b132e5394bc1441980022632209c0010832104c4c641cba386072a20cc23f06be1a9c2df4413847e03cc1ba818f2042139475280f909d2139c02a8183063d0ace3e482b32f5d0f3e25f839909a245cc0e084670cc25f443e485c108260f3c4c64413931a0ace3e487b30f861edc1cc84fd2a8203d406e423f800224741ba823f09a2062485882b301f21c8c02a837325f10ace3918189030a11cca0b82b31e861b84000898d081f035c307840e847f08fc1598e2286c30e6454a42b380020aca11fce23053e1a8c1b0816f0e4600042399109131e104c4c3823f20ae2ac47e5898a882700042399109131e2134391837500aa10642858fcb22e6104ca72898b095a0e6472f843b131a03e428291610e36123c3a684ed26c11066000898f0832265a0e0c4d100aa070438c906f09171ba426b444589ae103438e424fa11e093a20ac4e70e7d0e6e2848055238a3474a658ee1211e0b121c6d0c7123d0dee5a9800115150d9e1b38628837706ec5d2435d9c862b444fc435981e62bbc0008b2084d309a417d434581e655b219ec00106720ccc595433584e2143a0a9c24b0bb64ada0a5c2190296062caa480f908ce55ac19a84d10272054c25983b524320cf42e283b519ce0d144b88359127d0d161a2835908a629ea1acc33707390d162298b58867b04e45348963164a2c8c32c887908a6338a0a9c21902960cd4233914109ca13440d28153086205fc25c84bd0286168c328414b88ce052a19ac2190316552407c81391c561a6448383350b8a33b219aca6910f233b213acc1518ca03dc6e040d980ae036210cc18f0432119c02a80170be2054c25683bd22e6337c21985d52e2e194429082598abe4d4210cc4672ad601540d2818f002e17c4b8b910902a612b41de83b522e6337c13a84330baa16546d0825901f6156435b8ba10a2a0d5449a96a10bca086213ac4672ad635240b4425984b209d207dc06301f62f6a18dc4030de90c1e20b843685df0bbc4ca40fb81f62e72180c46702d10ba60008375068a398c55a42d5836e093a07cc0f92ad60b360c2938b1bc106161ba835d06be0d1207cc46701f2052e8b984ad029610c427585f10bd5052e285817b02964f8a07cc0f903060d5c6f040f99e86119c07c914109ca13a488484d12ad606942198ea50862180c2ea84b5096606141aa800113321b8439488330f3a20ac2c98001059a30cc19582db0dae144c3308a6f2fa229aa07cc0f9053f00044ca40f99e8655ac17290bb1db9018e07c806284eb0154b8b908e84cb505c326864f04b3173c2a98520845b0ba45064219929625244a68335125905a621a8433095a3ab20acc417064102be12c8353043e091c1a38581015e08b40b482db0c8e00f400586730c7602342d8820f0ae6086416d81f70b2a19240ac801884b308b40b482db068e19cc04685810e2209642b985f104310966389870b0e2208b40b483470ce616042b982db011a086418684f0848f08b40b483470ce6191c2c082471442528c30082db001602346778218848f05a41a383430f9508b612385dd02d20d1c339808d0b0215cc116424d950a01ac5b44247861205a416d85910119089e616827717dd05a60b48353015e38041a38673184e089c6c882470e161c4c2f884f0815f0934323803d001202bc31d424d8e221532057c7110c0218dc36a80ae848f13a412387110dc6122a123c247061a0d1c339838925e9091e0ad82a6848715c4126423f80020bac4ca4239861a0c6a0fcc655022d04ee139813a82b305646e28db304ee32d20acc15903f209dc65b862d196507e66e1862d1b8d05666da862d1b61017e0ac8c6e80b7005c02a819300b6017c1fe834700420c940fc84e3073907e602d805f07fa05542ee83470042005c2718e93064a0d1c1ce805515122a1c54084f90c3d06be40c825883330f04044405b8606016a0bec89905f104ee5fa827917fd04961ca928e80b7016c11f8d1a80b7016c11f8264819f07e4a66405b80b60d1c02f80cf0dba04942a5819902aa08e4121813b0eda1dd43d3817d260e194c0d78d911bd6380c2e3838d0ad506be1a3805f02aa152c12186dd02761dd43d3817d0d3211f432081af073637aa0d7cdeb078a37d20bec6b500be18ac1a380210b1e15a426c8677027104ee0d793731835016e1a3805f019e049411f81e11ac6076c0aa805b02fa533202dc1db0b0a4de402d8155004200ec9cf853524064ddc123405b8042019402d821102763cac7f2865709b104ee00a8009091a04ea0bec6cf091a1a62092c17d024a37ea12acc1f08023792092c0cf047e023400b81251a0e07eca6686d11e41049600b805f0c8a033c1218347011a1b7409286cd03f60c02092c275024a385a0bec0cf00be08e4121808d04aa37ec31f817d0dba0a7c13ac2d504ea30b42008e1485ab38c42008c36853f0d1c00b86cd05f505f60be808c84cb047c046425584ca017c3228d7900be18fc32282391cde09546d1426580be1774a1c8dec84b3152c73f87750f4e163c292856d078a30120d4c92d08ae) (ReplayFast.packedGroup 6 0xe32050c09b06ee247c055892681370154391825d1289025e2ea864880db063c962819280d319146b340598f8220544f9400780d2005c05c800700b2005c78b809b070a0164003806900da025c00b86e301824c1c36a80210abe07242ed85fd0706028499088bf0f81028600684e92f8d025e00b8343048a054c2af80971bb6088c05080b5193d03060368007002e03041a184de818301b40038059002e153427c83891e2e163405791aa8143088c6c0406d80b2001c1a380c080d3016404d8389186e01a400b806d01360d1c0e4800d06861b8ca68808d00b209bc113409b8136005a04bc3870192025c0068f0d0631026e003809a80db157c034c00700b23c5c00b400780b2005c2e7806900da001c290855f014202341c48309027609cc5fb40a184b2005a003c343000e0dac1c58059002e02843c081dc81435b04036c5cf002e156c29087091092001c1b5818703160e2c03680c9001a4c04b0e406d9092032a034c5cf002e01a4290855f00b207bc2e7801700d214842ad855f00b20712034c007002e0d0c1b581e31742143436540078b9e069400b8007031a01a4050971d00da15342eb867d07fe13d40f1406d800e01a40c6801701425c7426885cf034a039c03681c107fe078c17b975480db063402a8059002e14842ad855d1ad24ffc17987c109aa004c338806c81cf13442e781a5002e157c29f852103ce13ec19680e70f021b6a050c007038e142c365801680d302840348d66838f001c2e78059002e14842ad855d27fe1f0461280070b9e005c290855b0aba4ffc9a486bc800f06442e781c7002e34ec0038520838f157c02c8017038e07be1c49350838f156c2af8017038b4d4404683091a0d04de07a83fb024234a400940cb80b20b7a064c01703920bc40e24097802e0c6497c82a1012e178204dc05903f9025e12280172642012c02381ef0f81016600b805900f7043cb8b4059802e0a24021876f0d2e016419f8ddf0b92197432781f70756380a02cc017026e0a243b7929b0abe032c2a6867d179e005c347840d00b25c5c0c680430192025c04d86971a021274a09865d0cda10cc0e390fd1da612bc03d41c7881a504c3e080170d82071c0f883df02b215cc63c41c782e62c4463c82ad06fd016600b9717031a010c064809b0d2e1a3c23f8059204a1a140e386c10f8219b418985b50cba10cc58887bf1cda32c42408e5c85134a2400b80cb0d3504de00b8137019635ba0d8c2c717fa004a065c3472536016c046857f0712032c1848849191d032e1c4834700b615fc94d808d2c7a087c02d81b10dc65c5c1a3857f0196528c2ad85cb0b9213145a4964909d20a241c283228513016c0d886e3068e0a1e349826e83e75c5c00b40f585921f4c00940b58512261a051c55f008e0712050c01700aa4d4400b818d2e2d01b605c80b5129501a600b8055031a5c5c036806901424d42034c6b5031a005cb8b806d014601549a8801706ea01540348e2b23861e04073865f03e602c62e7855f0a4101a600b84c90a120e04178806881470154122824b0abe0284051850920423dba051c245002e0dd471591c30f02197c0f740a1802e0adc37283810f0101b603680550716062c0c68017014602c410c85d90b9e1af40509471062e031c29082e701a3154c32740c78a1613c2058c18d002e5c5c02a81fc814701541c5818d002e5c5c28f8467119e07f2036c18d002e5c5c02a818b049608642ec838b00da147c927406d8c9a2c542ea94710c51018e3378a68802702c41438327002e031c079808d03160e1cb8b82a9049e09142ee82192eba004c051806308da136cb7780f500da293a009c2fd0016004c2e780170106021420d8fcb0a41018e19380b1011a031c0798287002e5c5c154824503160864bae806301a22e72154c0c701e60a1c19380170162062c04682a90bc2516c19380b1011a031c14382a9002e178401e85dd01e65c5c0c580fb08ce27844cf87e9130d0bf62e784ba8553005c1c081390f8217f407997170316008412581f30432158c2f6975d001600f407d84bb0a3e14e4222964881630c9c1438017018e03cc04680b107160fcc17e971709a2093c2fe85fb0d7e0aa2068c0d101aa2b22058c08d064e031c07980172e2e137c1c5935107e61f52036c327002e031c07980b100da217227cc01709bf137c34d40f581ea340a114c6bd001658ea07ac0f517e607b45cb40f58452317c07a8ba4850f0a1c9c980c685db376c1768c26850f0a1c4f2406d818e01b45cb44db8c8a093a193c66f13b9031e33789dd124a06340038017011a136c06383f328e2152419344df87c64a6c0fe44db802e02346c184da864f0c9c53844db802e0234078824f022602642c14327864e2d12222c5330889122e38d848b0e31111629c844489af05549a744c588e23e1a223ced70fb20dee27b96a686c3119c88481ca868300041ba836106f50c6e2a0831a856314243da428d85620a32199c1850681034e22380d2859f595c122409f86660b3a034c09f00d112fe083974e806f00dcab94243834a090a133c05504cd09f61a4827c8197032c02d44bb99de005a158c2b1004112860d3865b06d912163738f3f140212148e686ab2135051e2968146891b13bc29d4413965e14ba1efca6502e50f3eaa791c323c6093a0e5c413047e000415981cb131e))) (q (ReplayFast.packedGroup 6 0x1c05742318af2533a0f9c95902da2ca20e2c1f304ad06be12c82fa8267016c0998d9083230d1c2f080ae827b07fc6ee41339b52346a057c05b1c0204cc613405b815e0d240578017060a09641a3808d04620c2409e8347015e005c182825905f602bc182801704b20d1c0e286990926016c11b87cb286d05e61268dfa82a700c40bc40af815e07140c8871302a506461a980af800e0e240d780af048e0d1c010808d06860c24182830d1c1204e40c8879709221334343975506a1091e0d78247079a06bc1a3834329460eca0d7c1af061221d40464261840a02220d7c1c507120d1c0e2801706860c240468191035e19ec324801722b216520e2c30504b20d1c1308231038a0c24139c28501190986184808d1a0e0d1c17d425d8baa150a12cd70503150936700862d1c05062e153824d03160d1c01082d6849b0a9c1a38055064a0e7412c824d05b626444c78489133109361a38139049a0c94153839d0892334212cc2a700aa078a126c08d0b8a0d1c19282a7073a01544c8898f133211241928488847314c429e85f719ed089e00081cb1331088e1be81cb13f5025e04b824a83ef1bd41b641c99c760a5c668416b868e4a6c0e495da81eb05ac07a41f18e2a3ba20f7c1ef17b639441e48e5683df07bc5e983cb1ca507be1e3844a83cf07fc36441e183c235720f2c22f172d03be0778dd083bb0b1c010418d985e100440b8e2e83170c941a3839d1d2d007e04683250002007c0c581dd031907162ab81c483c7262403589f48393010c2ac81c883bb05441a7418b950a062c5b141cd88aa0e7a0e3c2dd05c22a120d7c1af13fd062e000808d00aa0c94126818b15b507168ac8cee838302fc16a409f8026279a031c33d013e018a0d7c1af052209dc6db41af997209e46544191843e0d4a0c6c08d00aa2b6456d8a3d24fe1eaa0c5d1f916d1061e7008e030c5e37d20b5d63d0119054e3768305061208e2052c719014a1c6a0a7c0032769050675187310b920e5209dc369081d04d6af6872a825319445c0864c816b02d41608012820700f4045808308da133c6ec40e7872a1cba064c2c3002503062398650816b04d465e40a1814202d205dc055163102e6684906b1aa50286050818d0191028626880b90182402405080550a124424345966f01ce11a437980bb0736092c8e682c50baa4afa064d6870191039e26880cf8226148a064c0c9019e1344234852309ce473430e80a10c36100c27295210172030480486ab00aa076408186cd05f244d490c81292c52039c20a4129849e03c466d820a8207032406784d108d2148c27391cd0c3a028430d84030172030480486ab00aa5034b1384150206093c04c8cd9020e2eb47578f008207030406784d108d202e480491c301cf340470540cf8de6033c00089a101ce02e400c40e782a20004355886f13e1033e06080b9003226044cb87991319030626880a10cc2032405c86ab00aa1b9c2858421089a073487b91cf282e1a1433a818927ea52041aa8bcf0872045423483651eba15f4130857b05f2082c11a84b9028243ec190814f01822604253898c8183000402c89ef13424a944ee40ab8f7a107a050c6ab251e015406491bb2832028426880b90ed2402406080cf01e2092c64580ab2cde0a8420a40cfa37615c402a80c92832134405c87692012030435580cf1916156423a84f30945033e26880b90ed202848048055049e033c6218f3e819f46ec064805509a202e43b480a12012093c06785a9031a1754a0c80c10ae2479c2c283110c4611a417c8523058e12fc272812908620ebc081800100320164073898a8207006402c89ef01cf114486b40cf8ae21aac251839309e5030635582010b3e16ac379970501e213cc13140a1a83246ec0648055014208042cf85ab04c60304065c5d50b9203c2060c0c9237602842d584a3283208043b480b909a201542128f9b06220302050c0a1237602e435584d100aa1bcc79f91cd1de63b046458f650a5614b412780f102d602641888e7d058d02868dd80c9283216a405084a2819302e426880550342069401080c10d0a1da2060d00901e102e67b280b9016b02d404d40b9ad0e02e48b3861109a200842428013018255ac31586ab0d6a015423990b1215e04e406484150196076cbb485b125524d7c2909289046a039c1408117019e4cc4040873b020604ec71f8d6b1a6606bc720413b80022abc06b83408257334c66a840117d5040e2e28cac81cf0424ad340cbad0e004c17c828f23aa32f432193c92ca5032605c84d11ece11cc8b386110c2a008424284a1059604aca0640b989a2015405c81a7034a032408184152161032605a818b031220e4000883e81731aac8b386150c22100c18d80b881831aac26880552d0e1bcc7b291670c2a18440648f650182000426880210026121419b89fa8183032c26880c1004212144cb40c1a2ce184430a86ab24120c6c45380c081971aac26880552d0e1bcc7b291670c2a18444c4832b0026032618d90b109d24f14060c40301730efc8dd40b5ad0e3d94bb140aba9f633f48dd40a1870e42e204dc0a1002e02d449a80ab126e247419c8017013602d449a80070bca392a055c0ab123e388c5508926816b2474000892701560644285800727dd02ae48e800100d6079449340a19c46249a04dc09b01420d0c48e893500d6) (q (ReplayFast.packedGroup 6 0xcfc17c85b109ae06dc140809703d20d9c2bd80c9097243ec2fa821505ae121c1b942f982aa092c23b802100be1a0433a81bb05f20d842cb83d286c3025c32486270afa07a217cc00708ee0be21a9c007151201ac5b6413382660d461f5820c834f14c40d085410d2a069a162c4e509d60b121a7c36101422662181c1b5037504ee8ff80ec815704ec27080aa853f180c59440d7853e0c0a055c0d702765f2c44184dd0ece12940554349822e4df4122416186c605820d5c3b508c2133c7528ea71e5e0fdc31085790ae214dc93681ab1c490c0e00389f885e747b41064267891e0c7212dc6ed058907c643381ba82c305442238e8880e7001c07690af000e03b40c781b90142083439081f1000e11cc050825b10f227e44308073090627ea039c43b076219a442a807329fe05842c2860305e6192a12dc43b04b507c6003956b13e1078e00390ae8373001c4c440fd800e0b940f140ed81da4d4c07e800103722642076c0fd01da3d0a0dcc0fd04ce1ad40f881b901fa099c10682e52b1600620f8c51105bd06e61818958827f001c0f140fd81da001c4fd935303c503b607e809b165203f416f80ed041a099c2638603027e161cacd87f90f620ca209fc0fd05be03b413382e506e2028417680192ad6138c18c8959027e06fc1fe92f3049d03b68c48007014227e400384b706e244ec25793f7014203b40dd8aef05fe0d740458baa81db0dc4176825d063206e40ee8217096e44ec25793f70d621a8417b80ed06e20bb412e8319037212dc89d86b1014207740f885a72a363b5412793ff097e22fc71540ed800e0284106946b05b60bec15180ed258e38aa07ed68712b203f4181c37105da0c6412e8107021a0ff434f8129049d03f61b882ed1d46256412e80e101f90ac62af85f684cf5a1c14f421d8cc2099a106cf37000e27ba011c68505ea008a076c4c901da142478a941d054a128410e83950ae20ac410640cf800e132428490af031e2164067425f88d6055412f864c85bf001c0cb40cf8992142406783028377001c4c18001136d04ce09982df079606ea113c007067e004c2399109044e1712038c04f00e21b4a08ed655027a0472096c00700020cdc7038b65016604b45f6428b800e03cc0cb41c983920a2c2114347800e0be21a1c00713e90d0600389fa867f001cb4380a103250a060a1809709f509e600393aa80c7001c031425d96520dc412e81dc8317001c0c540179c5a38cc2028c2e800f0a0400b8d01000e09e200bc017067b0964115c13704563802199c5b700590a060038280803f007c5e640ef803e03ba04bc01f012d08e600f82388383007c0e0432d803e33da05ac01f016906ee00f81ba814b007c052412b803e04aa0d8c01f0361032e00f80ca864b007c26d4323803e0f3a190c01f18210c7e00f841482b3007c0ac431d803e122a129c01f04a50c6e00f8b1c855f007c1574319803e116a011c01f00450c3e00f830e85a7007c169411b803e046a008c01f002109b600f826c8537007c14d4313803e0e8216cc01f05b1097e00f825e861b007c889430b803e305a11ec01f04790c2600f841283fb007c0fe4071803e01c2027c01f009d0c1600f8b0e83d3007c0f44303803e0de217ec01f29810b3e00f82ce8497007c12542f7803e48b2179c01f0e810bc600f954285df007cb25424f803e093a176c01f165d0b9e00f93c485c3007c2f142df803e34e216ec01f25f1091600f824485af007c81f42d5803e325a165c01f1a6d0b2600f871a858f007c6e742c5803e1c72078c01f01e10b0e00f8e0e8583007c65642ad803e0c7a154c01f06390a9e00f8d348543007c1904291803e0c62147c01f18cd0a2600f8c3c850f007c7234285803e39220f2c1e517810a0600f82ed002d09e600f83e3002d09de1db853683bb007cb6741a7834e0772139c98900020bba12cc01f1b05095e6fa824d9bd60f1c5e342479bea37ac1e28dfa846f007c5e8421f803e34f210ec3951f8507c600f8217038a48b20e3d285222907162aa84a0835f007c72540d18a9a148423980d08323007c127824b08e6193432885ad0b72045a0c5d67b003e000422d89a0827f007c1ba809f05f604fa0bbc01f26a1058e00f858102c64d420bad0af027105ae688827b1b5d058e00f85811add05060aa80432e2e1dbc0d085ef0b6645b40408471269623f42ff83b7081904de00f8dda8267007c10e40e3803e09a409b40c9803e3432062c01f2be102be00f83e2811b5c5c1e6405f803e1c6202dc01f1a52032202ac46b0b0500b6176801f803e005c1a38055005a096402d402d80aa007c00b8347005a016e3e58dca805b007c016801700b5015600f802d002e0d1c02a82fb00b70dc40c54055803e005c1a381ae805b058c00fc16b00aa064c00f805f02d60d4c1a38021011a0c9409c850d05ae2c341ce81c705f6016c1a392f5186e36742ed8176803f05ac062830304b20c2c02f83530dda071402d8347004202bc38a87111e2e37840f891370322157cadf800b001a050469d92e3005a007c19940af80be02ba062c05f02d60d4c057871104e5017e1a380c500be19cc139834700be17e4296828680bf017c09940c5868e15fa02fc16b0fda05ac1a98711068e4a6c0e2805b011a031418180e3020e017a0b5c1c5043e001c0ba816b015d07160e28257002e) (ReplayFast.packedGroup 6 0x54c2038c071021e119c038801b06de021a038c0711a0201ec0c484e909ce55ac0644095834215640e4836c80e3340402197170186025403841c9828e06d4706407188ce01ec2728431096612d425684330c26026c19093610a12142c27381a100364d24328855906da07242d8814700e107262ac8e0d040206d400986990391001e003827282eb001c0ba41cd800e0732036c00700d9081e0038326838f001c13441c1800e0d720bec00702f9069e00384488327001ca56418f800e1f5a0bdc0070f9505c6003881c82db001c50f4169800e4fd20b3c007237d057600390b08273001c4ba4133800e23b2096c007032504ae003818e8233001c4304103800e0bea07ac00716c1038e00389f081bf001c56a40db800e2d6a05ac007150102b600382fe8153001c1b9407b80f6022e00d84670ca101360da804c80f7119c8a0902100f6022c1fc80a9013602b4101816701f502b62ac85bd170215d421a40a980f6022c27684eb2042156423391412ad6062444985bd0406045c68080c88117119c89f843080f740842ac84672282068400d8061170210ac03d80df020e092c2d681c1060d01ee03086170ab2001c21581a1031e05ec221406188ce006c326404d800e004cab584670446171409c812a8037001c00d846700c218fc0b481831861006e00d8021016a01ec04580610c7e119c272842f077a4d8428584e90aa24424aa781690aa60bbc16e852125120c04026401b816a01ec04580610c7e119c272842f077a4d8428584e909ce1544884954f02d2154c05685b1034e02a410082ad2512006c026c09d009a09b205cc00105662a8c5288e548153018405685b1016a01ec28584e909ce119c8848553015205c405882ac815b01ec030863f08ce13949b085510aa616f403d84e505da0b74030863f08ce10bc25993610aa6173c20180ac816b0184233863f02d212fc08d807b09ca10bc259936109d2139c884855302720ab42e780ad09420b5a056c01b0dea0f4a045c0610c7e119c272842f077a142c2a8816922120424045915b0406081405680f48117119c030863f02d204242a8808a815b16c410282031d9e02d203dc46700c218fc2a881690aa6148c256916100f6015c084808b015a456c2cd820301ea128405a407b800e018431f84670a4612b421784ed09d645848a085512212553c0b4855305da0ab4154928904c20c0476780e300f6063c06d804d02ea0a8c77d820703760d7405c407b800e01842a984670a4612b48b08301228244241308ecf01c64a2431f85512a9e05a40c485450136052c02682a31df6081c1ac835d1769018603d84670c9e01842728103010a4dd488a410380c2142c27484e700f60464233864f0b92157c1808ddf08ce55ac06481890136060c07d4061800e0464ab5837300c2119c08c807b0312060c04d80fb2e2e0902030c46700f65164884954f0c9e148c256815d025a04642e4820d0bba0214099815500c24a2418a8317280a045c08193a880c355ac233824500c210c427584ed019206240e341338d1a04ca0aec1a303420212096c6170b92057208cc4670c9e185c2e4807b28b24424aa78119025a148c25682ed02bb13641b6868d0abe04ca096c50b09d2139c08c84670c9e185c17382dd09b202c412c411980f65164233864f0b9214b408c812d05ba4a2410c8301023a045a096c4e909ce119cab5812d1dda05fc28e84b90d5208c4154412d89d213948a2411988ce193c29184ad0962046409692e7086104b62a0852d08ce10ac0bd84368233001c2338523095a45042a0852d00f65164884954f041a07bc32786172ad6063c0c28e2b07060464276815d0862036c083812d048a0a444bc8047117d04b629685c9060204760b68084823350141569289022d0326003837305590216606820b037501ee04280c900f60ff2042c5dd08ce047411381550a9e0ff4884933124ae0834042808b0236193c30b84d90706040e003824501f2119c32786170236442404d956b02960864254826b02b638ac1548355023208b2042c22707fa119c88492572662055408e8007007a442404d8103010a462c0da81ff268e0c2c13a8013025a1122113c467044e0b240d0803d0c9e172430b839104a61482164c2270592172417c82448593119c32742278abe096200dc5cf19de1954005801b15c1047608e855f04b20ff208ec0070312119c88493310bba55ac92b820d044e068401e864f0b92185c1b682530a42047400081cb069e0df455a8aa31cc20c0c174411d88ce193c30b86030239094e0d0815504a61ba4285848f059104760d0836d08ce4424ab581e922821344273814702390c0611a82f984c21482113c00708ce442499885dd2ad6042418088930236091430185c901f2098429081e9028613443698403002604e411382230257001c4c4833702550a0600389a084c3055428586ca83d338ac06b8007032e27ec351866909fe06de370940122ed065e00389fc8193043c233910924ae5bf202dc5290a5618a4233910900b6159c02283a7076a133c75781052855016e294852b0c52119c88485a30b4a169c0dd80c900b606c4020934703aa09840ef40c988ce442406480411d65032600382ff01e9025e003809727c6065a04bc15500be11dc127809719820454bb44097800e0554125824f00be11dc010825f0d02)))) (q (q (ReplayFast.packedGroup 6 0x99a07cc25900d1010e03480df008616742d085990ba1010e07f804301f103fe03480df0aa610340d0833c81f300b434e40df80d203fc089810f01f22d249e780450aba23f41db868f099600b406f869c81f303fc0878113016b0fac10680b5020e03e45de4107878a0f2c5dd40b587d602d410640ff815e01a205acded177e0f1c6f2404380860cf2057c02d0d9607f2051c41d1ce501a6016825a807b115c05a402d807a143419e91c300d2028c07f802d041a0c3c1e28107058d00b6034833d0a1a470c01e80a3015e00b4272850b021210e48a680db0ca2006207fc03d00d20cf428691c3014602bc087802c815f10e409b83eb041a050468080ff0385028e01e850d067a470c03485b9014608340578141826e041c1e381e4820f306c1178de681470cf4016803d0a1a470c03484390a161394051916d0032036c8f6914d0b5a041a051c33d007a0cca016c03d2e2e00b201ec50d067a01a428584e50e1e050404d971708a6083404d91c3087207f46b3803d0c9e5cf42d980a3117e06a201ec1fd0b5a00f20a0c33d0e1e01a4285814103fa359c02780d7029605342dc81ff078505360fe843903f1052e19e8141028f2de40fe4141867a157c28691c300d2142c27280430d2e051c0a0820d087209342dc8246828f10e400c8bcf0866036a034c14700d2029c0164069828e029c387814b00d205dc2af85b903fa1b240f38d6723560f0c06b414b828e029c28691c302ed01a60a380a702ee051c6fa80a71bd6052c03481fc8297051c6fa80a70a1607f45e38dfb1ace0f24106847105bd051e98a8782820f041c12541438b0a01b2092c99700020d0204bc4610419013e0a58097028e049416f81cf012e1a140a1804e8297051c0928685067a19cc0164147824a1a140aa8147067a08a40fe414782aa051c12c412580be055419e814703fa08a402f85e90bde068427d90eb0249051e94d96c30edd050e196825f067e017c33a8681042e34041e98507162a1924088938101090496b6185ef0bd2055435b86bd024a30243628084825306fc12741258aa6165c20184fb03ed048e10887890375041610481f081ff0f2c1e28bd9044a2ec207dc1ef06a103e66f183c91bd903de1ef800102e103d61f6820c81b7115421f80db00022a5a072c13f050102be19e8d01015d037e27385cb081a0602068d5470419032615b82ba818f093c2ad8094818713ec0e0401f87d6007c10640c188e2083205cc295036502c605681b50205025612794ab048901e603c820c811b0ed4106408b8d72177410e4089899e0832043d01f041901f621c845105e501ee06f8001148101c6076837105da006423881dd09c617cc35740618206083a02ec251037500f6613819501ee31ba00bc01b002e0174038803d00c24ff41ec80c080e311cc00d80a11b12193c26288e080c3005c256805d096612d400d803d27fa18fc04081bb1fca2de4056886680b72a7400080f4802f005c23981a50312016c26884c504ca193432781430b6212e466280891999016e00b803c809b140c0db403d88e603cc0d291090c9a193c2ee85cf0b0a154c01e8155024a035c00d805b1c5607a4026866904f1016e000823f1331013600d80d71c5607a4260819709fa206c13c403d88e619342e7826101a1005e00d85d9021e00f400b81910d7a057c37980c7016205da00bc473007a4424050810f0c06006c00b820d00e6000402685dd00b210244c6404d88e60304127836f1701005e2399109099e020403e86af015a07041d680ff0c7e063400b403d803617543148b870312180c23985d922122c542ee9331007a33bc9f180a9031211cc026851d05ae12e46628122809b44248a0902103d2061405c403d842a057c47486d48037006c01e804d00b6026c087824e80b703cc026803d0036016c5fc92d1049d016e02d820d01e6013401e801b00fe023414d405b809a00f400d83c101e65bf4127404d80e208340309549009a03e4ab5846700b612b4268868d01ae38ac9f1808b0b0a065c1a085030cd21a8c032405b809a018400d803d049e15dc30993e30132016c21684b500e2083430b954901f20694ab584670a46194427384e90b0a01ec0a582191cfa44ec1aa83110362100c06b8e2b098e065c110834080f7006c2338651009a018401e824f0aee184c1de84b50c2e0694ab58189085201ec054838e80f7004c0ba812702fa0714b1e405b807a006c233824f00b6148c27291d280b7006c01e824f009a55ac23380610c2e1a3410a8e7d0432052c30985230ca21394218817f030612e416b8739038a016c1214071aa9200f400d8467076a133ca98942b008a093a032c3992429015623d80652bf60672026c03d003603c201ec04d013600f4043807108ce01ec27293610a12142c27381a1003603ec12586510c9a1d1404e814b0432184c2d681bd01ca05fc2a2826d012a0afc25784f2809b00f4038807b0a12470c285801b08ce030c125811701f2027402a804c818701ec27284671e96062401e808700e24d8427381a10036092c328864d0252045c2ac82430c2610b426884bd028e12e4b298089801a053201ec07b09ca119c0448431077a00f2044c057007b00f4043801b08ce0dbc044408780f614248e184e508ce0ed4267919f2a620f9c01e820326d501c603d850923861394038919f020a) (q (ReplayFast.packedGroup 6 0x192400c416381324e22003c013000d0586662819882bf0484151978c8293052400c415d87520546325801881ef023404d80f6816302c40a84087809a021a07cc0f9004203ea0adc08d013610d20aac0c10031054605480f880d301a40a6c0a5011a03ea0a5c0fb1eea03da041ccc5010504ae046843081e703cc4b7408381e6020a075c0f301d5033e079812a8137033c04d40c18182026a040c081013501de03b809a829311ac04d414788d2026a086c10d0135044e089809a828b11cc04d410b8216026a08ac11501350446088809a80eb01d404d40e181c2026a05ec0bd013502fe05f809a821f043c04d41438a06466a0a0c16b050d04fe016851a827b00b40b24063805a018a099c55923b10466016854c822f00b42b74109805a0552083c02d09dd04061e083a481ff0f041d340fb87de083207cc3e7041903de1f4820c81df118c10640ed87b60832072c3dd0419033e232820c81870f5c10640b78b5e0832040c081041901fe03f820c8167168410640b18b3a083203bc077041902be265820c81570ee410640a9876e0832052c4d30419022e742828080e7106407140719dba065a036c149023100060998001113501ae5cd93af173d01a62da820c80cb0834237809a80bb1a8c1d88587098e1eec8d191290f621b7c045404d88da0832009c04d00320134009805d00ca01ac04d8001003601a4076846d01c6035422080b318924bcc642406980ba01a2035c00100e2065a032c05d00260134000835300e20b7a02ec013000204fc000805d009a1c8c0b980618036038a02ec013000204fc05b805b8312026a02ac02d27c5005e30780aa8027005c00984d1009a02840b9815d0a1604940f1801b00020a040cb80e300b20d8c0a886e126d9013e02780188027004c00bc1930149004e009802d009a4f8c00c401382560004009819301c9004e000828101ae054402e80d7009a006428881250002016c1068073098e1a9419a8013002e16142d39111100e1ae433086691ede1c8200bc04d00320004092805b00e602a400d847300c2005c05781b500ca0d2419181a3003611cc05f8b49234a59ac05e82e10c9614b46c4805480cb0d8c07d401783ea005a030c0af036a0cc400bc10f002e091202dc5b3010201b405783f106620182026c0010c5601ac026805b0186035c99386a50982019409286690502051486890890eca06ec3d884ab05a21ae41d781430419019631593270a02035c35280cf041a161c05887690cc20192058c0010161033e285816881870134000828100d6028400080c280b70134035800100b6035c05080b0818745fc0cb405b809a000402d80b18162434414040b18ed620cc7af819680b7016c10685870d4a1ad4035804d0c5602c405290d10eca1ec47fb80cf02f502c635a85090dce3a64a098103031e38da02dc06b009a14240b4404d80d6016c04d804d024a02c400080c3032e02ec23c85dd217e038a061c06b00b6026c026812501623d7c417874f0e46026c315800102325cd407181ab08b23a52058c50b005a083422e80b11ebe182441787fb0c7217742fa40b181da01a60008196809b1be402d806b0c560004026806901da028426793270a12046405881012dfe056c0c583710de6145c18483130d6209da058c0a125fe0bda026c06b009a035c050806980b6026c000860d032d0136334804d21fe0832026c6690d6a1be402d809b00d618ac058806922620132034c4cf1d5e15440bf8068809b00040b8804c816302c496b86b50002038c08c820700b601ac0ad818b06e20bdc0ee86f326ae0c4c1c7826b042e109c0dd80ad038242d2058c05b2262026a02dc18900d50136092805b0bbe1a9c026406b818601ac05840c3814a0584058c001068502be19c8136814b000414040699df257ec8714011805a012c2b2934b238601a4341918d002203249ae81a1055e3fb477084cb004203dc1e880c31e0501a6008802d0161017e07781ae8023470c0348ee100be32bc2b281a1005a0042034c05f0aca3b848e181a1005a01a477780118b420042034c02d036a470c77084cb00be2d3c02585652696068405286f7061a16ec5ca801923da036c6fa405fa3863b84265804b0aca4d2c0d08021005a01a400880af00be055407c81b50032035c85381ba81f3470c77084cb1dde083c0618f2a815f3b842b291c30342012c9a584cb00d21a4405740f7805a132c0d08f0b091a0aac97e40df822e026a034c02d0d060abc36c404381ee05ca010c069021e010c010824e80d30084021803f005a0a6a010d331282a20341ea803f005a13bc9a59331008600843418069015f05ec6e540698d06040a010c06909961264010802d09de15bc081879507c101a626592fd1a0e081a021ceb1007e00b42b291c31dc24dbc9a584cb008615bc03480af027a037c0bd86830519037e016815522121acc71a40c38f2a56fa057c09b0482068406481b508be5274061827480d300b4021823504823b848e1803f0aca4d2c0d0808100ee32bc16795bf055609f41f240439dc2010c0408caf00bd010e9b791c322120b7a016c069005a5c5c057402d805a01a406f85530086046c08385e90212166c07f836d063a004c32d816301f2080417e410980d2010c0a3833c820f010c0fe80f91ace01a2021c06900862d24106810f0226095a07fc5e90b36) (ReplayFast.packedGroup 6 0x28406b93532072022a09ac28b02e6142c00a807106b61a9c0b5825b0bba04d20b9c015024a03ac00d87f51f2a05cc0d7cf8f00e105ce1458015024a03ac00d88010f3a0284b4680d681f305cc039402d805a0064092403d811a03e2007c03d001d002e005800e8097012c00740298052003a01fc03f001d061e0c3800e82d305a400741318262003a079c0f3001d018e031800e80bb017400740438086003a02fc05f001d063e0c7800e818f031c007407d80fa003a04ac095001d036e06d800e831b063400741ab839a003a0c5c18b001d04d609a800e83530dec00741838306003a08cc119001d06060c0800e834f084c007417f82fe003a0bec17d001d05ae0b5800e8347518c007414d829a003a0ced601001d05ee0bd800e828b0514007413f827e003a0ccd5f5001d0656a05800e83131b0c007412f825e003a0c2d0ff001d05ce85f800e8247048c007411b8236003a081c103001d0406080800e82ab4e5400740ed81da003a0a8d11d001d0396072800e82933d7c007413da70e003a06ac0d5001d04ee853800e8253335c0074109a6fe003a07fc605001d03f62c4800e81d7177c00740dd9e0a003a069c43f001d0326228800e818318cc00740b18c62003a04fc455001d021e060800e80f718d4007406b8c72003a02ac58b001d013e2c3800e803b182c007401b8c7a003a00ac459001f031400a80ef001e01c402a8125030a14248848087003a049400c801a803b0d7c9ff801d2c36027a00ec6610d16035c0c886a325a500661978136802b013c288828a801f003c00c804f12b20bdc0ee83711652097418c9181042a03240758345002a4e240589424801f003c027401980324e4c02740198142035c027801d003201ac81c807a80d70064027801d271a05cc220968d190a1e4c882806a8033013c00e938d02e60a0400c80e3190a034c035406780ce4452022c04501fe2dbc2b08f14819b062406240b786aa0e8a027c0c5009e04a4288812d016e0af43ec87b701fa03748c880cd0c06219403840fd809e01cc0948511025a038409d8070809f04a4288812d009e035c07e80b70d4613dc15e844f0fb24a4c7ca85852ef60d7c09491492d9a0494301810902a2052403940b7825202dc0aa843d1be902de03981290a2204b402780d701fa0554070808d0276056c218860309ca01c405b8125027a19841af821a816f4744ab4404f825214440278125025a5a1c1ab80710312577486180731832130c05b81ba83135dec0384163815607640424129818a03bc0c48129014201c2094c0d701de0154092805b011600740c8816300e60164b3886a50ba502de04080b6816302c4094419185ca031207ac1d7273e03d2030ce05026e1bf4700403d8c56018200cc03d003104c6315813081e718ac07940b7816e0062021c62b0085063e31590a8810f021c00c40c78c56031a04ac62b0129063631582b0827704ec00c418b8c5608e20c4c23f003106160e58018827b04f400c41838c564bda08cc62b02310426084801880ab015400c41818c56074a0bfc62b28d105f63158b3a829b18ac0a6417b8c563baa0b1c1e30031051631596ca827f18ac78f412f8c56529a091c62b2965046e3159492820718aca4f41018c565212076c62b0821039631593d881ab18ac6b340c98c320062060c62b0c4502c61fe801881532e7463483c918d901868e680431c05013607d80a9174e02ac0ea4027814a02c2009c64f00c1002e07196b1032d0026004800b0026009a025c07300e203541af9428805344c40394027809a019404b851f019e009c178825b0086006473b8124804f0bc431240138012002c0268065012e177400c90bf00e500463b8878f0675002e145800a801b0a9487d9329002a4bc2005c007022600240608011021a026c07680e5049e046c122808521f204fc0218e7517be352c643804b18a10026003800b0226093c93080490aba04040048011001a0c14a0a820704de03a2004c0070016044c12792610aba040423e8049004e002408681150c560c94091808503a207640ed85691a36309c6fd854b22361dc43b987750ea61d243d3858f0d6a040c138801302e200a4002812f18b9002e005828a8097023c0b8400b800e002c0b18113049d002e00d800b003210e41cb85dd0aba2dbc08080491fda3c5406b8661019100fe30481968037012c00c800b828a006c003816307fa2dbc004800b008a00fc075955082c7093c078804502c503262c391e912f5012e31580070096157412780f1008a02649c4801080972dbc02280948023044c127855d0129001e0038011024a081c09b832b0189001e06281b503760b8c008800700960cfc038812501de0d6caee90668097001c8e18509019232aa003d1c30aca012c5b7817b000d024e0329108800f06d405781bb000e024c0dd417b836a02b2035c04d003101861dd8018807b00f422080608027004c035417980264eb20bbc013275d00f6009803c82a7004c0a941758026069a0b9c013049105c60098b5c82db004c0b64029802600a20b5c01313a1053600994ee825f004c09740ef80262642062c013037102de05b80ef0299018e0928063018905a621f83f5080e1fcc3c883af0fee572c07d405d8c0e017200ec01b0031003e00e800f2712046a082c5290aa6157c9cf8104815302a407d416582f2))) (q (ReplayFast.packedGroup 6 0xc400587df0ff60542005c503004610e401982f50376009c02a80a1012e002a018c503004601ec3ff8fbd0066009c05081970d4e0672015c01f023208ec0018c1f1bf2344c0be817718d9007e2ee8671003e10e4015800300f61fd43ff87b71f7a00c41958284806310e499193ff06864d6c4af809b093e4384071401f8ce2046411d801f005f000c015c023264600969ff828a803f007c14a8bfb1a8610046a0401f85aa007c165815f05060b0a00ec32b026d006e24a94b5063d003e1228001018a003c00d80b50046043a00dc0230225003e00781190012157409e8df0801f091408c80c5004602f405f8001025e10e4007855d279e498403c813d015e036c0128cd9009a06ea007c4390192008c0878350800b0214088886a800305142e4802f02aa04640028125025e154c29e85cf0b961734007818f0022035c3358667027e076c10281fb0062198c2e180011a2e2f0c00d8d5e8003066c00081ad2f7d00063b6801d01fe0004293401b80a600aa007c2630036003c09b8031065604c417a8206803700fc7014005828a00bc05385c90a7a154c2c28011025e1774092800d00460054281801b0fee1ffc3c88fbd08160e5c00282630067035c0b68d9b27fe0d0a002c0051c0500c604d82f2805f04bc0a285cf006204fc2a981310022046400680950266001c76f8033184e04dc6c88cbb1bd6024401a87a1005d00ce01188bf264500c61008244804f008c0d48342804b022401180650102058c07d40119c0a003616d8661001a00442c28555024a035c35d88090f223ddc0198201018e029c01380250bba04640818101025e08ec15c82a5031e02bc18f8497072e140ca974027802a03ac0a14025802200cc100822b018e029c33082db0b0a049400680d70d7620447de88090aaa02fc012818f16de455c90185711902009c0c384390285009600880330402031c053866105b6161400680d70d7620240128699040e024c092813706560d0c075809f0285009600880330402031c05f80b301e20264102818b0cc20b6c2c2800d01ae1aec4088fbd05720a9401280271c0100962aa806501120f4c33f814b096a02ac0128417024d004601b8033001a049406b80310072040c34c820700c600ec0888009002200f40b24011824a004404d403d801a528c90180868077057402f8603065603ac281812901020d44057839701f605a404680e2807300c401b80390ab604f40898012807300c401b8113006600dc01882b7067a03c40c580bf017a0a9415c815d007204b40ab802500ea02140f9817e80730adc01980370062057415c8039008a043c05a403981020224042806701f500c601882b7018d00c60068103006100de01180c4806700340564027824a55a40c0400d801a0adc17a86cd0d9e009c0dd94cd1819009e00686890d1619e415b82f50d9a1b1c3679263018e00e40b080830222062c009802701960db2006c6cd006204642ad811b027a583c0098009040e00dc94d800d09220104019400d8d8e1b3436780e9238a43ec25c800d010a044407980c2806f1b1c01881190d9a156c09e80130012081c092811b2c1e04bc07285dd0cc200dc9f491c509d204dc1958309032e02dc1a14037818e00c42ad811b2c1e12440238033ac4605ea018c125005303ac700401181d6028a002c023007d000e06a8d1b023208ec001804b183a001408a8b96800b0464001823b009630740048c1b079207b49da8051021a2f82001c11901aa173c0258585006200140088287016a2ef401b855d14fe07b400180dd0ee21dcc37c878f0e8601bc5b7833b009200a2008c0050a96035408c85850012004401980378a9605c40a9817926f20a4c13d829517462ecc5e281211e1900ce08c80050012023c01b8033021a31a201bc0d50b0a076c0f68c0d27422e72019c08f0006161408c8005001200cc08680a8806704649da810d1739004611e823706360b1c0a78152800b04dc06a81190476001406386f90b9e00f40258033011e01dc01d8011006d00ee06a829304f6015c03f8c6b196200ec06c407f821631ba02bc0570216318c0908c5480af05040908cb0806704642a5815302f2076c0f58271068e372a002c54b01aa0464002808f02ee054c13881db03d60d1c169400580960014147810b050d001602585cf007a01dc2a58005022a31aa002c03102320694085809d1be60a5405c81790eda000c00285e700ae00cc658803b004a04840cf8dae80ef378c0858c688097012c03b85cf00fe00f46f5407f80ee046411d80d5016210e42c2801501be01fc6118d17178605c40018e1e80ff035408e407781823802025c0c10872012c03b81a7080215dc6104077802a012c06083c5080230841198d150872069c2c2839706a201dc04081bb271e0782025c11904760d2a01ec0210aba0372014cfb91a35008e1458135005201fc0928023037603f402a80d70212505a011c07f024a00a4038806d051600f406b802302ea41d47a08148807b01fc0928029026a1614145804f007a012a03fc02900e205ac0a88fb31f1d01e62ae8123027a0bca014c1350b0a0054145802d0142035c02780fd011206ec07c8125019e0dc437982f70052025c04680fb00f201fc16c8191038e0d5c71440f9817600f42ee80f8807b022404b803c8213025c02181091c0504d61458173026a) (q (ReplayFast.packedGroup 5 0xca40624003818a008c00180068013031406482eb0311001e0628001000e04ac1fc800919b2002c0348125058a00b4120830d07ee003409c865b01d9003600080c5000e04ac0048125058a00b411d84ed09d60a82005c0c500020494003812b058a00b4004824107f233640ad81bb2752077a004c001024a037c010834c800f00240708007035637d2004c16f025a001e00081250a160344001c0c91be9000606280230006001c00081471be9000637c80eb00060004700812f0306380c02180a10012372a003c0d300e6001c37c8029019210e403c8dea800f0e5c00380290df2000c06480010112002c07b810f0102041404a400b81a601ca003c0c500521be40018001087200640aa855f031a04f42e6807d000e1004a1982890016308a003c0c50032001c37c800100060b1c6df8de900170cac0218207014206d40e0400380061be400586ab251e000437c800d0051002e062800b059900366b4813c801700dc005805b01dd002e062809f2c5a1f647ca81af0a22000c3558fc30c06027c075962d0fbe1fec03540098322035a002cf950291000e0018dcb01ae0b941a1816701ae027c001850301d6366c3ef87fb000a01ac004829d050100263018b29008603840ca815a800b027c2818d9b0fbe1fec011815105020a7c01f40038df20006000800d00c20492000c125001a04640088003000a0024000800b056a00741034001800604640008011024a035c3358207036a04ec0dd400b800e3b7c02c4009800e19c410382b5117d0016001855f0232001c0088125001a0024002932329c222fa004c003031a172c08c800701aa157c0d08001023600340048047056a4614a5a8158801304f424d8edf095e02bc06b80e5009e00fc73a4003800600046fd400582da4c8c17a8671040d000e00580010022049400180d70cd203f40278005024a04dc68d87a31bd5001630181190012004a001c00f040e002c058800102320bd40dd8055014a000c00494cd10d5000e0dd8055014a04bc07a80370162000c0028244801f004408d8125001a19c433580d7001e157400f801b002a087a00dc125001a006a00fc00f0aba04940088671001a00ba007c125002219ac06b8671001602c408d800d01ba173c0078015043e006e1959323099a006c76f4015852a0a6408f94b50581003e008811b0232002400782a7052e09fc64a94b51a41003e14a828680170004008812f02321774092800d001e08ec04a855d003e081c0058015000609546f6401580460054018802502da0bd40dd828b00aa21ac26880f480170034092812f002200040078119047602542a3855d003e081c2ee84390056) (ReplayFast.packedGroup 3 0xd01de0534000800701ad0006000800d01de00dc002800300e60024066400789ee366c3f2879d0015001600680ef057a1f64003800500e1001e000800701ae0026004969b0115001e00680ef057a1f743d884c3000d0036004808b006e016a003c04f000d000e04d80028013064c0068037001e051c006800900e2068c039400f800203240048003282e035c038807307ea0172006c009001a01c400b80728013000401b8009011201948b940098002142c03680bb022e1b9c08380e70c06177405080d70ed219840648185033201643fc84c90d220024103400d812e000a000c0010249002eb4680c4800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38379 : (runProg 6 (evenMask 217) (s38379,get4 s38379 0) p38379).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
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
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4113 := (m.poolC true [11, 61] [16] 0 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 38] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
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
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 30, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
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
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h12 h16 h23 h24 h27 h38 h64 h76 h78 h87 h88 h93 h102 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have good : Claims4 f s38379 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3832,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1030,(R (R Z5023 u12 12) u76 76),Z1030,Z1030⟩,⟨(R u38 Z1956 38),(R (R Z6945 u64 64) u128 128),(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨(R Z2786 u102 102),(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),(R Z2786 u102 102),(R Z2786 u102 102)⟩⟩,⟨⟨Z186,(R (R Z4112 u12 12) u76 76),Z186,Z186⟩,⟨Z1315,(R Z5152 u78 78),Z1315,Z1315⟩,⟨Z2175,Z7159,Z2175,Z2175⟩,Z2983⟩,⟨⟨(R (R Z378 u16 16) u24 24),Z4616,(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,⟨(R Z1465 u76 76),Z5409,(R Z1465 u76 76),(R Z1465 u76 76)⟩,⟨(R u45 Z2336 45),Z7414,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u80 Z756 80),(R (R (R Z4904 u12 12) u76 76) u78 78),(R u80 Z756 80),(R u80 Z756 80)⟩,⟨(R (R (R Z1651 u16 16) u24 24) u64 64),Z5846,(R (R (R Z1651 u16 16) u24 24) u64 64),(R (R (R Z1651 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2617 113),(R (R Z7568 u24 24) u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1102,(R (R Z5046 u12 12) u76 76),Z1102,Z1102⟩,⟨Z2025,(R (R Z6978 u24 24) u88 88),Z2025,Z2025⟩,⟨(R Z2835 u87 87),Z7735,(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4172 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1335,(R Z5181 u78 78),Z1335,Z1335⟩,⟨(R u43 Z2213 43),Z7216,(R u43 Z2213 43),(R u43 Z2213 43)⟩,Z2999⟩,⟨⟨(R u65 Z440 65),(R (R Z4735 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1517 93),Z5505,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u80 Z2479 80),Z7438,(R u80 Z2479 80),(R u80 Z2479 80)⟩,(R Z3210 u128 128)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4927 u12 12) u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1773,Z6749,Z1773,Z1773⟩,⟨Z2664,(R (R Z7604 u64 64) u128 128),Z2664,Z2664⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4012,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1140,(R Z5066 u78 78),Z1140,Z1140⟩,⟨(R u38 Z2053 38),Z7016,(R u38 Z2053 38),(R u38 Z2053 38)⟩,⟨Z2869,Z7777,Z2869,Z2869⟩⟩,⟨⟨(R Z294 u78 78),Z4252,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1354,Z5209,Z1354,Z1354⟩,⟨(R u43 Z2245 43),Z7246,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z512,(R Z4759 u78 78),Z512,Z512⟩,⟨(R u93 Z1547 93),Z5639,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u113 Z2519 113),Z7469,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3337⟩,⟨⟨Z930,(R (R Z4948 u12 12) u76 76),Z930,Z930⟩,⟨Z1837,(R (R Z6825 u24 24) u88 88),Z1837,Z1837⟩,⟨Z2680,(R (R Z7646 u24 24) u88 88),Z2680,Z2680⟩,Z3688⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4082 u12 12) u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u23 Z1172 23) u24 24),(R Z5096 u78 78),(R (R u23 Z1172 23) u24 24),(R (R u23 Z1172 23) u24 24)⟩,⟨Z2080,Z7073,Z2080,Z2080⟩,⟨Z2946,(R (R Z7826 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z335,Z4458,Z335,Z335⟩,⟨(R u27 Z1417 27),Z5295,(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u45 Z2311 45),(R (R Z7271 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z688,Z4810,Z688,Z688⟩,⟨Z1582,Z5773,Z1582,Z1582⟩,⟨(R u113 Z2556 113),(R (R Z7510 u24 24) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3460⟩,⟨⟨Z993,(R (R Z4984 u12 12) u76 76),Z993,Z993⟩,⟨Z1879,(R (R Z6889 u24 24) u88 88),Z1879,Z1879⟩,⟨Z2749,(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),Z2749,Z2749⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3859,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1037 u88 88),(R (R Z5027 u12 12) u76 76),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u38 Z1965 38),(R (R Z6959 u24 24) u88 88),(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u23 Z2796 23),Z7693,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z191 u76 76),(R (R Z4116 u12 12) u76 76),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1319,(R Z5156 u78 78),Z1319,Z1319⟩,⟨(R Z2180 u41 41),(R (R Z7172 u64 64) u128 128),(R Z2180 u41 41),(R Z2180 u41 41)⟩,Z2987⟩,⟨⟨(R u80 Z384 80),Z4688,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨(R u93 Z1497 93),Z5440,(R u93 Z1497 93),(R u93 Z1497 93)⟩,⟨(R u109 Z2356 109),(R (R Z7424 u24 24) u88 88),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3189⟩,⟨⟨(R u80 Z812 80),(R (R (R Z4911 u12 12) u76 76) u78 78),(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R u80 Z1663 80),Z5863,(R u80 Z1663 80),(R u80 Z1663 80)⟩,⟨Z2646,(R (R Z7572 u24 24) u88 88),Z2646,Z2646⟩,Z3578⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3881,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1112,(R (R Z5050 u12 12) u76 76),Z1112,Z1112⟩,⟨Z2035,Z6982,Z2035,Z2035⟩,⟨(R Z2839 u87 87),Z7742,(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z249,(R Z4184 u78 78),Z249,Z249⟩,⟨Z1340,(R Z5185 u78 78),Z1340,Z1340⟩,⟨(R u43 Z2224 43),(R (R Z7227 u24 24) u88 88),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3028 107)⟩,⟨⟨Z459,(R (R Z4742 u12 12) u76 76),Z459,Z459⟩,⟨Z1531,Z5614,Z1531,Z1531⟩,⟨(R u113 Z2506 113),Z7444,(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨Z883,(R (R Z4932 u12 12) u76 76),Z883,Z883⟩,⟨(R Z1780 u102 102),(R (R Z6794 u24 24) u88 88),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨Z2668,(R (R Z7633 u24 24) u88 88),Z2668,Z2668⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1144 u88 88),(R Z5070 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2057,(R (R Z7026 u64 64) u128 128),Z2057,Z2057⟩,⟨(R (R Z2888 u88 88) u128 128),(R (R Z7790 u64 64) u128 128),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R (R Z298 u78 78) u102 102),Z4302,(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨Z1359,Z5240,Z1359,Z1359⟩,⟨(R u107 Z2269 107),Z7250,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3087⟩,⟨⟨(R u107 Z551 107),(R Z4765 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u93 Z1554 93),Z5647,(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u49 Z2523 49),(R (R Z7485 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3378⟩,⟨⟨Z934,(R (R Z4953 u12 12) u76 76),Z934,Z934⟩,⟨Z1853,(R (R Z6847 u64 64) u128 128),Z1853,Z1853⟩,⟨(R u113 Z2708 113),(R (R Z7650 u24 24) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3712⟩⟩,⟨⟨⟨Z139,(R (R Z4094 u12 12) u76 76),Z139,Z139⟩,⟨(R u93 Z1286 93),(R Z5117 u78 78),(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨Z2084,(R (R Z7111 u24 24) u88 88),Z2084,Z2084⟩,⟨Z2958,Z7833,Z2958,Z2958⟩⟩,⟨⟨Z348,Z4468,Z348,Z348⟩,⟨Z1424,Z5303,Z1424,Z1424⟩,⟨(R u109 Z2317 109),(R (R Z7289 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R Z695 u16 16),Z4834,(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u23 Z1592 23),Z5780,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨Z2575,(R (R Z7530 u64 64) u128 128),Z2575,Z2575⟩,Z3465⟩,⟨⟨Z1003,(R (R Z4988 u12 12) u76 76),Z1003,Z1003⟩,⟨Z1885,(R (R Z6905 u24 24) u88 88),Z1885,Z1885⟩,⟨Z2762,(R (R Z7670 u24 24) u88 88),Z2762,Z2762⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3863,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1041 u88 88),(R (R Z5038 u12 12) u76 76),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u38 Z1969 38),(R (R Z6970 u64 64) u128 128),(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨Z2815,Z7703,Z2815,Z2815⟩⟩,⟨⟨(R u1 Z200 1),(R Z4126 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1323,(R Z5163 u78 78),Z1323,Z1323⟩,⟨Z2200,Z7193,Z2200,Z2200⟩,Z2991⟩,⟨⟨Z392,Z4704,Z392,Z392⟩,⟨(R u93 Z1503 93),Z5477,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨Z2435,(R (R Z7428 u24 24) u88 88),Z2435,Z2435⟩,Z3202⟩,⟨⟨(R u80 (R (R Z825 u76 76) u78 78) 80),(R (R (R Z4916 u12 12) u76 76) u78 78),(R u80 (R (R Z825 u76 76) u78 78) 80),(R u80 (R (R Z825 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5868,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2651,(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),Z2651,Z2651⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3885,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1126,(R (R Z5054 u12 12) u76 76),Z1126,Z1126⟩,⟨(R Z2044 u111 111),Z6995,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2846,(R (R Z7753 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z261,Z4218,Z261,Z261⟩,⟨Z1345,(R Z5189 u78 78),Z1345,Z1345⟩,⟨(R u107 Z2230 107),(R (R Z7232 u24 24) u88 88),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u107 Z3042 107)⟩,⟨⟨Z495,(R (R Z4747 u12 12) u76 76),Z495,Z495⟩,⟨Z1535,Z5619,Z1535,Z1535⟩,⟨(R u113 Z2510 113),(R (R Z7452 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R (R Z3260 u111 111) u128 128)⟩,⟨⟨Z907,(R (R Z4936 u12 12) u76 76),Z907,Z907⟩,⟨(R u43 Z1789 43),Z6811,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2672,(R (R Z7638 u24 24) u88 88),Z2672,Z2672⟩,Z3672⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4054 u12 12) u76 76),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1159 23),(R Z5078 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨(R u38 Z2061 38),(R (R Z7035 u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,⟨(R (R Z2892 u88 88) u128 128),Z7797,(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u23 Z308 23),Z4334,(R u23 Z308 23),(R u23 Z308 23)⟩,⟨(R u27 Z1381 27),Z5245,(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u107 Z2274 107),(R (R Z7256 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3098⟩,⟨⟨(R u45 Z622 45),Z4774,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1563,Z5652,Z1563,Z1563⟩,⟨(R u49 Z2532 49),(R (R Z7501 u24 24) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3399⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z4960 u12 12) u76 76),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨Z1864,(R (R Z6855 u64 64) u128 128),Z1864,Z1864⟩,⟨(R u113 Z2718 113),(R (R Z7654 u24 24) u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3719⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R Z4101 u12 12) u76 76),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1307,(R Z5122 u78 78),Z1307,Z1307⟩,⟨Z2094,Z7119,Z2094,Z2094⟩,⟨Z2965,(R (R Z7842 u64 64) u128 128),Z2965,Z2965⟩⟩,⟨⟨(R Z352 u87 87),Z4572,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1450,Z5310,Z1450,Z1450⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R Z7399 u24 24) u88 88),(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,(R u109 Z3145 109)⟩,⟨⟨(R (R Z746 u16 16) u47 47),Z4866,(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,⟨(R u93 Z1614 93),Z5786,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R u113 Z2602 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3493⟩,⟨⟨(R Z1014 u24 24),(R (R Z5014 u12 12) u76 76),(R Z1014 u24 24),(R Z1014 u24 24)⟩,⟨Z1889,Z6933,Z1889,Z1889⟩,⟨Z2773,(R (R Z7675 u24 24) u88 88),Z2773,Z2773⟩,Z3810⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1091 u87 87),(R (R Z5042 u12 12) u76 76),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R Z2018 u47 47),(R (R Z6974 u24 24) u88 88),(R Z2018 u47 47),(R Z2018 u47 47)⟩,⟨Z2821,(R (R Z7729 u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨(R u65 Z226 65),(R Z4161 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1327,(R Z5175 u78 78),Z1327,Z1327⟩,⟨(R Z2204 u105 105),Z7200,(R Z2204 u105 105),(R Z2204 u105 105)⟩,Z2995⟩,⟨⟨(R u1 Z414 1),Z4724,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1513 93),Z5499,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R Z7432 u24 24) u88 88),(R (R (R Z2459 u16 16) u47 47) u64 64),(R (R (R Z2459 u16 16) u47 47) u64 64)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z4920 u12 12) u76 76) u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u38 Z1742 38),Z6725,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨Z2660,Z7593,Z2660,Z2660⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z3978 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1130,(R Z5058 u78 78),Z1130,Z1130⟩,⟨Z2049,Z7002,Z2049,Z2049⟩,⟨(R (R Z2864 u24 24) u64 64),(R (R Z7765 u64 64) u128 128),(R (R Z2864 u24 24) u64 64),(R (R Z2864 u24 24) u64 64)⟩⟩,⟨⟨(R u38 Z267 38),Z4236,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨Z1349,Z5195,Z1349,Z1349⟩,⟨(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R Z7236 u24 24) u88 88),(R (R u107 (R Z2241 u105 105) 107) u111 111),(R (R u107 (R Z2241 u105 105) 107) u111 111)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R Z4751 u78 78),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,⟨Z1539,Z5633,Z1539,Z1539⟩,⟨(R u113 Z2515 113),Z7457,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3317⟩,⟨⟨Z922,(R (R Z4943 u12 12) u76 76),Z922,Z922⟩,⟨(R u107 Z1819 107),(R (R Z6821 u24 24) u88 88),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2676,(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),Z2676,Z2676⟩,Z3682⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4062 u12 12) u76 76),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1164 23),(R Z5085 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨(R u38 Z2065 38),Z7045,(R u38 Z2065 38),(R u38 Z2065 38)⟩,⟨(R u113 Z2924 113),(R (R Z7816 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z328,Z4364,Z328,Z328⟩,⟨(R u27 Z1386 27),Z5272,(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2300 45),Z7262,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3102⟩,⟨⟨(R u109 Z659 109),Z4786,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1578 27),Z5759,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u113 Z2552 113),(R (R Z7506 u24 24) u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3454⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z4964 u12 12) u76 76),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1873,Z6865,Z1873,Z1873⟩,⟨(R u113 Z2726 113),(R (R Z7658 u24 24) u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3758⟩⟩,⟨⟨⟨Z177,(R (R Z4105 u12 12) u76 76),Z177,Z177⟩,⟨Z1311,(R Z5126 u78 78),Z1311,Z1311⟩,⟨(R Z2099 u102 102),Z7149,(R Z2099 u102 102),(R Z2099 u102 102)⟩,⟨Z2976,(R (R Z7851 u64 64) u128 128),Z2976,Z2976⟩⟩,⟨⟨Z360,Z4588,Z360,Z360⟩,⟨(R (R Z1460 u76 76) u91 91),Z5347,(R (R Z1460 u76 76) u91 91),(R (R Z1460 u76 76) u91 91)⟩,⟨(R u45 Z2332 45),Z7409,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3158⟩,⟨⟨(R Z750 u47 47),Z4885,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R (R Z1647 u24 24) u64 64),Z5807,(R (R Z1647 u24 24) u64 64),(R (R Z1647 u24 24) u64 64)⟩,⟨(R u113 Z2612 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3536⟩,⟨⟨Z1023,(R (R Z5018 u12 12) u76 76),Z1023,Z1023⟩,⟨(R u109 Z1931 109),Z6937,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2782,(R (R Z7679 u24 24) u88 88),Z2782,Z2782⟩,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3842,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1031,(R (R Z5024 u12 12) u76 76),Z1031,Z1031⟩,⟨(R u38 Z1959 38),(R (R Z6947 u24 24) u88 88),(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2787,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z2787,Z2787⟩⟩,⟨⟨(R Z188 u76 76),(R (R Z4113 u12 12) u76 76),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨Z1316,(R Z5153 u78 78),Z1316,Z1316⟩,⟨(R Z2176 u41 41),Z7161,(R Z2176 u41 41),(R Z2176 u41 41)⟩,Z2984⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z4620,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,⟨(R u93 Z1493 93),Z5410,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7419,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R Z3181 u64 64)⟩,⟨⟨(R u80 Z758 80),(R (R (R Z4905 u12 12) u76 76) u78 78),(R u80 Z758 80),(R u80 Z758 80)⟩,⟨Z1652,Z5851,Z1652,Z1652⟩,⟨Z2626,(R (R Z7569 u24 24) u88 88),Z2626,Z2626⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1103,(R (R Z5047 u12 12) u76 76),Z1103,Z1103⟩,⟨Z2028,(R (R Z6979 u24 24) u88 88),Z2028,Z2028⟩,⟨(R Z2836 u87 87),Z7738,(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4176 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1336,(R Z5182 u78 78),Z1336,Z1336⟩,⟨(R u43 Z2214 43),Z7217,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z446 65),(R (R Z4736 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u93 Z1518 93),Z5608,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R (R Z2482 u111 111) u128 128),Z7440,(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩,Z3211⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4928 u12 12) u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1777,(R (R Z6752 u24 24) u88 88),Z1777,Z1777⟩,⟨Z2665,(R (R Z7622 u64 64) u128 128),Z2665,Z2665⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4016,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1141,(R Z5067 u78 78),Z1141,Z1141⟩,⟨Z2054,(R (R Z7021 u64 64) u128 128),Z2054,Z2054⟩,⟨Z2872,(R (R Z7781 u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4262,(R (R Z295 u78 78) u102 102),(R (R Z295 u78 78) u102 102)⟩,⟨Z1355,Z5218,Z1355,Z1355⟩,⟨(R u43 Z2247 43),(R (R Z7247 u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3078 u64 64)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4761 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 Z1549 93),Z5644,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u113 Z2520 113),Z7474,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3357⟩,⟨⟨Z931,(R (R Z4949 u12 12) u76 76),Z931,Z931⟩,⟨Z1838,(R (R Z6826 u24 24) u88 88),Z1838,Z1838⟩,⟨Z2681,(R (R Z7647 u24 24) u88 88),Z2681,Z2681⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4084 u12 12) u76 76),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R Z5097 u78 78),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,⟨Z2081,(R (R Z7107 u24 24) u88 88),Z2081,Z2081⟩,⟨Z2947,(R (R Z7829 u64 64) u128 128),Z2947,Z2947⟩⟩,⟨⟨Z341,Z4460,Z341,Z341⟩,⟨(R u27 Z1418 27),Z5300,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R (R u45 (R Z2312 u41 41) 45) u47 47),Z7272,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R u45 (R Z2312 u41 41) 45) u47 47)⟩,(R u45 Z3117 45)⟩,⟨⟨(R Z692 u16 16),Z4828,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u27 (R u23 Z1589 23) 27),Z5776,(R u27 (R u23 Z1589 23) 27),(R u27 (R u23 Z1589 23) 27)⟩,⟨(R u113 Z2557 113),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3462⟩,⟨⟨Z997,(R (R Z4985 u12 12) u76 76),Z997,Z997⟩,⟨Z1882,Z6891,Z1882,Z1882⟩,⟨(R u38 Z2750 38),(R (R Z7667 u24 24) u88 88),(R u38 Z2750 38),(R u38 Z2750 38)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3860,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1038 u88 88),(R (R Z5028 u12 12) u76 76),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u38 Z1966 38),Z6961,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u23 Z2797 23),Z7695,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R Z192 u76 76),(R (R Z4118 u12 12) u76 76),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1320,(R Z5158 u78 78),Z1320,Z1320⟩,⟨Z2195,(R (R Z7190 u24 24) u88 88),Z2195,Z2195⟩,Z2988⟩,⟨⟨Z386,Z4692,Z386,Z386⟩,⟨(R u93 Z1498 93),Z5442,(R u93 Z1498 93),(R u93 Z1498 93)⟩,⟨(R u109 Z2358 109),(R (R Z7425 u24 24) u88 88),(R u109 Z2358 109),(R u109 Z2358 109)⟩,Z3191⟩,⟨⟨(R u80 Z813 80),(R (R (R Z4912 u12 12) u76 76) u78 78),(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R (R Z1673 u88 88) u128 128),Z5864,(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨Z2647,(R (R Z7573 u24 24) u88 88),Z2647,Z2647⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3882,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1113,(R (R Z5051 u12 12) u76 76),Z1113,Z1113⟩,⟨Z2038,Z6990,Z2038,Z2038⟩,⟨Z2840,(R (R Z7747 u64 64) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R u38 Z256 38),(R Z4188 u78 78),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1341,(R Z5186 u78 78),Z1341,Z1341⟩,⟨(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R Z7228 u24 24) u88 88),(R (R u43 (R Z2225 u41 41) 43) u47 47),(R (R u43 (R Z2225 u41 41) 43) u47 47)⟩,(R u107 Z3031 107)⟩,⟨⟨Z477,(R (R Z4744 u12 12) u76 76),Z477,Z477⟩,⟨Z1532,Z5615,Z1532,Z1532⟩,⟨(R u113 Z2507 113),Z7445,(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R (R Z3236 u47 47) u64 64)⟩,⟨⟨Z894,(R (R Z4933 u12 12) u76 76),Z894,Z894⟩,⟨Z1781,Z6796,Z1781,Z1781⟩,⟨Z2669,(R (R Z7634 u24 24) u88 88),Z2669,Z2669⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4048,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1145 u88 88),(R Z5071 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2058,Z7027,Z2058,Z2058⟩,⟨(R Z2889 u88 88),(R (R Z7793 u64 64) u128 128),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R (R Z299 u78 78) u102 102),Z4306,(R (R Z299 u78 78) u102 102),(R (R Z299 u78 78) u102 102)⟩,⟨(R u27 Z1362 27),Z5241,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2270 107),Z7252,(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3092⟩,⟨⟨(R u107 Z556 107),(R Z4766 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1556,Z5648,Z1556,Z1556⟩,⟨(R u49 Z2526 49),(R (R Z7487 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3392⟩,⟨⟨Z936,(R (R Z4956 u12 12) u76 76),Z936,Z936⟩,⟨Z1856,Z6849,Z1856,Z1856⟩,⟨(R u113 Z2712 113),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3713⟩⟩,⟨⟨⟨Z141,(R (R Z4096 u12 12) u76 76),Z141,Z141⟩,⟨(R u93 Z1287 93),(R Z5118 u78 78),(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨Z2085,(R (R Z7112 u24 24) u88 88),Z2085,Z2085⟩,⟨Z2959,(R (R Z7839 u64 64) u128 128),Z2959,Z2959⟩⟩,⟨⟨(R Z349 u87 87),Z4556,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1426,Z5304,Z1426,Z1426⟩,⟨(R u109 Z2325 109),(R (R Z7291 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,(R u109 Z3139 109)⟩,⟨⟨Z696,Z4835,Z696,Z696⟩,⟨(R u93 Z1601 93),Z5781,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u49 Z2576 49),Z7532,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3467⟩,⟨⟨Z1004,(R (R Z4989 u12 12) u76 76),Z1004,Z1004⟩,⟨Z1886,Z6908,Z1886,Z1886⟩,⟨Z2764,(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),Z2764,Z2764⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3864,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1042,(R (R Z5039 u12 12) u76 76),Z1042,Z1042⟩,⟨Z2009,(R (R Z6971 u24 24) u88 88),Z2009,Z2009⟩,⟨Z2816,(R (R Z7704 u64 64) u128 128),Z2816,Z2816⟩⟩,⟨⟨Z218,(R Z4132 u78 78),Z218,Z218⟩,⟨Z1324,(R Z5164 u78 78),Z1324,Z1324⟩,⟨Z2201,Z7195,Z2201,Z2201⟩,Z2992⟩,⟨⟨(R u80 Z394 80),Z4708,(R u80 Z394 80),(R u80 Z394 80)⟩,⟨(R u93 Z1504 93),Z5478,(R u93 Z1504 93),(R u93 Z1504 93)⟩,⟨(R (R Z2456 u47 47) u64 64),(R (R Z7429 u24 24) u88 88),(R (R Z2456 u47 47) u64 64),(R (R Z2456 u47 47) u64 64)⟩,Z3203⟩,⟨⟨(R u80 (R (R Z826 u76 76) u78 78) 80),(R (R (R Z4917 u12 12) u76 76) u78 78),(R u80 (R (R Z826 u76 76) u78 78) 80),(R u80 (R (R Z826 u76 76) u78 78) 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5870,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2653,Z7578,Z2653,Z2653⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3886,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1127,(R (R Z5055 u12 12) u76 76),Z1127,Z1127⟩,⟨(R Z2046 u111 111),Z6997,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2852,Z7755,Z2852,Z2852⟩⟩,⟨⟨(R u38 Z262 38),Z4220,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1346,(R Z5190 u78 78),Z1346,Z1346⟩,⟨(R u107 Z2238 107),(R (R Z7233 u24 24) u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3047 u91 91)⟩,⟨⟨Z505,(R (R Z4748 u12 12) u76 76),Z505,Z505⟩,⟨Z1536,Z5620,Z1536,Z1536⟩,⟨(R u113 Z2511 113),Z7454,(R u113 Z2511 113),(R u113 Z2511 113)⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z908,(R (R Z4937 u12 12) u76 76),Z908,Z908⟩,⟨Z1807,(R (R Z6818 u24 24) u88 88),Z1807,Z1807⟩,⟨Z2673,(R (R Z7639 u24 24) u88 88),Z2673,Z2673⟩,Z3675⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4056 u12 12) u76 76),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1160 23),(R Z5081 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨(R u38 Z2062 38),Z7038,(R u38 Z2062 38),(R u38 Z2062 38)⟩,⟨Z2893,Z7798,Z2893,Z2893⟩⟩,⟨⟨Z309,Z4336,Z309,Z309⟩,⟨(R u27 Z1382 27),Z5268,(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u107 Z2276 107),Z7258,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R Z3099 u128 128)⟩,⟨⟨(R u45 Z631 45),Z4781,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R Z1571 u78 78),Z5754,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2549 113),(R (R Z7502 u24 24) u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3417⟩,⟨⟨(R (R Z984 u87 87) u91 91),(R (R Z4961 u12 12) u76 76),(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨Z1866,Z6856,Z1866,Z1866⟩,⟨(R u113 Z2719 113),(R (R Z7655 u24 24) u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3722⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R Z4102 u12 12) u76 76),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨Z1308,(R Z5123 u78 78),Z1308,Z1308⟩,⟨Z2095,(R (R Z7136 u64 64) u128 128),Z2095,Z2095⟩,⟨Z2968,(R (R Z7845 u64 64) u128 128),Z2968,Z2968⟩⟩,⟨⟨Z353,Z4576,Z353,Z353⟩,⟨Z1452,Z5311,Z1452,Z1452⟩,⟨Z2329,Z7401,Z2329,Z2329⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R (R Z747 u16 16) u47 47),Z4869,(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5788,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R u113 Z2603 113),Z7543,(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3495⟩,⟨⟨Z1017,(R (R Z5015 u12 12) u76 76),Z1017,Z1017⟩,⟨Z1890,(R (R Z6934 u24 24) u88 88),Z1890,Z1890⟩,⟨Z2775,(R (R Z7676 u24 24) u88 88),Z2775,Z2775⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1095,(R (R Z5043 u12 12) u76 76),Z1095,Z1095⟩,⟨(R Z2020 u47 47),(R (R Z6975 u24 24) u88 88),(R Z2020 u47 47),(R Z2020 u47 47)⟩,⟨Z2827,(R (R Z7731 u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨(R u65 Z227 65),(R Z4163 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1330,(R Z5176 u78 78),Z1330,Z1330⟩,⟨(R Z2205 u105 105),(R (R Z7201 u64 64) u128 128),(R Z2205 u105 105),(R Z2205 u105 105)⟩,Z2996⟩,⟨⟨(R u1 Z420 1),Z4732,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u93 Z1514 93),Z5500,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),(R (R (R Z2460 u16 16) u47 47) u64 64),(R (R (R Z2460 u16 16) u47 47) u64 64)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z4921 u12 12) u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R (R Z6730 u64 64) u128 128),Z1755,Z1755⟩,⟨Z2661,Z7595,Z2661,Z2661⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3980 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1131,(R Z5060 u78 78),Z1131,Z1131⟩,⟨(R u38 Z2050 38),Z7005,(R u38 Z2050 38),(R u38 Z2050 38)⟩,⟨(R (R Z2865 u24 24) u64 64),(R (R Z7768 u64 64) u128 128),(R (R Z2865 u24 24) u64 64),(R (R Z2865 u24 24) u64 64)⟩⟩,⟨⟨Z268,Z4240,Z268,Z268⟩,⟨Z1350,Z5201,Z1350,Z1350⟩,⟨Z2242,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z2242,Z2242⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z509 u76 76),(R Z4752 u78 78),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨(R Z1541 u29 29),Z5634,(R Z1541 u29 29),(R Z1541 u29 29)⟩,⟨(R u113 Z2516 113),Z7459,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3323⟩,⟨⟨Z923,(R (R Z4945 u12 12) u76 76),Z923,Z923⟩,⟨(R u107 Z1827 107),(R (R Z6822 u24 24) u88 88),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2677,(R (R Z7643 u24 24) u88 88),Z2677,Z2677⟩,Z3683⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4064 u12 12) u76 76),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1166 23),(R Z5086 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2066,Z7051,Z2066,Z2066⟩,⟨(R u113 Z2928 113),(R (R Z7817 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z330,Z4448,Z330,Z330⟩,⟨Z1413,Z5274,Z1413,Z1413⟩,⟨(R u45 Z2301 45),Z7263,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4794,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨(R u27 Z1579 27),Z5769,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u113 Z2553 113),(R (R Z7507 u24 24) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3455⟩,⟨⟨Z989,(R (R Z4965 u12 12) u76 76),Z989,Z989⟩,⟨Z1875,(R (R Z6873 u64 64) u128 128),Z1875,Z1875⟩,⟨Z2731,(R (R (R (R Z7659 u24 24) u64 64) u88 88) u128 128),Z2731,Z2731⟩,Z3759⟩⟩,⟨⟨⟨Z179,(R (R Z4107 u12 12) u76 76),Z179,Z179⟩,⟨Z1312,(R Z5148 u78 78),Z1312,Z1312⟩,⟨(R Z2101 u102 102),Z7150,(R Z2101 u102 102),(R Z2101 u102 102)⟩,⟨Z2978,(R (R Z7852 u64 64) u128 128),Z2978,Z2978⟩⟩,⟨⟨Z366,Z4596,Z366,Z366⟩,⟨(R (R Z1462 u76 76) u91 91),Z5380,(R (R Z1462 u76 76) u91 91),(R (R Z1462 u76 76) u91 91)⟩,⟨(R u45 Z2333 45),(R (R Z7410 u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3165⟩,⟨⟨(R u80 Z752 80),Z4887,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R (R Z1648 u16 16) u64 64),Z5815,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2613 113),Z7558,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3540⟩,⟨⟨Z1024,(R (R Z5019 u12 12) u76 76),Z1024,Z1024⟩,⟨(R Z1939 u102 102),Z6941,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨(R Z2783 u102 102),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R Z2783 u102 102),(R Z2783 u102 102)⟩,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3854,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1035,(R (R Z5025 u12 12) u76 76),Z1035,Z1035⟩,⟨(R u38 Z1962 38),Z6952,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u23 Z2794 23),(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),(R u23 Z2794 23),(R u23 Z2794 23)⟩⟩,⟨⟨(R Z189 u76 76),(R (R Z4114 u12 12) u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1317,(R Z5154 u78 78),Z1317,Z1317⟩,⟨(R Z2177 u41 41),(R (R Z7162 u64 64) u128 128),(R Z2177 u41 41),(R Z2177 u41 41)⟩,Z2985⟩,⟨⟨Z380,Z4676,Z380,Z380⟩,⟨(R u93 Z1494 93),Z5411,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7422 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,(R Z3182 u64 64)⟩,⟨⟨(R Z776 u111 111),(R (R (R Z4906 u12 12) u76 76) u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u80 Z1654 80),Z5852,(R u80 Z1654 80),(R u80 Z1654 80)⟩,⟨Z2628,(R (R Z7570 u24 24) u88 88),Z2628,Z2628⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3879,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1104,(R (R Z5048 u12 12) u76 76),Z1104,Z1104⟩,⟨Z2029,(R (R Z6980 u24 24) u88 88),Z2029,Z2029⟩,⟨(R Z2837 u87 87),Z7739,(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨Z244,(R Z4180 u78 78),Z244,Z244⟩,⟨Z1337,(R Z5183 u78 78),Z1337,Z1337⟩,⟨(R u43 Z2222 43),Z7223,(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R u65 Z449 65),(R (R Z4738 u12 12) u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1519,Z5611,Z1519,Z1519⟩,⟨(R u49 Z2490 49),Z7442,(R u49 Z2490 49),(R u49 Z2490 49)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4930 u12 12) u76 76),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R Z1778 u102 102),(R (R Z6781 u24 24) u88 88),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨Z2666,(R (R Z7629 u64 64) u128 128),Z2666,Z2666⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4032,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1142 u88 88),(R Z5068 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2055,Z7024,Z2055,Z2055⟩,⟨Z2878,Z7782,Z2878,Z2878⟩⟩,⟨⟨(R Z296 u102 102),Z4294,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨Z1356,Z5219,Z1356,Z1356⟩,⟨(R u43 Z2248 43),Z7248,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3080⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4763 u78 78),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1550 93),Z5645,(R u93 Z1550 93),(R u93 Z1550 93)⟩,⟨(R u113 Z2521 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3363⟩,⟨⟨Z932,(R (R Z4950 u12 12) u76 76),Z932,Z932⟩,⟨Z1849,(R (R Z6827 u24 24) u88 88),Z1849,Z1849⟩,⟨(R u49 Z2682 49),(R (R Z7648 u24 24) u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3708⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4086 u12 12) u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1254,(R Z5098 u78 78),Z1254,Z1254⟩,⟨Z2082,(R (R Z7108 u24 24) u88 88),Z2082,Z2082⟩,⟨Z2949,(R (R Z7831 u64 64) u128 128),Z2949,Z2949⟩⟩,⟨⟨Z344,Z4464,Z344,Z344⟩,⟨(R u27 Z1420 27),Z5301,(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u109 Z2315 109),(R (R Z7277 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u45 Z3119 45)⟩,⟨⟨(R Z693 u16 16),Z4831,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u27 (R u23 Z1590 23) 27),Z5777,(R u27 (R u23 Z1590 23) 27),(R u27 (R u23 Z1590 23) 27)⟩,⟨(R u113 Z2558 113),(R (R Z7521 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3463⟩,⟨⟨Z998,(R (R Z4986 u12 12) u76 76),Z998,Z998⟩,⟨Z1883,Z6898,Z1883,Z1883⟩,⟨(R u38 Z2754 38),(R (R Z7668 u24 24) u88 88),(R u38 Z2754 38),(R u38 Z2754 38)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3861,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1039,(R (R Z5036 u12 12) u76 76),Z1039,Z1039⟩,⟨(R u38 Z1967 38),Z6962,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u23 Z2805 23),(R (R Z7696 u64 64) u128 128),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩,⟨⟨(R Z193 u76 76),(R (R Z4120 u12 12) u76 76),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1321,(R Z5160 u78 78),Z1321,Z1321⟩,⟨Z2197,Z7191,Z2197,Z2197⟩,Z2989⟩,⟨⟨(R u80 Z388 80),Z4696,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u93 Z1500 93),Z5474,(R u93 Z1500 93),(R u93 Z1500 93)⟩,⟨(R u109 Z2361 109),(R (R Z7426 u24 24) u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3193⟩,⟨⟨(R u80 Z823 80),(R (R (R Z4914 u12 12) u76 76) u78 78),(R u80 Z823 80),(R u80 Z823 80)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5866,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2648,(R (R Z7574 u24 24) u88 88),Z2648,Z2648⟩,Z3601⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3883,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1114,(R (R Z5052 u12 12) u76 76),Z1114,Z1114⟩,⟨Z2041,(R (R Z6991 u64 64) u128 128),Z2041,Z2041⟩,⟨Z2841,Z7748,Z2841,Z2841⟩⟩,⟨⟨(R u38 Z257 38),Z4190,(R u38 Z257 38),(R u38 Z257 38)⟩,⟨Z1342,(R Z5187 u78 78),Z1342,Z1342⟩,⟨(R u107 Z2228 107),(R (R Z7229 u24 24) u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3033 107)⟩,⟨⟨Z478,(R (R Z4745 u12 12) u76 76),Z478,Z478⟩,⟨Z1533,Z5616,Z1533,Z1533⟩,⟨(R u113 Z2508 113),Z7449,(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3237 u47 47)⟩,⟨⟨Z905,(R (R Z4934 u12 12) u76 76),Z905,Z905⟩,⟨(R Z1782 u102 102),Z6803,(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨Z2670,(R (R Z7635 u24 24) u88 88),Z2670,Z2670⟩,Z3656⟩⟩,⟨⟨⟨Z87,(R (R (R Z4050 u12 12) u76 76) u78 78),Z87,Z87⟩,⟨Z1146,(R Z5072 u78 78),Z1146,Z1146⟩,⟨Z2059,(R (R Z7030 u64 64) u128 128),Z2059,Z2059⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7795 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z300,Z4310,Z300,Z300⟩,⟨(R u27 Z1365 27),Z5242,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2271 107),Z7253,(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3093⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R Z4767 u78 78),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1558,Z5649,Z1558,Z1558⟩,⟨(R u49 Z2530 49),(R (R Z7488 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3393⟩,⟨⟨(R u27 (R u23 Z941 23) 27),(R (R Z4957 u12 12) u76 76),(R u27 (R u23 Z941 23) 27),(R u27 (R u23 Z941 23) 27)⟩,⟨Z1858,Z6850,Z1858,Z1858⟩,⟨(R u113 Z2713 113),(R (R Z7652 u24 24) u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3715⟩⟩,⟨⟨⟨Z160,(R (R Z4098 u12 12) u76 76),Z160,Z160⟩,⟨(R u93 Z1299 93),(R Z5120 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨Z2092,(R (R Z7113 u24 24) u88 88),Z2092,Z2092⟩,⟨Z2960,Z7840,Z2960,Z2960⟩⟩,⟨⟨(R Z350 u87 87),Z4563,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1428,Z5305,Z1428,Z1428⟩,⟨(R u109 Z2326 109),(R (R Z7292 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨(R Z697 u16 16),Z4837,(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u93 Z1602 93),Z5782,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u49 Z2579 49),Z7533,(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3488⟩,⟨⟨Z1005,(R (R Z4990 u12 12) u76 76),Z1005,Z1005⟩,⟨Z1887,Z6910,Z1887,Z1887⟩,⟨Z2769,(R (R Z7673 u24 24) u88 88),Z2769,Z2769⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u93 Z1076 93),(R (R Z5040 u12 12) u76 76),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2015,(R (R Z6972 u24 24) u88 88),Z2015,Z2015⟩,⟨Z2818,(R (R Z7717 u64 64) u128 128),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z221 65),(R Z4152 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1325,(R Z5172 u78 78),Z1325,Z1325⟩,⟨(R Z2202 u105 105),Z7196,(R Z2202 u105 105),(R Z2202 u105 105)⟩,Z2993⟩,⟨⟨(R u80 Z397 80),Z4716,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u93 Z1506 93),Z5489,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R (R Z2457 u16 16) u47 47),(R (R Z7430 u24 24) u88 88),(R (R Z2457 u16 16) u47 47),(R (R Z2457 u16 16) u47 47)⟩,Z3204⟩,⟨⟨(R u80 (R Z827 u78 78) 80),(R (R (R Z4918 u12 12) u76 76) u78 78),(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5872,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2654,Z7586,Z2654,Z2654⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z3974 u12 12) u76 76),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,(R (R Z5056 u12 12) u76 76),Z1128,Z1128⟩,⟨(R Z2047 u111 111),Z6999,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R Z2861 u64 64),(R (R Z7758 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u38 Z263 38),Z4226,(R u38 Z263 38),(R u38 Z263 38)⟩,⟨Z1347,(R Z5191 u78 78),Z1347,Z1347⟩,⟨(R u107 Z2239 107),(R (R Z7234 u24 24) u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3052⟩,⟨⟨(R (R Z506 u76 76) u78 78),(R (R Z4749 u12 12) u76 76),(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨Z1537,Z5621,Z1537,Z1537⟩,⟨(R u113 Z2512 113),Z7455,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R (R Z3262 u111 111) u128 128)⟩,⟨⟨Z920,(R (R Z4939 u12 12) u76 76),Z920,Z920⟩,⟨(R u107 Z1815 107),(R (R Z6819 u24 24) u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2674,(R (R Z7640 u24 24) u88 88),Z2674,Z2674⟩,Z3677⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4058 u12 12) u76 76),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u23 Z1161 23),(R Z5083 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨(R u38 Z2063 38),(R (R Z7041 u24 24) u88 88),(R u38 Z2063 38),(R u38 Z2063 38)⟩,⟨(R u49 Z2902 49),(R (R Z7802 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u23 Z310 23),Z4352,(R u23 Z310 23),(R u23 Z310 23)⟩,⟨(R u27 Z1383 27),Z5270,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R Z2294 u76 76),Z7259,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R Z3100 u128 128)⟩,⟨⟨(R u45 Z633 45),Z4782,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1572,Z5756,Z1572,Z1572⟩,⟨(R u113 Z2550 113),(R (R Z7503 u24 24) u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3451⟩,⟨⟨(R Z985 u87 87),(R (R Z4962 u12 12) u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨Z1867,Z6858,Z1867,Z1867⟩,⟨(R u113 Z2720 113),(R (R Z7656 u24 24) u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3735⟩⟩,⟨⟨⟨Z173,(R (R Z4103 u12 12) u76 76),Z173,Z173⟩,⟨Z1309,(R Z5124 u78 78),Z1309,Z1309⟩,⟨(R Z2097 u102 102),Z7146,(R Z2097 u102 102),(R Z2097 u102 102)⟩,⟨Z2973,(R (R Z7847 u64 64) u128 128),Z2973,Z2973⟩⟩,⟨⟨Z354,Z4580,Z354,Z354⟩,⟨Z1454,Z5312,Z1454,Z1454⟩,⟨(R u45 Z2330 45),Z7406,(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z748 u16 16) u47 47),Z4872,(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,⟨Z1625,Z5797,Z1625,Z1625⟩,⟨(R u113 Z2604 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3496⟩,⟨⟨Z1018,(R (R Z5016 u12 12) u76 76),Z1018,Z1018⟩,⟨(R u45 (R u38 Z1892 38) 45),Z6935,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2778,(R (R (R (R Z7677 u24 24) u64 64) u88 88) u128 128),Z2778,Z2778⟩,Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1100,(R (R Z5044 u12 12) u76 76),Z1100,Z1100⟩,⟨(R Z2021 u47 47),(R (R Z6976 u24 24) u88 88),(R Z2021 u47 47),(R Z2021 u47 47)⟩,⟨Z2830,(R (R Z7732 u64 64) u128 128),Z2830,Z2830⟩⟩,⟨⟨(R u65 Z232 65),(R Z4166 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1333,(R Z5177 u78 78),Z1333,Z1333⟩,⟨(R Z2206 u105 105),(R (R Z7203 u24 24) u88 88),(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z2997⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4733 u12 12) u76 76) u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u93 Z1515 93),Z5502,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u80 Z2474 80),Z7434,(R u80 Z2474 80),(R u80 Z2474 80)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z4922 u12 12) u76 76),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1771,(R (R Z6736 u24 24) u88 88),Z1771,Z1771⟩,⟨Z2662,(R (R Z7596 u64 64) u128 128),Z2662,Z2662⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3984,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1138,(R Z5063 u78 78),Z1138,Z1138⟩,⟨(R u38 Z2051 38),(R (R Z7008 u64 64) u128 128),(R u38 Z2051 38),(R u38 Z2051 38)⟩,⟨(R (R Z2866 u24 24) u64 64),(R (R Z7775 u64 64) u128 128),(R (R Z2866 u24 24) u64 64),(R (R Z2866 u24 24) u64 64)⟩⟩,⟨⟨Z276,Z4246,Z276,Z276⟩,⟨Z1351,Z5203,Z1351,Z1351⟩,⟨(R u43 Z2243 43),Z7238,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R Z510 u78 78),(R Z4755 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1544 u29 29),Z5635,(R Z1544 u29 29),(R Z1544 u29 29)⟩,⟨(R u113 Z2517 113),(R (R Z7460 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3325⟩,⟨⟨Z926,(R (R Z4946 u12 12) u76 76),Z926,Z926⟩,⟨(R u107 Z1828 107),(R (R Z6823 u24 24) u88 88),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2678,(R (R Z7644 u24 24) u88 88),Z2678,Z2678⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4070 u12 12) u76 76),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1167 23),(R Z5087 u78 78),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2068,(R (R Z7052 u64 64) u128 128),Z2068,Z2068⟩,⟨(R u113 Z2934 113),Z7820,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z331,Z4450,Z331,Z331⟩,⟨(R u27 Z1414 27),Z5275,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2309 45),(R (R Z7264 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4797,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨(R u23 Z1580 23),Z5770,(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u113 Z2554 113),(R (R Z7508 u24 24) u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3456⟩,⟨⟨Z991,(R (R Z4981 u12 12) u76 76),Z991,Z991⟩,⟨Z1876,Z6875,Z1876,Z1876⟩,⟨Z2734,(R (R Z7662 u24 24) u88 88),Z2734,Z2734⟩,Z3760⟩⟩,⟨⟨⟨Z180,(R (R Z4108 u12 12) u76 76),Z180,Z180⟩,⟨Z1313,(R Z5150 u78 78),Z1313,Z1313⟩,⟨Z2155,(R (R Z7151 u64 64) u128 128),Z2155,Z2155⟩,Z2979⟩,⟨⟨(R Z375 u16 16),Z4600,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R (R Z1463 u76 76) u91 91),Z5407,(R (R Z1463 u76 76) u91 91),(R (R Z1463 u76 76) u91 91)⟩,⟨(R u45 (R u38 Z2334 38) 45),(R (R Z7411 u24 24) u88 88),(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,Z3176⟩,⟨⟨(R u80 Z753 80),Z4895,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R (R (R Z1649 u16 16) u24 24) u64 64),Z5838,(R (R (R Z1649 u16 16) u24 24) u64 64),(R (R (R Z1649 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2614 113),(R (R Z7566 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3553⟩,⟨⟨Z1025,(R (R Z5020 u12 12) u76 76),Z1025,Z1025⟩,⟨(R u38 Z1953 38),Z6942,(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨(R Z2784 u102 102),(R (R Z7682 u24 24) u88 88),(R Z2784 u102 102),(R Z2784 u102 102)⟩,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3858,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1036 u88 88),(R (R Z5026 u12 12) u76 76),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u38 Z1964 38),(R (R Z6958 u64 64) u128 128),(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨Z2795,Z7688,Z2795,Z2795⟩⟩,⟨⟨Z190,(R (R Z4115 u12 12) u76 76),Z190,Z190⟩,⟨Z1318,(R Z5155 u78 78),Z1318,Z1318⟩,⟨(R Z2178 u41 41),(R (R Z7171 u64 64) u128 128),(R Z2178 u41 41),(R Z2178 u41 41)⟩,Z2986⟩,⟨⟨(R u80 Z381 80),Z4684,(R u80 Z381 80),(R u80 Z381 80)⟩,⟨(R u93 Z1495 93),Z5438,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u45 Z2339 45),(R (R Z7423 u24 24) u88 88),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3184 u64 64)⟩,⟨⟨(R u80 Z811 80),(R (R (R Z4908 u12 12) u76 76) u78 78),(R u80 Z811 80),(R u80 Z811 80)⟩,⟨(R u80 Z1657 80),Z5862,(R u80 Z1657 80),(R u80 Z1657 80)⟩,⟨Z2645,(R (R Z7571 u24 24) u88 88),Z2645,Z2645⟩,Z3575⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1105,(R (R Z5049 u12 12) u76 76),Z1105,Z1105⟩,⟨Z2032,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z2032,Z2032⟩,⟨(R Z2838 u87 87),(R (R Z7740 u64 64) u128 128),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨Z247,(R Z4182 u78 78),Z247,Z247⟩,⟨Z1338,(R Z5184 u78 78),Z1338,Z1338⟩,⟨(R u43 Z2223 43),Z7225,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z455 u105 105),(R (R Z4741 u12 12) u76 76),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1530,Z5612,Z1530,Z1530⟩,⟨(R u49 Z2505 49),(R (R Z7443 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4931 u12 12) u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R Z1779 u102 102),Z6790,(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨Z2667,(R (R Z7632 u64 64) u128 128),Z2667,Z2667⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4036,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1143 u88 88),(R Z5069 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2056,Z7025,Z2056,Z2056⟩,⟨(R Z2887 u128 128),(R (R Z7786 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R (R Z297 u78 78) u102 102),Z4296,(R (R Z297 u78 78) u102 102),(R (R Z297 u78 78) u102 102)⟩,⟨Z1358,Z5238,Z1358,Z1358⟩,⟨(R u43 Z2250 43),Z7249,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3082⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R Z4764 u78 78),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u93 Z1552 93),Z5646,(R u93 Z1552 93),(R u93 Z1552 93)⟩,⟨Z2522,Z7480,Z2522,Z2522⟩,Z3375⟩,⟨⟨Z933,(R (R Z4951 u12 12) u76 76),Z933,Z933⟩,⟨Z1850,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z1850,Z1850⟩,⟨(R u49 Z2694 49),(R (R Z7649 u24 24) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3710⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4088 u12 12) u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u29 29),(R Z5099 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨Z2083,(R (R Z7109 u24 24) u88 88),Z2083,Z2083⟩,⟨Z2957,(R (R Z7832 u64 64) u128 128),Z2957,Z2957⟩⟩,⟨⟨(R Z347 u87 87),Z4466,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R u27 Z1422 27),Z5302,(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2316 109),(R (R Z7282 u64 64) u128 128),(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R Z694 u16 16),Z4833,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u27 Z1591 27),Z5779,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨Z2574,Z7523,Z2574,Z2574⟩,Z3464⟩,⟨⟨Z999,(R (R Z4987 u12 12) u76 76),Z999,Z999⟩,⟨Z1884,(R (R Z6900 u64 64) u128 128),Z1884,Z1884⟩,⟨Z2756,(R (R Z7669 u24 24) u88 88),Z2756,Z2756⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3862,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u88 88),(R (R Z5037 u12 12) u76 76),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u38 Z1968 38),Z6967,(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R u23 Z2807 23),Z7700,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4124 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1322,(R Z5162 u78 78),Z1322,Z1322⟩,⟨Z2198,Z7192,Z2198,Z2198⟩,Z2990⟩,⟨⟨(R u80 Z390 80),Z4700,(R u80 Z390 80),(R u80 Z390 80)⟩,⟨(R u93 Z1501 93),Z5476,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R (R Z2381 u78 78) u102 102),(R (R Z7427 u24 24) u88 88),(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,Z3201⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),(R (R (R Z4915 u12 12) u76 76) u78 78),(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5867,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨Z2650,(R (R Z7576 u24 24) u88 88),Z2650,Z2650⟩,Z3602⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3884,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1115,(R (R Z5053 u12 12) u76 76),Z1115,Z1115⟩,⟨(R Z2043 u111 111),Z6994,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2843,Z7750,Z2843,Z2843⟩⟩,⟨⟨Z258,Z4216,Z258,Z258⟩,⟨Z1344,(R Z5188 u78 78),Z1344,Z1344⟩,⟨(R u107 Z2229 107),(R (R Z7230 u24 24) u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z484,(R (R Z4746 u12 12) u76 76),Z484,Z484⟩,⟨Z1534,Z5618,Z1534,Z1534⟩,⟨(R u113 Z2509 113),Z7451,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R (R Z3258 u111 111) u128 128)⟩,⟨⟨Z906,(R (R Z4935 u12 12) u76 76),Z906,Z906⟩,⟨Z1784,(R (R Z6806 u24 24) u88 88),Z1784,Z1784⟩,⟨Z2671,(R (R Z7637 u24 24) u88 88),Z2671,Z2671⟩,Z3671⟩⟩,⟨⟨⟨Z88,(R (R (R Z4052 u12 12) u76 76) u78 78),Z88,Z88⟩,⟨(R Z1147 u88 88),(R Z5075 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u38 Z2060 38),(R (R Z7033 u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z7796 u64 64) u128 128),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u23 Z303 23),Z4318,(R u23 Z303 23),(R u23 Z303 23)⟩,⟨(R u27 Z1371 27),Z5244,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2273 107),Z7255,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z3094⟩,⟨⟨Z618,Z4771,Z618,Z618⟩,⟨Z1560,Z5651,Z1560,Z1560⟩,⟨(R u49 Z2531 49),(R (R Z7489 u24 24) u88 88),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3395⟩,⟨⟨Z972,(R (R Z4959 u12 12) u76 76),Z972,Z972⟩,⟨Z1859,Z6851,Z1859,Z1859⟩,⟨(R u113 Z2714 113),(R (R Z7653 u24 24) u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3716⟩⟩,⟨⟨⟨Z164,(R (R Z4100 u12 12) u76 76),Z164,Z164⟩,⟨(R Z1304 u91 91),(R Z5121 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2093,(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),Z2093,Z2093⟩,⟨Z2962,(R (R Z7841 u64 64) u128 128),Z2962,Z2962⟩⟩,⟨⟨(R Z351 u87 87),Z4568,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1431,Z5307,Z1431,Z1431⟩,⟨(R u109 Z2327 109),Z7398,(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R u109 Z3143 109)⟩,⟨⟨Z724,Z4864,Z724,Z724⟩,⟨Z1608,Z5784,Z1608,Z1608⟩,⟨(R u49 Z2587 49),Z7534,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3491⟩,⟨⟨Z1009,(R (R Z5012 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1888,(R (R Z6916 u64 64) u128 128),Z1888,Z1888⟩,⟨Z2771,(R (R Z7674 u24 24) u88 88),Z2771,Z2771⟩,Z3800⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u93 Z1077 93),(R (R Z5041 u12 12) u76 76),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨(R Z2017 u47 47),(R (R Z6973 u24 24) u88 88),(R Z2017 u47 47),(R Z2017 u47 47)⟩,⟨Z2819,(R (R Z7722 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z225 65),(R Z4156 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1326,(R Z5173 u78 78),Z1326,Z1326⟩,⟨(R Z2203 u105 105),Z7197,(R Z2203 u105 105),(R Z2203 u105 105)⟩,Z2994⟩,⟨⟨(R Z402 u88 88),Z4720,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u93 Z1507 93),Z5490,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R Z7431 u24 24) u88 88),(R (R (R Z2458 u16 16) u47 47) u64 64),(R (R (R Z2458 u16 16) u47 47) u64 64)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u80 (R (R Z829 u76 76) u78 78) 80),(R (R (R Z4919 u12 12) u76 76) u78 78),(R u80 (R (R Z829 u76 76) u78 78) 80),(R u80 (R (R Z829 u76 76) u78 78) 80)⟩,⟨Z1731,(R (R Z6719 u24 24) u88 88),Z1731,Z1731⟩,⟨Z2659,(R (R Z7587 u64 64) u128 128),Z2659,Z2659⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z3976 u12 12) u76 76),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1129,(R Z5057 u78 78),Z1129,Z1129⟩,⟨(R Z2048 u111 111),(R (R Z7000 u64 64) u128 128),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R (R Z2862 u24 24) u64 64),(R (R Z7762 u64 64) u128 128),(R (R Z2862 u24 24) u64 64),(R (R Z2862 u24 24) u64 64)⟩⟩,⟨⟨(R u38 Z266 38),Z4232,(R u38 Z266 38),(R u38 Z266 38)⟩,⟨Z1348,(R Z5192 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2240 107),(R (R Z7235 u24 24) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3067⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z4750 u12 12) u76 76),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,⟨Z1538,Z5624,Z1538,Z1538⟩,⟨(R u113 Z2513 113),Z7456,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3263 u111 111)⟩,⟨⟨Z921,(R (R Z4942 u12 12) u76 76),Z921,Z921⟩,⟨(R u107 Z1818 107),(R (R Z6820 u24 24) u88 88),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2675,(R (R Z7641 u24 24) u88 88),Z2675,Z2675⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4060 u12 12) u76 76),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1162 23),(R Z5084 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨(R u38 Z2064 38),Z7044,(R u38 Z2064 38),(R u38 Z2064 38)⟩,⟨(R u113 Z2921 113),Z7803,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u23 Z320 23),Z4356,(R u23 Z320 23),(R u23 Z320 23)⟩,⟨(R u27 Z1385 27),Z5271,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2299 45),Z7260,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u109 Z657 109),Z4783,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 (R u23 Z1577 23) 27),Z5757,(R u27 (R u23 Z1577 23) 27),(R u27 (R u23 Z1577 23) 27)⟩,⟨(R u113 Z2551 113),(R (R Z7504 u24 24) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3452⟩,⟨⟨(R Z986 u91 91),(R (R Z4963 u12 12) u76 76),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1870,Z6863,Z1870,Z1870⟩,⟨(R u113 Z2725 113),(R (R Z7657 u24 24) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3756⟩⟩,⟨⟨⟨Z174,(R (R Z4104 u12 12) u76 76),Z174,Z174⟩,⟨Z1310,(R Z5125 u78 78),Z1310,Z1310⟩,⟨(R Z2098 u102 102),Z7148,(R Z2098 u102 102),(R Z2098 u102 102)⟩,⟨Z2975,(R (R Z7850 u64 64) u128 128),Z2975,Z2975⟩⟩,⟨⟨Z357,Z4584,Z357,Z357⟩,⟨Z1457,Z5345,Z1457,Z1457⟩,⟨(R u45 (R u38 Z2331 38) 45),Z7408,(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z749 u16 16) u47 47),Z4884,(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,⟨(R (R Z1646 u16 16) u24 24),Z5798,(R (R Z1646 u16 16) u24 24),(R (R Z1646 u16 16) u24 24)⟩,⟨(R u113 Z2605 113),Z7547,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3512⟩,⟨⟨Z1019,(R (R Z5017 u12 12) u76 76),Z1019,Z1019⟩,⟨(R u109 Z1930 109),Z6936,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R Z2781 u102 102),(R (R Z7678 u24 24) u88 88),(R Z2781 u102 102),(R Z2781 u102 102)⟩,Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1101,(R (R Z5045 u12 12) u76 76),Z1101,Z1101⟩,⟨(R Z2022 u47 47),(R (R Z6977 u24 24) u88 88),(R Z2022 u47 47),(R Z2022 u47 47)⟩,⟨Z2834,Z7733,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z233 65),(R Z4168 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1334,(R Z5178 u78 78),Z1334,Z1334⟩,⟨(R u43 Z2212 43),(R (R Z7215 u24 24) u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,Z2998⟩,⟨⟨(R u65 Z437 65),(R (R Z4734 u12 12) u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u93 Z1516 93),Z5503,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u80 Z2476 80),Z7435,(R u80 Z2476 80),(R u80 Z2476 80)⟩,Z3209⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z4924 u12 12) u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1772,(R (R Z6747 u64 64) u128 128),Z1772,Z1772⟩,⟨Z2663,Z7601,Z2663,Z2663⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4010,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1139,(R Z5064 u78 78),Z1139,Z1139⟩,⟨(R u38 Z2052 38),(R (R Z7015 u64 64) u128 128),(R u38 Z2052 38),(R u38 Z2052 38)⟩,⟨Z2867,Z7776,Z2867,Z2867⟩⟩,⟨⟨Z285,Z4248,Z285,Z285⟩,⟨Z1353,Z5207,Z1353,Z1353⟩,⟨(R u43 Z2244 43),Z7239,(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3076⟩,⟨⟨(R (R Z511 u76 76) u78 78),(R Z4758 u78 78),(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,⟨(R u93 Z1546 93),Z5637,(R u93 Z1546 93),(R u93 Z1546 93)⟩,⟨(R u113 Z2518 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3327⟩,⟨⟨Z927,(R (R Z4947 u12 12) u76 76),Z927,Z927⟩,⟨Z1833,(R (R Z6824 u24 24) u88 88),Z1833,Z1833⟩,⟨Z2679,(R (R Z7645 u24 24) u88 88),Z2679,Z2679⟩,Z3686⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4072 u12 12) u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1168 23),(R Z5089 u78 78),(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨Z2069,(R (R Z7070 u24 24) u88 88),Z2069,Z2069⟩,⟨(R Z2942 u105 105),(R (R Z7822 u64 64) u128 128),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨Z333,Z4452,Z333,Z333⟩,⟨(R u27 Z1415 27),Z5276,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2310 45),Z7270,(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3105⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4800,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨(R u23 Z1581 23),Z5772,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u113 Z2555 113),(R (R Z7509 u24 24) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3458⟩,⟨⟨Z992,(R (R Z4982 u12 12) u76 76),Z992,Z992⟩,⟨Z1877,(R (R Z6882 u64 64) u128 128),Z1877,Z1877⟩,⟨(R u38 Z2748 38),(R (R Z7665 u24 24) u88 88),(R u38 Z2748 38),(R u38 Z2748 38)⟩,Z3761⟩⟩,⟨⟨⟨Z183,(R (R Z4110 u12 12) u76 76),Z183,Z183⟩,⟨Z1314,(R Z5151 u78 78),Z1314,Z1314⟩,⟨Z2169,Z7152,Z2169,Z2169⟩,Z2982⟩,⟨⟨(R (R Z377 u16 16) u24 24),Z4604,(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,⟨(R (R Z1464 u76 76) u91 91),Z5408,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R u45 Z2335 45),Z7413,(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u80 Z755 80),Z4897,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨(R (R (R Z1650 u16 16) u24 24) u64 64),Z5843,(R (R (R Z1650 u16 16) u24 24) u64 64),(R (R (R Z1650 u16 16) u24 24) u64 64)⟩,⟨(R u113 Z2616 113),(R (R Z7567 u24 24) u88 88),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3560⟩,⟨⟨Z1029,(R (R Z5022 u12 12) u76 76),Z1029,Z1029⟩,⟨(R u38 Z1955 38),Z6944,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨(R Z2785 u102 102),(R (R Z7683 u24 24) u88 88),(R Z2785 u102 102),(R Z2785 u102 102)⟩,Z3831⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38379 ok38379)
