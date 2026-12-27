import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s40350 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2023657) (lf 1098981673104474132) (lf 57349)) (node (lf 10330573028832560988168) (lf 107214598307894) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1098981675319574692) (lf 810740296198815784) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 121510330671253) (lf 1044951123167608870) (lf 121510330671253) (lf 121510330671253))) (node (node (lf 40133852209157) (lf 3260709) (lf 130854501482606) (lf 40133852209157)) (node (lf 88255274414894044026257412) (lf 927820693310242832) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 8523358263) (lf 954862085505450036) (lf 8523358263) (lf 8523358263)) (node (lf 1728715) (lf 950373883738456132) (lf 1728715) (lf 1728715))) (node (node (lf 112709673787531) (lf 3342691) (lf 846770199574429734) (lf 112709673787531)) (node (lf 3020251147) (lf 774702703086764056) (lf 3020251147) (lf 3020251147)) (node (lf 57729796874309) (lf 113258154393678) (lf 57729796874309) (lf 57729796874309)) (node (lf 15906676901) (lf 936823494652919816) (lf 15906676901) (lf 15906676901))) (node (node (lf 114909770817673) (lf 107212987154460) (lf 9003083061446384140336) (lf 114909770817673)) (node (lf 7449436175) (lf 100064014286876) (lf 7449436175) (lf 7449436175)) (node (lf 8117504253868195217548) (lf 122606285127700) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 8523735147) (lf 792721504877281294) (lf 8523735147) (lf 8523735147)))) (node (node (node (lf 1204363) (lf 1711436586065756268) (lf 792724804620124198) (lf 1204363)) (node (lf 2080612379) (lf 107214866989114) (lf 2080612379) (lf 2080612379)) (node (lf 135252212596902) (lf 927833887450071080) (lf 135252212596902) (lf 135252212596902)) (node (lf 581655) (lf 1044957720505810986) (lf 581655) (lf 581655))) (node (node (lf 110512261111943) (lf 3359035) (lf 6567788577942053109796) (lf 110512261111943)) (node (lf 88859811120682653817520134) (lf 810727102059282448) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 954863185017077814) (lf 1597507) (lf 1597507)) (node (lf 8389369885) (lf 6493884492663606050824) (lf 8389369885) (lf 8389369885))) (node (node (lf 5301739535) (lf 3195253) (lf 8781532975879558823974) (lf 5301739535)) (node (lf 59926403964941) (lf 927825091357048856) (lf 59926403964941) (lf 59926403964941)) (node (lf 128106595131529) (lf 122604673761288) (lf 128106595131529) (lf 128106595131529)) (node (lf 1908841) (lf 7674485122781442850828) (lf 1908841) (lf 1908841))) (node (node (lf 12013756563) (lf 10939777052) (lf 9003074055346641010738) (lf 12013756563)) (node (lf 97318390276241) (lf 112158642372636) (lf 97318390276241) (lf 97318390276241)) (node (lf 131405532684431) (lf 122606956314666) (lf 131405532684431) (lf 131405532684431)) (node (lf 1958065) (lf 846770197963816974) (lf 1958065) (lf 1958065)))) (node (node (node (lf 4630814725) (lf 3211529) (lf 1044928582776586282) (lf 4630814725)) (node (lf 1302559) (lf 918844288233209928) (lf 1302559) (lf 1302559)) (node (lf 11511056563710617616424) (lf 837764092986343468) (lf 11511056563710617616424) (lf 11511056563710617616424)) (node (lf 2023575) (lf 1062965522348212272) (lf 2023575) (lf 2023575))) (node (node (lf 1138699) (lf 3244363) (lf 792723698129174564) (lf 1138699)) (node (lf 57727649128487) (lf 918813497277120528) (lf 57727649128487) (lf 57727649128487)) (node (lf 112713432342661) (lf 102263038115898) (lf 112713432342661) (lf 112713432342661)) (node (lf 876647) (lf 792721504474628104) (lf 876647) (lf 876647))) (node (node (lf 9346855575561) (lf 3473791) (lf 936852087995236394) (lf 9346855575561)) (node (lf 130303739125901) (lf 86865713807388) (lf 130303739125901) (lf 130303739125901)) (node (lf 13758980235) (lf 122606285062156) (lf 13758980235) (lf 13758980235)) (node (lf 1908905) (lf 1098966279404814348) (lf 1908905) (lf 1908905))) (node (node (lf 117108257235077) (lf 810740296400142376) (lf 1044942878306795588) (lf 117108257235077)) (node (lf 102816619585683) (lf 810734798640676894) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750363153) (lf 129757338665068) (lf 53331750363153) (lf 53331750363153)) (node (lf 16846332147) (lf 8781713106670514438158) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 4764803079) (lf 3326229) (lf 936846589766008882) (lf 4764803079)) (node (lf 10805772432) (lf 13087244384) (lf 10805772432) (lf 10805772432)) (node (lf 1126003273486450842) (lf 7527091336166825705524) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 761883) (lf 127558314950712) (lf 761883) (lf 761883))) (node (node (lf 1155085) (lf 3473751) (lf 936838887815708708) (lf 1155085)) (node (lf 128104447402149) (lf 6862900447727854010392) (lf 128104447402149) (lf 128104447402149)) (node (lf 6912860231) (lf 116554675683392) (lf 6912860231) (lf 6912860231)) (node (lf 7315726437) (lf 8560027915313891016712) (lf 7315726437) (lf 7315726437))) (node (node (lf 88520417992845) (lf 878288798956634136) (lf 936845484885475376) (lf 88520417992845)) (node (lf 8707709976289488437388) (lf 810742494416699420) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082885) (lf 1004392886386851854) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224444023324234301610) (lf 8707655913298387664908) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3691175943) (lf 878304193998700596) (lf 3691175943) (lf 3691175943)) (node (lf 31339638464533) (lf 954849988058808350) (lf 31339638464533) (lf 31339638464533)) (node (lf 942163) (lf 1044957720103157796) (lf 942163) (lf 942163)) (node (lf 16443662549) (lf 846766899831537684) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 155655) (lf 135256306680024) (lf 765702107344224292) (lf 155655)) (node (lf 88520954929289) (lf 102258876825635) (lf 88520954929289) (lf 88520954929289)) (node (lf 1098981675319459988) (lf 7822230227550390878248) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8117540287063797563540) (lf 1098994318696153126) (lf 8117540287063797563540) (lf 8117540287063797563540))) (node (node (lf 40134926082057) (lf 3162411) (lf 1062957274937262148) (lf 40134926082057)) (node (lf 99517145063557) (lf 6862900443329807499280) (lf 99517145063557) (lf 99517145063557)) (node (lf 483383) (lf 837769594571014198) (lf 483383) (lf 483383)) (node (lf 1663131) (lf 1071972722945146948) (lf 1663131) (lf 1663131))) (node (node (lf 112711552868493) (lf 3309929) (lf 8560081975002093977638) (lf 112711552868493)) (node (lf 129204227498123) (lf 7379508360984463310872) (lf 129204227498123) (lf 129204227498123)) (node (lf 57729796874249) (lf 116009886015530) (lf 57729796874249) (lf 57729796874249)) (node (lf 9003074085041038983332) (lf 1044938476770623496) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7674566190327676371080) (lf 100066497314844) (lf 1098976173398360114) (lf 7674566190327676371080)) (node (lf 909327) (lf 102263037575196) (lf 909327) (lf 909327)) (node (lf 8707854109071898083468) (lf 116008409301012) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735119) (lf 936836692953399310) (lf 8523735119) (lf 8523735119)))) (node (node (node (lf 1597587) (lf 14093884496544902529118) (lf 882796797167697958) (lf 1597587)) (node (lf 3959676955) (lf 113262784528448) (lf 3959676955) (lf 3959676955)) (node (lf 1107986125593821334) (lf 7527172394363048755240) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 1827033) (lf 1071979318270083114) (lf 1827033) (lf 1827033))) (node (node (lf 92919001325701) (lf 3506497) (lf 8560036937906308562980) (lf 92919001325701)) (node (lf 819747502366670982) (lf 819734305474789392) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1614019) (lf 918836583665762362) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 9002641686692668473352) (lf 778319) (lf 778319))) (node (node (lf 87420906365063) (lf 3252619) (lf 846773498377797674) (lf 87420906365063)) (node (lf 59926403915789) (lf 83571339952152) (lf 59926403915789) (lf 59926403915789)) (node (lf 7969930299079227113608) (lf 1004410478170505224) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282128667113555558440) (lf 738678309214519308) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46731190509587) (lf 878301993499017246) (lf 127555966140472) (lf 46731190509587)) (node (lf 97318323159184) (lf 8322285596) (lf 97318323159184) (lf 97318323159184)) (node (lf 8781650092566125265038) (lf 14161281080) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 15906709681) (lf 8707655914397899292686) (lf 15906709681) (lf 15906709681)))) (node (node (node (lf 13221568645) (lf 3195149) (lf 801737501433020464) (lf 13221568645)) (node (lf 88521357582479) (lf 109964249792584) (lf 88521357582479) (lf 88521357582479)) (node (lf 1531963) (lf 927836086473326636) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 122607492333618) (lf 5973385241) (lf 5973385241))) (node (node (lf 5033271307) (lf 3490125) (lf 8560081973902582349860) (lf 5033271307)) (node (lf 31339370061861) (lf 79173293932560) (lf 31339370061861) (lf 31339370061861)) (node (lf 117111747289221) (lf 109957605818432) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 882793497022201864) (lf 1925349) (lf 1925349))) (node (node (lf 44531361898505) (lf 13087260707) (lf 8560172049193664806954) (lf 44531361898505)) (node (lf 103915728511117) (lf 86867861291036) (lf 103915728511117) (lf 103915728511117)) (node (lf 8634004080183119200394) (lf 1004399483322499084) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976939) (lf 846766899294666764) (lf 7449976939) (lf 7449976939))) (node (node (lf 954846693886673028) (lf 92369916002344) (lf 1062963873886077008) (lf 954846693886673028)) (node (lf 6863008549520194945170) (lf 819742000042917918) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912858316945) (lf 950350791846445092) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315699) (lf 792721505279934484) (lf 16846315699) (lf 16846315699)))) (node (node (node (lf 11208302727) (lf 3522841) (lf 1098976176351641650) (lf 11208302727)) (node (lf 417827) (lf 684626310076760080) (lf 417827) (lf 417827)) (node (lf 103916399665325) (lf 837768495193604148) (lf 103916399665325) (lf 103916399665325)) (node (lf 614427) (lf 134154579509304) (lf 614427) (lf 614427))) (node (node (lf 24740957921293) (lf 3318163) (lf 882808892064038948) (lf 24740957921293)) (node (lf 97318121808009) (lf 711652310450946072) (lf 97318121808009) (lf 97318121808009)) (node (lf 13893181639) (lf 8456503360) (lf 13893181639) (lf 13893181639)) (node (lf 7852630117) (lf 7674593206973476683784) (lf 7852630117) (lf 7852630117))) (node (node (lf 97316511015049) (lf 837759151089598488) (lf 936852088397889584) (lf 97316511015049)) (node (lf 7449485355) (lf 94566456066076) (lf 7449485355) (lf 7449485355)) (node (lf 130305886871693) (lf 1004399483456716814) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 103363488710668) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12282175639) (lf 107214464090164) (lf 12282175639) (lf 12282175639)) (node (lf 11363716797751741530132) (lf 900806793335734302) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1990867) (lf 1098994318561935396) (lf 1990867) (lf 1990867)) (node (lf 16443416757) (lf 6567833605142233874452) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 1138821) (lf 8389615723) (lf 103365100175396) (lf 1138821)) (node (lf 119307817394313) (lf 900827140340645946) (lf 119307817394313) (lf 119307817394313)) (node (lf 65424767508531) (lf 819747495453573160) (lf 65424767508531) (lf 65424767508531)) (node (lf 729171) (lf 116009885696042) (lf 729171) (lf 729171))) (node (node (lf 79791760605869319544422404) (lf 3244337) (lf 1071971071261786192) (lf 79791760605869319544422404)) (node (lf 125906229436549) (lf 756683906530738192) (lf 125906229436549) (lf 125906229436549)) (node (lf 1040443) (lf 927841584031465526) (lf 1040443) (lf 1040443)) (node (lf 6510321741) (lf 1062972121565462608) (lf 6510321741) (lf 6510321741))) (node (node (lf 7527046280383705464964) (lf 3244397) (lf 9002812839971183280166) (lf 7527046280383705464964)) (node (lf 8633913990596238000266) (lf 810731504266543128) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 99135754527527676485877768) (lf 950340894362599432) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927751) (lf 8560226073697495678984) (lf 7449927751) (lf 7449927751))) (node (node (lf 7674638256168252833928) (lf 10939269148) (lf 1098981675117740082) (lf 7674638256168252833928)) (node (lf 3288702993) (lf 116553870213148) (lf 3288702993) (lf 3288702993)) (node (lf 100949364644900102929465414) (lf 1062965520469164052) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 131407344877774) (lf 1098966279539032078) (lf 131407344877774) (lf 131407344877774)))) (node (node (node (lf 1409359877) (lf 3252619) (lf 1071947981517602854) (lf 1409359877)) (node (lf 12550627475) (lf 6442999872) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558569) (lf 927833890671411240) (lf 35737953558569) (lf 35737953558569)) (node (lf 1728711) (lf 116011094638640) (lf 1728711) (lf 1728711))) (node (node (lf 110512261177481) (lf 3195205) (lf 846770199440212004) (lf 110512261177481)) (node (lf 1035927981061849222) (lf 900799095143661584) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 46734412161093) (lf 102262903406650) (lf 46734412161093) (lf 46734412161093)) (node (lf 1826975) (lf 7674485120582419595272) (lf 1826975) (lf 1826975))) (node (node (lf 113810124955783) (lf 3375485) (lf 801734195918815274) (lf 113810124955783)) (node (lf 103915728511147) (lf 927825094578389016) (lf 103915728511147) (lf 103915728511147)) (node (lf 8560262142083443753096) (lf 1044957718224109576) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638257865) (lf 801728703997820940) (lf 15638257865) (lf 15638257865))) (node (node (lf 46731190509573) (lf 89620801388574) (lf 936856480001851448) (lf 46731190509573)) (node (lf 92487031319406406334308386) (lf 6715371534432717832222) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 53331750412365) (lf 14966816928) (lf 53331750412365) (lf 53331750412365)) (node (lf 1908945) (lf 1062927584633225230) (lf 1908945) (lf 1908945)))) (node (node (node (lf 11074183301) (lf 3375377) (lf 936845490254381104) (lf 11074183301)) (node (lf 999887088878010510) (lf 112161125564492) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 103916399648923) (lf 94566456229932) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 1098994319501459506) (lf 14564368585) (lf 14564368585))) (node (node (lf 11476770955) (lf 3211601) (lf 801730897383931940) (lf 11476770955)) (node (lf 57728185999397) (lf 819738698689249304) (lf 57728185999397) (lf 57728185999397)) (node (lf 7822338331541218279556) (lf 954875276826345536) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1990887) (lf 1071944681372106760) (lf 1990887) (lf 1990887))) (node (node (lf 44533509398541) (lf 878300893047848976) (lf 9003083058147849257002) (lf 44533509398541)) (node (lf 130304812884133) (lf 819747494782369820) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162629) (lf 1004410478438940684) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846266603) (lf 846767998806310924) (lf 16846266603) (lf 16846266603))) (node (node (lf 954862087250813060) (lf 94562295316515) (lf 1099008064067895404) (lf 954862087250813060)) (node (lf 8929061901273685835922) (lf 7527109338470707314718) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14027432137) (lf 1004399484933111844) (lf 14027432137) (lf 14027432137)) (node (lf 68727329415221) (lf 882793497827508244) (lf 68727329415221) (lf 68727329415221)))) (node (node (node (lf 13355835527) (lf 3490077) (lf 127554087092280) (lf 13355835527)) (node (lf 1466531) (lf 684626312492679184) (lf 1466531) (lf 1466531)) (node (lf 103916332548268) (lf 954862082686713908) (lf 103916332548268) (lf 103916332548268)) (node (lf 1810643) (lf 116012436914256) (lf 1810643) (lf 1810643))) (node (node (lf 42334217805837) (lf 3473761) (lf 1071960076413943844) (lf 42334217805837)) (node (lf 792726454291169416) (lf 6715371531134182948888) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 13893165191) (lf 109959619280968) (lf 13893165191) (lf 13893165191)) (node (lf 7852564517) (lf 792708304966385672) (lf 7852564517) (lf 7852564517))) (node (node (lf 114910844559503) (lf 83567380529176) (lf 1098981674983522352) (lf 114910844559503)) (node (lf 401423) (lf 98962489376796) (lf 401423) (lf 401423)) (node (lf 130306960662733) (lf 1004410478573158414) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906726061) (lf 936852085981970444) (lf 15906726061) (lf 15906726061))) (node (node (lf 12282224791) (lf 100059853537315) (lf 12282224791) (lf 12282224791)) (node (lf 99517816152213) (lf 954849990877544478) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327672045637) (lf 1004399485067329574) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896951) (lf 846774596413046804) (lf 7986896951) (lf 7986896951))))) (node (node (node (node (lf 1138823) (lf 16846250171) (lf 1062939682751217700) (lf 1138823)) (node (lf 972861642219094152) (lf 107214866743354) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 3691405335) (lf 819747499614322728) (lf 3691405335) (lf 3691405335)) (node (lf 680007) (lf 1004410480452206634) (lf 680007) (lf 680007))) (node (node (lf 92918464454791) (lf 3424565) (lf 1099005863165591656) (lf 92918464454791)) (node (lf 8412526037914533249156) (lf 756683910691487760) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8523276319) (lf 100064014368822) (lf 8523276319) (lf 8523276319)) (node (lf 8389369941) (lf 1099008065611399276) (lf 8389369941) (lf 8389369941))) (node (node (lf 1171471) (lf 3285391) (lf 882808892198256678) (lf 1171471)) (node (lf 26941055131661) (lf 837753097870065688) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912455614601) (lf 950352988990685192) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911047) (lf 720654015100207116) (lf 16040911047) (lf 16040911047))) (node (node (lf 10134659219) (lf 116561319460892) (lf 8781587025672157134898) (lf 10134659219)) (node (lf 26941055115281) (lf 918844280247222300) (lf 26941055115281) (lf 26941055115281)) (node (lf 100949364644899552838074382) (lf 122606553661476) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958121) (lf 8781388847497343172622) (lf 1958121) (lf 1958121)))) (node (node (node (lf 2483134469) (lf 3326211) (lf 93469226237994) (lf 2483134469)) (node (lf 10478164980977407000588) (lf 8456241187) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 35737953542169) (lf 7527082324569524437036) (lf 35737953542169) (lf 35737953542169)) (node (lf 2023647) (lf 936845485086998576) (lf 2023647) (lf 2023647))) (node (node (lf 7379454313395251101828) (lf 3342661) (lf 8707628904894762926116) (lf 7379454313395251101828)) (node (lf 22542605918217) (lf 79171280175120) (lf 22542605918217) (lf 22542605918217)) (node (lf 97926681115941660810297348) (lf 918836587021303866) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348688) (lf 7674512142180183867400) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 927828394321764490) (lf 3473789) (lf 882798990016839722) (lf 927828394321764490)) (node (lf 95119232770189) (lf 756691601501437980) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302214667) (lf 1071979315988381704) (lf 5302214667) (lf 5302214667)) (node (lf 1908965) (lf 936836692819181580) (lf 1908965) (lf 1908965))) (node (node (lf 99516071190675) (lf 954870333990141982) (lf 1071971067906097208) (lf 99516071190675)) (node (lf 100617462112403) (lf 756691607272882206) (lf 100617462112403) (lf 100617462112403)) (node (lf 53331750412305) (lf 116012436684880) (lf 53331750412305) (lf 53331750412305)) (node (lf 1071986469257216176) (lf 1062952875682791438) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 1105927) (lf 3358995) (lf 1098975076840013872) (lf 1105927)) (node (lf 88521290481808) (lf 116561319559252) (lf 88521290481808) (lf 88521290481808)) (node (lf 102816351084699) (lf 94566456721452) (lf 102816351084699) (lf 102816351084699)) (node (lf 14564270233) (lf 14966816824) (lf 14564270233) (lf 14564270233))) (node (node (lf 13624270987) (lf 3473749) (lf 8707664933691781955620) (lf 13624270987)) (node (lf 57727649128457) (lf 83569326391320) (lf 57727649128457) (lf 57727649128457)) (node (lf 1630279) (lf 954876376337989696) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 6567779555349635563528) (lf 1925315) (lf 1925315))) (node (node (lf 10035389090457605750796) (lf 107212048400400) (lf 8560090987698906873904) (lf 10035389090457605750796)) (node (lf 8707709976289488486564) (lf 927833887449874460) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939109294114947140) (lf 1071979316256817164) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 8560054939110678544396) (lf 16040943819) (lf 16040943819))) (node (node (lf 1677910023) (lf 107213927465004) (lf 1677910023) (lf 1677910023)) (node (lf 64325255864371) (lf 837756400565698590) (lf 64325255864371) (lf 64325255864371)) (node (lf 941365585509941392) (lf 122606552809508) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13724936101522781798452) (lf 1098966279941685268) (lf 13724936101522781798452) (lf 13724936101522781798452)))) (node (node (node (lf 1122313) (lf 3473695) (lf 107764757299268) (lf 1122313)) (node (lf 88253503491431971867082756) (lf 819734300642738192) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 4362559519) (lf 900818889976905780) (lf 4362559519) (lf 4362559519)) (node (lf 1827027) (lf 129756533588076) (lf 1827027) (lf 1827027))) (node (node (lf 81000834017453136398098442) (lf 3162467) (lf 8781587017975575740452) (lf 81000834017453136398098442)) (node (lf 1044931881915957384) (lf 7822176175558769311768) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 57729259987013) (lf 112158642536524) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638241477) (lf 8560081958509419560968) (lf 15638241477) (lf 15638241477))) (node (node (lf 97317584773261) (lf 107212585041944) (lf 8781587024572645507120) (lf 97317584773261)) (node (lf 2886000655) (lf 918834384642424860) (lf 2886000655) (lf 2886000655)) (node (lf 121509793800333) (lf 1062972117136277518) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 720657313769357326) (lf 15906480301) (lf 15906480301))) (node (node (lf 31337759285257) (lf 900827140072210486) (lf 31337759285257) (lf 31337759285257)) (node (lf 134702859460773) (lf 774711499179786280) (lf 134702859460773) (lf 134702859460773)) (node (lf 102762974726248130400632852) (lf 103365233762342) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023607) (lf 936830091722686484) (lf 2023607) (lf 2023607)))))) (node (node (node (node (node (lf 90117) (lf 2007273) (lf 7674728321559367811092) (lf 90117)) (node (lf 10330573028832560971784) (lf 107214598537270) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1098981675319574676) (lf 7379508369780556333096) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 134705007206549) (lf 1062965521677123622) (lf 134705007206549) (lf 134705007206549))) (node (node (lf 22541666230281) (lf 3309861) (lf 134153036365940) (lf 22541666230281)) (node (lf 99517413531813) (lf 79171279880208) (lf 99517413531813) (lf 99517413531813)) (node (lf 532511) (lf 98964503003188) (lf 532511) (lf 532511)) (node (lf 2056403) (lf 1004417079266902084) (lf 2056403) (lf 2056403))) (node (node (lf 112711552835723) (lf 3178857) (lf 792724797640802342) (lf 112711552835723)) (node (lf 90068884532266470469812234) (lf 7527046284777389129752) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535120437257) (lf 116556689047636) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547845) (lf 1044909887320424456) (lf 16443547845) (lf 16443547845))) (node (node (lf 114910844559497) (lf 92369915805724) (lf 103366038847538) (lf 114910844559497)) (node (lf 319503) (lf 102258876825628) (lf 319503) (lf 319503)) (node (lf 8707800064226900869260) (lf 950349691261059092) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 69826438291535) (lf 87970460139534) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 1335435) (lf 1711436586065756252) (lf 801732003874881574) (lf 1335435)) (node (lf 1946378259) (lf 109964249595968) (lf 1946378259) (lf 1946378259)) (node (lf 135252212596886) (lf 92365419708456) (lf 135252212596886) (lf 135252212596886)) (node (lf 974871) (lf 1062965521945559082) (lf 974871) (lf 974871))) (node (node (lf 84122371432581) (lf 3350935) (lf 747687701855387684) (lf 84122371432581)) (node (lf 100616656707719) (lf 810727106220032016) (lf 100616656707719) (lf 100616656707719)) (node (lf 565315) (lf 100064014630966) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 630578718380752904) (lf 14832804045) (lf 14832804045))) (node (node (lf 5301854223) (lf 3277173) (lf 8560226090190170095654) (lf 5301854223)) (node (lf 26941055082509) (lf 954846689523925016) (lf 26941055082509) (lf 26941055082509)) (node (lf 128107132035209) (lf 116011094310920) (lf 128107132035209) (lf 128107132035209)) (node (lf 1621353597059760200) (lf 8781289767206029213708) (lf 1621353597059760200) (lf 1621353597059760200))) (node (node (lf 7748434236364146507923) (lf 13087260700) (lf 9003083062545895768114) (lf 7748434236364146507923)) (node (lf 11879686313) (lf 113256140750876) (lf 11879686313) (lf 11879686313)) (node (lf 8781650092566125297862) (lf 116010289201200) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040730801) (lf 8781415869095107444750) (lf 16040730801) (lf 16040730801)))) (node (node (node (lf 9463472261) (lf 3227913) (lf 1062942981286101034) (lf 9463472261)) (node (lf 10551960965571011592206) (lf 927851487487967304) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11511056563710617616408) (lf 837764097147093036) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 9076798002143725928598) (lf 1062972119417978928) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 1006739467) (lf 3342667) (lf 846773497975144484) (lf 1006739467)) (node (lf 31338833174537) (lf 927820696531877904) (lf 31338833174537) (lf 31338833174537)) (node (lf 125908377215173) (lf 918844280247222336) (lf 125908377215173) (lf 125908377215173)) (node (lf 942183) (lf 801728703729385480) (lf 942183) (lf 942183))) (node (node (lf 26939175854093) (lf 3506559) (lf 1044938479052324906) (lf 26939175854093)) (node (lf 103915728511141) (lf 900806791724777500) (lf 103915728511141) (lf 103915728511141)) (node (lf 15772278987) (lf 1004393985764278284) (lf 15772278987) (lf 15772278987)) (node (lf 15638012073) (lf 6272631652368769122316) (lf 15638012073) (lf 15638012073))) (node (node (lf 117110136316053) (lf 819747502097350696) (lf 1062957276816310340) (lf 117110136316053)) (node (lf 133603213631667) (lf 810734802801426462) (lf 133603213631667) (lf 133603213631667)) (node (lf 12396576851988690042896) (lf 130856850292846) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 16443662515) (lf 738678309751390228) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 2617368583) (lf 3375385) (lf 1044932980823097394) (lf 2617368583)) (node (lf 303139) (lf 10939777120) (lf 303139) (lf 303139)) (node (lf 1126003273486385306) (lf 819754096684089396) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 778267) (lf 129756532932664) (lf 778267) (lf 778267))) (node (node (lf 15944059559947) (lf 3539287) (lf 1044925280483213348) (lf 15944059559947)) (node (lf 97318121824393) (lf 711652308303462424) (lf 97318121824393) (lf 97318121824393)) (node (lf 5302181895) (lf 116556554731584) (lf 5302181895) (lf 5302181895)) (node (lf 7852597349) (lf 6494001586253917896712) (lf 7852597349) (lf 7852597349))) (node (node (lf 97316511015053) (lf 878300893584719896) (lf 1044931877552980016) (lf 97316511015053)) (node (lf 3288686631) (lf 94562295316508) (lf 3288686631) (lf 3288686631)) (node (lf 114912724082829) (lf 950350790370050062) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 801717703244398604) (lf 1941613) (lf 1941613))) (node (node (lf 10268893331) (lf 98966985769012) (lf 10268893331) (lf 10268893331)) (node (lf 64325255864357) (lf 86867861569566) (lf 64325255864357) (lf 64325255864357)) (node (lf 679955) (lf 1062965521542905892) (lf 679955) (lf 679955)) (node (lf 16443662517) (lf 7674584206371291693076) (lf 16443662517) (lf 16443662517))))) (node (node (node (node (lf 155659) (lf 2056315) (lf 792723705108496420) (lf 155659)) (node (lf 88520954912905) (lf 102265520652346) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 810740298346299432) (lf 1499191) (lf 1499191)) (node (lf 9003002018649834406036) (lf 950356289807319082) (lf 9003002018649834406036) (lf 9003002018649834406036))) (node (node (lf 79790579942186610048679940) (lf 3391789) (lf 1098986071956291652) (lf 79790579942186610048679940)) (node (lf 125906229469349) (lf 711647910256951312) (lf 125906229469349) (lf 125906229469349)) (node (lf 3959873567) (lf 837769594705231926) (lf 3959873567) (lf 3959873567)) (node (lf 2056347) (lf 1071979320014913604) (lf 2056347) (lf 2056347))) (node (node (lf 112711552835717) (lf 3342697) (lf 8707655927592038826022) (lf 112711552835717)) (node (lf 837764100167843978) (lf 7527082313574408159256) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 99135754527527676485877828) (lf 1004379691844468744) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1892455) (lf 1062952875280138248) (lf 1892455) (lf 1892455))) (node (node (lf 7674638247921714299016) (lf 100060054863900) (lf 1044938479589195826) (lf 7674638247921714299016)) (node (lf 1450033) (lf 109955995140124) (lf 1450033) (lf 1450033)) (node (lf 1695823) (lf 116011094409236) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182222) (lf 1044923084010487822) (lf 13503584176538450182222) (lf 13503584176538450182222)))) (node (node (node (lf 7158066364012550996100) (lf 3162371) (lf 936839992696242214) (lf 7158066364012550996100)) (node (lf 10671579283) (lf 116561319460928) (lf 10671579283) (lf 10671579283)) (node (lf 35737953558581) (lf 7822338313941447966760) (lf 35737953558581) (lf 35737953558581)) (node (lf 1777863) (lf 1098994318964588586) (lf 1777863) (lf 1777863))) (node (node (lf 110511187370117) (lf 3522881) (lf 6494019616045590200356) (lf 110511187370117)) (node (lf 1035927981128999074) (lf 837748699823554576) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 1630403) (lf 927843783054721082) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 720654014831771656) (lf 1040479) (lf 1040479))) (node (node (lf 113809185431687) (lf 3449251) (lf 7674638261661448142890) (lf 113809185431687)) (node (lf 11068262641749675245580) (lf 7527172385566955733016) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8560226109437932765320) (lf 950373879711924232) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1621353597059530792) (lf 747685508469276684) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 29139004497941) (lf 837756396002107422) (lf 129754989428792) (lf 29139004497941)) (node (lf 1466419) (lf 8456503324) (lf 1466419) (lf 1466419)) (node (lf 8781650092016033906830) (lf 14966587448) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941713) (lf 9002812826777043746830) (lf 1941713) (lf 1941713)))) (node (node (node (lf 10000375941) (lf 3244301) (lf 96767761121328) (lf 10000375941)) (node (lf 8191075032088930599054) (lf 109964250021960) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 3959840811) (lf 954857684640202796) (lf 3959840811) (lf 3959840811)) (node (lf 6510288969) (lf 950367285460631602) (lf 6510288969) (lf 6510288969))) (node (node (lf 2885804043) (lf 3359055) (lf 8707655926492527198244) (lf 2885804043)) (node (lf 26940786647049) (lf 711652306021744664) (lf 26940786647049) (lf 26940786647049)) (node (lf 125907840311429) (lf 109959484866624) (lf 125907840311429) (lf 125907840311429)) (node (lf 1990885) (lf 936836692550746120) (lf 1990885) (lf 1990885))) (node (node (lf 44533509398543) (lf 878285499884830736) (lf 8560226092389193351210) (lf 44533509398543)) (node (lf 130304812916909) (lf 86869740339228) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 122604942196748) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 8707601870102859120652) (lf 7315742795) (lf 7315742795))) (node (node (lf 954862087250813074) (lf 927833893154439208) (lf 1071971073140834384) (lf 954862087250813074)) (node (lf 8929061901273753084066) (lf 819742002056183838) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 14027448521) (lf 1004393987374891044) (lf 14027448521) (lf 14027448521)) (node (lf 9224480056519836713138) (lf 801728704534691860) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 13355786375) (lf 3375389) (lf 12617777208) (lf 13355786375)) (node (lf 1351843) (lf 6198790635077291409424) (lf 1351843) (lf 1351843)) (node (lf 103916332548268) (lf 900818886352961588) (lf 103916332548268) (lf 103916332548268)) (node (lf 1007643) (lf 134155384815672) (lf 1007643) (lf 1007643))) (node (node (lf 42333143965709) (lf 3375457) (lf 936852087592583204) (lf 42333143965709)) (node (lf 128104984289445) (lf 711652312329994264) (lf 128104984289445) (lf 128104984289445)) (node (lf 15503794375) (lf 8456732736) (lf 15503794375) (lf 15503794375)) (node (lf 7315693637) (lf 8560036922513145774088) (lf 7315693637) (lf 7315693637))) (node (node (lf 114908697059465) (lf 878304192119652376) (lf 1044938479454978096) (lf 114908697059465)) (node (lf 401447) (lf 819754091852234780) (lf 401447) (lf 401447)) (node (lf 121510062301381) (lf 116008006647822) (lf 121510062301381) (lf 121510062301381)) (node (lf 13429720636300764741676) (lf 1044912086343680012) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 10671546515) (lf 98966986276916) (lf 10671546515) (lf 10671546515)) (node (lf 103915996995749) (lf 900806795349000222) (lf 103915996995749) (lf 103915996995749)) (node (lf 1728659) (lf 1099000915631702052) (lf 1728659) (lf 1728659)) (node (lf 1103514964915290292) (lf 792714902036152340) (lf 1103514964915290292) (lf 1103514964915290292))))) (node (node (node (node (lf 1204357) (lf 8389615675) (lf 882795697656070180) (lf 1204357)) (node (lf 720660063086346376) (lf 918841538850160698) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 3825655847) (lf 7379517376979811090472) (lf 3825655847) (lf 3825655847)) (node (lf 729159) (lf 116011094589482) (lf 729159) (lf 729159))) (node (node (lf 79791760605869320014209030) (lf 3309873) (lf 1098992669026058320) (lf 79791760605869320014209030)) (node (lf 6641602578041397330052) (lf 7527028265980833103888) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 8523309087) (lf 954863182198341686) (lf 8523309087) (lf 8523309087)) (node (lf 8389402717) (lf 1071979320820219984) (lf 8389402717) (lf 8389402717))) (node (node (lf 918828891648401546) (lf 3309933) (lf 103365233541158) (lf 918828891648401546)) (node (lf 1053944578863022218) (lf 819738699360550936) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 99135754527527676485861384) (lf 122606285029384) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 8707800026287440527368) (lf 16040927463) (lf 16040927463))) (node (node (lf 1204243) (lf 13086752796) (lf 8560172053591711318066) (lf 1204243)) (node (lf 4362477609) (lf 6442975260) (lf 4362477609) (lf 4362477609)) (node (lf 100948774286038799349235726) (lf 1071972719723921428) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040960233) (lf 6567779558648170446862) (lf 16040960233) (lf 16040960233)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 1098969579281874982) (lf 2483101701)) (node (lf 12550627467) (lf 13087014976) (lf 12550627467) (lf 12550627467)) (node (lf 35737953558553) (lf 954855488435683368) (lf 35737953558553) (lf 35737953558553)) (node (lf 2023635) (lf 122608164405296) (lf 2023635) (lf 2023635))) (node (node (lf 110512261243017) (lf 3227973) (lf 7231889378995314442276) (lf 110512261243017)) (node (lf 1384489) (lf 918813493921579024) (lf 1384489) (lf 1384489)) (node (lf 55531042054213) (lf 102263037624378) (lf 55531042054213) (lf 55531042054213)) (node (lf 12986944728738600517712) (lf 8781289765007005958152) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 711647915559436422) (lf 3391869) (lf 7231925411090868355114) (lf 711647915559436422)) (node (lf 97318390292621) (lf 954846692342661144) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1062965519663857672) (lf 1663051) (lf 1663051)) (node (lf 15638257833) (lf 87970325921804) (lf 15638257833) (lf 15638257833))) (node (node (lf 46732801187861) (lf 107212987432990) (lf 1044942872669356088) (lf 46732801187861)) (node (lf 92487031301390908245950482) (lf 6862945487022662680606) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 44535523155985) (lf 116011631378500) (lf 44535523155985) (lf 44535523155985)) (node (lf 1908913) (lf 882808890587643918) (lf 1908913) (lf 1908913)))) (node (node (node (lf 13221666949) (lf 3457297) (lf 1044931881311469616) (lf 13221666949)) (node (lf 999886538786652302) (lf 112163273048140) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 138001394393267) (lf 7527172396562072010796) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777877) (lf 1099000916571226162) (lf 1777877) (lf 1777877))) (node (node (lf 13624254603) (lf 3293521) (lf 846774597486788644) (lf 13624254603)) (node (lf 57727112224777) (lf 83567178907672) (lf 57727112224777) (lf 57727112224777)) (node (lf 8412634141899923931268) (lf 112156629106752) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892547) (lf 1098966279136378888) (lf 1892547) (lf 1892547))) (node (node (lf 44533509398537) (lf 878301992559493136) (lf 801737494453698608) (lf 44533509398537)) (node (lf 130303739076749) (lf 92363272028188) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535388872717) (lf 1004417075508805644) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726091) (lf 8781397853597086302220) (lf 15906726091) (lf 15906726091))) (node (node (lf 1237015) (lf 94568939257900) (lf 8560226106682844512324) (lf 1237015)) (node (lf 1482805) (lf 7600896314765679738910) (lf 1482805) (lf 1482805)) (node (lf 114912724066449) (lf 950357388916310052) (lf 114912724066449) (lf 114912724066449)) (node (lf 68727329300565) (lf 936836693356052500) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 11208417415) (lf 3522845) (lf 129753110380600) (lf 11208417415)) (node (lf 1351717) (lf 684626316653428752) (lf 1351717) (lf 1351717)) (node (lf 12685050028) (lf 98962489475124) (lf 12685050028) (lf 12685050028)) (node (lf 1810635) (lf 122609506680912) (lf 1810635) (lf 1810635))) (node (node (lf 80999653353768227677749252) (lf 3490145) (lf 1098981674178215972) (lf 80999653353768227677749252)) (node (lf 1044931881915957412) (lf 756688304577249304) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 15503777927) (lf 927853681880711244) (lf 15503777927) (lf 15503777927)) (node (lf 6778560549) (lf 846773496096096264) (lf 6778560549) (lf 6778560549))) (node (node (lf 88520417976457) (lf 107212584779800) (lf 7674728336952530599984) (lf 88520417976457)) (node (lf 909361) (lf 98964502642716) (lf 909361) (lf 909361)) (node (lf 121510062301325) (lf 1004417075643023374) (lf 121510062301325) (lf 121510062301325)) (node (lf 130307900154029) (lf 1044938477039058956) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 12282159239) (lf 100066497396790) (lf 12282159239) (lf 12282159239)) (node (lf 134702322573477) (lf 86869740879902) (lf 134702322573477) (lf 134702322573477)) (node (lf 64327135043605) (lf 950357389050527782) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800631) (lf 7674647256766074994708) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1204359) (lf 138004951548090) (lf 1071946882005975076) (lf 1204359)) (node (lf 972865490711134344) (lf 102265521143866) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 100617327796375) (lf 837761893963087912) (lf 100617327796375) (lf 100617327796375)) (node (lf 679959) (lf 950373881993625642) (lf 679959) (lf 679959))) (node (node (lf 110510650499207) (lf 3178809) (lf 1071986464424575084) (lf 110510650499207)) (node (lf 8412526040113556504708) (lf 774698305040252944) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1040415) (lf 900819989488533558) (lf 1040415) (lf 1040415)) (node (lf 6241820701) (lf 5239505895649074839560) (lf 6241820701) (lf 6241820701))) (node (node (lf 43431850270727) (lf 3482023) (lf 936852087726800934) (lf 43431850270727)) (node (lf 59926672416811) (lf 837753102030815256) (lf 59926672416811) (lf 59926672416811)) (node (lf 128107132035269) (lf 1004396184519131144) (lf 128107132035269) (lf 128107132035269)) (node (lf 16040911015) (lf 6124958620587021942796) (lf 16040911015) (lf 16040911015))) (node (node (lf 10403094675) (lf 10939531292) (lf 9002947954557074407474) (lf 10403094675)) (node (lf 35737416605713) (lf 109959619084316) (lf 35737416605713) (lf 35737416605713)) (node (lf 114912858267791) (lf 116009618112550) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040927441) (lf 846767998940528654) (lf 16040927441) (lf 16040927441)))) (node (node (node (lf 4630618117) (lf 3350935) (lf 103365502828586) (lf 4630618117)) (node (lf 1279072873654468628) (lf 10939777088) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 31339638497305) (lf 7822230229749414133804) (lf 31339638497305) (lf 31339638497305)) (node (lf 1826967) (lf 950373882396278832) (lf 1826967) (lf 1826967))) (node (node (lf 7379454317793297612932) (lf 3293511) (lf 8781415881189735350308) (lf 7379454317793297612932)) (node (lf 57727112241189) (lf 79173159223312) (lf 57727112241189) (lf 57727112241189)) (node (lf 97926681115943859833552900) (lf 954865384040333370) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457315920) (lf 738678308946083848) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 927828394321764486) (lf 3506557) (lf 1044928579018096682) (lf 927828394321764486)) (node (lf 130303739125925) (lf 810734797835190300) (lf 130303739125925) (lf 130303739125925)) (node (lf 99740291179273090748661770) (lf 1098994316682887176) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638241449) (lf 1044923083876270092) (lf 15638241449) (lf 15638241449))) (node (node (lf 117108257235091) (lf 107212987695134) (lf 1071984262045827128) (lf 117108257235091)) (node (lf 133602945179827) (lf 6715389548831227346974) (lf 133602945179827) (lf 133602945179827)) (node (lf 53331750395977) (lf 122609506451536) (lf 53331750395977) (lf 53331750395977)) (node (lf 7852679219) (lf 1071960074937548814) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1006706695) (lf 3178773) (lf 97867272749106) (lf 1006706695)) (node (lf 10805821592) (lf 116561319788628) (lf 10805821592) (lf 10805821592)) (node (lf 138001260109995) (lf 6863008549512073887796) (lf 138001260109995) (lf 138001260109995)) (node (lf 1777817) (lf 116011630624824) (lf 1777817) (lf 1777817))) (node (node (lf 11476885643) (lf 3490133) (lf 8781451909986754379812) (lf 11476885643)) (node (lf 57728185999369) (lf 83571339657240) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302198343) (lf 113256140750912) (lf 5302198343) (lf 5302198343)) (node (lf 1925283) (lf 738665109437841416) (lf 1925283) (lf 1925283))) (node (node (lf 10035389090457605750792) (lf 89619862372368) (lf 9002812845468741419056) (lf 10035389090457605750792)) (node (lf 8707655931444491223180) (lf 954855485616750620) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344237589254090412032012) (lf 950340894765252622) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 8707628891700623392780) (lf 16040943787) (lf 16040943787))) (node (node (lf 3691192343) (lf 819754099167117364) (lf 3691192343) (lf 3691192343)) (node (lf 29140480991253) (lf 900806791725056030) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 116011094540324) (lf 1728595) (lf 1728595)) (node (lf 13724904574675183108148) (lf 6493992585651732906004) (lf 13724904574675183108148) (lf 13724904574675183108148)))) (node (node (node (lf 22541129293831) (lf 3178789) (lf 114361827065936) (lf 22541129293831)) (node (lf 88255274414894044227608610) (lf 837748699420655632) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8523358267) (lf 7822338320538517733428) (lf 8523358267) (lf 8523358267)) (node (lf 1827019) (lf 129757338894444) (lf 1827019) (lf 1827019))) (node (node (lf 81000834017453136196747268) (lf 3195235) (lf 9002947946860493013028) (lf 81000834017453136196747268)) (node (lf 1044931881915941000) (lf 756688308737998872) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 40136939708425) (lf 112158642765900) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241445) (lf 7674647250169005228040) (lf 15638241445) (lf 15638241445))) (node (node (lf 114909770817677) (lf 107212585271320) (lf 8707908134668730171440) (lf 114909770817677)) (node (lf 7449436199) (lf 954863182198259740) (lf 7449436199) (lf 7449436199)) (node (lf 130305886822541) (lf 1071972719321268238) (lf 130305886822541) (lf 130305886822541)) (node (lf 1067481769849749676) (lf 738678309348737038) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 10330428896601853558792) (lf 918841538581725238) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 134702859460757) (lf 7822194198753371848744) (lf 134702859460757) (lf 134702859460757)) (node (lf 119311307415701) (lf 116011094556710) (lf 119311307415701) (lf 119311307415701)) (node (lf 16577880247) (lf 1098959680723943444) (lf 16577880247) (lf 16577880247)))))) (node (node (node (node (node (lf 155653) (lf 2007257) (lf 8781532965983954173972) (lf 155653)) (node (lf 88520954929301) (lf 100066497904694) (lf 88520954929301) (lf 88520954929301)) (node (lf 1098977826827436180) (lf 7527082322370501181480) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 134704470204565) (lf 1062972118746890278) (lf 134704470204565) (lf 134704470204565))) (node (node (lf 40133852274697) (lf 3326245) (lf 936856485370658884) (lf 40133852274697)) (node (lf 95119098552453) (lf 79173293146128) (lf 95119098552453) (lf 95119098552453)) (node (lf 1040449) (lf 98964503232564) (lf 1040449) (lf 1040449)) (node (lf 1728667) (lf 1044957722250641476) (lf 1728667) (lf 1728667))) (node (node (lf 95117487743109) (lf 3211625) (lf 846773498109362214) (lf 95117487743109)) (node (lf 102815948431499) (lf 7822194189957278826520) (lf 102815948431499) (lf 102815948431499)) (node (lf 48933166948361) (lf 116556689277012) (lf 48933166948361) (lf 48933166948361)) (node (lf 16443547813) (lf 882808890184990728) (lf 16443547813) (lf 16443547813))) (node (node (lf 114910844690577) (lf 98960543219740) (lf 936846584397103154) (lf 114910844690577)) (node (lf 909351) (lf 954865381221548060) (lf 909351) (lf 909351)) (node (lf 8707854109071898132620) (lf 950350790772703252) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 8523735143) (lf 103364831592462) (lf 8523735143) (lf 8523735143)))) (node (node (node (lf 1597579) (lf 1711436586065690716) (lf 91270202982438) (lf 1597579)) (node (lf 1946378251) (lf 112155286831139) (lf 1946378251) (lf 1946378251)) (node (lf 1107986125593821334) (lf 92367298756648) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 103367511432038938879508502) (lf 1062972119015325738) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 92918464454789) (lf 3408193) (lf 846768000416923684) (lf 92918464454789)) (node (lf 127005875314855) (lf 819734301314039824) (lf 127005875314855) (lf 127005875314855)) (node (lf 581699) (lf 100064014860342) (lf 581699) (lf 581699)) (node (lf 14832795852) (lf 846753704886501384) (lf 14832795852) (lf 14832795852))) (node (node (lf 87420906365067) (lf 3309941) (lf 8781587019075087368230) (lf 87420906365067)) (node (lf 59926672416805) (lf 83569326686232) (lf 59926672416805) (lf 59926672416805)) (node (lf 128107668906121) (lf 122608164077576) (lf 128107668906121) (lf 128107668906121)) (node (lf 1621353597059760168) (lf 720657313635139596) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 1220629) (lf 878294296917508126) (lf 107764756545592) (lf 1220629)) (node (lf 11879686289) (lf 113258154016796) (lf 11879686289) (lf 11879686289)) (node (lf 8191291231262545068174) (lf 122607358967856) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941737) (lf 846773496498749454) (lf 1941737) (lf 1941737)))) (node (node (node (lf 10000343173) (lf 3293449) (lf 1071950180540858410) (lf 10000343173)) (node (lf 88521357615255) (lf 954873085252239432) (lf 88521357615255) (lf 88521357615255)) (node (lf 11511025036863824265240) (lf 900814488306450476) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6510288981) (lf 1071979318672736304) (lf 6510288981) (lf 6510288981))) (node (node (lf 1812045835) (lf 3391821) (lf 7231916400593078714404) (lf 1812045835)) (node (lf 57728185999399) (lf 954842294296150032) (lf 57728185999399) (lf 57728185999399)) (node (lf 117111478853765) (lf 927851479636181056) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 87970057486344) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 44531361898509) (lf 107214597963811) (lf 1062952877561839658) (lf 44531361898509)) (node (lf 97318390243469) (lf 918821190502694940) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893197963) (lf 950352989259120652) (lf 13893197963) (lf 13893197963)) (node (lf 15638012073) (lf 6493992581253686394892) (lf 15638012073) (lf 15638012073))) (node (node (lf 117110136283269) (lf 878301994170105896) (lf 1071964476071067716) (lf 117110136283269)) (node (lf 133602945163411) (lf 6863008537417445982238) (lf 133602945163411) (lf 133602945163411)) (node (lf 114912858317001) (lf 134154579869812) (lf 114912858317001) (lf 114912858317001)) (node (lf 16846348531) (lf 747685509006147604) (lf 16846348531) (lf 16846348531)))) (node (node (node (lf 9597689991) (lf 3408153) (lf 1062947379332612146) (lf 9597689991)) (node (lf 319523) (lf 13087260768) (lf 319523) (lf 319523)) (node (lf 9224218816401005428890) (lf 837768491032854580) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 679963) (lf 129757338239032) (lf 679963) (lf 679963))) (node (node (lf 42333143932939) (lf 3359067) (lf 1071946878650089508) (lf 42333143932939)) (node (lf 128104984289447) (lf 7379409281792660979736) (lf 128104984289447) (lf 128104984289447)) (node (lf 6912794631) (lf 116556688949312) (lf 6912794631) (lf 6912794631)) (node (lf 7047258181) (lf 747672308692598792) (lf 7047258181) (lf 7047258181))) (node (node (lf 114908697059469) (lf 819744752580083736) (lf 1098975073886732336) (lf 114908697059469)) (node (lf 401451) (lf 954857684640038940) (lf 401451) (lf 401451)) (node (lf 130305886871749) (lf 950352989393338382) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792478797) (lf 8560090967907697573900) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 10671562903) (lf 107214463828020) (lf 10671562903) (lf 10671562903)) (node (lf 64325255864341) (lf 86869740617758) (lf 64325255864341) (lf 64325255864341)) (node (lf 1745107) (lf 1071972720797663268) (lf 1745107) (lf 1745107)) (node (lf 16443547861) (lf 9002749779680795328532) (lf 16443547861) (lf 16443547861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 8523849851) (lf 801730904363253796) (lf 77978150488493595035746308)) (node (lf 119307817394325) (lf 102259078201402) (lf 119307817394325) (lf 119307817394325)) (node (lf 3825655859) (lf 810740300359565352) (lf 3825655859) (lf 3825655859)) (node (lf 9002984002601856041108) (lf 1004399485335765034) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 79791760533807327459983364) (lf 3457325) (lf 1044949473497514064) (lf 79791760533807327459983364)) (node (lf 99517413499013) (lf 711647914417700880) (lf 99517413499013) (lf 99517413499013)) (node (lf 8523309111) (lf 900819985864589366) (lf 8523309111) (lf 8523309111)) (node (lf 9224371956932425629850) (lf 1044957723055947856) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 774698310208405636) (lf 3178861) (lf 801731996895559718) (lf 774698310208405636)) (node (lf 1053944578930204834) (lf 7822230218754297856024) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 99135164195684672269221896) (lf 950337595827666952) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7449944167) (lf 1071960074534895624) (lf 7449944167) (lf 7449944167))) (node (node (lf 7674638256168252850316) (lf 107214597963804) (lf 1062952878098710578) (lf 7674638256168252850316)) (node (lf 3288703017) (lf 112155286831132) (lf 3288703017) (lf 3288703017)) (node (lf 61028331806735) (lf 950367283447365652) (lf 61028331806735) (lf 61028331806735)) (node (lf 16040943823) (lf 1062937482520002574) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 1089541) (lf 3187075) (lf 1044926383753330726) (lf 1089541)) (node (lf 10671579275) (lf 6442975267) (lf 10671579275) (lf 10671579275)) (node (lf 31339772813353) (lf 918826691416653864) (lf 31339772813353) (lf 31339772813353)) (node (lf 2023641) (lf 1004400585250062384) (lf 2023641) (lf 2023641))) (node (node (lf 92919001391241) (lf 3547567) (lf 6567806592340562624548) (lf 92919001391241)) (node (lf 1035920284480454790) (lf 837748703850086416) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1663171) (lf 954865381221597242) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 6493893499862860808200) (lf 778271) (lf 778271))) (node (node (lf 113810124972175) (lf 3187075) (lf 8707655929791062081578) (lf 113810124972175)) (node (lf 11068532859376786243596) (lf 900803496814116888) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8560262138234951729288) (lf 1004417075240370184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1621353596925313064) (lf 765699906978791436) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 46731190542357) (lf 837756396606275614) (lf 130854501072952) (lf 46731190542357)) (node (lf 63225610002451) (lf 8456732700) (lf 63225610002451) (lf 63225610002451)) (node (lf 1712209) (lf 12617777235) (lf 1712209) (lf 1712209)) (node (lf 1941681) (lf 103363622928398) (lf 1941681) (lf 1941681)))) (node (node (node (lf 11074117765) (lf 3293453) (lf 103365905481776) (lf 11074117765)) (node (lf 999887088878043286) (lf 109964250038344) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 11585104749883086422042) (lf 94564442964012) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6510288921) (lf 936846584598626354) (lf 6510288921) (lf 6510288921))) (node (node (lf 9597722763) (lf 3408207) (lf 8781442902787499622436) (lf 9597722763)) (node (lf 57727649128485) (lf 756688302966538264) (lf 57727649128485) (lf 57727649128485)) (node (lf 125908377182341) (lf 109959619084352) (lf 125908377182341) (lf 125908377182341)) (node (lf 1876163) (lf 1044923083607834632) (lf 1876163) (lf 1876163))) (node (node (lf 26939175837705) (lf 107212047613968) (lf 8781695107665167712298) (lf 26939175837705)) (node (lf 130304007577741) (lf 86869874556956) (lf 130304007577741) (lf 130304007577741)) (node (lf 59928551710789) (lf 116011094343692) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315742763) (lf 8781388846397831544844) (lf 7315742763) (lf 7315742763))) (node (node (lf 7822230218758660702340) (lf 92369916510248) (lf 1062977068025610344) (lf 7822230218758660702340)) (node (lf 8929043885775664726162) (lf 837756396404949022) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 114912858284177) (lf 950352990869733412) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 87970862792724) (lf 2007157) (lf 2007157)))) (node (node (node (lf 10134610055) (lf 3391773) (lf 107762877497400) (lf 10134610055)) (node (lf 1368227) (lf 6346364587667236257808) (lf 1368227) (lf 1368227)) (node (lf 12685099188) (lf 918833285130879028) (lf 12685099188) (lf 12685099188)) (node (lf 104576584825608356753915930) (lf 116011631607876) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42334217707533) (lf 3408225) (lf 1044938478649671716) (lf 42334217707533)) (node (lf 128104447385737) (lf 711652312464211992) (lf 128104447385737) (lf 128104447385737)) (node (lf 13490512007) (lf 918844283602698312) (lf 13490512007) (lf 13490512007)) (node (lf 7315693605) (lf 846770197561163784) (lf 7315693605) (lf 7315693605))) (node (node (lf 97317584773263) (lf 83567178965016) (lf 1062952877964492848) (lf 97317584773263)) (node (lf 3288653839) (lf 98960341893148) (lf 3288653839) (lf 3288653839)) (node (lf 130306155323589) (lf 116011094360078) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824868412175078228012) (lf 1098955282677432332) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12282159251) (lf 107214464335924) (lf 12282159251) (lf 12282159251)) (node (lf 103915996995733) (lf 918821193858514974) (lf 103915996995733) (lf 103915996995733)) (node (lf 1744981) (lf 950352991003951142) (lf 1744981) (lf 1744981)) (node (lf 2023543) (lf 846773496901402644) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 1335429) (lf 8523833403) (lf 936838893184614436) (lf 1335429)) (node (lf 7969714099905612644488) (lf 954870335869190202) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 7986421815) (lf 7527091329569755938856) (lf 7986421815) (lf 7986421815)) (node (lf 974937) (lf 122608164356138) (lf 974937) (lf 974937))) (node (node (lf 79791760605869320014209028) (lf 3162419) (lf 1062977066146562152) (lf 79791760605869320014209028)) (node (lf 8412526040113757855906) (lf 7600815242275805528080) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 450591) (lf 100062001102902) (lf 450591) (lf 450591)) (node (lf 6510321693) (lf 1062977070374420584) (lf 6510321693) (lf 6510321693))) (node (node (lf 918828891447050372) (lf 3342701) (lf 936839987327336486) (lf 918828891447050372)) (node (lf 1417261) (lf 819738701508034584) (lf 1417261) (lf 1417261)) (node (lf 128106595147973) (lf 1004392885984198664) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 8781587002582412951560) (lf 15638257831) (lf 15638257831))) (node (node (lf 3422724115) (lf 109964249595932) (lf 8781532982476628590642) (lf 3422724115)) (node (lf 3288670225) (lf 8322023452) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929465358) (lf 90170691575844) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958125) (lf 846766899428884494) (lf 1958125) (lf 1958125)))) (node (node (node (lf 4630585349) (lf 3293443) (lf 792727003643379754) (lf 4630585349)) (node (lf 15944730714125) (lf 10939760704) (lf 15944730714125) (lf 15944730714125)) (node (lf 31339772715033) (lf 92367433236520) (lf 31339772715033) (lf 31339772715033)) (node (lf 1728663) (lf 950367285326413872) (lf 1728663) (lf 1728663))) (node (node (lf 6198790635083801870468) (lf 3260741) (lf 7674611236765148987428) (lf 6198790635083801870468)) (node (lf 26940786663461) (lf 927820693310537744) (lf 26940786663461) (lf 26940786663461)) (node (lf 46734143692805) (lf 900822188511789114) (lf 46734143692805) (lf 46734143692805)) (node (lf 12986944728738600517712) (lf 720657313366704136) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 7600770206283894702214) (lf 3416479) (lf 8560090984400371990570) (lf 7600770206283894702214)) (node (lf 130304007577771) (lf 83571340214296) (lf 130304007577771) (lf 130304007577771)) (node (lf 5302231115) (lf 1062972116733624328) (lf 5302231115) (lf 5302231115)) (node (lf 15638257865) (lf 103364831576076) (lf 15638257865) (lf 15638257865))) (node (node (lf 83418980840614172431630340) (lf 900827138461597726) (lf 1071964470836232248) (lf 83418980840614172431630340)) (node (lf 92487031319405306755432466) (lf 756691603112132638) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 53331750412361) (lf 122608701145156) (lf 53331750412361) (lf 53331750412361)) (node (lf 15638077617) (lf 936852086116188174) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 13221798021) (lf 3490065) (lf 1062946279820984368) (lf 13221798021)) (node (lf 88521357598865) (lf 112163273293900) (lf 88521357598865) (lf 88521357598865)) (node (lf 103916399583387) (lf 7822338316140471222316) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 12617146424) (lf 14564368537) (lf 14564368537))) (node (node (lf 10403045515) (lf 3391829) (lf 7674647265562168016932) (lf 10403045515)) (node (lf 31339370061833) (lf 900803493189877784) (lf 31339370061833) (lf 31339370061833)) (node (lf 8412670170696942895236) (lf 112158508154944) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1892515) (lf 6125057697579801018376) (lf 1892515) (lf 1892515))) (node (node (lf 10035244958226898321416) (lf 878304191582781456) (lf 846774598292095024) (lf 10035244958226898321416)) (node (lf 130304812884109) (lf 900812289282998300) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928820162573) (lf 1044957718492545036) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726059) (lf 6494019602851450667020) (lf 15906726059) (lf 15906726059))) (node (node (lf 1677910035) (lf 94562496806956) (lf 9003083092232709718120) (lf 1677910035)) (node (lf 31339638579237) (lf 837756398552432670) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 1004400584444756004) (lf 14027432081) (lf 14027432081)) (node (lf 68727329300533) (lf 1044923084413141012) (lf 68727329300533) (lf 68727329300533)))) (node (node (node (lf 13356032135) (lf 3359007) (lf 130852622024760) (lf 13356032135)) (node (lf 29140078370853) (lf 756683904920027152) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362559543) (lf 98964368523316) (lf 4362559543) (lf 4362559543)) (node (lf 2056413) (lf 127557510332520) (lf 2056413) (lf 2056413))) (node (node (lf 81000833945388945089052676) (lf 3514795) (lf 8781532974780047196196) (lf 81000833945388945089052676)) (node (lf 8560081976655523119240) (lf 7379454317788934766616) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 8486430125394151096454) (lf 954875279644983372) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906709733) (lf 7231916385199915925512) (lf 15906709733) (lf 15906709733))) (node (node (lf 97316510998665) (lf 900827138058944536) (lf 8560172052492199690288) (lf 97316510998665)) (node (lf 7449485327) (lf 837769590141796380) (lf 7449485327) (lf 7449485327)) (node (lf 130306155323533) (lf 1044951121556996110) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676941) (lf 1062952875548573708) (lf 15906676941) (lf 15906676941))) (node (node (lf 1253401) (lf 100060054945846) (lf 1253401) (lf 1253401)) (node (lf 134702322573461) (lf 86869875097630) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762974726248130400632900) (lf 116009617260582) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023667) (lf 9002812830075578630164) (lf 2023667) (lf 2023667))))) (node (node (node (node (lf 1335431) (lf 68727732084845) (lf 1098968479770247204) (lf 1335431)) (node (lf 972865490711117960) (lf 107214866972730) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 135801968418983) (lf 837761898123837480) (lf 135801968418983) (lf 135801968418983)) (node (lf 778311) (lf 1004417077522071594) (lf 778311) (lf 778311))) (node (node (lf 92919001325703) (lf 3211577) (lf 1099008062188847212) (lf 92919001325703)) (node (lf 1368103) (lf 774698309201002512) (lf 1368103) (lf 1368103)) (node (lf 4362543153) (lf 918834387998048310) (lf 4362543153) (lf 4362543153)) (node (lf 8389369933) (lf 5460866824533992112136) (lf 8389369933) (lf 8389369933))) (node (node (lf 2080514063) (lf 3424627) (lf 1044938478783889446) (lf 2080514063)) (node (lf 24741897609229) (lf 900803493190172696) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912455598217) (lf 1004399483054063624) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 6493893502061884063756) (lf 15503777959) (lf 15503777959))) (node (node (lf 12013707411) (lf 13087014940) (lf 8781695112063214223410) (lf 12013707411)) (node (lf 35737416572945) (lf 954875276826345500) (lf 35737416572945) (lf 35737416572945)) (node (lf 131405666967695) (lf 122606687879206) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040927409) (lf 8707610878401625505806) (lf 16040927409) (lf 16040927409)))) (node (node (node (lf 2483200005) (lf 3547567) (lf 882798996190953514) (lf 2483200005)) (node (lf 1279072873654468620) (lf 8456265792) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 35737953443865) (lf 819749694476828716) (lf 35737953443865) (lf 35737953443865)) (node (lf 2023623) (lf 1004417077924724784) (lf 2023623) (lf 2023623))) (node (node (lf 7379454317793767399558) (lf 3424585) (lf 9002776810074652622884) (lf 7379454317793767399558)) (node (lf 31339370061863) (lf 79173293441040) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111747322053) (lf 102262903668794) (lf 117111747322053) (lf 117111747322053)) (node (lf 843877) (lf 747685508200841224) (lf 843877) (lf 843877))) (node (node (lf 927828394254614662) (lf 3359103) (lf 1098971775351849002) (lf 927828394254614662)) (node (lf 103915460059277) (lf 819741997224149020) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893214411) (lf 1004380791624548364) (lf 13893214411) (lf 13893214411)) (node (lf 15638241449) (lf 1062937482385784844) (lf 15638241449) (lf 15638241449))) (node (node (lf 117110136283283) (lf 107212987924510) (lf 1099005860212703288) (lf 117110136283283)) (node (lf 102816485367955) (lf 774706001621647390) (lf 102816485367955) (lf 102816485367955)) (node (lf 44535388905489) (lf 127558315409512) (lf 44535388905489) (lf 44535388905489)) (node (lf 111830139851395719213236274) (lf 8707908115977032499214) (lf 111830139851395719213236274) (lf 111830139851395719213236274)))) (node (node (node (lf 1543577607) (lf 3277077) (lf 103366039699506) (lf 1543577607)) (node (lf 10805821584) (lf 116559172321364) (lf 10805821584) (lf 10805821584)) (node (lf 846779546229620890) (lf 819754092523339828) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 761931) (lf 116012436029496) (lf 761931) (lf 761931))) (node (node (lf 13624500363) (lf 3359063) (lf 9002812838871671652388) (lf 13624500363)) (node (lf 97318121824421) (lf 6198817661073102192664) (lf 97318121824421) (lf 97318121824421)) (node (lf 6912811079) (lf 113258019799104) (lf 6912811079) (lf 6912811079)) (node (lf 8929278100447367282850) (lf 846766899026231304) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10035389090457605734408) (lf 107212048416784) (lf 103365904629808) (lf 10035389090457605734408)) (node (lf 8707709976289488486540) (lf 92365419511836) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827939109294114947084) (lf 122606285078542) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846250155) (lf 846773496364531724) (lf 16846250155) (lf 16846250155))) (node (node (lf 3691175955) (lf 878301994975412276) (lf 3691175955) (lf 3691175955)) (node (lf 64324987412517) (lf 918821190502973470) (lf 64324987412517) (lf 64324987412517)) (node (lf 696403) (lf 122608164306980) (lf 696403) (lf 696403)) (node (lf 112434676543674628493180980) (lf 6567779561946705330196) (lf 112434676543674628493180980) (lf 112434676543674628493180980)))) (node (node (node (lf 40133852209159) (lf 3195173) (lf 127555966599272) (lf 40133852209159)) (node (lf 88255274378863047984037892) (lf 79169132396560) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 532535) (lf 918833288486420532) (lf 532535) (lf 532535)) (node (lf 2056415) (lf 130856045215854) (lf 2056415) (lf 2056415))) (node (node (lf 81000834017453136398098436) (lf 3228003) (lf 8781695104366632828964) (lf 81000834017453136398098436)) (node (lf 1400875) (lf 6641602569237720039448) (lf 1400875) (lf 1400875)) (node (lf 57729259986953) (lf 954876379156611150) (lf 57729259986953) (lf 57729259986953)) (node (lf 16443613413) (lf 9002812823478508863496) (lf 16443613413) (lf 16443613413))) (node (node (lf 114910844559501) (lf 89620399243288) (lf 9003056039848619868208) (lf 114910844559501)) (node (lf 352271) (lf 100062001020956) (lf 352271) (lf 352271)) (node (lf 130306960629901) (lf 1071979316391034894) (lf 130306960629901) (lf 130306960629901)) (node (lf 1957999) (lf 747685508603494414) (lf 1957999) (lf 1957999))) (node (node (lf 10330573011789929414664) (lf 954870335600754742) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 134702322458773) (lf 774711503340535848) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 122608164323366) (lf 134704738771093) (lf 134704738771093)) (node (lf 16577781943) (lf 936852086518841364) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 90119) (lf 1908953) (lf 747687708834709540) (lf 90119)) (node (lf 84122774184073) (lf 107214598553654) (lf 84122774184073) (lf 84122774184073)) (node (lf 9002857884217955877012) (lf 7600869298665473605672) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9003002018649834406084) (lf 1071972720931880998) (lf 9003002018649834406084) (lf 9003002018649834406084))) (node (node (lf 40134926016521) (lf 3162407) (lf 1044942876427747396) (lf 40134926016521)) (node (lf 125905692598437) (lf 6346391609265000529936) (lf 125905692598437) (lf 125905692598437)) (node (lf 8523358239) (lf 837769590544482358) (lf 8523358239) (lf 8523358239)) (node (lf 2056395) (lf 1062965523690389572) (lf 2056395) (lf 2056395))) (node (node (lf 112709673787525) (lf 3228009) (lf 7674638259462424887334) (lf 112709673787525)) (node (lf 129205167038635) (lf 810731500105793560) (lf 129205167038635) (lf 129205167038635)) (node (lf 57729259970569) (lf 8456732768) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 936852085713534984) (lf 15369543845) (lf 15369543845))) (node (node (lf 6493974569610265067656) (lf 100059182293020) (lf 1044932977064607794) (lf 6493974569610265067656)) (node (lf 7449403407) (lf 102261024309276) (lf 7449403407) (lf 7449403407)) (node (lf 8707854107422429315212) (lf 950352989795991572) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449927759) (lf 882793497424855054) (lf 7449927759) (lf 7449927759)))) (node (node (node (lf 1335443) (lf 1711436585663037532) (lf 103365234393126) (lf 1335443)) (node (lf 3959660571) (lf 112163272884288) (lf 3959660571) (lf 3959660571)) (node (lf 135252212498582) (lf 92367432974376) (lf 135252212498582) (lf 135252212498582)) (node (lf 1777875) (lf 1071972721200316458) (lf 1777875) (lf 1777875))) (node (node (lf 110510650499205) (lf 3440961) (lf 7674593222366639472676) (lf 110510650499205)) (node (lf 127005875298439) (lf 7822239221555506102288) (lf 127005875298439) (lf 127005875298439)) (node (lf 614467) (lf 900822184887844922) (lf 614467) (lf 614467)) (node (lf 794719) (lf 7674476113383164837896) (lf 794719) (lf 794719))) (node (node (lf 113809185431691) (lf 3342709) (lf 8781713119864653971494) (lf 113809185431691)) (node (lf 59926672416781) (lf 83571205734424) (lf 59926672416781) (lf 59926672416781)) (node (lf 8560262142083443769540) (lf 950367282642059272) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 846758103201513484) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 46730922074131) (lf 819744752982736926) (lf 114361826410552) (lf 46730922074131)) (node (lf 11879653521) (lf 116556688949276) (lf 11879653521) (lf 11879653521)) (node (lf 8781650092566125297806) (lf 122607493185586) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906709713) (lf 7674638246268285353998) (lf 15906709713) (lf 15906709713)))) (node (node (node (lf 11074084997) (lf 3326217) (lf 1098971778305130538) (lf 11074084997)) (node (lf 88521357615247) (lf 109962102308936) (lf 88521357615247) (lf 88521357615247)) (node (lf 11511056563710483300376) (lf 918828887084367916) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 5973385289) (lf 1099000916437008432) (lf 5973385289) (lf 5973385289))) (node (node (lf 2885787659) (lf 3457357) (lf 7674638258362913259556) (lf 2885787659)) (node (lf 57727112241161) (lf 79173293703184) (lf 57727112241161) (lf 57727112241161)) (node (lf 125908377247941) (lf 954873077803057216) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 103364831543304) (lf 1892581) (lf 1892581))) (node (node (lf 26939175854089) (lf 13086752803) (lf 1071960076816597034) (lf 26939175854089)) (node (lf 130304007577765) (lf 927828389891653660) (lf 130304007577765) (lf 130304007577765)) (node (lf 15772246155) (lf 1004396184787566604) (lf 15772246155) (lf 15772246155)) (node (lf 1925227) (lf 6567779557548658819084) (lf 1925227) (lf 1925227))) (node (node (lf 810731505810817156) (lf 837761900606865448) (lf 1044949475376562256) (lf 810731505810817156)) (node (lf 133603213598867) (lf 819741997895434270) (lf 133603213598867) (lf 133603213598867)) (node (lf 14027448525) (lf 134155385176180) (lf 14027448525) (lf 14027448525)) (node (lf 16577880243) (lf 765699907515662356) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 10134560903) (lf 3424537) (lf 1071954578587369522) (lf 10134560903)) (node (lf 352291) (lf 13087260796) (lf 352291) (lf 352291)) (node (lf 1126002723126591642) (lf 837768495059386420) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1007691) (lf 130856044576824) (lf 1007691) (lf 1007691))) (node (node (lf 15944059559941) (lf 3391835) (lf 1098968476816965668) (lf 15944059559941)) (node (lf 128104447402121) (lf 7526983234382605828120) (lf 128104447402121) (lf 128104447402121)) (node (lf 98531217785703672605851654) (lf 8322285632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047258149) (lf 846767998537875464) (lf 7047258149) (lf 7047258149))) (node (node (lf 88520417992841) (lf 878301993096364056) (lf 882808892869345328) (lf 88520417992841)) (node (lf 3288686607) (lf 94564442800156) (lf 3288686607) (lf 3288686607)) (node (lf 112713566560397) (lf 1004396184921784334) (lf 112713566560397) (lf 112713566560397)) (node (lf 68726792478765) (lf 9002812825677532119052) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10268893319) (lf 98966986031156) (lf 10268893319) (lf 10268893319)) (node (lf 64324987297813) (lf 86869874835486) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728707) (lf 1071979317867429924) (lf 1728707) (lf 1728707)) (node (lf 16443547829) (lf 747678905762365460) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 1106053) (lf 8389615731) (lf 90170691354660) (lf 1106053)) (node (lf 119307280490633) (lf 107214866481210) (lf 119307280490633) (lf 119307280490633)) (node (lf 31339772796967) (lf 6863008542915004121128) (lf 31339772796967) (lf 31339772796967)) (node (lf 9003002017000365523092) (lf 950357389318963242) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 79791760605864921497911300) (lf 3211569) (lf 1062963872007028816) (lf 79791760605864921497911300)) (node (lf 125906229502117) (lf 6641584550441164013584) (lf 125906229502117) (lf 125906229502117)) (node (lf 483359) (lf 918834384642506806) (lf 483359) (lf 483359)) (node (lf 6510321749) (lf 1062965524495695952) (lf 6510321749) (lf 6510321749))) (node (node (lf 918813498284261508) (lf 3195245) (lf 8560090982201348735014) (lf 918813498284261508)) (node (lf 1053936882281627786) (lf 810731502253277208) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 99135754527523827993837576) (lf 1004380791356112904) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7047274535) (lf 7674728314962298044424) (lf 7047274535) (lf 7047274535))) (node (node (lf 7674638256168252850312) (lf 107214866432028) (lf 1071960077353467954) (lf 7674638256168252850312)) (node (lf 4362477613) (lf 113254932676636) (lf 4362477613) (lf 4362477613)) (node (lf 61028197556295) (lf 1044951121959649300) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040911055) (lf 1071944681774759950) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 872488965) (lf 3227907) (lf 1062940782262845478) (lf 872488965)) (node (lf 12550660251) (lf 10939531328) (lf 12550660251) (lf 12550660251)) (node (lf 31339772813337) (lf 927833888658145320) (lf 31339772813337) (lf 31339772813337)) (node (lf 1777815) (lf 122607358115888) (lf 1777815) (lf 1777815))) (node (node (lf 110511187435657) (lf 3178821) (lf 765702100364902436) (lf 110511187435657)) (node (lf 8486322021408760414342) (lf 837748703984304144) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1613893) (lf 102261024358458) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 846754804398145544) (lf 1827023) (lf 1827023))) (node (node (lf 113810124955787) (lf 3219847) (lf 9002803834970951778346) (lf 113810124955787)) (node (lf 97318390292645) (lf 918817895323631640) (lf 97318390292645) (lf 97318390292645)) (node (lf 8560262142083443769480) (lf 1044951121154342920) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1908967) (lf 792721504743063564) (lf 1908967) (lf 1908967))) (node (node (lf 46732801155093) (lf 878304192522305566) (lf 134153036005432) (lf 46732801155093)) (node (lf 92484965266054652776169490) (lf 6641584558137745408030) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 44535523156041) (lf 14161510560) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906513073) (lf 936826793187803150) (lf 15906513073) (lf 15906513073)))) (node (node (node (lf 13221601413) (lf 3326221) (lf 882802294725836848) (lf 13221601413)) (node (lf 999887088878043278) (lf 927853686511222860) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 103916399648939) (lf 94566322012204) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973286937) (lf 1062965522482430002) (lf 5973286937) (lf 5973286937))) (node (node (lf 10403029131) (lf 3457359) (lf 9002803831672416895012) (lf 10403029131)) (node (lf 31338833158153) (lf 810731499300290584) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172896167502018) (lf 927853678659469376) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1925351) (lf 1062937482117349384) (lf 1925351) (lf 1925351))) (node (node (lf 44531361882121) (lf 878288798419763216) (lf 9003056036550084984874) (lf 44531361882121)) (node (lf 103915460010125) (lf 810740295393411100) (lf 103915460010125) (lf 103915460010125)) (node (lf 59928551710733) (lf 122608164110348) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040960235) (lf 9002749775282748817420) (lf 16040960235) (lf 16040960235))) (node (node (lf 954862087049461892) (lf 107213659029544) (lf 1071986466303623276) (lf 954862087049461892)) (node (lf 8929061900174174208146) (lf 7379535385880762466334) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 14027448465) (lf 1004396186398179364) (lf 14027448465) (lf 14027448465)) (node (lf 68727329415253) (lf 103364831641620) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 11208351879) (lf 3440925) (lf 114359947362360) (lf 11208351879)) (node (lf 1400995) (lf 6715299469142098378768) (lf 1400995) (lf 1400995)) (node (lf 12685099180) (lf 927840484519837748) (lf 12685099180) (lf 12685099180)) (node (lf 1827037) (lf 114361826435152) (lf 1827037) (lf 1827037))) (node (node (lf 42333143932933) (lf 3440993) (lf 1062952877159186468) (lf 42333143932933)) (node (lf 128104984289417) (lf 6641584554839210524696) (lf 128104984289417) (lf 128104984289417)) (node (lf 15503843527) (lf 954873080621727816) (lf 15503843527) (lf 15503843527)) (node (lf 7852564549) (lf 7674611221371986198536) (lf 7852564549) (lf 7852564549))) (node (node (lf 114909770817679) (lf 89620398735384) (lf 1071960077219250224) (lf 114909770817679)) (node (lf 7449485351) (lf 927840484519739420) (lf 7449485351) (lf 7449485351)) (node (lf 114912724033677) (lf 122608164126734) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726093) (lf 882808890453426188) (lf 15906726093) (lf 15906726093))) (node (node (lf 10671546503) (lf 878304194132918326) (lf 10671546503) (lf 10671546503)) (node (lf 134702859460787) (lf 954849988864278558) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972254741) (lf 1004396186532397094) (lf 48933972254741) (lf 48933972254741)) (node (lf 8523800691) (lf 801722101290909716) (lf 8523800691) (lf 8523800691))))) (node (node (node (node (lf 1597573) (lf 16846315707) (lf 1044925284241702948) (lf 1597573)) (node (lf 972865490711134356) (lf 102265520914490) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 3691405351) (lf 819747497601056808) (lf 3691405351) (lf 3691405351)) (node (lf 729111) (lf 950367284923760682) (lf 729111) (lf 729111))) (node (node (lf 84122371432583) (lf 3195187) (lf 1071984265401319528) (lf 84122371432583)) (node (lf 8412490009117514285188) (lf 756683908678221840) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1040439) (lf 100063880151094) (lf 1040439) (lf 1040439)) (node (lf 6241820749) (lf 1071986468652433516) (lf 6241820749) (lf 6241820749))) (node (node (lf 918828891648401540) (lf 3162479) (lf 1044926379994841126) (lf 918828891648401540)) (node (lf 26941055131685) (lf 819738703521300504) (lf 26941055131685) (lf 26941055131685)) (node (lf 110514274869385) (lf 950350789967396872) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 9002947931467330224136) (lf 16577847527) (lf 16577847527))) (node (node (lf 82814444134824463330082835) (lf 116559171977244) (lf 8560226096787239862322) (lf 82814444134824463330082835)) (node (lf 4362477585) (lf 8456241180) (lf 4362477585) (lf 4362477585)) (node (lf 100949364644900102929432590) (lf 90170691674148) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040960209) (lf 8707601871202370748430) (lf 16040960209) (lf 16040960209)))) (node (node (node (lf 1409392645) (lf 3318163) (lf 801734202898137130) (lf 1409392645)) (node (lf 1279038238836817932) (lf 13087244352) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 35737953542185) (lf 810742495222071340) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827015) (lf 1004410480854859824) (lf 1827015) (lf 1827015))) (node (node (lf 7379382255801213173892) (lf 3293509) (lf 8560054952304818077732) (lf 7379382255801213173892)) (node (lf 31338833174565) (lf 954842291477413904) (lf 31338833174565) (lf 31338833174565)) (node (lf 97926681079912863791333380) (lf 918836586887086138) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1585320401457348696) (lf 666607515399782408) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 927820697673220230) (lf 3441021) (lf 9002812842170206535722) (lf 927820697673220230)) (node (lf 103915460059301) (lf 83571340443672) (lf 103915460059301) (lf 103915460059301)) (node (lf 7181295691) (lf 1071972718918615048) (lf 7181295691) (lf 7181295691)) (node (lf 15638257833) (lf 882793497290637324) (lf 15638257833) (lf 15638257833))) (node (node (lf 83418980840616371454885892) (lf 918841536971112478) (lf 1044949469739221048) (lf 83418980840616371454885892)) (node (lf 102816619602099) (lf 756691605259616286) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523123217) (lf 114359947386960) (lf 44535523123217) (lf 44535523123217)) (node (lf 1712305) (lf 1044938477173276686) (lf 1712305) (lf 1712305)))) (node (node (node (lf 7231862348606289805445) (lf 3522833) (lf 1071953479075741744) (lf 7231862348606289805445)) (node (lf 88521290481808) (lf 113262784921678) (lf 88521290481808) (lf 88521290481808)) (node (lf 138001394393259) (lf 918828890439909420) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777865) (lf 14161510456) (lf 1777865) (lf 1777865))) (node (node (lf 11476787339) (lf 3424597) (lf 8560090981101837107236) (lf 11476787339)) (node (lf 57728186064937) (lf 918817891967795224) (lf 57728186064937) (lf 57728186064937)) (node (lf 8412670172895966150788) (lf 112158642372672) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990891) (lf 6493992579054663139336) (lf 1990891) (lf 1990891))) (node (node (lf 10035389073414974177288) (lf 107212047908880) (lf 7231925414389403238448) (lf 10035389073414974177288)) (node (lf 6936768500368374268044) (lf 918826688060915740) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 59928551661581) (lf 1062965519932293132) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 846770197829599244) (lf 16846282987) (lf 16846282987))) (node (node (lf 2080579607) (lf 107213926957100) (lf 2080579607) (lf 2080579607)) (node (lf 31339638579221) (lf 837756400431480862) (lf 31339638579221) (lf 31339638579221)) (node (lf 14027399313) (lf 116009483042852) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 1062937482922655764) (lf 68727329169461) (lf 68727329169461)))) (node (node (node (lf 7305658333200028598407) (lf 3408159) (lf 134151156957240) (lf 7305658333200028598407)) (node (lf 24741763391493) (lf 810727101253779472) (lf 24741763391493) (lf 24741763391493)) (node (lf 532539) (lf 98964502741044) (lf 532539) (lf 532539)) (node (lf 1810587) (lf 127558315638888) (lf 1810587) (lf 1810587))) (node (node (lf 81000834017446539126980612) (lf 3539297) (lf 8560226089090658467876) (lf 81000834017446539126980612)) (node (lf 1044928033423917192) (lf 7527028270378879615000) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1646665) (lf 112158508318796) (lf 1646665) (lf 1646665)) (node (lf 16443580645) (lf 7674638242969750470664) (lf 16443580645) (lf 16443580645))) (node (node (lf 114908697043081) (lf 954870333587488792) (lf 8560226095687728234544) (lf 114908697043081)) (node (lf 352295) (lf 100059853537308) (lf 352295) (lf 352295)) (node (lf 130306960629957) (lf 1062965520066510862) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906676909) (lf 8781695091172493295628) (lf 15906676909) (lf 15906676909))) (node (node (lf 31337759301641) (lf 107214598045750) (lf 31337759301641) (lf 31337759301641)) (node (lf 103915996881045) (lf 86869875327006) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762089264516544363790356) (lf 122606687027238) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 2023655) (lf 103364025581588) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1597575) (lf 14020088513050675347548) (lf 765703206855852070) (lf 1597575)) (node (lf 1269787) (lf 102265521160250) (lf 1269787) (lf 1269787)) (node (lf 100617260679318) (lf 900812289283194920) (lf 100617260679318) (lf 100617260679318)) (node (lf 974919) (lf 1044951123436044330) (lf 974919) (lf 974919))) (node (node (lf 110511187370119) (lf 3277113) (lf 6494001601647080685604) (lf 110511187370119)) (node (lf 3691323431) (lf 6862999522521609830416) (lf 3691323431) (lf 3691323431)) (node (lf 175926222979120) (lf 927841587252805686) (lf 175926222979120) (lf 175926222979120)) (node (lf 6241755165) (lf 720652915320127496) (lf 6241755165) (lf 6241755165))) (node (node (lf 43432789811215) (lf 3178869) (lf 1062952877293404198) (lf 43432789811215)) (node (lf 59926403964965) (lf 918817891968090136) (lf 59926403964965) (lf 59926403964965)) (node (lf 119310502109321) (lf 116007603994632) (lf 119310502109321) (lf 119310502109321)) (node (lf 9076870068535266164902) (lf 846754804666581004) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12013723795) (lf 13087244316) (lf 9003056040948131495986) (lf 12013723795)) (node (lf 11215908654132547092496) (lf 112156629106716) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 113813078204559) (lf 116009886548010) (lf 113813078204559) (lf 113813078204559)) (node (lf 1958097) (lf 8781397854696597929998) (lf 1958097) (lf 1958097)))) (node (node (node (lf 4630683653) (lf 3178761) (lf 936842191719497770) (lf 4630683653)) (node (lf 1279072873654419468) (lf 13087260736) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 94298575369917379513745432) (lf 819749698637578284) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 1630359) (lf 1044957720908464176) (lf 1630359) (lf 1630359))) (node (node (lf 7379454317793767399556) (lf 3162443) (lf 6567833613938326896676) (lf 7379454317793767399556)) (node (lf 26940786663433) (lf 900799098767605776) (lf 26940786663433) (lf 26940786663433)) (node (lf 125907840344261) (lf 102263037886522) (lf 125907840344261) (lf 125907840344261)) (node (lf 827459) (lf 765699906710355976) (lf 827459) (lf 827459))) (node (node (lf 1187857) (lf 3383707) (lf 882808892466692138) (lf 1187857)) (node (lf 130304812884139) (lf 837756396002066460) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772262603) (lf 116009215295500) (lf 15772262603) (lf 15772262603)) (node (lf 1908937) (lf 1071944681640542220) (lf 1908937) (lf 1908937))) (node (node (lf 99516071190661) (lf 107212987940894) (lf 936856487249707076) (lf 99516071190661)) (node (lf 133603213615283) (lf 774706005782396958) (lf 133603213615283) (lf 133603213615283)) (node (lf 53331750395921) (lf 129756533358700) (lf 53331750395921) (lf 53331750395921)) (node (lf 16577896691) (lf 8781695092272004923406) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 2617319431) (lf 3293461) (lf 882803394237464626) (lf 2617319431)) (node (lf 88521290481808) (lf 116561319805012) (lf 88521290481808) (lf 88521290481808)) (node (lf 1126003273486450858) (lf 7379517383576880857140) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1007709) (lf 127557509644344) (lf 1007709) (lf 1007709))) (node (node (lf 7453250302387237781643) (lf 3424599) (lf 103365099323428) (lf 7453250302387237781643)) (node (lf 92919941079177) (lf 6641539518842936737816) (lf 92919941079177) (lf 92919941079177)) (node (lf 4899528711) (lf 113258154016832) (lf 4899528711) (lf 4899528711)) (node (lf 1876069) (lf 7674584199774221926408) (lf 1876069) (lf 1876069))) (node (node (lf 79724190736521) (lf 107212584484888) (lf 882802288551723056) (lf 79724190736521)) (node (lf 8707709974640019669132) (lf 92367432777756) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939107644646129676) (lf 950349690858405902) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15772246187) (lf 7674638245168773726220) (lf 15772246187) (lf 15772246187))) (node (node (lf 3691241495) (lf 837768497676632116) (lf 3691241495) (lf 3691241495)) (node (lf 64324987412501) (lf 927828389891932190) (lf 64324987412501) (lf 64324987412501)) (node (lf 680003) (lf 1044951123033391140) (lf 680003) (lf 680003)) (node (lf 13724936101521842143284) (lf 738671706507608084) (lf 13724936101521842143284) (lf 13724936101521842143284)))) (node (node (node (lf 22541666164741) (lf 3227941) (lf 129754989854828) (lf 22541666164741)) (node (lf 88255274414891845003001860) (lf 900799095143366672) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362526751) (lf 927840487741177908) (lf 4362526751) (lf 4362526751)) (node (lf 1826971) (lf 134154580099188) (lf 1826971) (lf 1826971))) (node (node (lf 95117487743115) (lf 3309923) (lf 9003083054849314373668) (lf 95117487743115)) (node (lf 3959791659) (lf 6715389545532692463640) (lf 3959791659) (lf 3959791659)) (node (lf 48933703852101) (lf 113258154164302) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906676933) (lf 103363220275208) (lf 15906676933) (lf 15906676933))) (node (node (lf 97317584773257) (lf 107212585287704) (lf 8781713125362212110384) (lf 97317584773257)) (node (lf 909355) (lf 100063880069148) (lf 909355) (lf 909355)) (node (lf 8707854109071898132676) (lf 116009215361044) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 69826438324303) (lf 765699907113009166) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10330573028832560988180) (lf 100066497658934) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 846776247694688404) (lf 6715425583125804515368) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134705007206597) (lf 950367284655325222) (lf 134705007206597) (lf 134705007206597)) (node (lf 2023669) (lf 1062952876085444628) (lf 2023669) (lf 2023669)))))))
set_option maxRecDepth 524288 in
private def p40350 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3c5c4188ea7006e49ac91d8f0f09461bbc2f992710976152c41b85571e261c043aa877aa4e31eec419c8b51066248c3ed526d906222cc787926d0e023c4c9378ea70b06155c9358c38a4df09ac026834f052549b6135829524d70cdc41b526584d61c1441b8f0707f20cdc14a525b80de0ab2919c92f111d486678a8eb101ae47c248fc7151e2120de77782911dee48641b3883700de3ac241bceef05223bdc135921906d20ab438d8f14906320dc418844907a609ac48f8f0124ca3bec9198f1707ca496a919c26b2465496e75c8051033a0a6c36583cea49f1684321491590762452426c92d110d20de1338eef24ae09a477d8267249e3bba418c3d305223bdc135925b10620c5414a82930e02013478983271d4d20c61e9925b04d620c4380829506a23c1a418d25b10623c5c42692571dde20dc78986e907a622cc78791eb1d4e0d3c78351eb818e155c9138302916709ac02a870705311db637484a30076155c25d87d70ed921364188f1707a609ac14980511d720f9478048379e260f4c13587470e9a3bbc92b91eb052520c678983d304d61c1414a8299005a013402a80511d4e3c3c75c88310e9a49aa418cf130dd6155c251876b1222244c41888371166213425d81b301f6031c935d2571ddd49a6486876a92031b1441d8900a4cf0c541488ef704d60044068829b1d4e1c041938f12a4b7496c77d9267062a3c04932c3d304d60f5c1ec8eb924ca3c5a933d25b1df60f4c148826b24ce3bbc90c82e11e023c441eb83d91e0e3ae478b80510e0a0a6c1a783511d4e3c4c06386e10e9a0c0c444882d121a1dac2a58557241a3c3a933cf0107a609ac1eb83d91e0e3ae478b833724cb0144382829aa4c712ac03885a10e3213d2930d2371ddd1d4e3a887530d19497e2c48eee923f495c48f8eee854f1b7401582a70dba00ac3fe925d83e6109a92dc91f1dde493c92bc3371e0d493e1e9826b249e1b243658f07089e0f3c0108310a49f0f4c135829b0022004c91b83cf0dae0c42923c04d1d4e00441488ef704d60c9c7838f13089e493a915c26b0e0a1f0c14d80130799247e148858986ca3bda148c26b248e16241e9829105ba48ac7744589a4ae496c16e8291123e1622926c2dd04d648bc14b86c70d92493292dc2dd0522491c135826704d23bbc77d922f052e1b1c36482ab076e0c32917c00f00220ab4367830e923f0b74148924704d6112448f8eef061a0c2c3648011052d247e225891e8523491c91d8f0f04d60a5414882928b133c042c4840d123f48bc77d45898b12491c92b82dd24763c3c92d922f1d723c5c2f986ef1df61eec1d78895105a247c3ed525ba4ae0b74923826b0e0a0a541fc8f06a4b31d5418743af832a0eba915c37724563bba92bd2471dd2495c777826b24570e141c1922aa4af0ddc7745255912a24b444d52538952015438384d2a4a312a402a870709a9493e3aa8310a493194c306523192061c9242fc83710bd48be1f58f06a45b24b444451dd8e1e1c922c4c5890f5a3c4a44bc92f112d162692485888a6309a4162840f0a6116262c48ea700a2491c135829305ba3ba48ee8eef245a04340bc8ecaa45b033491651dda48e09ac8ee85891d4e3186068830e8b131d8c028924704d603842c48eef24920a6c14992310d961bec383870505ba3c3c2c18f070aae48bc7808ee91df6103c9278c608a6314c400483b2a49f1fe4212862f10114936156924b80320c3a2c4c3210b1249261fb8f068b1303843b18051248e3c04135829b05261b2c37d87070e0a0b747878f170aae160c61c83d91df6476c3fc88090c5e109a2c1c5890ce6160a923c3431e0d49162a08584a4871964297524191d221323efc5ed0fbd48fe425923d925222ca238c7c3079d0a460288eb9009a3a9c0168011094609ac36486df0e021c141488f131e2e155c2f984bb115e20b4444830f1dde099c3a680c706420c0c22484711e0d48ee13580550e0e0a5a91cc91110ff24a443f52358dda00f41405231a4623ae491a8f00a46f113c783523587ae0f947838efb1e2e113c919c7050f860f3c009829aa463014414d86cb0e0a3c0478b83d91e0e3bec917c44f033a0f3a916c3791d6123f641888fd0d8948ae7588f1501ae48a63ad830ea44f1dac444892d1219489617083f91e223c5c37192238e1a1c9209dc93f10e904e609c80190275488606e868ca43f0364346521d81ae1d54189521b8e361d3c3c852199dd23bdc1b18eeea42f0b0415a8ee0a3ef1abc8fb4e3781a20ccc0864e359c6e38d432152158eba0c3a909c819102e1b72908d1e904a6483e116802a8a631c3c150452b8a6218ac295520d8952181438184d6a4171d643ab868ca413196410c52078cb2086a902c8ed0e5b24d446a472b8e5a1af43955203845a037a900c69504721ad48ffc86d23fb24d4476455b8a6a156a8fdc1c3043147e635784e90a7a17142d251f789d216a28fac53d0afd47ce7718ef1058a3be28f8c75b062547be43a893f10c547b632d821a843b234418884570d19084e10e862f0425234622a80db0621117e458892f11a1117622f868b08b947ae008830ea3d307ac1158252a3cf08bc12651e58d4e191434786b6a3c71a442df855aa3c31a4435385bf0d67193435951df819e034c34651dd8db61b24028829aa3b706741e651d984c609f28ebc04b021d) (ReplayFast.packedGroup 6 0x481a98ec0a3012e00aa98dc659042d4c662ee84b10be94c5e26d88dd927e237431248ab915a22aa467c91b119d4c560428200a62706b40ff53118a7a168a8f3c6b123cd182e0e1860aa61f0edc201530d87ca07f2985c5e90d194c262e785a8a60f06ac11d5305810a07f2981c6fb05294c06115802aa5ff192c2e086b4a5fb1a5495d52fba0d6420c1f19010a5f31a5432692bb03fe4bde47792f59256219a979c7f70fea1b72978c04b038e008408a52498bca4922977c38122dd4bae2f292eaa5db136432152eb8d46182a974d1a707c243aa973c5e50c15181e25e8606a5cb415c81a837b20414b8e2f28606a5c323d447943c9833a0f2296fc22704754b7611d92dba526219296cc1ef017f13b432140bd817a003c05f52d78fc61f9c36e52d5835a4a962ee92a4a5a70edc22e52d19026208a5fec3b708c12fe65fc8bfca59f196c10b52cd83e20932965c65b253d08b6116812504954a9e32485dd254d4b2649f893ca58f07a496052c58ff24b0e0f892c1876e108a95fc22f0d62479c23081eb03e20f325fcc48517f14af60f891e6a577193435b52b989d214ba95bc93512654ad649b88d70bf14ace47691e4a563236c47a893b10454abe07580851d3d4ab641191fd23c9235e49588d6a5571a6c954c5dd0c8a17e490291e4a54f17e40ff88d5126a2192952c5f911ae24ac437823aa547079410b52a190461adc8fed1fd12654a7e0f48216a53b17943f2920b0db94a6e3358822a5331f344115297a3fe08ea949c93510d94a2e406882290eb21d449f886aa4c31fe4212880900d21c54156524b83ca479a13ec04104f948de35184bd0c1148ce0689228910f023c443892d107d34b6136871d1a59249e3fb89268db71b5c36d81a1079d486636d86cf00d20ab278ac04b02293bbe068810c9113058c086458991123bdc2c483651ddd3c4e919887c8b1316244448ef704e20dcc1b892188b131624930444188161102424c715109116264448588822f036c34641138226004408b488991123bbc1bf87a11e29222691b88889dd31c6c3ad924b05613ae63aa830c91133c1c444846e9d633ac41c48f14888f111c23e8444923f09c49494889a52e3ba494c806f123e22247834ea78e2a0b9492d491f9e0209c410e8edf05660b4448f82ac91134a2c77783491d4e031c10e8edf00720d2c789874d0dda0c54780827104c609f443d887d125a24bc444889d0606112424484771d724a6c2388f1707c6110294dcf0107a6110275ccf01043a3b7c0ce8eb907c2110294cd28b1dde0df47585297a5160ddc777529580da190a949c19d07ea11c2948c87d125e2272947c7f9251b195c3a28808a5170cc4783528981ae0c3a943c4a30aae12ea942c68d23be159c08a48b791d222da941c5690afa1a32940c4eb0a5d49fe15d8ee8a4fb067402581c6a4f71c3c39452798af21a3293bc4ed0055497e25185f30971495e138801900420ac436883d0a44b030c0a180f2a41b19443214f0f80a618140e74d2d80ea0aba493c71d0c850a46029920c843b0a4410e925e907720ec49349079252241a695c233046200aa424c06f056120de0ce81c6905b24bc424482b9056003210ec2911dee3c0424e9257043a0a4477b882d01a2035c753818b1d62050c54d482d905a3ba441b82e124ae0a44135830f0eaa1d6c3dc4c6180de0c3c36782b0906308c4230482d85220dac77b421d85223bdc1358315043a1b243808f13064e0c6c7538c611ddd0876783831505223bdc4688eb9105a00b401b803f1d4e3c3c4188f130636087477748318af6489210ec26b1a5634b4068821d022920b618a88d11d720a4477b826b105a3c4c193831b1d4e3bbc02680d1053620c408a52678eba1a32418c3eb1df60fe478b80d104d634ac69688310be6499a418c54b1e261ba4068883104d634ac6969271248e499e787821d8af2159c10e875d0d1a1154185482d862a234475c883104d620b4753804d05360fe41f58f171df6499c912854b0af63c3c3779271248d48964688eb9009a09ac14d83f91e2e499c1fc8f1707d63bec3dd8837056620c4148877b0e9e3c543d28f1105f21b8c3ed922524eb24844978904a4cf17b42f98f0f09af12a42bd84d6a48f128c37785f3097520b618a88d11d720a4477b826b06323bbc3aa882d1e2e0fe4933830e91a309ac02883f7053520b618a82911dee0c64777826b0eaa23444188d2b1a5a20b414d83eb1df62254787877b248e49ce2bb85650d19491e3aa826b08ae0c3244ac315094649ca416c2911dee0c647778315106209ac0088055248e0c447878efb0892128c37785f304d21eec0ca83b5112a20b442d88af036e03c425d483790620a4477b826b106e0c5491d8f0f094649d414b8295005a01340288ea71d720c641938eef1e263c1c923875507f23bec78b92738ef61bbc2f99272a4eb20dc18a923b1e1e128c41882911dee1b7c38087051e263c5c193831b1d4e3bbc783804d24de03441fb83eb1d723bec08a85f3007e49ce2a59271097520de41b8f0690d324b444a483d840220f4434526d8d0e161242fc85f124949ae362890d125a23e2932c4a909ad2fee03a8642924724644914837a4ca3c5c1488ef704d634ac93683f71d723c0441b804d069e0a5c91d86fb1e1e3c442f982d724922fea41bd26d07d63bec1fb8eb924ca)) (q (ReplayFast.packedGroup 6 0xa62267c4a9099d135625484d48f9717a43e541a38bd6068a14ac26b05290a5e1358296852709ac14942af84da0aba158c26d05610c2e137830a855b09b415642ab84da0aaa154c26d0551183e2f2860e8c131794304460d8bca18322a4c4ad0a91134625484d089a712a426945a58d5e169227ac4ab09e90c4e1378312a73b09bc186431184de0c42187c26f061d169e35785a68b471abc2d145a98d5e16a22d5c6af0b553b7e10e8ede9df7162477d43cf84e20f3a1e8c27107a10f3613883cc879709c41e551db84e2476a9cdc1e923d90946358825084971ac4125424d8d620932127c6b1049d3a9e1368ea6a49b0cbc92651e98d6247a29ccc72105a614ac91d9014a72f195c39f880884a71ac412953958f1231229c9c4eb0c854e4612186690b25173627485cd0a5d4e3e00d81cca71b076c359c64d0d4e080497b86b2a71714f42c2483d907a23da9bdc04301693ade2d685d10b964dec623486d87ce3ada35bc4430ca617944368bf90886194c2f289d307a611cc9c386b70ff21ffc4008c3d085a41ac8d791a927163fdc306923b23494e2e10581c11dfe0a4c16990dea70f07940f48bbd12674a9461e46b78d6e110c32985e5256a24cc62452b58d5e13a43214933888617943298c4d0d6e313c1e98473256a1a844998bbd04ba08840578219034a08ec43888f512764cf2499c4430bca194c62686b7189e0f4c23992b50d4e1a8412a8a9b0b721ae4476893512664cf66289329901a208c39f92bb8f9a202295acdb123da190c057851909d22a6c83d85b918911ade22186530bca1adc436cc370fd2070c306923b080a102423783b710d922f639085128d6f1adc436cc3d092e314235bc3d308e6313c6268c450c961a8435386b711da24d4499886d0886194c2f289d317f21fe40f492b5117a2ef412e82210476069410c80a305264694411880d18a146961f283e721bd22f632586a70d6e23bc49588bd11da24d449986b104aa190c54d84d90b82021c2888c510e4220348d252b583d21fe41e98473189e110c32985e50d42274c4eb8db1265247b432181a503760704035823b005602e4110822d17794a9624c8c50a4c3085c10d81bb263908b6358822ca49707c421151a5a532202242bc7d710ad24f6353843526792356110823a888731346278c4b0886191435086a70cae1adc476893512661cfc628880d270e1f349bb4867823203ac0ab44439896177462786a117f2311432384430c5a18bc32d8b01189a06b404486a7257623b44778935125621b446a88670bf207ec3eb8435186e30f446d92c11881236e35092de8887110c62548c98fae4a92456c93b11ea232242bc5dd0d424ad22fbc8db1275110e6228c4d08862fe404481ad0d4e191c2ee8c4f0d424aec47688ef126a24ac43688d510ce17e42fb81fb0f9a12bc2588435188e30f43fc88090f4a1ec42c180e1047d110e62686a7188a191c2ee8c4f0d421adc47588ed127e24d4472886d1266215c2378c41044e204c336823b1046209411e81a5036617cc3e687d30e96153c61b876b121e1024497923b113a4694244844290af31446268bf9188a2c043238c4f0d421a9c35b88f7115a215c477892b117a23b449a893311d624fc49e880d24964e243e687d7186e49849c586a70d620794117825515361704043931105ae056c08c8252a4c3274c9308c3d09324dfc5de5389901a4e1e3508822a497313c4068c4d188a191c35086a70d6e23bc49588bd11d624fc49e93870f9a1f5c61b924b27124e2e5de8499187a4b1e3fc92c6a7131a9c6228bf90d62095454d85c1010e4c44390937790121fe49bb53118c8e144428984d90c3e136c25888291892311c3be85c72621492e4e98dab24c230f424c924b177949860f483b724c2086a9c3cc4f101a313432386a125431a9c9505385926a24cc411538383d2086295ac82303664ad297ec6a725f94e06092812900554a9635092a4a6ff07948f3537d8d4e1ada9bdc55b18914de696e81faa6ef125c61e53758d3606b496f53738b6a4d72981c26b26054dc60d292e6a6df24ac45e536da5ee07ea9b5c8f725be21ce4568872a6d310ec61b534ba6962a6a9b3c10700554d962ee85f6a6c703ac11e536187262fe2953c1ad254d4d7e3408642a6bb136c288535b84d61002952c1b325494d262009349080520d600688e9106948a61379228a6b31bd436e535783ae07fa9aac2b520954d4e11985410d194d46302852aa69f069411d534d8bba06942fc534b988e044c07585bf1e714d26028829691b723d446d5347915a215a465c93f11954966021810c840709bc92c41fb8406185c0fd53458cd6197c11d48a7a5ea229a9a1c5b90d2a1a9c29a934310a2214c49f891b119623c42c986130d69181e2f28606a68703ac2d98158a46f179491b534191ee22ac24f48f391e623d44549338a67f03ac11f533d83b64be2989c64926254cee0f286b104aa092c10d8217024a4cea8f9d10905b647ca99dc1b926394ce61c9849ea66f172c8fb5335835a08ea305c5e50c154cce35081ab260e4b6c0ff41bd838a06f401553318d6207c41178252a65f089c983532d8a7a1a32210c6890b0d107e20f864108414cae43888f512754ca60f493278caa085a992c6750cee118295ec6b125794c8e1cb849ea643195497552cd8cee19bc966531f815e) (q (ReplayFast.packedGroup 6 0x1d14296938d8c7a2022984cb63160206b434d8649046a4c249b2872d11da4da635a8c4ca61312bc25892f918894c1e2ea8c4d00f22d8c5808c4b035a1a6c32485dd046a1a9c9cf825b11d623b4477872d25ea4d9425792f9188a13ec98380e102c224741138c41266230f40ed9313082a2372983cb63160206b4324869b273e23b43969365046a01e425792f9188a13ec5b18b010d364e7c47588cb04b608d475883a703153ac608c812d18923ac42cb52f98e8a14aa943cc4b046a2c042579365035e30dc94382fb0e8a1be4267528785160a249325201905e212a848d25305f51ace3fc8808846b2d8c2218653046a2a6c84886b30b5a31342e0934b0b72311425e8c490e7e3c0627485268d6742445fc8b01046a2a6c0418b63189e1a8422185e50ca648043598c45017a3c04623811301d63a7a780c64f0d46171c6268c49273e136c477936f25ea14342578f008d672a6c041873f0ba231346238113273e38e407588f7187a3a7c79d8d41268e1fe428c815d0d66190a900d09117f22c0411a8a9b01062d8c62786a108863b2c62680bd273e4d2c97b9286a123098411acb0116c6424462282350b5a313c3508c4d273e173c62484db0baa311c29a88eb11963ac42c8423597f22c048488c4501122d8c62786a10886194c62692010b6a16ec6248c470d4614f411a85811e0218240708865034a4a4c11f4235846a2d8c2218c4d2122311490085b5189216ec623853d17f22c04044923b09924be405d92ff80ca01ac2d252f99d763b1416882c91d9a1ecc7605271834a4baa900c23516c6110c6268bf9160242446228089189e1a842f286531b763b2c71c8c3d0ff24a7405d804500924be47e9423596024244622864f17f202245b18c4f0d42110c11a85ad02de173c6248c4d04b6136c9cf88ef26de4bd428684af1e0219dc71c8c3d03e2094a758c78918a138e621a938c846b08d45fc8b01212231140448b63189e110c6288c4d04b6203497e85b50b7623ac4778c49188e4b2497a812d0d4614f478085a70b4a13243be84f11c7108d65809091188a2fe4758816702e605fc11a4f018ca64b8c9388608846b2c043278bf901122d8c62786a10886194c6288c4d04b620349cf88eb11da23bc96492b726de4bd478085110a1a12bc9008c47046a0b5c0fd81a525f306ac30692d98fd230da900c6a30b0648049714f0189b2187c26d882918921df42d44eb181123b7c7588f110f663c041648ef69d633b7c1668ef702da1e8475852d581760114024860ca55301140248608a53b07cc930c06b0c85484626392e2a123175c84846b385ae074c3595091a4222d8c58084430ca61cfc9308079189a2fe497e8c5111de4bd49438c47212216c462484e90a4e48ec954929d02d21e848fb52a9a552405c956c2c920e14aa616682d7201d4a76829900b245f0b448255091a4c2029c03c8bf9211a48bc82881690f4242448fb9394a45f0b3416b901503f60a5c91d8705245d4a1e32992370c0e49c60d287e926d207ea930cc4d17f214ac2e684bd1892311c2d88ecb27324232908c5d7242148d63e6922f834a183290bc4eb0db948465b18c4f0d42110c3298b010e7e313412d8c5125fa203447588ed11964b2495b91eb02ce05fc04d80a71c721df43dc8763104938e64e989d710521fcc49081f1187908d697e88ed256e23ac3538c4f0d423d7c71c882522d2153c237866d266208d449e8c3ca4031f343b1881ea3d714bc29585cd09b212f46248c470a6a16c43c485909dd307b4015489587b2225275cc7e1253931863549390927f195493049358dd647aa497c693255924b635392f892571a6c96a492987b249c2490c6b124212476353920092371a3c95449198d424c1a48bc6af2611243e35392fe84fb1bcc13e490b8d624b6247fc26f18c123ee1378eb891f31bac94348f584de3ba21d7c2bf242d09a613483ae91d309bc917430d84da0c32473c26324691aee32a91fa8d731a9c35d43b384d20eca1d8c26907610ed613483b48607099c18144b7894612da25cc4a3097112ee25184ba84f7098c13d428184c60a022c9c6a90b2517e62ee85f88beb17742fa46ad8d4e1ae2121c6ad048520a635588288b331aa42cc45978d52165a2c8c6a90b211656354859484ff098c13f427984c609e242ac8f510a921c647a8870905f24a441748439252210a461c92f118523964978920916324bc458487d925e21f2463c92f121d231648d88c6911b246c44648539236214a3dec92b0f7922ee49588ba913324ac44c48c1926a2302451c9351189222e49a888a8cdb24fc3364197927e065a450c93f114120e6451883891c7228c48548b9914622e2273c8e909cd234e47488d2908b23a4422489f9232227a42ec91910b91b1649686c48a7724b429d482b925a20aa470c92d122d1ef648e87bc8d8b23e436248df91fe1b12461c8fb0d8919b6472866c9183239c336462591c2189245fc8e30c4922ee46f86248a7722fc29d4859918214ea41cc8c30a75139e45d84e6832f21640cb400d90720032417c82f00190a86387826584ca0a829cfc64d0d6b1a9c35a46078ca21a8c30343c984e20f22923c03f248d21261368848a51309bc944525b84da496a919c26f24654876137921c88e309c4238522b87e648aa90ac26f242947c613791f0853709ac14d429984d6) (ReplayFast.packedGroup 6 0x188c0fe5301989a1a4c2858c4900fa08d43a08601188a16ec623853d074e16b44e989d704b604b40c585a5020e18fc2788920a5f3195c3a285cc9b6f01f411a8b010e82180462285bb188e24de5b188d9835a312c35192d88c0302c432b85cc8a172c04326807d0b5a08d42da85b1188a311c05892f926d212bc625850b26ca156639688ed26f9142e11a80b100fa16b49b493b8882b12c49b28559118a23620ead3650e5a039647686b4810307ac015407d96023134326841503aa08d44e989d70a16180447792f500fa01e404c80a502d607f40e981d7177a08b4980824a80fb31342858b6316021804476929303aa01f40ed81d7187a2ef495e930680fb3134285893718962d8c34a8b010c9a105430088ef25ea23b494988eb1196075411a81fd03fe36dc5de85d500fa175c62280810fd21814239874120f2141c83e40818ca6313c6228c4711b6310411787410b9e2024624864109b614d49d5824a80fb311c329841503aa08d41598b0113aa274462788db18824af461e842f186e1fa430685d7188a494c040807d1f8609e443d823f04760394111882aa1234d144114db796c62c0430088eb027619340ea82350442090c48e811901c20e9c0c34937846a2c0432684150c0223b43968b630d2a17e43e69365095e4e4462284b10baa311a300c64d0d71142e62681a51602193420a823516c648040d681ab11de312c61b936f0ca64b643f486a30c1a12bc3a085d70b9e0e9c622925318920bec26d80790a1913f649b8822882b4f0c0ea8fd3276e312c5808c4d0c9a08d44e989d716c61a5490088ed11de4a4c97a84151d9607f404c81d303b6075c61e8bbd257a08b462081bd265e30da20ac1d5189a2c0432693c327624edc6258fd316c607dc90088eb027601e49de8bbd11de4dbc47692930ca636dc3538235189e236c62092bd187a10bc61b87e92122311427e8601210a13ec20a88dc89fb194c3f49091188a36dc97184af09fa237428587ed0e42202227ecc450fd2194c27e9399211a1cf49d053c3846a075458093b103f2069476580b1188a02949db8c4b189a19341598653189e1a4c35a88ef26de2d8c96c81ab0d4630dc3f4860d095e494c269850d0a26405436f84dd04f64f0644288e30e494efe38184d2a76f31349df93b70d1e2c0432681d5046a274c4eb8ecb0d6a3f4c04c80a511de4bd40fe81d303ae2ef4116802b033609329dfd3b7189a1a3c2ee8b010c9a1a9c9d881d5046a01e40fb86b511d623b409d92930e5a4d9425792f9188a13ec46e8b63277a2ef420acc4f11b6310495e841518794ef6110891d0486038408c8188a77714f42d153b998964ede58081ad16c53c4e8ec8f13073d4ed629a8592a7671ad490285f8a763075483753af83d6068a9d6c71b05614eae08c8592a75320d446f53a78df2134a9d1c6a125a14e7e0b380a512414976151925ca71b0154383829aa61314d42c8528787e20b8421241d583aa3132758d293123107567588185030205bc0ea928716c62c04326920104b623b4477929326de4bd49c6930903f94e363298235160206940d592d9186e1a8c3f4860d095e175c62292530a261c8417d52018d2a4e7a758ceb1189947ae1db841e9d632d8c90081d5160219349cf825b11d623b447788cb25264bd48f581fd0c423ac498451eb96022d8c9439201273e23bc9b7864d03aa194c11a81a503564b6461b86730d461fa430684af21223114929850d080a136426d85891892059c2d2509181621d149c6852e83ab31345b1928703aa0614848816f00f2194c11a8b010d2a19349cf825b11d623b447788cb25264bd48f5930903fe1d042eb85cf05f6311462484db274630dc3f4828b2742202433b864104a54e8697192e7038a134a984cb0103b64c2461e51eb8baa07528e9c809095e1c84285509180f2194c11a8b01034a06ac96c8c370d461fa430687410bae42420eacb01189a19340ea4e4da74a4b8a0eac1d516c64a1c90080790ca608d4580939f11d6232c9d08741074e39340fb81db187a1fe47fc82fb101201443f487e50535393611a83a70e822d8c94381d504b62c04900939f11d6232c9d088ef25ea01e40ff82fb23d631149298e4d09f613f48e94e4da4024e7c476929311d6232c3538653274630dc3f488091c9a18328f5c65323d631429d2c05309a54e8603c8653046a2c040d281ab186e1fa43068741074e0bec62891eb24a507565b19287240201e411a8b0126d2311432781d4a4031a8462741d5989a2c0411a928700f24da4622808100fa2d8c35192d90a9604fc4ea89d1273e096c47588cb27324e840fb81db03aa30f475893311f5e3104113891d0186480407b53a1846a4a1c9b48c4516c6096c9cc8b01273e23bc97a936f11da4a4c47588cb0d464b6432981ff274630dc3f492e3095e142c39083a727420bea9d1c42f265e30f46208eb126614e8635386530fd24bac4048e4d87e21fb43fc88dd187a1034726539989b2136c624812d272b14f42d25369897a4be296cc653034a06ac96c92e6a50f31349438b631602312c0d6869b0c924e7c12d88eb11da23bc465929325ea07f431081db187a3ac4984d331260f310446d8c4ea50f2d8c5808c4b0d36192403c9307188e4c240c29369188e2c0462581ad0d36192411a88ed0e5a4d942fc928709621f3462293918cae)))) (q (q (ReplayFast.packedGroup 6 0x6aca0b52b3810607ea0e8d2932565072e0e88013039524762df80eb123950be0d6892ca85b195c39f8526a8571c5415854298baa062aa13c3c3076e1faa20ac6470829509645c800ca8470134086542181ae00aa42cc8fd10b123fe06b88fea83f203442b541d835a1a6c110941ba52e4bf2a0cd1ff25f9505e21781fea82b034418754138b8e169a9bdc06926f550460249264a81f12b4346540d8246090aa05c08702b550260e98422a7d71a3c35a53878716057291fc11d02b5480638986f70db931463af80dd061d313e3808c4d809a0a6a623c6fd0e9e1b72622c8df116e12da620d23f096d2ef608f824296c70a5c00782ac9537020c71c49d7917222124e9c6ff09a51ade27a864288874804121407d988e01f42218655189a274c4eb8c4f0d261adc9c38c450c962d8ca0480ad0152027454d85c126fa23b494992b718a2085c0d281c30376236c239802b188241ec119934511aa1ec44118bbd0f9a4faaa04cc4d188e313c03e8443270e2d8c622864b0d261954109821b034a07945de940791aa4fc68ff937ca70f1adc623807d088619543a180b30426481c31f86410a5a4dde3028808a697079c05c533d819a0432623cc47189d31469c3807c988f31343498c47188a192c9be88ed256e1adc03e84430caa1d04628880d25324dda623c6b700fa02cc3a18c4d0d26110c32a93f116c64d2c62393e9034a501c949887111da24ec356933d0b5a18f4297540780fa235411f8bbd01d6095454d540583d2086aa01c4e90b455006116893ea7ff02740f38214a7fb23b4848d293256e42422aec6670ab94f5e04e81e727d14c4629a866ca5db1fd43e552a5809e1342951c641042d49a63448584a3eb013c38184d49897136c98444f9a5da1442221cc4d088613e2624c68f0c8a16ec25881d48ab315642fc4c3d89aa1bfc2c2444380fa196c62591e511da1cb4625868f034a19142fc87cd16c6110c3a0937718a1275603782b089f313e403e865b259630f495292a31779274609085929267171c8fa44f989f2313a46cc6c524d1219e3a5866c89f3313446c8c4512662a6c2e08c4b23ca23dc9a388ef26de23ac964864500fa274c4eb86b705661d045b1825d03ca4fa403c809d0152314427c8c49188e219c49044f98d6217048f288ef26de23ac96486a7101a4c4440684b3096a01f40f2865b0b82479447b934711d64b24476868f0c8a177435389d513a627444eb84f9124204640ab80e3270a1f3440487ed0ff223744148c3d03c20774386882b2461312628684d90c3e136c62485c70a7a168c628877d27ad1ade35b807c926701f412a8b63177a110c03e80ad00fa4fa40f489328d6f1adc5b153fb815a086a9fcc21f04a54fd61e187caa7e718ac31f8218907320e400653ed8e7a1b729f4c65b04314ee63839264a697196431f81e50a5e175c12e533d80fa196499e533f8c82086a980c8cf11e14b660f2821aa40318842c94eb78b624c2261bc4af0a5923666268c4b16c6110c03e80b30d1e19143a2937d11da1cb446c81a50bf24d943e684af27212c063fa83ca91b34c04904423580d20bca03ecc4f16022d8c03e8a9b189a19349fa920111de4bd4476929327723adc6228085046a236c0fe8c4103b64fca11acb0100fa2a6c5b18c4d188a02149f48c4b0ca608d43a0920111ee4d1c9dc88d903564b64623934b186e19cc07585d90fd2055c404879f023218f42d54eb796022d8c03e8a9b189a19349fa920111da228c94986951d6e4fb499f8c469d6f4fa4625865316c6313434a93b900fa2a6c58081a511b206ac623934b186e03ac3f48eb7095e18329f6cb0116c6313490088ed27d2312c9f68606a7e7075c9f98c3ca7db1f3495b929316c6313434a8b0111b242429f4cb63160206b462686950c9a313c9fa920111da4a4c39688db0bf231049f6822f27d22ef29f6d3e927da2ef29fbc04f09a54fd62d693b900fa2a6c34985c10b7e16e46228c47189213a429e8c510b4620343be937d11d64b2441487f30936124461e8c4127e74af45de53f18ba24da29f7c0cd02214fb69dc82350f9a1d049f5862f04994fae404864104994ec62e593b0a7d3126c62853e7a6de1432980c6570c7e1904296930110114f9634c81af0fae17e29f1c6870b0d4f8602480b6a7bf046412953dd80ca02da9edc0b727b3006c0e340bf80da02fa9a6c7cd26994f5e4068828a7ab01240218582a7a7012c08653d18a7e1b729e7c66710514f3636e93cb8a861e342d153c988b61a329e3c22f04a54f1602280b6a78700840e353bd81ae48a29dcc07d04c14ede310850ca6e31f349b853b189d21692980c7cd26014eae2a08580a733136c2c948c38e4a230c482530780921342980c4af0be9481629f868ca3df033408a4ee983e63ba26dbc1d70442090a49bd2050be9180634a937d0442142e475813b048501f6627823500fa31342d68b010d2636dc2858079016231142da85bb1892311c29e893716c61a4c3269307023204b45de81d7044207f48f782428a1708d403e83a70e8216b45808191031e038408c850b189218040968c45177a16ec0eb8c4716c62364110823910eb21d412152f981624be26dbcc4d0d262c04326807d0b5a08d42858c491b6e1d043008c450b76311c29e930100f2059c983c5a70efa3144406937d11d623bc96492f51052) (q (ReplayFast.packedGroup 6 0xc0caac951d891e12445f3521b85c6391e0348e2d8e360ab26f7c6af0d6205a409c4d359a8e37bc7218d351b8238a6358817f04b937be1bb8d471bde031c1e983152a3e220c92080390c6e18e431d86b10c520d2c68e8e2901ee152c6d2825b04ba028c05781811c7a154c4e98e3487630f4c1fd83ed1c5e391c716844b081a1eec1d84e298d62381609f825d1b4937be6f7833f069638326f7ce43066238926a3c37704e603841c583651a860d6c1b98e972a5e0dac7024d43867e350c1b98e289a871abc90d836b1bdd0ddea9f95372a3a35241988d4706fa34f435786b106ee0dfc09c8d431ab20e84a90553faa3a54dc35786b106920cf4706837d06ee35a4a9f8df0aa3b54dca8e95570d5e1ac41b2837106d65502aacc6b1090a120c23b8bd8aaaf0d946a3551d867a555ca8e8d58aaaf54bc1b58d42aaab017c13255538a121c9aaa8c6b1090a120c5dc554f9c520d9c6be554d827e04e2aa5c6af0d62019409e5549893a3962aa3c6e70e1a522c13d55458e1a1c9aaa1c6af0d620da41b783752a8337bc6b3953f80de033409e553d827e043aa9dc605289954761b783751a86547469e55378cfe19f4a998461076e54daa9cd52f05e554dea9b95390936120c64c5539aa6e1ac45e58485178d54de3588497092a11f45f35533aa6654dca9c8483196554e624d9537aa661ac4a9acbd9090a2f32a99c491091e1ac423b8be6981f1ac45d98c0f183954c61c28df12a3a0e246b4552f8d5e54963ad9524aa5b035c8f84c0f8932303a11cc2210d2a08e2a95c21904b554a609f825caa4f1ac412e54f38fd253ca9f5c64527d5549638d8790aa4715446144a9780ca04d2549c6af152e2a542d88a92aa431c6c92d551f807209e2a8ec6af0d62454606b806f027939868a88e611c5e0b346ec518187c243ca8a8d1511c7e0b446e8515185920b5c6f0512fa2a244bc1bf9180a37b439c8de82cd22c945461b2837322a1546e16682d31de1546632b865b0175545e01991d8aa2b01d403785a4a4731bb4a8892390ed5544e38686e72916544601c91d88d83147492946bd8d7a1b043b5550f811e543645c8846aa1706ac21d892ca30b136c2da85929ff31f0c1e64fe39fc63fe487083db230952be021815f295d3fce1f083d7217d3f8e7f18ff307c243527f1c3d507ae3f8aa84c067040e5392a83c78f09de168aa82c6a30a7a171c3ba84c70afd540e0979202aa03148437c804909a953ce32d81c325d653cc30654ff8c9616d435a54fd86ea0e1c88354fb8c961ae24a1c5cf074a1ee24a0c9411286233c97085910c261ad2a7cc6550146070410a54f79eba430c194916ca9eb4e7418980d106c11cf639e8808a9e71fe40f494f190120864a77c0490df2148426954ed8672013408a54eb82e606042c04ee1a9d6438c85482c31dc153aea7582b7059e3baaa75cf030572445aa5ec01500460432771cee3059a0b0416c8ed49dc752f416982bb1dc552f6a5e8ed6a9d343b47b9832322d5539e766902d0572405aa72c0450175538e0ed942ea9c310240ce83d0a9bf537ca658f57063e3d22a65c3212995537e7ba90ef063a4512a6ec3212391536e008802103915366007801b0391535e0128017022953563808296a76719149d954d3a68e23daa68c0eb02b9533e3828294a99b43ac7b8832322d1532e19490b0a993013414954c7a3be4f4aa62d293046d530e8ff823c81cb4a4c07254c18eb64e72a5fc31f1fad52f6163909ea9775064997518985d20a4a7fac021039d3fbe8ef938102193f767f78ff521ba0f947ee4ff587c60f847fa4fefa3123fbc1f390d093ab1c0414a46618096073a11fc71b13a908de11b8661047d197632e86b4a9731d0ca1b54b78d221ad2a5ac131296704bc01554b1809e52be066810ea95b04640e9824aa957242439354a980a2015430454a5a5c6529497354a7a5ce4b8c0ce94a580a6071aa51c6750cee118aa50c5d7293f1d0c297549d8bae494aa4dc927056152668f4949704a6248434484f10b49525e31f81ef0b4a52562a2802aa92716a42d3863f0d12094a91bc651246d52461b69030a703012c0278608a41f51f49c0947d04a2093c0f7920e814b029404c802aa8930134a24548f819a04daa46c64d26f9522e393948991c62212a43c8a301c95216343857ea90708bc12754818c5e18fc296547f89e204ac2d2545b8162516aa3ec22b03d60932a3dc7d7123515663478558a8f3275c25b53af84564ebaa3bc727011e51d64228908a8e7076ca18547184561a32a37c1db125951b6021810ea8d716c4a34c5350b293c9e0788f26a8cf0e447ae54658f920f32040c1ef0101518e3c48f8ea62f1aa498b52a78d36076c95352b1a56217e2a30c87f1095517e3b48824a8bb0d5c90e8360a8b71d0c2eb852aa8ab5154a2e945b2251517618b83231ead516e18e8f5ca8ab430ca2a90b0a8b30c5c1929144a8af0c7c8b6545586323d229c7c00f271d514e02894518e0a0a6aa27c4950912125c5ec544d80a64992a25c68f0bf150fea1f9082a8931c041a9829aa88f04b412541ff83b607faa22c4b126c917de2fb928aa8871f1c8ed544188c2485422e543fa0ba0f7480843418682080aa1ec3070db950ee11386a1047950e678c8eab029a3e02a1bc4e90b9614baa1ac0b303d2481aa19c42f266550c60d5892ca82f) (ReplayFast.packedGroup 6 0xca46898d9905d248ec6d584230b0e10345bc4a6f866a18e431d866f0c5211bc690844f1b4e1eb46e083291b320fe41fb8dab0846085c6c092e7081a2a9c53c81ad14dd348633f867d1b42119c18e83eb1b31347624e8daa950f0cd43588a87090e2a72629cdb51a8219ec31b866f0c521ecc3d687b71b7a149c6e085871b7614042ab8c5297fb2ff469882cb1bc12ff61668bfc9a2b348468a8dd1059e347268ac2d505923452690ce2f1bb20b2c6904e5984ba05cc10c4e3f9ba234741698e3e9bfb1c54157448b89162f9a6f3c493190d349638a8069055d0cd619a84692a650cd619a838b1a492ff616c8d14866b0cd45fe9532866b0cd490e82b31cb2377415b82d1059e379c6fe521d9c6619fc33e832f08c654ca6b8c71b0555349619a8e331a4a35c472c4e9380de0aa2746c49b196539de3a4876a9c7b1ac471e84850922126c24b8bcd17fa2f1a71ec6b11c7a2f9caac847d17fa2f2a71ec6af0906048c66f4df78d62096a5fec67f0cfa2ff26f8c0450171303e38a8c0e9b9739846e58df71c5e0adc1678df09b9739841598dd11bb20af416a8dcb1a8634526fbc2b3056a0b241658df71a8634826f8c2b31cc237c46a18d1c9c0b01a41564de785560aa438a80691a61373e03482a89b3b550caa74d71857a37f2692c2b31c66396416a82d71a4a39dc6a1c0691a731c541564d3586d2370a5d8c05b011d27160a0881f80b6022a37ac6b10dea1ac440f49a58dea207e5dc849518311bd624d849717610ec609f8258866b0ec419a86f506ef5524719433587620cd41bb83a12a4e36c21bbc67f0cfa0ec42318d34866b0cd41d29526866b0cd44d28377062a366440f87a11b85207e6e0874913891bd669c83a31a72207c4d283b106ee038435786b106c20d5c6b886f51b9e007c012813d1a8535c66d28de7076e35c41b583711b86367411f8d5c9bcf48741b88d5c8deb1d5413886b12a4e096c05682f105f61bd438a86dd07760efc92b83129a8735c46a14dcf8f2654e26b8c3732a61350e6be83711c89343e24d8c26903f343c40f8d39984e1ac424d8bb4903f343c69c881f152f126c674481f9a1e207c6758d0f0d5e207c66f83b106ee03844d28a972a4e0e841ab826f06c21d543498a3f07fe10040d287cd0fd24b5c672873727660bec2da80b11999207e1d8837701c2269454b952707420d843b18d0f1a86203434987a508020bec3e687e90162207c49d92e126fa47946b3c64b198d350e68786af1ace350c66e4d679a1e26941d8868f08021fa46714d4387620ddc07089a5152e549c1d083611a1e0ffc20081a50f9a1fa46718779276616c466a4d3987620ddc07089a5152e549c1d083610ec6343c35786b117ce2f8c5ef8be5101a1a4c69c88ed256e207c3e684009a731ab4a7f91e50b5a16c45ed8be117ba02c49b44d0f876219fc33e84612ab12f16243848108f62f1254bc3b11b6127163db92390aaa36ea4d2ca97076219fc33e8463152e0a0c146826b07621ac41828d3907e20ef41db8db104b609746a181f5027e00ac68789c5093226926a1c63b0d6218a412d825d012e086269cc67f0cfa1182607c2ad003e1b7254bc2831a690ec631c863b0d6211a41d8828307d62a5c2118c0f08f211ec5dc4a9382ce08621d8c46907622a4c69c8d431ba1351e24c848d1799350e1b2837306d6373c6f3952f1b9534e635786b102720e8469ad559152d2a4e1d88d351ac22a4c198837d1b9d2a4e5498d3588d20a0c1f58a970d6234d45dc847b176534d654b863b0c7211e42118c0e9a1f18ec3148a9915f6273c98e8218952f1ac45da8c270926306a549c3b11ac20dc46e843b186ee038418a83d304e600e4a8f8883108a2a5c68783b115260d6c3b18d471a7235a2549c3b11a1e2a5c1e9831506ee547c4418845248200e435786b1069634d406383a504ba357402d8141011e03dc27b854b0bb20e8c5498dba9a6b0c543578e251ace030c02d814101ee023c2a5855509ee38741d285d887631abc3588d351a1e2a5c18a837704e603841ad83b106ca350a69ac3a502710ec603c83d32a3e21ec434863b0d6218a470683b12a563692687ca9707a60c541bb951f10f6213423483311a1e34d269cc6b100b6050404581f504b63692245c48b196534d635786b1289e54c4722875b0f2254bc38595551be1343e54b83d3062a0ddca8f887d111e11a40a68e3c952f0f4c1bb827308d2038469a87632a7e5504702835b1a1e2a5c06080c32a9647c41b98d7c9a1f343c1b991f11a71343e06b83711a1d2a5e1bb80e104e634d43b1803907a60c54a8f8883248211a4a9f954106b6381454b80d71d1a152c2aa855706e2035c6b98d7129de1474aae4e8d8d6203dc09f814304ba357254bc3d32a3e220c92080390d5e1ac474680f7027e050c12e8a971ab93a361e9951f10fa223c2a585550aae555c74194ef00923a34749955f89ee134c36483129d27544c8f88e92aaaf155c2a5955709ee148c28e8e852a2647c474555578d5e176409f8e3daab20e7a702c37700720f4c18a951f1106490469a84692a7e550435786370c7218ec3148d1d2aae38142a585550aae38f471a851d0bb206046d2555d8c7218a400884d32ab71c0c4044e058d62381407b55578182030caa58d68aa830cc468d8e291b4154fe18a951f10f648b4358874d018e))) (q (ReplayFast.packedGroup 6 0x206aac3c0650169560eac19072ab0b1c141a28d20ab073f5c0fc8eceab03107c21381ed079d558e179956305f555fe1999574aafb1c0c02792648c5318a4346557b89da14baa5cc651297155e603c818ea96f16c4a5b55778e020a6aabac0d1022155ce1828462aae322cc295556f8e0a0a62ab6c5cf0b4d55ae27885aaa9571abc274920c894b1294a554235846a0beaab4d1fd25a1559e275871eaacb1dc436e4235846a02daa26c6ff289924de2dd84b1126e1ad2ab1c0690561558613583fe978b1a44a46499788fe11e4645465f978a265c5ec455d8cbe1572aaec3110d920a6aaacc4ab0bce190aaabc0ff020a00aa8bdc7b10f5645eaaa8c3bd2a95553e31386350429552e0f181a2a54718b4951551b8f4a512417d542d84e209b421253fb83d250b410d4999a2ce45c42f98fec932f11e4a8d498d80ca010c05c4095932e26640154093931a262401540018126000404a49a983d24fea4d3c9a7135200aaaa4c47b08ea2e02aa3c6890495511634b9444aa3711d423d8bca981f09b46075457859a551a91cc32924714d8e34f9362a82f076ca0b4d478902351a9d9c2d12a35460634793b291ab0f948c047bd862e515a2f1c69511a9065e2f181968a7717843de44e7894e14ea252c4a509cd36763818d9c9c7f0b8c71f55038a8a540aa76c0d129d946260239188aa87035c185554183e209329f2c64927c909f6131827c91f300ec47c41d58c8a1a3c0ea545387fa514aa9fc3ab089a0bf41ae83eb06b5535e0d994d6a92b16a42d384f1292948362f2920caa7316d426d8590aa6718fc31787430f3e14baa93c06b0a2e13d2a8fc8c90cd6215aa89c22f049553d612a81e5043608b498e54d78d1e1914a0354d58a6a4612a61c64d0c922962a16c62d08494fb61568424a6f717542c052b18fae4ac27fdc5d327d93f9610386429f673f747fd83d51fc93b8e1748296875f3b8c9bd83af21520b2c7754a4fa902481a521d4f506b129068b38fb306ce44fa478c8f10b6216ec52148f1949e16d452048c5918a23c29f6c4a9095602bc32c8528a6f73b8c77c90c90572442292bc4a9095650b290ec68f29864faa780c2eb1a95396611388269c8b194c3044e298cb6179c25587f903d2190a706c1af035626626fbc1f1084d370e52a8a4d0962297a093c1270a8a16926e0c5cb1e01367630284d492571cdc9f648278c9224aa410c8210cbe209a6c0c0b30e8a0bea6b4cd9d1c1a39141c08d68903f051c40f4d799c6638a470a4bfdaa662ff226bc04f0dfe135a6a0c56d24a52d8e38a82dd0df62d8a68ec3f108c1343e6878bb4954f0c2c9ce80111af129be09187891af91bd692b8d4e86ef29bc6d88a6f0dea0dda1a0c0d106811bd637a81792a4d29e670a831f1cf529be37a8a7914de2a9c6a04a6f94f2396437a83350cfa19ec31c866f0c5236044048d4b0f621e6439c873f0e5e372c5fc8a6f1bee34741f6804b03861f2c26a857f29ae045401180d11b7b1d8436e4d8194f2396437a833507f20fec4018e611a3a2fe46fb8a6e94f31bd41e987ad0f421ecc53c83f907f634746fb8dab1b3237046de8d811b861bb4168921c9cb31bd41e986390c520acc3a0880907f20fec68e8df71cb21eb43d08d991b8236f46c08dc30dda487601e8e658e1a487272cc6f50c5218e43a08809154f0fec68e8df7154d36966d28d5d06ce3682543ca871b4938fe0ba937a97fb2ff471f4e2f8d9e0c3a694c5090a0234a2714c3171bb9378673d8e33064a37726e8c04d29a935e636482969adf05e412e4d61a5ae20226a5c6fb1a43013414b4d1d8c761ac43148e59042d344e0b9825c98a74d048f24a93890e2cd2537cd991b820c946d2418980d2062237aca6f18a6347469086f51ad235bc19183271ac235e41fc8d408deb348468e8d1318a618ec358862906ee1bd46a08d4b093a390c1948dd107ee2a4c6fb4d4b9c5e0c9c7324d418c7218a43d288089a4334746a5849d1a912a4e549825c9a3b347468986b11a42097268ecd1314de3782689cc531a82344c5534c5394de314c68e83771bc354e4a934d1d866a314c6fb86390d6218a412e8d1d0dea20243a087b10e72547c5fc8de102ce345268ec63b0c5238a468e821898a70cd433d866f1a8236ac24e8da51b6229e43d687b707f21fa43f388030f42314c2c28d991b7a370c26782d109ee544aa9cc16d1add54ce38a82aa876b1eec1da552b9a9e54ac6ee5531859a0c8c5fc552f80320c3aa95c3231c65547e19a863b0c520fdc6988218a89f0fe4404541190061012698c6fb282129be6988a6ea8230bb49b4c047052d34961738d24a4af37741948e7aa43b1c94a44827e9c7b23844814d319a621bd408c86390c5220243d887410e72378619a86b104ba096c0c580a3052e372caa846f586ee18e431d86b10c520fbc1fc83fb0846200c730825d04b6086405686f49b6b02b412d4d319a62549a69ac08f108a220a698ce3d1a4305fc31d86b10c5254ac68ec3fb14f129be6a08aa714de344e6d887ad14f237041fc83291b3129be5378aa702320cd433d866f0f6e1eb453c8c53031216143f387e928212a9e68e8da4950f34d46d04a798c7218a43d9880894df350468e8da514de2a1c0a287b71b7529be6a08db11a3a369419a867b0c7218ec33795591a421eb4537844f1b8203b407481411b4e) (q (ReplayFast.packedGroup 6 0x5b3e37d8298ad9b17ac2f281ce81cb1a7407580e5287556761fe959cad97016c0178141011d554e370870f2aa55abe379887d11625abc13f56c981ae0c4ab63c5b9242153de0088136a55b0dac1b99124a32353dc9564d1d87ee3472305c6550c1543ce3ae83109b77464487983d5235d36e66dc8dbb0d195b168d5840f23195b0e46592c92d65571696488cb0f12571441456c18b46169c2788132a45348a400c82acad5b39143f5555d87d60cdc22796ad079e0084aae56bf80d20b7c05d5689a182438c16090a29fbf402c80782d7202d0f7e7ef83df21cd53deb4494f706463dd2b44c329064a3d72956d0ef2d1253da917d22f059a4ab2917d22f20a55af649386b6ad771d749ce56b98d2216fc35656b78d521a4498856b58336071a460c5e50bd21faa43cc5c110f118662e884c10afe16043d280430a55163e30c858f11815ace2cb85950c3e4f3ab58c63f04955abe0d784b8ad5b004c008844f066e0c44b55c6d7079d5aa601786e10aae5a9e28384b6a6774cec11594f4ad4b1d5494456a380d20b8c15656a193e65a7e0f487f928595966aad8218a8170e74a0552118d261ab24cbc7e50ca6484232fc9970cbd512e322944a846308c4b2c564d8c8a5932b06c5d72c194fd63fd93f4a88b191ca22498d82be263206ec75f01b9225601d88949fdf17947f7549783d6525aa19c1db28654afeb0c92be926b099c49a569d8a7e1d82ab4c6932ad2576ab4dc3f32d331f0c3f556978d265942b4ac7391011556ea8080492ab61352b49c5c129f55a4621b849ead1f2024b46c7b10f4a160a630c49b092a326239ac73509d6149a332c66511b919762dc811f0c96243c26d88eb0cba232c630568b8e0a1faab44c3271e915a1e47586ac925724ac17d5685a5ee07f2b41c6fd0fd5131ea2884c705355a0640b88191256484c3fb8808acff12b42548586acfb2034412567b8e820bea986d30d04013c86790814d1f4d59e63e6928aacef17ac2f483ccaceb1f3448d556b8a7a55aab37c0832cdd4ca632b9328ace7194c97556718e7e14aa71cc0891c7159be21a820091bf1f3c3e988deacdb1934aed55c58b625712a40c0b32901575602695d4a9031964a408218acd7306cb34c0792ccf0e540ad56658ef216142c1853f01ba0d7c1ae83a31165503e2f3940eacc7082c17c5661996a574460e565f8b723312b2ec1e90845596e349928aacb30f04aa5556184e25582b2bc09f2411595629e85a6aca71a4caed9651a3fa2092b27c85d1169593634785f4ac9714f42e38584ac93174426a564780f20862a09c53d282557262f286af0a7a171ca8395c8a65b1abc9964443919604ec3358667088559162648608ac8706948c056418e4e12dcb1fc8b11209233e29e85c5280521e6042815a8cbb21e409d88cf11d619742c955c9aa0a5722985c6dd24264c2ab1ec5d10a5d501e2778916a7cf1a54a0341a38782068a87bc5b527ce53fa788cf1121ee0ae489153f18d2a4fc411c563b89de190ab1cd1ff0bc54cfe316933eac6f06b42fc5635834a178ab19c015004e071aaf0c0b107425782b18c31f207558be01986ed04fd58b60ce962b80a2073ab14c4b114a5589eaab81869b3b014c6ce562586524152b11c70709a94efe30493bf25cd588626d94fb11d6232c75b5463827a1e440919462aaa306e4aa840578cb2070402b561f90fa09fa4cbc487132d587623c84871969586e24e904cac3309c4137845cabc3174caf056178ef20e941b056158d5e14f4a82950724261a34a3f8d2a825704acaab56138dfe1bf4971561180960722b07c38b03214e563509394ac1b18f431687432b694e563b495f7265620922e4c5c92729582e24d8ccca8d316c40919468ac131f343065607a83250eab02c0ad074e0642b01c4c90b0156f634c95bcac03174c25e8580a52b01c494a55ff80ca00aaafec5d5032157ee019827eaaa308c4aa84c3d987a1602afcc56f254957de34f80f1047957d62e0815aabe7025caab818cabe317542c155ef872e056aabcc1192af1131e263860eabdb17540c655eb81d208f2af4c0b103214e06037813280af131495493812952015a625c5af18954f169c793c4abcf12f43289277013614a2af2c4bd0a55578e34c92d0abc304240c8523f872e48faaefcd2b0d194f9e9f388eeabbb03340c855db8d264df22aec76901da1574ae655d98246535261bc4d9186d4ed62d893b49bcf12646f355c78a6a571aaebc7fd2725575619c9574aba71bfc26755d183d2573e0599208ab9b1a74a2f55cb8b66156aae4d2130d1922b692983608abf22b42af55c78b66164aae2c61f261149de2559276ab871d8c41055c1905a21023b2c765275156fe3a187b8ab7b06bc95855bb901a204c65955b9890e11fc65155b789e61c7a03bc4f100ed56d6058852eab6714d4465866d0c324c22ad8d5b1195e121c65f55b188f2124c67455afa1be460c1ed8ff68b570ac4277871b0b5556b638d82f8ab57249c15755a985e2212417d55a7801e0442ad2c5ab0f3e1692ad1c1e9084d568628e851b05f6567e02a93b889a31344267925300921be417d559d80a20a62acdc1a52b330a0c20454e1a9c21002acbc19d079d565615482ab2b2701cc49340dd81ba0c4aac8c26b04de0d5a9d3c51b274d563e3808298ab1b1d54189558b8c5a18bc21155898f82) (ReplayFast.packedGroup 6 0x523c089804f0b8a14aa832d7b12025410e807831f207131ee18a94cf28a61c14a288c4d056600b402a80472f6e4154bd3973705ba5eec8218fd7211231ec84a9583205e099c06384a30e1e017c048883f109a20acaaa8195081648ac83257bb86423f1c81e90412072407c28396a903f2017cbdcc8b9108e0242bdbc2b3062a3c94bc98f3d1e6e3a7cb9b82dd0dd63cec7958f330a0e1c3c02f81f90dbd5ed642388e30e4d23964728f34a13b411c18f909caf67367c18f8dbeaf63422418f903ca97f52fc7e357afa0820c7c84a5631ac6241fab57c90512125abc4228090af5b17b43ed57ab9f8e40dc81c97a98be624a447c57a79d9e0c8475f4ee3808e3b8abd1c6d70fd51b7e3949475012103b618a88d107ee1b7c38083152e6e00bc028829305660b74bd08321212a422463d902f0e1e017c3948905121222c442284b701da023abd0d043208240f480f96a90a0e1c3cb974c7ba12a141c84448e5a0fe0c8481d474f863240ea0dbd79d2f320c5481a8f2f063a4134805870111a23f2401b877b0e9e415cbd09059036e494c91d8055277213dc3a182b32aee17b482983d307d61b8c38690490e4e1eec48288e50fb506de18a904d063a402c38088d11f9200dc3bd97a120b2413c2f997a3156e03a40769247116a21740db8c7b2f4b0f9482541b787a60fac0db819520915e8e18e900b209a0c5438088d124915e8636b83f9299e5e5c3f582b300aa011c3a085ed209e3b0482986e50a0e12e4bcfd63f0e555e7618a8112af3713dc05b5799862a41540899792af2f0fe4a28579585be084a82ad055064e0c8481a5055a0860c6482a57939e5e3cf418d8f2caf2302b48f6529990164a62bc7c43928615e3691d860caf171cfcbc4c4e91b8252ac9e584c325e54cae99588daaf0f1bcc25c89d793ae09f2bc2d02120160ae4760578380de04dabc0c26104ba07949e3577f8102190abbec4db0b6e165abbdd4d32815517e350945e82bb0e440ae53cfa9fe1e2447588cb25924f3ca9c57798d2a03a41cd922eac6f06b49b255cdabee19acae653c988b24f2246bc69b2c6d13f646b866b09f95dde25e852683f706ac21c9777046e21bc94992f5114a07ec0a9849eaeef05440a788a7893e229c0fd57758ca64b8abb9c1a52ee31fa4b39576f8e8a5d4aae5c69f01d6572abb6c68b04954dae0d686950c9a4dac35a576b901a5712bb4c1bd25cd5d9e9959388aecb1d8cb3e576383ca0954a8957618cb64cea948d29108894fc60d280e127e15d7e0548218aebb1fa4305522fa45e1ab20add64702b50576074815caeb7053424f57598d32191c95857578cae4ad2b00c1e3259d579ebab86890cee174c91b960100ae066cb5a81012bce06f2babc6890cee174c26081070b015d5694992deaea7195c29754b18ade52c2acec7052b39107e138826d083d5a9e37296a6aea3450c88e83791f6d5d3eba790a7058e3c42ba7c27305a63c42ba6c6a3097a15fa92ac3d924a95d2e3a08808ae9302cc903574783c606e4967536da6da4df2ba2c0cf021d46861ea91a0879f17a41e7574380d237c2ba0c0d9026d5cfe79781411d815cf645c8847011957ee0f39260a1570c8485545198a3201ac27a48bf8de257ea439c873117d516632984d4a16305e40b1824a8f7b42c4a2c87bd225142c686190ef063642c2b9dc01307a146be16782c321493fde8d78ff6a307460c1ec83e321a5460e86f83dd23055ce646a91afa34a46bab9bc2eb260555ce0158d2b2ae55cd63c69402aae3175c39f9571075d5cce12a937e8fc71b7490987e3077e4bb292ac44524aa5bb2b98c0310dc6141c2f984b92e5f58fc394572d86864622b95c6ed0652544230fc8cb25924c2430f8828ae531fe42115297834a4a5ab93d2cb273601140e757258d8e1c54b91c7eb10115c861728d38ae3f073c10c541b8356506a55bcab7158b1214562571d8f9a4e22b8dc61f0b315c6690286dca5831fe4960571780ea0ab2b8ac5c712664f2ca8387758eea1b7287bc64b09b643dab89c103021600aa622c4a31889586eb0d906aae231c5492d4dbd8bce17a434086831b795c3e7e7908307ca41aab86c6f909a95c2e2a88503096d20ce2f9883324bd5c267bd837d20115c1e2c685c2ae0b05f4089444b889640eab81c74d06055bfe38a96feae031de42c1483b90761f6ab7fcd2d055e01cc3215491adfe415ca488f8eadff5bfc1ba838720415bfe7c0836f1ef95bf61c38f8cadf73c943ee8f30adf333242db8cdaadef006400880b8adeb413415a9026ade7051479756f18032004405a56ef832a06d2b76c7bb07655bae37883e7007a09fab74c6e704fd5b9e20796d8adcb0adc13f41ff886607fa98ac64f26295b8e32c92770056027c29456e180ca523a9d5c22b0495015e05786590d4612f491b85d300ae14a40dd927702024eaa9a5c2172696084a42fc34f1a951f760ca85f30f7606d442f87dcac9f06d4b2784ba80c3018404856df8e064fda5cec3f523b51a3e00d8021026d185e34786910d2a2e72285c2210a161ab211cd3f10c2e08e267bc26b04da0bc243ac69f0d4233da11cc22110ea08e2b6ed29311da1ab25fecbfd2b295b6e45982990df614b2917d4d302b13f7e9178fdeadb3213443495550d860ecab6bc6e50a0e0004a8684b6adab563c1ae8292ada747fc46d56d1808e))))) (q (q (q (ReplayFast.packedGroup 6 0x234481d4da180aa0c54383829b1b421354b3992529b430f4c02a870709aa17b46ce83f31f8e40dc01881f9032a5bbcb73885a81db131c031900910c20bac82082dd203e1c3c29286e105661d8c81d8ebf0a0e00d42578315107631ec8238da100a203b43948f2d120a40fe45885c490770fdc1fc8fc7208e20ec92f4861898e018c8048763062a48ec81e86eb10c2410437d97371a960a5c4728f2d00a20fe42ab8fc7208e20ec923486180c6402418a886100a20a4c1fb903a90c3149475f806320120c5491d903d0a0e00d437584c70ec63f1c43088e51e5a5aa441d94cf1b42411a81ac05f0e1e0b1c1324da19f8e3afc81c821303f20f94584483b87f2411c2f9883a90c348ec81e86eb009a561414990470be6497c81d883b87d640dc4949038898f149475f806320121d8c18a9055206a5e4c026903b098e217c91d8293208240f41fb850705b23f1c81c821303f22bd2263c31500c640243b190552f26013481d9797208e1ba42928ebf0566131c46883f70df61c1c820903d0a0e5e7c2e2c0350a0e12e4b5385ed0a96073c0108f14898f0c5403190090ec64154bc9804d20765e5c82386e90a4a3afc7e380310b8a40f492996230af217b426383d307d640dc81c81950f7607e40da883b10c1171601882b3062a018c804876320aa5e4c026903b2f2e411c37485f30b8a22e4423903903f224a458590370a0e0fac82086fb18991716018831500c640243b190552f26013481d9797208e1ba492f92470a0e1da482086fb053640e41e983eb03f21f7481b452580c640243b18315008e34c482086e10a4a415481a97932076171416f901f06da3dfc587c15f2679171618a80472f2e411c82a97931a62410491d8293207a0f4c1f583f7206e3f1c81c87bb007e17cc4948833248e14042a5903f02ee5e62292c06320120c5469890410dc2011c3b191891dc60ba43828707208e40f413b88e51e5a0fac1fb97aa84ef05d49524063864a0c7c81a83291e5a171475f8175008636843b197b32c6209cc18a9043161e0f4c0318005008200f413b97b11f8e0fec1f68113021a427481b801900421eec29297af269613dc303851f0e56072448181f5040e02cc426886924aa14c420595ab203d4d2e00c96f7016e0b8c0fa901f212b103c92a452585de1484b7b4063961e0c9418f903506523cb42e28ebf02ea010c3b19631062a018c7e383ed022604342a080cf0a4a410417796f70a42148c2bf867520cb119c23745258ec658c4587831f00c63f1c1fd909d07da40dc3dd83291e5a171475f8043062a0c9481a8175021a0f4c13990430dda0b4413f887b110a213443488e30a62407c171872b09ee5bda031cb0f07a609cc821831f0b8a3afc1948f2d064a40d43768763062a0694292887b110a213447190652f5e0b4403184f7212a1c9a031c06326950a8600c810c80c70b8c80f8175008604340668f7f00c6104c150534b82ea010c952d6f702194196376831f064a40d41948f2d0b8a3afc1399043161e0f4c2928883116e05d4021876305de4a94832865b2695419618f85c51d7e1bb4139876309ee14842919065207e154425b52a580860c5405e96f109ee14840889065240f152c25b452582ea010c13f96e505660b4480f90411a4a01a471f81e90172149410b50958e161c3cb51901e961f1d8cb188889862a11ca2e2c31f06523cb419290350dda1d8c139831500f200cc444906520860b3c84a85c51f8e012c903903f2e16140c45b8b0f1106044c086827f004215041f181cf0afe180c8235207809605f4089810d0a9615cc01081cf038e17b432a84bb04364b8c45b81e911063fe413f83d5206d42561399043059e1d8c444906500660c7c1948f2d064a40d437683d32c5e220c45b970b207e05f484a96a70f6a410284ac3152113152c0894b0f827e058c0be8f7f207e016ca87970a91131d8c18f909511122c3ca5f81f920710ed60ca83b4961f1d8cb18831f06523cb484a8889009e00cc03c86ed04e64a9413f887b1102248c8218b0f208e0fec9034b0f90d207d484483ed206e2c3c2f681c903261034b76508983ea072c0e385ed033a40dc587c7bb0fb5222618f83291e5a013c0198079064a40d43768763062a42247e38b0f254a09fc44188451112022a952c3d3240e42741f19038a40f013c3028d9d039e072c0f19206a1130c7c1948f2d064a40d4376908907a61712844c04f00660c54844827ea12b0b3c81c508991062114444808b161f04fc0278113267a15bc7bf8149207d222602d8f7f0fbf033444445c584e6410c16783e12c5e220c42288b7034a01e410981f9007a0c7c1948f2d064a40d43768763062a171484e90892f62013c3ef8b0b8122000402d813f267a3dfa3efc31f06523cb43b183150dda0c9481a803d07c207e4167962f1102220c45b909d21125ec45778845124613dc3ef856f207e142482082e5203e017c58785c101151f7e18f83291e5a1bb458592a50ed21f7a844d70b248e40fc2a597048b8b410c0fc83e1059e069403c821315de58bc4418845116e00f418f83291e5a0c9481a86ed0ec6171482082e5203e017c048808b21124194b8587b5207d422627b96df0ade40fc2e08b0e8b8b069403c8213007a0c5439085c509ee141c28497b1207e15bcb6f45c580f202440008b0900b2016c09f8f7f267a) (q (ReplayFast.packedGroup 6 0x1340ac81891d860ba40cbc0b9017a079c96741898be600fc37583151252422425d415982ea05f476540618be600fc02e85010a0e1bac076832106361d8c7978ec120a241240bb89292f32152c25d405d898e03b4190831b00c60c5402e806120163cbc026926f2f2e0f4c1fb90590b8a3f22030c05d098e03b40ac806082e305d40348e3f055e02e40f4931a82b312bc3b1831502b205c4026926f2b0a0a5c1e983f707d61b1c1d483010e421bac25784a304ce05d40b1817d0a56084c0c48379032e0ab402c82951d8a41bc7e6905b006a5c2c0ca9424852b0a547ec8ed303f20b6c57a42958b8a3ad47e587bb0529065e7e285c5206506267c885c51ef105c62c185d50751056618083210e9a0c6c1338315075a0ea40ac8f2b0e1e0de41bd8f1902d23a7c01a82c7032d05660ac8f1907023cfc38d87a303120ab20acc721095e05a40b88e9f0a563ce40ac8f32875b0c540898315009a0a5c363926f07ee1c84257817502c605f4109852b022a006415683ad0aa230a45958cc3087a3b141639024875b40ac1bc8f8880c3017439084af01da0c8403183151e5201841d4817502fa410c75d90150a56056616d952280c3152c0768063062a01741908f2900c23dec0ac813f02ea3aec01a805b2d4e22e4423808f05b6403a0acc31500ba0ea2030c16307510176076832100c60c5402e802d006a018431281591e523aec0ba933d06f23dea0acc0610c4a0c8418d82e906f21292030c3210636402c76082df0b2a0de4810405d898e03b4190831b00c60c5402e86c30e1e01848058f2f2042013416f979720963b0482c829507a60f941ec8c4d1f924124365819d23b6106c0e781c70caa086a030c05d0e1e1b0c26380ed0642018c18a85e10c4a018416e90251e560134bcb9033052a0f4c1f283d9189a3f1481186cb033a476c0e781c70caa5012030c06301da0c6c19084c700ba0184387862500b6032c36182b30dd6099c18a8f292086056425b970b0a965c1480a4159894622bc45c882b108e064c04881f503f23f0c02581c707a60fec14a901c80c31c3438782b30dd6018431281591e523dec803901b02c601bca47859d202a5e7cb8541598e1e0c5416e8f2b075a3df2030c70f0d860c548058f2f1f021654810826b009a033403784a52f2e412c82c829507a60f941ec8c4d1f924124366819d0055017615984c70dd603b4190831b00c60c54298805d20163cbc2ca804d094a5e5c82c97310e523f2448283f7207d0176298854d05661bac0768321062a017416e8f2b1efa1ca402680cd02c6241408888b1240d017603185310a9a189415986eb01da0c843a6831b04ce3ca47bd900702c601bc821948f2c82162c7948f7b019a36546cb86eb09460c542a585511e2a40543938fc30b3a240c482890903f2406c47086c51162211400080610f1612e404881590fde17bc02e88dd10a114c615986eb01da0c84031831506f214c448289091162211425b854b0cc6189402d808f027e1f6416e81131e511f660898f2a8cc70acc076831b00c6402c81081b705be04fc5d88ec08a630acc29846258bc23af416e8eba8bc30b8c17490068b2b0c548058f2f1f02011c587454d85661bac07683210e9a0c6c1338063062a0c041bc837b032e12943938905116212dc2a585510a9a06dc797817720a115361748f291ef6010c0ba93ee894b0c5475d8ec11d3e3aac1d6c04d0fbd065e37584a300be14c4481890512122134362882b11622114aaa85e12e165a9c25c8091011e076c1d687f10a9a19240d3815910a2214c46581970b2a198c25286248a631bac39444c78dd603b418d80630ec60c5480888e5209a013426382b305d20bac16e8ec720fa409c01a85070e1e0de47c280cd02c604442a5972f2d4d131e3b180632022239402680ed0636413418a82931a96561483e84c71f9e420c1e983150a62171601f86eb107620cc45b86c312121c8a263c31b209a56148418315009a0a5c3638d4b20fa0a4c1e983f120d64174263853189ee141c13b8ec6898f1eec18d904d052a3b1c263872b058a381481344c78f761bac251874d04ce240c362870d0f42420214ac6eb006a0b6cbcf84b70ed21f6493a872a81db40e4263903d0dd603b427b806320121d8c18a85c510c2411c81d853105260a5402880470df63f1c75f8a4f20820f9416d81f915dd218618a8c7b0e0a14c414b804d11c9171681d82b3098e40f437580ed09ee018c8048763062a14c42e28c7b2e6e5cb416e904720823afc80f870f2f421ca4b988f2d120a3f1c026903e8b8b018c80484c7207a1bac07684f70a620acc3b1831520aa5e4c0269797208e313437d90410e562414458883b1f8e171475f80b101665e6430381ca907700fc92f453190760fdc01f8fc6898f03b427b806320120c54383805524760a6c15983d32072131c75f8d3105be410480f86e10e1e1c9c81d89032f2e0fac4268869208e40dc3dd8530898f40e4031900900aa0c54383923b056603b427b8763098e407c16e82e120aa4104bc9903b0e5623444848fc7108a00c40fc8b0a898f018c8048055062a1c1c14d83d324760acc07684f700be131c7e3803103f2024441f8525206e0fac81d4525832a5b9a263c06320120c54383909c81db018c80483150a4a3afc263886105660b7480f903901da40f43838da1213b) (ReplayFast.packedGroup 6 0x2bd60e1860c95370e74b484a4f834a4b3a481c90300f924a608e8600924b070cbb84903890a31621d6c1e5263d0bfe1d682fe91c3193c98248b5a9525142457c26d04d60bca44bc69b2669218631e87f52799214e5fd96bc90a310cc953483b8bd651c2419d1ff26c51fc61738d428fdf428c1ed910c8fbb1f0c5ce47d98cea1d82394d02d05a2401a366c3f9299d1b2e3659161222a0ad487046cb8d96431c15e90a68d970adc16491068d873bc477282b51db5198e02293da8c4b03348eb45ef816614aa2f0d37525b64c4a2e2c0352d4d165688b82cd220515368d78ee686f344147d28379225114c6334971a85ff0bfc5b044c78c9a12960ed966e89471a8cae4440d8b96500a1dac5bf15350eb60d583ac8767155491c43ad835a30ea180c22103ae4cca17fc1af03562d9214ad2f703fd018e02d850700c6023a13bc6e50a0212dcb1f8722836f5b0409c41898ade4e9a0b8c5a50f210566027928481db1be49fb408d8a120b6c3954063908e238c395405d80c603b4190808d1e520174809804f0636402c18a87df2e11023602e80ed063605640c4904f011a1edc842408d862a0c6c82783211e6e013404683f70fbe49bc7c382dd06f240a2046c3150636413c1908f371e02421c0269797211641b43748fd107ca0234937829707d61b1c82f87bb032a06dc764817120521c3c1628294836f0b6c13b408da0da0c541908f37009a5e5c8458fd107ca16b418d904f1e02421c15982e905ba3b24109852b205214240fc8b0907d602320c4c15901da0c8418d8063062a1c1c02a923b11a20a6cbcb82b307a60fac0c48f2f209641647e490490dd21eec0ca81b720a20bfc82982ed05c23b0481081f90062149402f883f10b602440da84f70bda588a17fc1950f761ba415982771d820b7c810870f052b103c39283b3112e241213bc5090e56240c43483b504d3112423741b780aa0c54383829b07a648ec159856f24a64ee436081b709ee17b4760813f0fb607e400088451249062602a83150e0e0a6c1f5923b05665e5c46883211dc60b740c4827700c23a7c7998f411e4a3cc41348f2a84ef41bc83090931dbe3f4c134902a83130c5491d82dd05d61c1c771805505360fac159979711a206247ea909920c63b34838902d04d307e40ca909483130c5491d82dd0e0e3b8c02a829b07d60f4c159979711a206243128fc52066408c81281f9032a103492a41898dc20acc387808d1d8a3ad4761826924610236387850900be554c4818909109a21a4422826505fe02342078fcd076a41da046d05b011a3f2a0acc05d01da0c6c3b1831511ca41e4826906b0e0e48ec7718c4d05660bac16e8ec720fa409c387805f00c241ec284955312062424426884504ca103c82e83f11f9e02360fc8031012101860be856f02250176030805d01da0c6c03181592016410c80b808d1f8607e40c490071d4e3dec13b87b5202909de02d80350dd6140cb8581492e7906267e181f90636402c01a86eb00be0b0c3da90150a065ee4b85408d80ba018c0ac901701da0184263831508e60fb41fd901d07a60c5418d900b06423ca402587df1ef6016c0c4900d0f7609dc089810d01a61ed402d80350dd612bc3b190150afe140c0a4970b0d4622e40e4884703ea023213bc04b006a1bac09f817d202a140cb8588b51172248c423808d03ea5eb40e44189806a1bac25182670042064c086816302fa3dec80a80cb00b65094b85415980c200d403c805d098e1bac076832106360c540ac90531e7641c402697972132062446883f70d9649bc15982dd205a09dc83183d9081e0a540e592f1038e17b42a5819309765b644574295a05a41c4831840f21320f6403c84af149e4fec62f8503211a05f4089810d0ae600840cb81ce84ef06748ed81c7267e568a0c4c315009a5e5c84c9071006a3f540fc83e50312418c1f58472831317cc375818882b3018401a84c70dd603b4190831b0ec60c5437d88d104ee5e4c7998f252e6e07e41e983f907d63d0479885f32df606540ac4277862a1bec46880350dd601346a58c4d2f2e0bac1e983eb20963f2482c904903f217cc0c4c1950fba05663b4964e80c3017426380ed06420c6c18a806102b23b0474f8f011d99056618a8d31008e414c79d90712f2e5cb40ba909907ee0fac7ea818920c5018602e8063202e03b418d87b32015017626384af01da0c8418d8063062a017427b85070a02018413b900b1e523aec0ac804b021a4cf4b7b8f7b06f2189213bc05128a60fdc13b8f2f1d8241440bb8113021a15cc00c8021016e073c10792e284ef0fdca2980512e5a3a7c7658159022604342b98021039e071c0cbc65525c5018602e850709ee03b4190831b00c601847e18eb51e4a3f24174804702ea065a134c8690c4a103c17f826880c3018c076806100ba140480a831b0f6e402a030c05d0a02141c26386eb01da0c8418d876300c231ec13b82951e5e3b04828926f02ee0acc16f97992042152c3879247116e24243924295ae5a1edc7654277a0b25cb4769406180ba141c27b84c701da0c8418d831507f2018482c8ed304ee3d02030c05d0a0e13dc076832106360c540308ec520963ccc13bc2e9008e09da030c5f3098e0fac1e9803f00ba140428384f70dd603b41908061052a3a7c79c8f3105d2060c49480bd097607d43b496fa852b))) (q (ReplayFast.packedGroup 6 0x19a44e7959b047500fe32285b90d5a23b495b872d11d6232c2fa91811046208401f86671022203c37593df230a164c2708c4483ab12a435192e3253240fa08fc5b921261ab447692b70d62196c0f295590fda40cc2a584a92f0204644b5811f03aa120451586a325c61f34b2d41d58952005c0148025003e024c4fe86a32e3a4b8a08fc80d0b72424c35688eb259220a43c1877f11da4adc25080170052009400f811f012625144fb967d27125de4374876b0f9e49aa08fc6450bba203484986ad11d64b2441487830efe232c477865b0d52128424089471446136c8c288dd0a7210640ee81e1023e075487b81df834a591a08fc4b3096a20d49d488df0a7502564ba8095023e09844aa8975004a007c09b9482823f28a42dc8a4b12ee4fac475813b002e00a40e4895f12aa25d4012801f026a258412c811f04423de45de81b303a6077c4b192c112cd02564b58975003e255432e8025247228a45258975002e00a40e4801f016e009404a89f9012627f404281ad04c23ad204ac64d0b72424c35a88ef25ea23ac35480170052009400f81db134e02544ca85dd09b623743f989a2934f076c32689a7035a291498a84331455269e0ed88e103fe288a32ec9751452424c525896b0c9a16e435a88eb0276005c01481c904b2007c05b89a703ae2ef432e82211329269e4da8981137202144d3495592ea124c4b58a1112aa263a4bdd6c7143925ae2e8925692ab255400b8029003e13dc507897b12d6292c05b8261010a072450a89a7835a3ad24bdc65b1442121c24089af206627ba4bac975092625ec4b58a29002e00a44c78a4b039228540d684a9211a44342ea8a1108de16d47fe497b92ea124c5148ffb1422192c2da898f2126283c35a88ed252625ec4f78481144125ee32d9033135258d44d7497594b63f4c4d3897512f626a6714866f03d2196c25484ad259653ac10c497b934e1fe44bd8a5b12ea196c71489a90da61b643c88025003e04f433784a9095a39cc2c0857f068235a2739c1a5212616b4b1c86ac935319bc0f484a9095a39cc4d4818502f21602739c6d3003e0ab421349759452424c52d8fdd12ea23ac09d849b1ce53f7652d8fd38936268a739d26f12fd296e4bd89a71452005c014898114b639cc7ee8961149626e40e481ad211a17544da85b51fa53f7625484ad1c5219bc9bd4e7394b625ec4d38a2901c226048498e7312c2292c4ba89b911da3ece0d694c49ce712b47fd8e29273626d4337867d0cfe05dc6dcc5b51b71296e4bd89bf134e28a44d9825b14b63fec714817b021226d41bb85b508e639ca52dd093095212b412d8ffb1c5226d433785b529f6161c4768763256e59f44de49a7802e00a4012801f134e296c4d184990125296e4d390931452126c7ee8a0703be048c28549a792f6005c0148025003e26fc4d384811365292e25480170052194c35192e3210a267e3518e4492f725ec95e899f13ee267c4eec497147d267e95e847d090a281a4bdc5d50952095484984ad145225ec51f899312e628dc406897511da4a4c95b88250ec657c42bf80e10d4608dc0d68a2a92f71754254910d04aa424c51489dd2be2475c3b1899f12ea23b44779293256e4bd44bd967d104a25fc595934492f7005c01481c912f6292c52d864d035a3ff40ff8473258a280a4bad2fd12e9267e849899f1f66268c9089275901a59424eec255002e00a4012801f01c20584998908913ba421a844c967090225fa4eed2fd11da4a4c11b81a5035a06ac59589dd2ee242224eec48113b92cae0d58b2b13d93ac675888eca4df075c110940ca4bf009400f9239826e4cc2918c6952669481e0d287cd2375475e25484ad0d464dea1d6c255075946ee99593a2a30750649ba5161ac522962824d04911d944362ea81092e0127462d7853509b62742853c5d10ef25d3284cc1212ccd24de3228936965712a40d281ad1656297a7eec5b5211a29327d9c5b5211a26521efcfb31fba0f641ee83de8927124c23b8a3e8927426423b8a2912e6124c4d990a7091a27da853c6b1146607c48198a570cae288c2da90a71325439e47594b6a14f4dac5154dbba30636ea84cc477213142761f0905aa127424c4ce86a114c1424e3499092a133427432d9098a13b26cc2498a3ea13340cc84ac9f7091a28fa614c255185125d6a7f86ad12ea16b492b5087a10e268a849c695133d292e51485b50b5a495c525508d8bae495a845c1db08660802844c48113f9421e2408092a10b1fa40e35063a5ba4d5a82ac6492b79295e32987f92ab128a652b848514512cae3298b2aa0934adcaf150438fd22bd2820c6550c1140fe358822f281d2bd632a8af49f673f747d983d707b6439a81ec2ed2da140deb189010a0671fe4816c6b103e25562815c1a5259540a6341867d0c85408e32593729fab11dc65f4879a9a621e27e2c23d02ae3e4610f93de9e8302249bc4f3f82f6044a79dc7772ac93cde02883f705253cc61f188be9e5b4bf40d593fc9e571c14b4d4ec3865e3b8a42cc4db09ba216275ec1431d3d36860e7800f29ed365e06695a7291d36560e1932698f74d6c9a44c5f9dba0afc8524c5986d246ea61dc2f128560bea614c1e52f212ec623f8487187d2e760d588a696cb0adc8b14b618d1215fa595c7e90c192c3e3fd83c3084520ce41996b8961703acb5c91ff046d) (q (ReplayFast.packedGroup 6 0x200c70f82d1149235142f58f0f148a385c4f48d189493012cb6649e993fa388c4018e1f0a0e0ca44f44a458bca17ac02283f5039d289e2f285eb008a289a20ace1b0bca03cc07e80c30192155c20a8d65146f05bc55b4a2b86d6382c1c287a11c4d28a602185e70bd60334aff4a2784160722510c5e50bd65842314cd8b03f2348a2e1c6270c51117e25b845f0b852866292883e864345b47ae83212251285650a8323064e0c6485c4a15942a3d2c18b8f5a942b0c6c1928f4294270c8c1938de294231c3401982d30a12522c8ec4a0387c64682500c5571d0127f637e88c093f7155474349f98c8e4c622cfc6af0c62167c34648d59fee23547f083e3200127be66584b119c527a62ab894a8d735a5c35c461d8a0e12e22cec0cd02ca1674bc1458f8c3a163a4ecc0352dad142e34a850a81cb16fc072494b8082252a4e2c02f138904d63228134939f0104bc349bf8c9258da4dec6eb2e1524de3488936926b0c8449a44bb8de612ea4ddc2cf1e6126e60b294b091af192446b49b78a865cd24dac0472d7d21d634a8874935f0d1478049a986a637424cbc6a3132d269e1cb839100f9265692d86cf25110a9e20f82a6931f1aa4ad9497f8f5a546a4bdd5a109a1105634b8414926b1d3449a49798212585a4bbc0b1294122762438de6800b1b8c92a8445000a587c44e497587ee01440e3496b833a0fb40e644bb808212ea4b3d77b121d258e11095ea92c30794a00495980864cf24aacb11035a2dca4a9c81727e9254602180d102ee04324a7c1f901212536366978c92971bcca3c827c92931bb48ec4947928e5184b954947807215540a280f683430fbc22881a108e1251687182c72145250619283271e51237ebc286c311be401a361c2bf057a1b0a478c6a32c89237e16490249043208446f91f305ae0b5477548df90423b9488182d9222d208641088df057e0b0478148df90423bc4163916290430af416282c31df116562ca88212d120af416290c88b2b237c2ca82c905a2442246fd0a3213e0b5c8544821856a0aec5b2480f8d925e8a3bfc6ed2a2d1b6636c912706ea3e7236cc36f06da3f02369c3270da60dbc1b68f228da73d4c1ba8f1a8ccf442c8bf83871f5119761ed909c8c3f187c8188369203d187e1b783632089182627b84f48ab302b49f4453b82121de42ea910d0f7254040c545398c7a5d4a25ac64510ad12ce0e7802b03ce24fa249c6951e590ed600b801f016e00940878973144e264c4ab92af14450a5697183fd0c1104d60d68558812b5e04a41403f807e299409a803f012a26ec51486d9004a1b4c00f9462826b00fc04a89bb14521b6401286d3003e096c09a8a011c5204f43c88a6e826b00fc04a84991375025601f81350926286414a8095140212045324295807e28ca09ac03f14660a54249803f076a04d214ac03f026a0a5401f899d04aa25e42498a19145204d4259854b0952005c36c80290da640cc96286530cae27a40e38791149206ac3c49161200912ce1da82551432294c4bc8a4b21262674a618a5914c206b440692b1090227a49628a00876b286495e82958902280209aca65007f28a425480170db200a4369803f026a0ed435884b30b6212d429c8a3f211a1e4414a92bd20664b149988e290ca627b40e3816f12fe370c7069002852b1a442d8908d149a192c369801f140e0ac429d82550d6a25fc14a89a28a771a442d8908d149a192c36c80252c421ad447588cb29aa04641c083872922407c1d2830e852b2cac14a45398926288225aca29007e0ed42598493096a14e43c485b1090227bc81986572c42284229cc493141d12d601f83b5096628a42d886910f12121424b84b502321386b619686896b4cc44fb44b394aa12145134419815e48221dac135007e28a484688f1076a10643c489be883328a401f84190269128616b82d11dad106684684190c9612cca5b88eb119657621dac3b509425884259c49b14a912868468419893629321dad08d136e58844da41d58c96312c46590e6826b00fc514813503aa0ed44de849b14cd0ed61da89bf090628fa1dac49b101a16e44db878904b31a4429a89410c3e20a447586150d69075601f81d5146e00fc0ea848514cd077637288c283ab28a409a86930b721ab447581d5144e5dac51f41d59452124c09a81d50d2616e4356925f11de4bd425484ab04b20774844864d0832281c0ed8433076a4c5410089cf149a01e43a086570a5910662dc86930d5a5dac47541dd845e077212cca55090227ea0eec1e5004a007c09b825283ab1a4c509897b11da4a4c45192b7131e12a407595cb26c608dc33581a510461f342f99249142904d64ae811f890a255a04ac6b1257a38a4130403f807e25d404a894f0906255a04ac95512ea255c04a894b0c9a256425495db11da23bc39692f5023e254c0ed81ff086606944cf8ab72626253208fc6b103e2295c56292c527ca254204ac6b11c5225744ab848112a500fe4ba8095007e0974514803f0242007c4ba8025026a1b4c6ae8e2905623df436c8791070a3e3a01fc95512ea28a4012801f03ca00fc09b9512807f196c819803f14ce28dc2408a02807f16e484986ad11da4adc0f2822f0cb6152c08f89491346075452f86452a3e27b401f87cd024228fc2dc86ad11ee4d1c476929311d6232cbbc89d908d225ac52691852816) (ReplayFast.packedGroup 6 0x27a42f28279110a238c06281f71c3e0b9ca808bf90172385c1aa85231296388c2a88e1a83ef0b2439540c5944e361c01e89e9059209e444288e3122a28ac6f6826d00d2010c0b98a2909ee02e41738e1f0dce111470b85011c3603142ec8e230a960bfa005c0091c160b244f482730bca34640fb800b1c3e0bec11f841189ee141c2848e172bf2386a11fc03313d20b2413c8883108a28ac6f694570312389ca908d6483ef00cc2f28315064a388c26b80c51c2e386c379850304fe220c45b8845096e06242a58d6502c2044a005cd1900660b244f48a2b1bda09b42f385eb04f2220c45b8845001606246b2806f019a00ac0258d8703ee07e452a41f78bce17ac136806f019a00ac0258d870e2a031471186ed1372167470b8dbd09721bdc0d3c5f31c55062602d8147011d002e68c803313d20b2413c8885122a220c4228091145637b42f284f70016361c1fd8a21009638ac0fa970d1c2e140c70d80c51c460624713859d103e35920c4c17b0de21d243b5854b021e03342ec400b9a3200cc4f482c904f2220c42286350c4e06940fc82190312002c70b40c586aa15d479f400b8a06386c0bd82608013382c164809113d228ac6f685e51a8a00e4191827910f6220c4349241108a069c11f8d19029a134427b80091c2e1be4b8684cf00a6152c6c380f703f2001c0454009807227a413c8883108a4904440892310ba21ec43480910de6002c0fc808b000e002407b84b10369002e2818d090bb6361c20a83fb07da38ac70787bb0fb613ec28285f1096203dc003800b018a022cb76823b03ee104443944d1829a5b2c000808f1aca07e40048d8707f60fb47158e0f2dda102c424423f8e2a382c6a2832304da09cc2f485e705ce2fe479d835a834f351401c89e91c160b2419182791106211445b9241012209cc34286831c3e069c11f8a271b0e134470b86bd248e252c715850107de386c3d5835b20c91af62a985571c361eac71144d1945637b403486e71a8a00e44f482c9064609e444288e3122a220c920826d0d0a1a042f485e70bd6012401580c101be059c22284f70a3a515c70d8e2702a21c6ca9080f7016615545368f3b1c45111602485e5260e13542a586ff1c460bfe35e8724847f387c7058d45064600e413985e51a320bec0a69531011600041ad800709ee141c07b8e170a96574a0d3ce1f1c1602443198627034e34640fc8d87046b0fec40441a783ea35145158ded04da1a1434085e70bca17ac03481a7046a385c024802b01be059c9ee8ab70a3a054470d42358dce351401c89e905920c8c13c888511c6220c45b89cf11f214047118e1b0f2e08fa0d3ca271b0e07d4373803913d20b241918279110a238c4419241012228ac6f681ad244a35940b381a70092385c2f98e2b07de08d411fd2231c4d08d63198635084608fa0d3c03913d20b241918279110649049128d65145637b4034826d0bce17ac01593dd018213dc07980fb28ae05447138e1b0a3a1e5c70b85571c4502464f48a2b1bda18cc3138a371b0e024468c844514b6382c16489c1101228dc6c3803d088a367c52d8e0b059227a41398a2b1bda024468c89c11c3e5ba444188b710f61b9c26881f500d209b413186810bce17942f589fd1c460c945268043145205cc01582351aca0bfc06084f70206069cabe84b91c2d069e0d681a714ee4ec45b7811b130a20aa526c9fd06b629324e0c5e505ce30240d68b4e888b024468c8a371b0e00f44f48a2b1bda179452d8e0b05921114a808d251c2e102c379929104fd111651b8a5b1c160b246c3803d13d209cc31986271c3e5ba4440889f09a2202446086c7088a102cab145d98d0218c4ad285d889a328dc6c3803d14b6382c16489e91c3e5ba443d8a2b1bda024468c806904da09cc13186810bce17942f589c11812294c4fe8e23064a2fe41ad9557008628a4547802b017235945a780c1276206a42688c0694b7024468c8a371b0e00f44f48a2b1bda486c7138a591c3e1b9c1688e6494b30b8c6a144d1823620aa048ca371b0e27a45158ded04da17a42f385e50c6a189c03c82cf03f208645778b0d012238acb7585f31106385c4228a530e2a0b9437c8e0b03121b7452c8d45029a0c8c0008afd09ee1dcc2684a599c1609cc711832506b62bf20c4c5e5009e5c340c484f714ab386c0a9800094a718cc3138808812327a43138a370c6a01e410c8d8703f20b3c577803d145637b413989fd1c4658bc44188b7108a294c6a28a551aca016c048808b0292051c70d8e0b06920b940308e1f0a0e385a52ace2300f209b434186810bce17ac318862700de0334015804f1c2e26f470d859d0ec229547538e1f0a5a141c5844a558bd2179c4954a5393d20b3c4fe8e232c5e220c4228a371b0e07e407089c51aca294c38188c0946f27a42f285eb1492351401c81cf0396011402981f51a32385c16786f304fe220c42289c51aca28dc529ce170de627a46a28039059e09fc44188b7145637b413986810ce2388c2c383290aae5aa461c8e1f1d4e0d6a51bc9e90bca072c0fa86350c4e17ac0e780450436346416780531c2e1bcc5248d45007209fc4418845248211cc4e28d650bca0c541a58e0b029a022c00080070a0603dc70d84b1146d29364fe8e231a8a1a0433888c10e06385c2c38557187127a61e983e107c60f546c38e2b1c1e)))) (q (q (ReplayFast.packedGroup 6 0x1052282c3f705160d94002838b053a375c72b83230a4613eea0884d087ef0d94002828b0bd2395c19b955d277a10546b5836d1be90a2e1b2800507ee0a2c18a86850d0613ec1fc83f308c2530227dc365000a0fdc1458315064e0dac27d84031bf653041db88f489f717a4aae84150f2a380a145c3f706ca00141458337093a01f220ac6330c6a176a145c3f706ca00143ad826f0bd2179c20a871b0dba0a2c14787051ae24c3ca60441587ee0d94002875b04de17a42f384fb0dba0a2c14786fb082a2fe227dcdfb09f61c4c1fb8365000a15449de85048aa310541b2800504de179c2f5833b05060a34182802b0a0a019431386350432038434085e50ce239d473c8d230c5236bc0a6803114d639b40b785852b3d13ee1b284fb000914161b68d6c882b0af416b8e0087ef0d94002826f0716038428283f708120d8420a871b06d637ea27dd52d1ada0db46fd43f78a0a11a41fb84050bd217ac1e886330c6a109c282846906ca00141fb840509f61d6c13785e90bce18cc313871b0e7a1b7227dc4fb0e360ab400c91f089f717a42f583d10c6618d421343f786ca001428284692a5a0cfc18a84b90eb609bc1c583d307de13ec2f882f30b2a15443198635084a0014137875b09f654b41fb8883110a490447186bd0186050c07b86bf0d9a0db46f946cd8a9617942078e030aae37fc8f887030022499235fc49d18211af66b18d771aea1bb48ee45f186ca0014137875b0bce1c6c96b459d9b22155c6c6450586ca00143ad826f0c6618d49de85050a4610142ce85db884623d22cec4fb0716134419185519abe0db46e44523889e5302282c365000a1d6c137838b07fe1024a6083b711ea13ec26883231bb513ee2f485e724011346179859517f112e601c80371b05111e2a989fa888b398c2aa8e5c887f39a42f98e5a882b17a42f38c4688230b7c70243f780720b2413c42359bf638241fc8dc88017038433884af0d02161c2f285f3160a31540fc85571cc500260708671095e1a042c385e51a66002468840058bca00146e68e13001608d4698903d2a020d3c1a883f907ee0fac70b8d451c4638ac7088d871c1e1bbcbd44235800a37347098a53034f17a42f2870507f21faa005c00b1c2100c62ab89d88017346470980051b9a18d431384111b0e08640fc80311c3e10540d38d45009a0d3c11a800b2f2e2c241f28e2a834f00c40028dcd0c4e179431881a72b3e58f492841a7834e382c68c814d082a00c470f80051b9a384c2088d8703f2189c31a821905aa18c470b852d13b2141c2ab8b091c460f944fe8e2a882b00c40028dcd1c2609963138633289d00c668c80051b9a384c2088d8703f2189c31a8219034e382c16a826b0d0217a42f385e50ce21bec0188d4504ca0b8438a8af90dba10541fc8e2b0be6385cacf92512476146c3b98584882b351470980051b9a1a04338930311660d4470b85871c46155c57b44118bca17ac02883f7039d09966f6805f005e069c705814d05aa07e4045883f04ca104470783d70a4910462f485eb0c6618d421383cc84cb069c70582d51c2600146e683d307d614947074031800a373437d8d19034e382c16a8e130c6618d4313804d069e217c14d88d105c20f4c1f58d87043237b42128e0f006207e4292805f081e20fc44d8aff01160e6c21f42638a96567a11fc5e50bd618d4313971e846b179431886270a5a14bc2b7959e83ef17942f5962a834f00146e681a7000a373411a81f70d9a384a0fbc1f71a3200146e6823528a6361c01882b305ba0bac6f68e111c3e017c387823f1c2e141c4a7883f109a0994205840f2456383a11fc05f000a3734a298d8700621794928938d09ee0f4c1f9894f1432383a11ac0051b9a18cc3138e2b046a08fc1758808847f00146e680510c66189c14b86fb101108d670881f71a32361c01880051b9a179431a862703f2086411a82b305ba0bac6f68e1f00be1c3c37197311c2e494427b86de846b07dc68c81f9000a37342f2923b1c2e17cc57c82c305b637b45b18e1e83ef00146e681a7000a373431986271dc634c40e4c7051011069e1a18e12832b1b9c15d927a818b13dc05e40918a121caa005c5e5082100262f9855718a900167088e13001603140258009069217942f581c9032a043400c81f501220fec71586f107da383c4f48a2b1bda0ea415982e305ca346470f89bb000a221420588e305621c2c39241958c6a189c0ba8179043503166cf8a2b1bda0024005834902f218d431383a905c60864130400b812227a46a280390016346416780c51c3e5ba4440889f032a361c0fc8446832b18cc3138234818b002c68c82cf1a8a00e4004809113d228ac6f685e50e2a0b947538d6500b6030c06289c503ea07e46c394d905590316131883f108221f413f88bf0d7e38ac41583ef07f6383c0ca8d86801700245158ded00d20b8c00582d11a72387a005c009145637b4171921b1a8a09b434085e50ce2367c5138d870016387c38a95010f5236f470b85871c461bdc2ab81a71855002e5158ded0012486c713803913d25ba444288e30e1a1b9c39240099b3e382c16489e9145637b42f28009001601a4513804302e6361c01e80c5062a0c940898e230a9615d426b8e1b1c2e1bcc13f8883116e12dc27b850101720b9c70f40c5944e361c01e8173145637b402180690592) (q (ReplayFast.packedGroup 6 0x3c82394c9c10e5240924e0c9c120e20adc80b49c185760b1480749bba0d63b1c16d907c9373249c702498f8a7a4bfa378c6f1007a4ea24c2c45d28ca118a4bdd06b20220f847e7494f81c2251e49d8871046d248e80a906f07aa418247cc1e72cad23d61df87ca91cf1a8cbba48d991b20b3c16a90c891b3458c16590e291a31ba446c48c98f521cf22e6c6590b9922fe3478da0913f4d1441248678d2a57ac7c897789023204443388249137194c3594895a7d2084c0f2825c90f323b4b5c4873887a10dc56f431d942a432c896831d1ec121a6a54829290bf214c212485b861e31449ce82330d1921361948946882f419c20b90309093477c78a4843908621248ad83d5219d21261f183d9217d210e8b290c107ba454a41fc63324164bca41ac6a12121207e1f9956e8fb71bac01d84b68f77035c09b47a98f52052c0a98eaa8f533b040a48f808e7b4144765814d1e711bde242848317d51bbe38083471dc615b41a3925124760bac29746df8dce0b4c8ec46cd82c6523a35fc6530c851af6351938a8d6b1a54b6e82368897112c82e45f1a67a003ca4745e7801e4f622edc21105f516763bc81090b09161e32288c88aa30a942134525836606ac591452380224f0a27dc121230912e6b2886b4835f06bc5c844478df21bdc9714445844e1a7c4c7886b265d110634a94ba887f21e42074415802602e2207c695121d0fe623b847d18b50fde98e8214879f1c6427a428b901240f446a428180de526a13cc6a1101619d494992b704764dc44114273a20a0e1c8b74265886e0e748ae42638bd60f3a08dc66b2709018e42984268017111c5008e8e8013030c92080f701f6046c0d48834800f098c14583d30012001c25c800b00c609e4440889f06ca001413283731ccd099624e826501ae0dcc1b583131c0e1b3c03784410561098e131800700160d94002844f08d209cc03e838b0d0a18d427d88ff04a62ec45dd8481177d09ce3198635084509961b883731af5098e14583731cf9022e2ab8e6c80c7001c14583731bc9002e191800706ca0014509831505163794b528550800f0a2c1b280050116018c1418007046a098c73e400780c60a0c045800700120a2c1b280051cfa002c131d6a506ea35b2031c08b000e00241458365000a018c5fc833b0017179473c8e7d1cea1d2438686e10e4a2414463800b0ed6098c73640638c6218cc18a82352476362c73a8701088a39b401b82970e3e011c4ca8d231ada05340314235864e39e2045c265000f00241458365000a03841e986810bd218d4338862704e614142c38007066e55741fc8d3104320a041938bf905c208d46c98d111b1a16743a4808b082908d63198635084a0fdc6938e4b1cb608d46ff43f78bca155c62a8b030be610fc0fc8d3a8503189c31a821901c214142f28d911a663a1c7278e991cc600dc2f981f92dde2be442d82e10a4a380a003c0e10ce209cc34085050b0e00242f2800705da39e46c58e6d0aae30ac2f988031cfd001e07082730a0a00241458006811700bc0a6891324820dbc07b8d8501860b8438a925b1ab5001e73c8d231b1639f47368327029a00bc375855700162444489923d1086490447c80f701fa001c0d6808a84e71bec1b2800501c21a043388755088a0cec39987a7247616043bd423583f2103c57f400980120ad415e8dd700120b0415f82bd06ca001468f8e57066e34c472f400980120acc1b280050bd23614140827307ee0c54193923b1bf608d47018dff2aba1d543808df3112a37d21fbc2810012038434085e50ce20fdc291959f24a214142c28e010a3a0b6468b452380120fdc701828104e636141458e071bfe1bac2ab800b122248f4923823487ef0a04004828b06ca00143188633088a1e9438f4281801237241648df480171d242ab876a80130acc1458365000a0f4c2f28281006e002400597110e2a0fdc50985db05920b2c29195011cc6239c2f388831af63a2492080c30286155c07b45e78bca54041e986ed11ce1d2444289150ed6155c72d45238a4634da2edc2b32e2237942a8c3751abd1056375876a87ef09bc2f485e707ed002e004800b05920b3472f400b9bbe0b5c6eb4009882a10441b28005082a111415985510016348c6998d3b066e0c9c91d80091a4d002e2a88365000a10542228281056618d431382d51cae0cdc91d8e690432398c72d8327001515461fc8d2305aa395a291c3751a19141634085e50ce2567c928851b0b09111613785e90bce1d5438086dc882b1c5420a82d505b2397a20ac715082a34bc16b8d1e882b0acc1b280050d8e011c14b85e70bd609bc034802b01ae0cdc6b682b306ca00143638047052e0cdc14583751cf90a061458365000a09bc1e985e70bd6364c14084450e2a363c16c8d11008e01a401580d7082911161e98365000a0a041458d930566104468882d91b1e5c4420ac3751ab50a06159826f0bd2179c2f284b91b060c8c16682cb1b1e3444b8887152a02356c6c680c302861bcc1408883248203dc2ce83f78eaa4d62145c3f7051636221fbc28b06ca00141fb93bd2a5a11a472b43f785160fdc1b68d6a87ef105418a83f709720a2c1b2800507160f4c2f28e57067e11a46eb8d6b1bea398c06181430e36239c8f888830032490415680f70a9611142ab897b1cb510561458365000a141472b8df50a46) (ReplayFast.packedGroup 6 0x46496292fd11d623b447b88cb25924a4c4558531090a32046828cfd0b3e50c448c849f0c42294633483730b3114c66718c7119ca336440689190f1214c44144a47948e33942418bf0948f121424d8be094872c8c2428b3293af275c64984851941287e080936693f71904317974a93af11f424b8ce4939b18fc9e349c38ade0d824bfccd1090a33d22e6c0af0b99156eae3855b0c26521a2add5c7186e156a2cfc433087232849628c8089a3473487683291ee511c615d8ee488d701c4318868d0b3e5d02157c9d7097501de2e7812d14ee134403b83a7055e09aca2480a503150abe03b83a709a204b453b82af03e211ac17982f10f260294586891688d704b403b83a709a229dc2e7826d014a25fc0c542af80ee0e9c09689e709a229dc157826d014a0bec3c9891709e20ac2157c3a704a31d041794077825a1344595825108d629dc2e787ad055e11c44fd8a430f2635c44e68077143e270a521c5cf025a1eb44fd8a7728264cdc48b8d2d00ee1e944e68a1f17fe2c0c57784331f5e44541c391b8943f235450b8ff92b5d27ee0e389fb0096062a238c47109a101de13580772b1d279e3c7940680ef2754023807688e304b40f887a50f2a245c315863d09e213bc2388808855f094426887ad025a1e943ca891709e213bc1579331055a27346008af316a6308c2208c1a855f0abc4e68c1118022bcc5a98c23142e51ca238d33108e24fb24e6c5951042011cac7452598ee125c62e44d18a4a13424e3c04d2d9d14963cc812d0b9e524a268c5cf0a4a0e9c595846b025a29dc4e389cd02e602948c8836104da13424e6c5cf025a29dc29283a705f6271e096826b014a062c02694988a4b2cac235812d14ee173c29283a512861e344f3826b138e47c41ae81052931271e2358b2b0a4a250c3c689e704d60e940968a770b9e4cc44e689c700ed279e1d2812d14ee173c1b08359148605cc1379331139a01da292c9e70a4927fe15d911293cf173c1c587b90f1e1e3418789ff02e625944f349ff87160c849b0807c8a4b04b42e7852502fe1ee43c7878d1c0a0c3c1bc45258b9e14940bc89650f721e3c91989e7855a53241d787bd17f1149609685cf03161e84a4941af8a4a06bc56949898b7653ea128c12d04aa0794128446b825a26242e78a7708d62c144f387a11611279e0c780430319276e53b83a7014a063a4c4c97d025a11b4998846b14ee173c239898913b6270c052818b069e04144f349db93b62624096846d266209542358a77143e02944ff4a1f943e304424b8c26943f287c52384851831291e0ed848116be50c461a4a1f95e2120457d49db931204b4236933104aa11ac53b89db13fe029450bca17087210ac57849ff88e604b42e7818b069e27fa50bcc11085e2bca4ffc473025a4cc453b85cf031601dc08289cd13cf52543cc82fa93b72624239812d08da4cc42358a770b9e270c052818b069e59ea3f7c7ef1fcd01de096818b020a555ca4b8076931304b4239846b14ee173c4c4834f0316271e0239498931304b42369331131211cc23589c6939b35c46968916938f0acc0968a770b9e5264a4981051ae20d6c3c98594931311cc096846d266209542358a770b9e0cfc19e8337089e062ca4c9493278e27ec05280a727aa35c4317863f0c82296c33992a90f32165440487cd1312270e6068bff090230024c4cfe3138626246128af316a6124c6114989890226224e1cc17182a16ec6094989983230cc5af8afb08564a9a4b2d47f0a7a2bfa235cb2b04aa11ac4b2897d874a11ca4b2c46d025a4cc42e7818b00f211cc137826b06b61de44b289f313c628bc4c8896f169e51ca4b2c96513b610e44be8a05134251cc531497d887212044c489ff10ea06ac4b4c64d26d925964be848112c911ae12a826b04da05e40b9846b0e820bd2235c12d13864cc4235810912d2278c5058a2f132211044b74969938e27344b4847b12f92736136843d139a279c528899b142e1a7c0d5822726f255c40448a46939b12144f589a10882287a4e3c9c9139a11ec4e34b4f93e6278c217896e938758cc135826d04e2276c1ef8803075e270a4edc9e313b612044f54b2b825a2cac31f8a5b0d12093a4e1c9cd139212044e14b2b825a0942586c63d28592c2609685cf0b4e245c34496b0960b04b401594972a8e51fa581cc0b180616ec6024aff801e006408a4afd80be1c3ca3b462d8c5618b438f4af9a28e0dd47d04a77895a29da57bc6730cee037a572c31922852b16808903b062e4132418c4ab095a168c01f43bd877a20c24fcc4ab095a00fc2e789f8951f1d6c3c84a6b81a229aa4fcc5a3277a31442d246978d2e27e253bc4ab14b600fa537d15d1fda0f5c8aa4a6d9c66385418c8d4e86430c845368a6f06323dd2537d14514db0c9c18d8f5694d7010c08a4a6786da4402530c3e52039296e2e785a494ab083cb668fe494a7006c00781ce949b107c5024a378c0e2b924a0ca37128240641918f3c946f402cb128f2e942b04b4ab6431d942a0c72515c30b2a86036c1254a278a7a541a510c1b303562cca45ac8b525c50c7618e8a21065242aa510cf45063e3d521edca21144e3fac1ed9152944f0f841ea8fe8944343047f98fda94330084009810c942700447fa4a0187b2374a4fdc20b13d301140e349cf8e0a31324e2c047052527061c58153028e))) (q (ReplayFast.packedGroup 6 0x31e62f78c3788fa11dc645461383ca094c490821f269e4f5a2f7c1ff0bde12143094867815252ca309d2c5266207943fc842700de2c0c32d869b0c26191447e91e511da4a4c3968867190a06cc585891b26ca08dc67d87cd095e0384b4748678bda4b148f288f7268e2c0c47e87f924960f0c32d81e5084e5c949988119113e496c3a08397101230dca1385c10b721c0c63c8dc118fd184e3fc924b2662046496285ed158e341c641951f1a12184c32388cd19e21cfc9cb94270e061bf46e08cff2b8e33e42e8948f0b0517be43384851a0114de2db84db27325df4ae385370bdd34065288967113e2c4623e8c62949b17cc87b48fd9592227c551486791fa07fc242886714a2345caa881e50cb633bc9e38131025e11f45038a4d0055219e43381e514a24f1c08c8b1108fa0e5c64e9343193d2d3e3e695c290cf219c5a78d011a2f259c322955103ca196caed88f716224d1c9e3847d023204c40978a07149a3064015839d037e4fa40ad80ab0b82326a680d55108fa281c5268d00969f14f42e395072aa2196c1208d3714ca298c65183971a0230d41558431053e440c5a791129a03079432d874119de52d429e85c72a0e504c2d2878d0c7a3582433c09514a2219c4b3c47d1949219e322811903ca1a6caed88ed11ee4a4c45593471a023a4c588847d1832327c1ce85b9093e259c4339099193630fc16185d108d2446a680c6452bb623dc9a388ed252604640f28741162211f41cb8c9f0b72219c61b8c3f196b1fdc605c3a318152c4623e8aa894a311f465148fdae6607fa45dc72b105f51d400045bd8b7a021ca6845e18e7e195c6e044fb96222cda21fc0e12be107fe0ff84851a2e13ec21f84e588ee2c6a21fc69b035a19247ea95db026a349c47687cd0ff207c4949872d256e4e5c9ba9345246208dc4df8825196a346410f80e1095e1d8caf88aaf27be0e5c21f41e1905e23f40f084e5117513ee24085e108ea2c6a0ffc4fb03fe12144aa8d65166e341c6528c8526624af408c8261025a340421c869b2862479431088eb11da23dc4659293115608ec528849e9acb3594588cb11113e2cd26b2c9550d361924a8f8c8318c6576c99892bd11da0984949872d256e05840b79345046e26fc41284af0ec6155c2c18c7c83ff13ec24081ff166e341c642881d887251ca0ffc1ff113e20740ed8b1083ff320c59a81ff20a913ee23e92c5090a1a6c6528ca3162e1914aed81ad11d623b446592930e5a4adc9a2823b046e26fc412866901c2155c2578763193a57c42c18aa90b8e174464f84fb1935358e95d81349abf158c0894c17982e4cc26aec12d2ec5356e65f84751945217e0f286b10cb60954a7a885f0456511a6a7c48308fa2f2a6a2c7f92cb91fc63fc81e90fe134ee41384249a47348c6924d37958e298c53294f517e92f262408bc89a6710f48254d2f97ea11e465f4d279946460c64545e183b610cc2f0942f090232fa692c48315d9348e6918ca3283a2f2a691c47f08662fd4a718bca914f0e7445344bf8b06161425f93d091af4d341ff48278c86249cb8b44fd8d36209c27e88d6914f10f404188a69a1306cc6844d1fa886190a4aac1b312a9346665c94451969217e0f2865b0ff22efc9659727075a17ac0ce885e9a2f33046839183166d344669581e9076e5544212802b1c0a0c1438e902908c917e62fb85f89a1b0a941794851890a2f2a40ec81d09022c4240ec433285e120464141ff901a2cd40ff881d10a134263eb883499eb16fc075921c8e771b1c39d956299df06fcbaf4bffa85a108c5ff82fa99c710e49a04cd1a3d20f32663cfa525de44a2139c2731f4931561178466821f010cb7b810e98970d644e3835c8d6f006c0f186b684ef1c3413b4aeb989631545748aeb15c24124aed4c55904e235c113872d17aa2f5c47695da989719143248ae896cb1d8c5b24c378cb6056c61b8808988f0b3c8614c4583661f5c8dd4c39924e496a1f4c3ab086e0fa261bc1a52ce9227e0d9947a8b9304b42e441ff835a192434d81ff10ca4a4c95b889e98571de43dc4c2582425df260bc46b0c8530562a1876098271fec2114c0b8e820a0cab14c0983ce086a603d5dd031d301621d92b298071a1c344846098034adc94995cc97ff0ee40524bf9844e57da5f8d1ab064a437a25cc693102612e25dfc6b12d3e38a4bb047f18cb6202410c87f1084d2ef62dc86ac977702cc44a4bb18cea1a1c2c04b6f80ca55aa5b2d53f08092d8e11395ea8a6314c423b849119c92bbe6408441166514c62988aee9607095495e4a4788fa2dea468c2410bc6097481545ef8f062342298ca470a622c0c2f747758ede1dd22f7c9d703d217bc96087f90cb607a458492bd2662492c12a8119084e0f0c55b806f2e4a0e5c156874110121f34a138703090a34145b196932d8e33bc6e08cfc96c707a447688f7106a4d1c0d295d102b6170467745ef8ff2196c0f4869517c2339495e92c52496095421383c107862adc6719725101a2c143a088090f9a509c381882312764b84b4986ad198e16b42f74b4f88d20ea2595c5d101665dba586c47d19412c262428bf083931bec0e44b05855a3814007971e9607120c24d8ce495f74434459897895e31744adf45318a622bbe5c88a5b890a2e9a298c531148f32b42428cba8a63290c4eb8a47257a4cc4130812d2662) (q (ReplayFast.packedGroup 6 0x2cbc97e864d08ea23b44778c9d25264dbc3fc81f125be190c4049397034a1364390874119da183461684af0112143a2cfc9670b3e5ccc32985e50d6218843fc81f1257a4cc4a168125025a05b40b781670eca095a510d3010d5924b697e88eb11ee232c45593b5267230c2310c92d14422d3c97e864d11d623bc47b88cb25ea22ac58884392f1e505c24f81d30c420dcc9e38eb7025a327a510cc7d165e207464e492dae6624b24bec1bb2a9524b66418a630ca617943588b35087229443fc81f1257a4cc4092812d02da05bc0b38765186a209c1c99571173a0224678476583e21ac43fc86430e82492c21382fb0782214c93b80550a5503be07787648b3f34146818c810b3e30a412a8b032ec630cc7498ca1053e0e4c813897d2041167e5998a2125fa167ca37892d11d623b447b8ca10c42232c94988ab2662246424f8119025a19a41b9859919f9259e9628b0d0ca61fa44e68b3115c2259c5a7c47d162d259e4b392fd11ee22ac4768c01169e2cb423e8c19176710f499c4b4f88fa30fa570d2c515c12cc69628a50965b1d0465a8808961b4b145864aeb98fa32e42208b2e95c311f464e49cd83ca09546ca49ab8b4a00fa261c4c30c191cd60ad89550ca61cd44d589cd03ca09541168c370ff240b4b4f893e939b25542ea8fd50d2a273497e8a1b16362cdc4f5d237240e181a4e6c8ed256e2b84b3987cd13d627340d584e495c30694291846d0d46265c94992b713d608dc9a292df0f9a038466088e72cca2094264829b0616532c62149ab8e6a194c2f285d50d625dc43f481c5124a06943038a4b13562ab63fc81f110121d0412b49ab94a2287454f89ab025a526254fc6951559277e6ad8ae1153e06ac4ef4ae1963611d458b4a9f953e322c2208c62955b4bf454f88ed2eaa322a4d5c69516362cc459692df23fe53fa39ad7330ca608bc2f285d50d622a2439a87f903e24af499889ab02ce018c4f0c73f2bc91cd65258735246e294450e84a30b23164423e8b170356318a39aca4b132e194c0d29633094629442c88607097a1cd43f0921313c1164634a847d162e326c64f8c6325fa136c2da843911d623b447b88cb252622ac11d849f0cd20dcc2c84a9f886651ba544ca4b045e1ac496287e911ce181c2578a510d2a28742518a8908fa2c5c64d8c9f1832022487b4a898fd21a8c4cb86530bca1d04b4088090d1a14fc9794a1d88fa281250dc69525fa4df43258b2c93db27ac0d58c6925a232124f5d29325be20d466049e18d46265c52586530bca48dc25e87352c661b74af392048e6b174c39a49df98d211d463149cd98d24e8c64249ad821204942a08305240526ae09689cd0b9125562988d0283bf077c0aa48fd815a4b62354c6a92621235e9d580768f07235c200465f8b8e45a2309d69f0ff2196c4a988090e721cbc3d987a50dba0c1c62544fb815e175cba9441988460fb4b0d415b890a056a0eec7790baa0e944bc910d0f721cfc928415b82b6077427d86130cbe1e0c20c84791981106632d85ed03d2479447692930bc6069446884190ff20864aad92cb030205fc110869b047a038495b88fd08f2587465c85bb096246c424e917291fb57c45a78c7e8f0713ecad8465f89f6197a309c1dd02b613ec32d869b0bda17745ec8bf717ea089c40986a723ca23ac476866d25264adc46d943b25a220940d280e10f9a153c5f6865f0ff207a463f93972cb117be227842289f7120c27d44fd815a4e0a27dcbf709f62f0c9638d4e89f7227c5fa43ef8fee1fd479d41dd8906077212bc827084d077612b815b09fa077423d8ae083bb056c12b83ef0ff2077432481ad0d362bac27d87cd23ca4e5c476929326ea2f3c5d98089087a4db20eec649035a056c12b83ef09fa1fe434d82b315d61f349cb85ef23ca23ac47688ef11964a4c39692b726de4dd49b289ad13562f5c5e784af0f9e59f4624823b046e1d8c5e8866901c2160caf885c715122f4c04295390e9207722f7c47b17a913f65ec8bf715da4dd4324929311da576c69743ef84ae056c32f425782b6095c24283ee89f7096c2f68bf315d22edc0d684fd087a3f343e694d9272e2fa4a7284f981123b121f7cd2307de120c5fb8aed1772227c21e8bc3285e074c96043ef8d3630d45fa8b35087a08840d6864920c5095e0ad84f9090a04fc12b85ed07de17bc0e5895509f63f3421c941d178513e627c815b090a096c2f685ef0396255447e8fcd074e12747e445ef9a464b044fd87cd026a349227cc15b07f312141f7c48317e907fe1948f3482b707fc2f7815b09f20fe430983ef08f64794476872d2526191434d8c6703661204955823716164d9464487cd01c232dc2578c7e8c27227c242847718d10fe627c83f907de11ec2f68aad143a286c240885f19110fe62f6889f07f2120423d861287f3227c2f689eb11fa27b442f83f88c272a7c62d89df13c2217a27cc4f908ee32f227cc4851906311465f43f5810e38ec27c415b890a056a0eed0230f06077487b415b8bde31e40ad83ef88ee33020adc1ff177e1a6c7ea86452bb623b447b9293268e33fc23b87f903ca196c35883970846109c0ad88270d0a094c92d95210d9e1cbcb648809000a0fbc1bf8e7c82b707943fc84230d6238a4b4f865b05661d046778613101204641fa815b0b82598267fc477155d31fe3fc865b2d1d) (ReplayFast.packedGroup 6 0x208c3f4865304421a542058487143623ac476813b2526178c11e81a501c25dc430688f324a636dc2028119076e232427c493f8ff2097458487e9104624fc9cb80bd14b9197e12e8a5714be197c4118a93090e281252fc487158d295e3fc8bef0fd2208c9cb892d017a297a503c7cd24e125762438aa291e729cc4198b2e9047196c3f481c3124a410c10992a312b908e6241823889f707a4503969f0ca64b2c27d82190462028c04b817302ce4c74695830515ee037c2a093be86ef1fe4453865312a620249cb872f0f321e9490986dd060e1d8211cc11b104608e450e837708fe121447947618ec25a743398e4d25cd281e01f86af14ad23ce34a87f91786281c5dc843711e64df4356864b0b5a2fac057873f09f64d449cb4a0797ee1a540f4892d0ab21f3430281a528b620d45f588ed0c964df2453c6530fca5a522cec5d50b390dde241825b06ee11fc242869515da2f0c5fb8bb90c9a06ac21c95db26da23b447b807901124a4c4558beb046e127c2eb88a690ef16bc9cc437786ee24b43e6847f103b121434a8aed17863cb45fb447f890a2fd21bbc3772b72121c40e847f162d20760eb847f2f1e318a1bbca07090a2bb45e1881d179508e608d88230ca60ddc3f48a1d0ff253cc359892d272e096c3d987390f6229440c781910232038453181a514ca08e454494c510ed2a266db8a9294cb096c3fc939714bb121452e4a638fd2194cbb893f70c1929765768bb914ba2faa52fcae917d22edc52ec089087a3b12528c5e5253a4b5227dc0af0e7e4fcc27d455f8ed203c49ca945f0cd2157a50ec11b10a3120c23e8850940f2f245fa49df8e7e13ea48fc1c111e1066632986a32ce65294a5381992e51229e070960e912b06ac2f1486783ae5e3a411c11b02b61e2e2418b088cbf121c68144458f1211122cdc1ab114d164694992b725364d8a214c22f0d62166a20cd6b90c422c2c47684af034a4adcb8e860c8237121408d426583ca196c40487411609046e23b84290b22219c503841908fa33fc411846d0d2a33046458c6904ca3074496865f0f9a32e4b5c8833023623b2132c43704ca1eb43d087b70f6646ac8d691a723521b843a4870d0b8216e43918e3d0f15197e0f286b1125a0e5c15986530bca1fe43218423084e247c4938895133e5984a9382e30b82197a411d4f32086249455484af0c4232723b2d6b9161620cc31088ed034a19ac25792b72c12208a310c0eb2d7220cc47686691146478a20cc4290b22219c503876509f2098454489df083211dc34a8b1b18d207ee32692fd03f606ac21c88f70d6a4db4455975a883307c43fc8a890d2a194c3f486210d665dc43d9841893bf2c5c4ef8c9d2ee62a7a27cc261155e29cc55484410ff22a8c49f87e915324e5c21e8abf017a13e23b2c4290b22219c5038a1d08161a544ef87e915121884bb88607034a286c8ff8764943b11d45574a078b223f52502c7f90ca61fa449f86b3186a1ecc1ce8d3293db1b6c905495b8ca61fa40e1895b20852576a77880892b72494a78486782b625522cdc7f9182d16460ad842912aa11f44338591140a166c2df80eb03ca1a5432996b9161623b447b81a525264d1c4f6459b940a07942c886950ca617943588ac91552256c4ae8aeb0ff24cc447588ed0c86046492584271196300426c83c3124e4ed454e8ac31e7616842cd88270e820e8c3dc4a058b22098495e8a89155116462c88095023229740f286530bca08bc3588a050ff2295ca1686432496109c03883c10786249c5868cfb140e04bc413802b0152070444a4a078bca194c4938b0d0c86136408c8cf310a616e49cb977914be1f9462b86730cea180c36e8771060e2eeca908760940b194c2f28a07194a281464e89970d4629445568c9f0c8616e450e4a5d83ca194c2f2822f0d622b04554895b12ba1fe492584270786164e4938b0c8b23194c11786b104c24af45038ca515522c5c5028c9d25fa1a8c47588ed119629742518591193e04642dc8593273213645708c9a90cf255432985e5045e1ac45328a6319461fe40f892bd2662190c13080712496109c1e08927104e24b43f2921308d6180c5dd821910ce214a586c5e5132e1a8c577d2132e312bae4ae895b0ca64df4356864b0b5a16c455f978b15852a26075869f0ca65ae458588ed034a4a4c45192b726c619a433591e3095e18343e687e9104632140d58b369497172cbc449e18ba2278250ec4d914bd16465258653045e544c31f8a1d1512128c2c88ae18e7e1744bbb4a5f8d2a1ab44758a5f11d92ab63fb92f32426481252fc8cb14ba164a510c5b1144251aa52ec5e50cd214cc13cc2790d192946996881924264bccb1d49edac8e3f12223c7e92742111c359496784aa2582496c7f9125924fe3f4892d8ca65d2a43ac7f90ca617949478062824f049c03b4429890a10a239ac7f92495167e2dd8e3888531cd4358815b0b3e259c528842903ca09541168c3709cb5a7c714893e8853167c528865310ea277c3fc8fd515d6297427289ed0f9a10a421c843d181910a62f281f10d62209c32184d90852529c33b8253023204b44964a5d8ff21d0440487cd09ca27b697e88ed256e27b2528ca5f1a06297465d8aef08ea217c650496782b61cd42cf86b112aa179432987e9155a30da3b2ca9f25be2c6a310c7e90ca617943588cf91972)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5d9c48c46159112018a196cdcb104d044e355806302362c94639861519a6044c08d8ce701e2046c406876928be24ec49c8871111a0cb45f182212bed0cb608d8c29184609d41c6832c8227018c18a86150226046c55c8cd301e2339c23987691eea1eb4a3346158236185441a8be28c2b1aac08d8ce7101a31cc42a8ce1283e233430a86471262332496488290efa233c3c48cda90ab046c59281e5146628bc42a82552801215608d8b25123e19540f28063062a11cc55c80e910aa3cd43588a1d267a5db242ac11b164a247c32a8063062a11cc67386ab132e0a6c4358855246e082c4f0486b82362ae407486b10d4228cc517886b127621c4af5943b043e128c657486b8b8e14f4a83899710c21a8c2f2880d0d420c549c488250f9a1d8c97588092c96531c3d992132d761ef242ac11b1992247c18a899705362ae407486a30caa17940f286b119ce1a842398c73146628bc66d85b710d657ac11b943b043e06948d29739195e2ab410c93891006214c03c95fb127602e442a938705e521ae43588cb10cd242e87783d5231921be0ce866090cb5d9c439481d923e2072031c063106b126c355c11b19d11aa666f91f91999198e1d281092bd9186e22884228b9317245488089156117260428083183d164e76f8f1707ba3bea26ed213129913169db88e084cb109c53b80ef8bca164a031c265023601f45f180ef0236018c6698c7319ce33a4406905519c206ac35081f514ca07c43fc94ab19b6137455c84c5195e089c8dd88db0f9a21ac49686a91846186c308843b266513160f887f90bca194c4858a33145e4af49989729024a05bc0b383c100561314b3844dd8236339c350813f01d6098411b92bd10d632bc23682271b5a1aa2222c497192903be08d806319a631cc2e48ab9023633246738ce9101a415467086530bca28b451880ef192a1fe426e8caf257a4cc4096816d0889137608d8ce719d2203482a8ce103561a8411391bb0f9a24b4611843b1e8111160f886b10c86046c6648cdb10a616bc26e8445195d137666485af257a4cc40b792630f124ab48bc40ef8c9e06ac40686a12866505c3328223044a219426f84dd25264adc41a8237104a1f443ea80ee8b93046c664864f18e606ac0fa813f010a03ac1308663046e11b443792bd25ea505c64a40638236018c67444c989b2136c2e48cda80c7046c6398ce7101a415467089970ca628cc51780630c0e12f439f85d1214e1f84293853f242d018e3bc811b18e6339c406905519c2265c3518a33145e332432786ab157204242ea910d0f164e2c2c284c919b614fc04084db25e6018c3328c9480c7194c2ea86a30ef204249c586b10bca018a355c11b1992193c63981ab146628bc67381f5027e0214130866308da08bc95e84a3192a336c26d86658d56076c3f98664951b4bd4a0b46639d8e198c7e74665a82e1994a194a898c92547a53bc7fb0786492a132c11b04ca01f2539c11b00f923363eb938884cb2994132811b0b2333a42488cae84cb29cc0f4811b19ce31cc5f18a3319d21ac45819331045e2ae408c865b0ff2109c21183c30782164467088f1283e0994582864707461fac7958cc90d9202cc46145918ff2046c67386a1146628bc2f28643104e249c26c892d161a1f343f28cd30dba484c2c888cd2b8e3cec37b8cda94e7046c5924a658236325424b8ce894c7046c58c8b13091a2ca252fd15d0646437a2a8c7fd0aa12976143873a936f0b843dc412b8b9e581409589b694af00fc0968a76877306e41dc93ae946f3bcc0a08fa483bf03a40ef823694430c5418b83192022313c79a4a1d82261a8c7f749d393a60d8250dd2eb24a528163cf818a937f0e9408495fc937b49740f88bff05f64e7c11649b7abe6063a4b1d5d110a52576124864292b31dd42bf494da87a118a12cc5b104b120c641894948f1704043c548fd84aa23f230ec6e50c392136061884c91eb3cdc4a646df80661b7a3edc5570fb5205e40b88f4927f057c4ac469b8d3626fa495c0351379247e32a891e91e7172c4db4859894e2162478c6d12e4923461599570919314f4b8a48c399ee24aa452c03d2d5d21863fb88608a770e9429d4899890a3f5243bc0792e9d21ce350896290c750e4b9f81471d790fee91b83fb0c0d19963328862838b07144784231837608c2433c789184920762e8840b2e991e2e2ea92448def1e341838c148cbf1abc3fe963a8b3716e43c484e08a6b1e245104419a5c22ef2205c541246e12f42e881bb2dc5101629a887687f3192caed43f783ca095411683f687d31c3446142398742589a0adcd2b1619046e241811b02b607ee2428bf682b7046c0ad8239143a10141f483f90f16194c2f287f904ba07ec0f492cb114e07042058299090a2f0c5dc8437073a36ac82587b3104e1ca2205c1fb2596069434a892d286a1f3441a88ed121e1bda0fdc6530d2a102c2cd84190cbe07ec5738add10e60e7424f88a511524adc9709389121e1f3451b41fb8d2a07ea32fcbaf15be21cc1ce934125f9166e5e18aed0b362ee2205c92d0f9a20721f4c40507f2097427c895d08161fe4243886714e607a496588d1034a21bc949889911da576c3258abf286a4e5c2118a990f9a0fa227cc485151910163fc825d0cbe24fc29886530fd2208c35993970f661d043d880bd0809102e2438ac8880b) (ReplayFast.packedGroup 6 0x194c8e988e696cb204c113869525fa23ac47688a125264adc46d943b274620940d280e10f9a2d9257ac4891925293697e95db0c962c722efc1c30caa2bd497584af0c4232a2253c4a70bbe19b2470c1c30caa2bd497584af2b9632a2451c085149a23822aed6b923fa5ae42df88ed1146157243ccc0110f1130e32884c296d707a40df80ab043119b640982270cd917de2fb89cf010e2b52567d33119a1191e3238acf08562b422fac69d0be9191e219843916d517de0fa8083139d17d625886470fae17dc2fa4be58ff207a421241fb83f62f9264fccd7091a323a64ec1b92a95326e32481ad03f92c265848be094f72aac08d8a7a89f313e45454b4397b6046c5a14a7f9562046c53f4c8b943e160a121c2212812090a640c08919892276760905305a6402a245c89d0916326244ec89d1901322624d8be4990b0d9481c4c819a8e2f1a63ecb1309322b8a63cc499154921a695b8868919b046c46643c7878e119a634cec1209e141c82945f98d3217e2633c14b02a23a6a631c14f1e39157e5bb8c8f0d42157a62fcc01191d316e5c78a7d0b662e3262bc05d1d9d313e2848d350dbd310e0eb864d0c01167e348859e979f2f3c62145af8b5e16ec2d88cc48c3b00d430e4a2f8b6616fc66d499b945e266a622c15f2dc1310e8e38f070a0e46fa620cc4318823112625c3191ee128be08d8a2e935707ac9d544ab895612b44d54c4398863c7a622cfa5028a45a2621cf5d02963dc2620c15102863ed261fcddb1c620c8c6a64af795ee38c259bc2bd058246a22d7ccc90b5e336a59ad6f5202112de59b84b722092b9e5738cc695d32ba48b5915d05b63bca56fcadf21863bcc169916a958f2b1c59a8ef2986f1bec1708297001e01449c18dfc986b294c9eb4c338e3648a2618c6c70d9254bc1564aed84b641fa150c00f05410c3e18a830e946f2bb451b4c2d82e651b2612c0d10672508a59acb3522d13076283979f0b8930661a28c4c982f142445d4c0da28253747b84bff82f241fa533c06724c10de6533837897ef011cab74bf582e641fa086c31502192d8633b8b60966f12dc59b90c293d306744f44bf39d8e3cd40a7907a97df194c32b925097db19d49364beb8cea4f8a5f4c67724d12f660f2825297af09841274bd58ace49e2314c25d206d15363148e56879753841e542b98572153488942b997aa0ae48d790de97ab3b7415b8efe97a71c1c02a829907460a6a5dfc53d2a292e765ce8bbf23520adc8764bd1a1e20c7c8a346cd80de1b325e7cbcf238214247824bcf8a02140c7844bb9977247325e5cedd1e160c7c7764bc99792434c1eb8fe097930f541f08ff0977f2efc5ce4b4f969e47225e1cbc321da3b7416d90de97872f0c16782d11e112f0e8d482d31dfd2efe16282bb21bd1c3e38786e70e4a5224a884bbd9f723c7c1948f9497770aa415580191c5d2ee6876831f22852ebe7ca831f1f411afe2f286be973b447485282d122252dd68e490eb06523dc25a7d141063e43aa59bc2b91de528de51b8f5c966b05247d24b33842208243214b318032004405d4b2fa4a61af49284a75965e0e5c1c98a74965f2d4c1ca8a7c96370c549ce4b178d625dfa588c08104a52c1638b879094cf299c7d083631f35299e1b38a6682e31f1481440ddaa5a1d6c06e8170958f2b1c783814b1d5d2be6179871b2ac50f4622d87c907a103f6774842481f303e400180fc8f970fc43e54af7800e3532576caed1d4a050c7574aed828e053478f40bd817202f432d95fa95d739fc73685f31b152ba65748f0905aa46a2574c2d905ae3bfa573caf906d20d9c7dd4ae1864a473256fcadf1dba0b648764adf859a0b2c78444b798be0b2c15a8ee680831bcc02084b72c7e065256ed54325124e041179266959313dc2694a9f8a0e2a7a563c153028e3ed2099c13f02652b0e137921321e52b060bd907e957f0b8c03286cd119e2632557c33328292aa60ba80431c6d0b9e173971081eb0ce491940c3805e030cb6595c101e92a8e03787ba953f00d43728189153b51d4aa24a99af6a5b2a549c2bb032a5224b954a918e020d1c7714a31807605442a98c4101f928b637f93f6939f29d4566808516a9253e3f39264929b1b94aa24111862a04424a3c0432b0d24e60908b8e911b22345c1848916ed21ae43588cd88ee12145c4488d88ee11f45ba488994e22c740438af290d72e0c2488b9690d31a74b3e48558b9229c241ac0dd24cd1aae3ae881a8ccb017484d44c5810a193c9b792f50989148e0ed84a503fa2384613807927223332264c11b151603ac5ee41ff80ba41fa0ccc3232021044e83f81ff2021018e031811b18e5018e08d8063022633a4673880d0356066466980f1128e517a0ccc0630226185408d8ce719d2203482a8ce10ca607d418a86a303322f8c12d822109321aac64a87cd125a529c434943e8333044c0fa80630c2a06ac08d8ce719d2203482a8ce110aa148c41a831503321f34a29886b1111066608d8ce7022633a4406905519c2018c0fa8615035620d43038cc90c9e13243328199192922262ea83150c0a160c3d6820328a9215641a888910aa3f82444c653062a046c9c6899f0c1a334c4e78f2690ab046c13a885518460e9c7f64835862a046c55c826101d23f3c41a8f3490d7253c9c448558d420c941918947104920d629193d28d57)) (q (ReplayFast.packedGroup 6 0x11f45c041df873209a4234807b172e0e6c55e815d8cb601f407481e510f2335c4928ce523ca23b447b9293268e08dc0d293e900f201f44d3815d03be16e42e081190d510e6e51f8a3b2ec10e66134846900f60fb413092bd0732046c56d8a8516d22e041cd8cec873301ec59483ed157a09a4234807d00f62e5c07492fd073223b47d9853087db01ec13483ed023611a45b48adb258a2e041c78cec87db01ec59483ed19ca0e663f485e504d201ec5cb864d08d201f451f8a3b045e1ac497e88ed11de30049b78cd709461a8c1fd899719be2ab41cc8ccc87db01ec1348b29172e11a403e8155835a1a4c97e88ed25261cb495b8c01268a335c0aa882484d301ec114826907d7046c5c4426980f608a4659407b890a01ec406826908d24b1403e83eb124a410c25784970abd0fae13492c500f61fa41f5826107da2ddc53e8ad30c9a576c47791e725ea27ec2528b5287db0984234807d258a1fa432986b10d2610fc97e8cf911da115c95b91e7143a59f44fd876311ea0ea44a043eb84d24b1423a826908d201f4962843f0c9a4bf447688ef18024dbc13492c5045e01ec3588a57092e1fa42f289f3191e0fec4cb86a3094632345568c91073316d426d8ca084d308a417e822900f62e0c1348aab0fd2177c58c92fd11da4adc13086530d621a4c3fc8cb51a0624b465d93290f660fac60d8a5111bd09a611482fd045201ec5c189cd16324bf447692b708de0e943f486b10d261fe465a8d03125a32ec99487b107da0fac60d86cb194e59cc2dd8ca882ab1d8c1fa407b84d201ec0aa8531258a11d420b869323ca23b495b967d0ec623dc9a3929311d64b2440681e508d201f40748237034a4fa403c92c50cb602547e281190b5a17040ef838b0732122c3f988290efa1ee43a0873f183d122e64695cf1821105e962832b892e2a920aac26900f620341148cad15561914aed8cbd11da23bc3e692b726de055417ec497190d0556322865b0d261fe435993290e421d043cc87b1194e306c2e080870a264d7428884b1195613649dd8ca880f709a4406822904c2122c962807b15a62e4453e8b770c9a479465e88ef0f9a4bd48f384c713f62d4a03dc53108d201f4962880d0d26177432291e5197a23ac47688ef11ee1f343e7929311164adc97a93472cfa1d9c02e82fd089e479ca4181d30c8227ec08c88ff277a01ec0d6823703fa03a4994885480f7203465e86930d4e29c44b6897115e62c4c07495eb07321fcc20b82370656088c112815511ba1c4403d86f0891709843498b19141a28246568b8308de2aac09a81ad25fa0c543e78b0b11d623b44778ca911964a4c39692b725ea1de444b82370d3659f410f80e1095e160c2e385d11956329c45194ad0a6d09a611482692e66282c507976084d308a41348b83258a11d624b8b7684d308a4134853108d201f496291e511da300423a8479a58a125c64744758d26479447692b72cfa1d8c396929307ea10fe24b8b1287eb06b434d8237095e10fa134c693163232b423781ad25fa23b4949872d256e08dc34d967d0aae12bc8868ca8845312441fa847507ea09a42488449172e08a455e80e7091508a61fa8269089208a4a79848a84530fd42488be719f601f45cb82690892339424586450ff233040f483a50452204c8f28cc711d6069445092cb27d235143d281732a7d0fd6134865b09221ac40f28479023626844d1933b150a552408d865b0ff253cc5d3864523ca330447787210e821cfc9b78b5f17361ecc3d8839d0b820fd223cc49104d22e5c32d8a3f14764cec55e848901cf089c51c8a3d0d261a9c3fc94f319ca17743228cf519821c843a0873f184e333448785c1010e23ac47688ef243a19b4949936f01c6039c11d84b9204614440d4874b09be20e2064c65b044e0324492848d154a20cc64740c9844e1a4c3538531198a17748f29569198e23ac47688ef0f9e1f4c0d285f30cda4a4c95b936f0432123411e967d102201e455289f1191a03242a785c110b2143219ac65b044e1a4c35387f929e614c42ee864523ca55a46638cc111d623b447787cd0f9e1f4c0d285f30e421cfc3369293256e4dbc9c1955b047a59f4408807901c203242a78c7f1986289442c850e84d309a4248833508eb046c23c8b4c866b1244134848f17cd09a623b8491165219345cb8269157a039466b864d19e2331cbb98ce484d31244134833502362b6c32684752bb62e0447b88ab02362b6c4d189a1074a1fe45d98b5f05061d044de433589222ca41348b97044e19341d2833510261a4c67892fd2c0e55a467288eb11da03843e688a1256e20943b1953f1a0612262448c989a0707c43fc892d197610925b2c64d2ad21f346788cc70a62069465a86530c1a5dc43d9925316c934063c887b899ff1e942ca4cfd862a11ba67dc31504d128ae18a8a2a99f31a4c97e805d24e933c63228cf099ef046c5d5447f88fe2f8a210c67708412d9e5b3811b00fa11a46574cf399d6046c5d64a2b94560172678c1ad198d33b632684332682576a2f1c221291a23b494988970bc60694668d7710a61331eb6995da96cf2e1c2348b66998b19146b34cc18cb620243e69568997f09bca108920997b1a4c9504cbb83e232e2526c8ed149932e62f28653104d32de09a8530996b1fa444d4ca3994614c2652c2212461328e11392309943) (q (ReplayFast.packedGroup 6 0x4bf447792f50c9a046c09a81ad0f9a09340e989fb03fa020c6084201a5fa23bc97a88ed0e5a193408d8135035a1a6c3e684af0a45071607883a507764b1423792fd11de4bd447588cb0c9a1ac408d8a5707ea17943f48653165a565414681db092e28ec61381c5086a335c100859f00f233342eb873f286e14bc66f84d90b624ed4a7e8eb6851b194c3f48a57258a4b244f98c971932055440695c5192204b42e789e7051a1df450a89170ce615142789768851b1fa4117807b10521fb440b88dd09ba3cec1468739099a1c221fac8ad092e0fd2456d2fd11da1cb4475811b192e3264649880d035a1a6c257910d191e57146248c910bc232321fac1db25fa23bc97a864d0236339409a81ad0f9a24f40fe8c2700f20a0c1d08c3b29b210220e2c6530fd2179411786b1135a59cc4cb86a3038a0fd40de803709e62c5a237c11b07764b14237454f82ce09822a1d25313a50eee08d891f077625b4078811b0a86162432987e925fa23b495b88eb0c9a01ec34a811b1026581c6638825034a5dc43068c9f0ec6038435385550a9e19b46d68e6f04c206142eb88ac8a87046c2a18589921e325a2a1c11b19e22bd21ddc11b123e255c50781f10ff250b497e88ef26de1ac44998cad0bca1fa43298cb5114e4e5c49687210e5e1e643d88ca71836294469d80890776162481186dd0b8232ac2a18a1514f524ce48f8957023632cc3fc92fd11da1cb447588cb0c9a03c434a8135035a4d943e684af272e329c6248ca9221a1de41308aab10ce32ac966893292af03c408d895712cb124467549578ff24bf447692b727461f349cb8b6488f3153c336445794ae255a1fac7e90bca1a8c4cb8037102e2bba114c11b18be325a078c3f5023601f44b292fd11da03c43f48229147628fc6758c0108ae335a114d2c5023611a497e88ed0236300424b81558fd24b144fb89f308ae323a078c531023601f44b28cb70f9a4bf447792f511da1cb432683f5258a06b434d84af01e2326467581550a462af2078c1ad023601f497e88ed25264b1411b80f108f2046c03e81ad25fa23b4949823701d24adc3968695092e046c5528229192d25961fa92c5128f046c237c43f16510fd648f811b00fa251c3a0846f07ea32d44b24947823601f448f894712cb25944b6cc87092e32ca4b2d2fd11da4a4c34a811b044e2fe4651823b2ee6327a4a3c11b00fa247c35881f10ff20fd44a0ccb9084d0fd697e88ed256e1cb494986950236328c6598cb1195a56eca2f967d19521d8c51583f504c1247e08d8b1909222ca2487c48d19d5240e1dd8c128e1f4784a69870e91eb04842dc869501d20e44917470f8b7e5342336c6a10cd912b615d870e81870504061440b895a102a478c07b29c123762559498914701ec63d46478236191a44bcd31186d222e90d8abe8c2b01ec30a487985b22a7a40cc6e12a891bde40c86f690e701ecacc42a192ca0a8214ec38b0539217e0af894690b301ec969440780f6101a201c07b0805102603d8408880301ec20043ff80f60ffa239c07b08e511b603d846c90ab15ec516483f80f627f241cc07b14911e0e03d95608ecf01eca9b455b8d22156a259c4b3038d10a60f88428806f18cc5564009806e00223b0c6c90ec112feb3f84be85170f4c145474b80f6118a205c91f081514d634885348e2301ec3c144e583d21392378d69f10bd1ade2f586b68ddf0b1c57e46c3808a2952354c639107d178e3fb88f084c7098c4f644478ca6111a235c63708d5177e377959e8abf1a84af5429d853a1b0a29bc65916d511166628255044e079434a937d11da4a4c527823a80f7111403d8cf28a2712045bf4445890a1112237c9fb0f9a1fa465b444580f61114234c497192d111603d8445120611a403d84911961111603d8c89062a11ba03dc44500f633dc222807b19d114463bc81090baa2fa2287c497094911be962846e89bf1a04a8344b9933a046c51944a5992a046c5be4445894a111403d8b93096312045be44a5888a01ec2528b49090e2e4a252c44500f62e4c962847b170d111603d844509222d9a222c31508de01ec222849b08fd115e32985e5045e1ac43518997155a205c404872f1619111608d92c5088908a6bb283f483bf3964670407b845201ec0ef83eb89060fea114c22900f6077c1fd8cb307d64b1c63043eb83be01ec1fd848307d6077c03d83fb172e2ca4234807d0d2652344768c010bc6335a1fdcb4d02362f9a1f5c1df04520fac65941df8936077a134c49916ed077e24281df04d201ec9638497178d077e03d822907f6077a134c48504d111562bc815887f7046c2438b3e84d301ec13483ed89362d02134c1df08d201f4134807b0d260fb497e88ed252630041fd85e310e62aca1fdca8b17ba03a411b81a5035a33421f6ca7115c631f443288730ff21f349499397149909a6406807b0d26077c234807d04b609a44c8899316822b4c24c948d0c9a2ddc4768cbd076e1fe495b87cd2cfa1da402e8b8d0bde17548f5958b03e607b44fd89950d66287c3d9818c84d301ec0ef825b04d211a403e92fd11da3004949872d0d264adcb3e876307da14c467c89f908ae11541378c5107f6122e24d8bdc87f717542f184a30d460fec5ed8db917bd0fb665283f517b909a624d8ae283bf01ec114849b179901ee03d826903be046c1cdd2c50733) (ReplayFast.packedGroup 6 0x46c71487f929564e5c3e687e1018233543ba881c8183089c4198695023627ac9688ccf083224ea004c00d023612cc004846f0012039408d8589001a032439f82270d2a1a9c08d88131066074429881a5035206c42ee864523ca55a466088eb11da23bc3e687d30f9e1fb445084a725264adc2018b632876209440883ab01c61dac22684911222099c0f08c98801300240648227001a046c0e885310366191463a873f0ff23302004c00d01921ac471480e5077214dc004811b12c9002611386950d4e204c41981d10a6206940d481b10bba19148f288f92ad223ac476802b0f9a1f4c3e788a1119619b42539293256e03042018b63047a209440883ab0ed61134486891304ce20ac36284e70012138c3c385b90b2d039609380e5156e0764093811b001a032411381e50d2a1fe4a559397157a2aec55a87cd26522054ab489eb12621844b5b8ab281cb049c08d84350c8a032439f800d0cb2049c08d87f910121f34ab48aba8193003409380e50192076432a86950476192c20788ed25264b7c0d2811b044e20cc64f92eb0f9a55a42c4423b8236131c64641d9823610d2064c1d90ff20a2c11380c910661a542e0840f252e08ea145c11b092233320ecc11b001a039432a80c9024e11240f28aa114fe1fe4325846d157655a466387cd034a0a2c10c40e5819211bc29883350236331406481d9087e31b40728c74887f032408d81d918d617043fc854b0192089c21f823a866b046c06481271542076455b40c9801a0324073c1c30fd2410c492925308110326073811b198a049c19a8c9f086a03940648cea866b14c408d8cc50d2a4df4476844511de4dbc39680e706690eee1ca85bc866b046c6628227001a079432d833501ca24744f78ccb034a59342df93e90f9a01e445e86b2866b003408d8cd7066a3352073c11b01ce1224064c11b024e00340f2848d0191039e08d8cc50d2a4df447588cb01ce046c662869526fa23b4949844516c601f43bc85c70a7a1ac40068e292a0e0ee403d81e50cb61fe42139515055a33bc14183a30775039e006811b088a131419a80e6898b33ac665886719b91116093800d02362af419a8aba875b33546248cca824f00341d6800d04aa11144e68127007e0794a7c84c5241d131e2468ccc898b046c259d6a1091a28ea222c00d0236111211dc44908da1a5435688ef26de23b495b800d0cb60794358811b043201e411d86bf09b212cc3e693a319963354325850d095e267a259d673051631b211dc6950d5a23b49498227047623bc9b7800d0236331429881b318ea31acab48cc10be622f2237c11b08de0764298446f98ee123462e444184e209ac200443f834a074634a823b03a214c221acabd091a2a92064c0c9192d0fd608d9094845b079412a822d0d62139471486f0877732fc1ac42238c3e4b920aac00f003612ca078c7f72725003611180f1001a046c1dd864d03564bf447792f5282e2a941fa8c9709261f34585815487eb046c6498a89192d0eee1118946860717042dc8ca72eae32aa111c00d04c24af4078811b044606ac97e8441196223bc555849315124bd43e68cad180a24b460d4223801a098495e891e82ab323c4738607095e088c64640f181e2046c63b8525023603c40068aa104c24af408d8b070236319497e88ed256e4a4c326869518ea4a2c66380e502aa328a146c2870db908a6335855e844b0c144c242238b821312100c74d244e0c0a0e2cb0b038a18820ecc1b30d2a074496f41c5895e48d20aac7cd034a59cc636400d801a03c434a811b02aa0764111864d25fa23ac47688ef11964a4c97a8201282e325ca0f84931232203464987cd0cd2071464882252b8a323a112c607191a1e24a9c41c583564a4c08d9417192e08dc070941f192627cc4fb822f025a173c251822900fa0e940c58079261a074c0e2422382362ca4006843e83b303c4006811b0a49055608d815514c6193497e844111de2a346434155823631dc62e848d18c901fe274828d276100360f880f10d620eec0069331257a04640b7812d02ce05b403f92fd11da4a4c47588cb023605546758cdf1512124c48c8ce50f9a19a43fc8875230a309c65c88d11999055697e88ed0e5a4a4c47588cb0d2a046c3fc81550a6a1e2427085b503b214c435f84d90b3219a448c8cd513c2332a0ecc11b15121a6c66584af2ce105563fc81ab0d2a046c66e8a89092633643e6892d184232e421d88d1190225a203fd2fd11d64b24465811b18ee31bc3c496b30a6a16d46368c6b18ea1e2497e88eb2592046c40688290fda278439f86571ac631c2006c0f10776055497e88ed252623ac964869502360fd422081ab141a2824658947b0926203448c8cad0f9a1f443ea8225044624b460d843b2a1625a431181d900fe20a400687810f0a24021fac0f10776055408d849118c90eee078869502362c1c594891f26624af408c812d02ce2c843c4853509c22c7c2da8b1d164e046c40684b513c22c8a093c5cf077618fc0f58126877704b411688d6851b195c9af4201823631dca0b8c9882ab046c0aa41c5a7f208ea0aacc77088232ca078c3bb038a098495e846f25fa23bc97a80f10236055464c8abd098e309c1008ce50fd2194c596415587760714130846f01e2125c95e822f02362a941468c930fd2194c0aa8b2d1822020c1ca870e851b)))) (q (q (ReplayFast.packedGroup 6 0x2da2246c5170a3e190a244ccd302362e7a237c9c90236260a234c26f2879115e3fe8426889b2ed408d8b38888b21dc788927f1dbd10fe0048062886b1b3c32f854887db0fb45cb407f80fe3f3220cc3dd201d105e0c081670956029220ac80d04b1103e06b8c51242a1a32205c5e50d46041caef43f597e245721ebd1911dde1ef20dfc3f3037d0ef69c688b4877706744ba43b98c9a192c56a43ad901a03c21d5c5d5185507463268693038a07441f28cbc832f1a8c0cb43358fc2254a11ec23d0b290cae08e8121168d0c4e5b9800919050c0e568800916290bf636887370fee5c8a155c83506250aa6050957a854f0274604429f88120674200428d8c5618fc10d428b8a7a569211dc89d04763aec16c901684f3067c1e642678ada270a119c04d0531089611980210449099615582a90da2006c1e6423d9b9e2ff211dc89d059a0b2c76642318df6303a113c7f9128107860e186550fd2039c0d995cf0c824a320d9c4090366100a0ecd6192ae5074632681d7107a52320e2c64d03ae5a14a4641bf87e2286c30641b387e25e320d8c57f068216020d4d00d07ae403a0aec64d03ae24a20abccc7140e55a2097c32722d103c63268cbc81d73ac497e40e580361052071c07b07790306ace8bf7042501fe1f18fc2806f178c156400d9e761bdc1464009801a046c51d8008801b046c0068009092e5a82004c07f001a196c004811b006e03046598a3f19d631dc117889f19ca039466b84a301c6337a072c6950ec9038e2f2811b147e003432d81e50d621a542dc81210d5a23ac47b88cb268e03ac666873f01e2038c0728cd681d71a542dc86ad11d6232c47681210bca002408d8cb3045e1ac44e8918519ae19a429986a304f10396075815700f2156a060c03700fe003408d80c101ca04bc298812708d2046c0068127045e196c0f2815d094606a439f8a4a8353203408d81a90c96125c65e81c5191d06a608d84971919057624b89f6824f1ac47148126825f1a5408d864523ca23b4396812f18ea06cc48d93650f9a12bc234811b18ea06cc2f6800d0cb61fe492587f1272e20241e086612d1a0eb2097c5ed001a196c0f2811b113e125c4f28c5d26621fe49258131025e109c1e0802b0bc6496c0df8741015231ac40493e90b821f34b2140e5818200dc09f807f001a1a5408d815d0362039434a81a90236125c64840e58bca00fc32d81e50d621fe445384271972249c429892d24260394ae841b1835233620aec695023606a4637889f19b9030601b807f00121a5408d8cb118ca203444f81a9195a32ac17e85e50012046c658800d0cb6079435886950ff21afc95a830309b2329c356864b11de23dc65e936f268e1f34650892d19520eec60d4037801a002408d803719665ccc55e40378236115c03f800d001200dc06081b11aba2adc19581278cb6079435893310ff208c4098812f084e00ac65c81c12ebd0306004800d023619140608d5d1542507c55d40378236115c03f800d0cb600240f286b10d2a05740d8812704aa2aec55a8ab7101a1e242f28259156600dc55287f303a100de358822f0d46265c01b865b03ca09920e8d3cf156203c407141b18236115c53d896719590576006811b02ba0954550889f1575057600486450182049e9bf800c8183046c658941f18c901fe093811b001a032403f8ceb02ba0034004811b1966554451f80c9018206fc666840f29a606c20dfc65b0e7e50dc055809f005604bc2a293b08363046c0048cb3258a0034aa880c900f6196c0f286b1199a17040df81d119de1d0414183a318162be417988312826176449340c18012046c65992c5001a196c34a8cdf036216e467286ad0fd2039c47b93470181057608d815d001907462e0811b1932309c1dd829f19ae504c2e38d71223506fe51f865b03ca0464098812f005606fc67793e92cd2309a0d8d1e50236002465992c519be16e447a807d03a233340d8809483a316e48f288f7268e23b4396811b001232cc962800d0cb6079439f80c10f9a5934a2584af034a52049f48c2700f24262060c73f023623d403e85b90d2a4e5c596863d184e030484c80eb00f258f466b41b199be23dc9a388eb119601ec4e88cd70ef206c46138283074656a462283608363021c84c407f801a01ec32d81e50d6201fc2f281c312b61fa4821975d124a039c07893e90986573c3fa8409095248ec33b851d10c21374004800d023632a465596b9118a238203fc07f258a046c0d88497192506c634a81a9258a003408d91e5092e23dc6489347012a4b144fb95510cb6079408c8131025e00ac0df8cef27d2304403c80ab072a57d4646407f8012046c6588cad001a002408d8497190e1a540d48cab0ff20ee48f288f7268e23b495b865b03ca1ac40d881d100fe329c0ec811b0e821ec43cc8c1b2caa0eec65441d9acf21aca0e8ca0f0cb6079408c8131025e00ac0df8cef2cd64fa20d8c7f9141e16b418185c10b7e19c431885e90d02329c6548619119256949e593970e0604bc15341a98242166a093c11b001a00240648abd082e2aaa072c6030851032632d8a57267503062dc8395024248ba004c00d023612cc060800901ca0324113800d03ca1ac441985e50cb203c408d83f5193e038e2e886a3097a181c20587e112b1030611380e51066003406486590d6200242f281e52bae) (q (ReplayFast.packedGroup 6 0x16f400b9602902301c401543bd8cb6131c3598b008367194c3f481b3080610243a281be862b0c541de4295862a0a5203ec81100f9007e18a801e92e70c54a64440f862a103a234c46900f90eae1d5807c87af0c541eb497194ba01f24b7d45d00f90036006807c83c30c540f047cf8f9e01f22cec59d00f906ce18a81b284cf099c03e4225844a01f20ecc1d900f9150e2a1807c88ab0c5422a45118a2201f24b6c315186525a618a8c30912f0c5444b4967862a29aa4b2c3152979258618a936892bf0c54690495b862a2eea4acc31515b9255e18a8d5e92a30c549e94787862a1e1a37bc6f700f9198e331807c825704ac03e44dd89ba01f24a3c9bf00f921ce439807c89f713ec03e4239847201f21bbc37700f91cde39b807c87df0fbc03e46138c2601f20eec1dd00f9080e18a820292870c548f74941862a271249fcafb00f90a8618a82a0927b0c5457f4849862a2122499c3152845216e18a885a925b0c5449f4929862a28622f8c3150be1248618a8994923f0c544a8453b8a7601f2362c6c500f9247618a9302921f0c546cb490d862a5a92480d10d00f91f7e18a87de91ff0c547714061862a01820acc31502b123ee18a938c91f30c5462648f5862a5aea478c31518a123a64bc807c91c30c54a2048ddacca01f246bd5e100f9234618a957691930c5447d48c5862a55d2311c62300f9230e18a8d30917b0c546a548b5862a2a9a456c3152779229e4a1807c91470c5499e48a1862a462244ec31513a921de18a954290eb0c54a294867862a23fa430c315251120d618a8f1490670c54919482b862a48ea414c31511d10c3618a830c904b0c5490a47738ee601f21a8c35100f90d4e1a9807c868f0d1c03e4285850a01f214dc31505350d2e1a5807c86870d0c03e435586aa01f21a7c34f00f90ce619c807c867b0cf403e4345868a01f21a4c34900f90d361a6807c8217042c03e433f867e01f219dc33b00f90cde19b807c865f0cbc03e4333866601f2183c30700f90cc6198807c86130c2403e4103820601f2141c28300f90a5e18a829685270c5414943a9862a0ea2185c31506151dc63b8807c874b0e9403e43a3874601f23bcc77900f91dee18a877a822b0c5408a4311862a0c421b0c36100f90d6e1ad807c850f0a1c03e47778eee01f2147c28f00f90d5e1ab807c88e70c5423943a1874201f207fc0ff00f90416082807c860b0c1403e481d83e2575a084c10900f9205e36e8808862f001471883171bb50ef60ba9258852b0a541de4815876e1002254c4a9215a42f41ec90ae90230a0c1ff47eda39243ac19291688fcf41fc808832520991f8e3ad85d888171fe43108426802f005c2054469802e11a23e9c01712c1003600b800c8f9f005cb8947bd802e52d20ecc01703b11ebe00b8cbe8f0f005c56140fd802e03f23c2c017162d1e0600b8b1081df005c077412b802e04aa26ec01709b91dd600b881c8ecb005c4ac415b802e056a1fbc01707ed08e600b823886ef005c1bb4737802e34421f7c01707dd184e00b86128e1f005c5864709802e287a378c0170ee91b7600b92f28d53005c35446c5802e3cea052c01701491a6e00b88608103005c040466d802e1f8a334c0172d01197e00b88c28cbb005c98544a3802e128a311c0172aad188600b8ee88c3f005c6954619802e483a308c01725ad183e00b931c837b005c0de460d802e3ae22f0c0172425177600b89208bb3005c36e402b802e00aa2dec0170baa1a8c2f296148b3f078c8f6459b815a0be22ccc2d3201d16262c482d113fd162685282c521bd157e8768ae122d5156e00b8c8a8a9338b43dc453387a623546dd819d0a66071a216ca17085a10dc21d8b128a6714cc46a454597ba046c5a24537802e18ec31a806d1a56487c0154533840a4bea03fc07f0a660f845304533a0ee0f9c80741a98a6619740d445339f963f341ea8fc280ff01fc7ec452584b63f7a291c6fd2d31138608d84e1184508f6159823c8a1b0bec15644e789ce2d4c2168b7689cf10dc2158b5089cb2e9c2438b0889c70b2416a8ed489c3046c29894d7176913362668a011bd113361ea83e31ca1131e32d8808897312e47b683dd1ec512e61ea83e31ecd12a6254913d07aa44da254c3e307ba44c21dac34524750d7630186a486b3435487d83d921c10c0602e908e804f266c1ac835d12de193451a89e304d6009c00a82711322071c00481ab1362096c7e18fcb07aa0c021aec35913365a844c88009147612644d84359823612144d040f18f9a03c20aad6ad0c1d047e3d7835e816f09bc135959128aa01f2049c3590f7a01f2042d20b0ec100fe33a9484804b005c1379420803b007404b8025042500a6639811b16e1009600b801902a9007e47888a32e760a5a00bc4c7147e131c00b8a57093626ca00bc4b90952047c263809306ba131c51185c1005202140128017003e02dc01f825f1d96171c1da44c7890a12a651f811b13450d7601f84a90bc1024e0048992805300944b9811b12bd009601f86af1c5200944ee89f6804b00a408d801f002e009401f86af1c52024c25c835d092a26021aec017004a007c01f86af1c5200a4004908686430c841ae807c898b41ac1ec90828987017483f903b144241321afc35f29be01f2259d53509063a32255c7e703921022253c5d72ce101f6539807d090a) (ReplayFast.packedGroup 6 0x269414e84e30fdd1c3e1a8835506961ae42de80ad2b511ae6014825d03511a66014835107bd12ce259866388ee5472270c02909c217ce59c848316a5166e8de859b10da3b6a2cdc8d90b360b4c8604419a0ee106482d40fb8076491c2f988b9109e03ec327c11b0a6314c46704647a3720f548cc46178f865ab22ced1492a76453a2cdc2d911b115968288f3902863e222adc53b0236337c5ef8499192114ee5c78483168d147e5db84831845144692895f10c2d143e02381c9053513660f487f9084e196c35982270fe2294c69c448d82362e0223ac7410b35115e0dd802a852b046c56d402980f60a54014442f8e06556c460848c882f1b1c17e43cf8d324a2a189c5d72bd10a5603d831318ee0f3c004849b05290f3e18983ce8827214c22b84f487ef13649da4313862601ec14a811b090e2dca189c00900f62db42428312879f01ec5b6429580f62f0408d8b3a83bf270479081411ebd0776657811b170d06c63238ad316da10bc5bb41718cb60fda06ec26b0d6217540b881b1074a1de448085110cc604243c98707031603740ee8417013202c417680810bd62cbc92883ab0d46482c1e781bc81bb05c42ea81b1074a04240c5866304aa2404383879304d61ac406e8b3124a202ec04086a300d6167429f81bd8dba1afa06ec1b10ef204241d28901116601ec19081710baa062c33182550e0e1ac425e851f0a2e148429d81bd060a1e2c33882950f9a037440e888d0236002465781df16490a56135875b102d06f60b885d503620e94084818b120212f404d877900f60c84383879304d600ac47e81bc836317540d883a710560a5420990b113522d82209c1b1074e20ac3d695f0852b06c41d3882b0baa09ac0f781eb0f5a156a0d8c1710362046c0048ce9052a4cc428741dd8baa09ac00c802102021e2c2ad818b0d46077214ac29503631754135817108e606c4358854b08261c6c435822f26624eb46b88411177e01d415982e10f221b5c387975324a20ee41c7916b1de630748b3441382e21754135847303620de4419875b0f2a062c18795f10f1620ac3838bef0d4602c436e955a877311d45cb41b18baa05c43c9826b2caa1d642b28255051220ec3b193310362062c03c82df0162104c32783b9096312c45d543b98772144caed869311da23bc95b92f52cfa2e048458ada8c9f2e4c5cb8b95171e2e2c1dc880d0b6a1ae2209c473023600241e38ce919b62c942528cc90d4259f40ed87f30c9e24c498b8e55082637e20d8c1710baa1e4c3ac82890afa15a42bd81b108e62b9a2b2c5d5031a04042b2483b82e220ec0808cfd06162b9a41dc5d502e21e4c3ac818b11861ee441d85411192480a289c513175920ee04c826b010217723c9c04d008e062a3acc24d052e1bec3dc45659356276a0eec0b124a105c609281710cea19dc0ee8779040611cc2b246198e3e17620eec1710d460774239861902c205b4af88321105649444568af08c3307740b886a30baa18642bc882b24a20e9caf446198baa0774239812d0b06058c30c895f117a1b1c3648d008c330a2445681fe878f046c0048ce685131d043dc41dd82e21a8c092812904d6240402a870724a200ac0ee828311ae583412a81cb275e5a6494641dd824a04a4135890100aa00ac0b886a324a21c1c08483a5116601ec47e8321037b4e5c0ee875b0db905c60b881bd0026093414483a50b3a240408486870a7e22cc03d832101c65b22144c171037a004c12685d504d620ac2c181610c31093638082970ef106f609281290baa09ac015870900aa160c3d685d502e209ac0948709024a00ac02a80471202160c101889d00f606f43448793032108ae39995ac837f11b419b83c682e305c41d3812d024a17543a087b9045606fc3c886c70e321fdc1258681049a23ec47c8582849b09ac480828517de1e12125c5d50b3a23ec2bf41bf824a04a43ac8757037d08ae0968125025209ac358807b05060a24456802b064217ac115892d241656b43c84171824a04a42ea826b0ef2080c0b8862f17de092c03d8289005608ac126879382c21604343856588c621ac14ac11b00121642125c1250ef2080c2ea944911a21604125868908e6118c41d4171824a1de43b78701025217541358171037e159414a8793008e230c052829b102e23f61fe8f2b275d1e4e09487a504d605c409287790ede0c3c2ea83a711fa06fc34086890ad21e4a47ec26b02e204943bc876f061e17541d386710cee15f43c9c191049211cc231879300560a2441dc43f10d51e4e3bc870104d61ac4009829b05f2249c15889030de106fe358883b037b09ac0158709037d05c6135817112ee583427586f10f824a320b8c5d504961a1c1d3877904d606f43c988c30e6628540b88081020204940c541bd8baa092c47e8687074e09ac35881bd0c7e19040408101024a062c90189b51302260e3ca871e93031de4380868b0d0e19d43b7826b0cba2c6a0dec7790e021a1c13581bd02e21e5450a41bd8baa092c3458683074e1ac449381bd024a094a125c6870cea01340dfc0550b0106f634586870cea09ac14d802b05f206f49288c3d29d624b412541bd84d606f40df93ae82e31bc427a817092f31b9428386ee8beb01ec6698ce118e6339c67485f5199125d6b09877a8b7b06346da818a802f1a8ca8285cf0a7a51fca8386af0bc2))) (q (ReplayFast.packedGroup 6 0x68414488a70bae104a006c25d0742096c056865b00f61d0423a82fb066e1c14236800d0c7e078c10281e713be3fe401383a10e820bec142861f0562119c17e822b0cea0eac9df400d80f6096c12e83a1015a1d0417d828527d25b343ee833708ea196c013846d047a3c3c0e784a70fc2093c493800d0ffe214a127c67d0cfe119a11ec07b074202b43a082fb27d21c1423a865b003606ec17e82b0847734f46ac8d511a9221e468540319c4a38640188d1a834301ec079824f034208ec13b8ff9033e08f4181825b0ab20972181c23d01e6093c03d82771ff2067c01387c30d8a148c329883f0f4a0cfc1a8834b15f20bcc5438926847b03cc127807b04ee08ec2918653107e1e941a8834b047a0b3213bc23b00f6009c079824f0f861b1429186530d3220fc3d28351069634341328525059908ee079824f0f8601ec01386c50a461a6441f87a50ef20d441a586b100f6009c32987c308da2b3c08c823b1ff20084009819f28fa1e1449384ef0d1e059c1d782f5087e191a11dc6b11a1a07c411341a18ee203cc12787c300f6009c13b86c50a46194c34c81a1107e1e943bc835106961f740ce95970c0608ec3588acf03e210a43468125086908ee686807b04ca0b3412d81c7008a08ea132c1e9084e154419682cc849f093c13287a501e60d441a5807b004e0fbc263825b005201ec17d89e900fd093e03d843f04ca1e940798779067e0d441aa834b0ec601ec013846d0b76093c18183c303e21544362430388da1ac403d967706060bccb9981e5012a176c14043038962144c34983032cda23b495b967d0731093e3b18355067e1de4079846d00f616ec22882650f4a0d441a592bd26fe479c127947d0362074c03683cd0da20ac417a80790962144c181864d107a59b2181c30309022b6a132c7a501e61de419f835106aa0d2c3b1807b08da14342dd84d904ca01ec21f859516be12045a844d98ec60d5419f877901e611b403d80270a1a16ec21f86b10f4a0d441a58029257a4cc408c84d92e6604b40b38647086e166c1bb81ca8c8f2d5c5ae8b5f0a6a2d6226cc07b09b209822ddc07b087e2e5c5ca8b93171a1a4c406967d126224ecae292e1092e2e3c5bb9503078201dcb5c8a7c8a1b01ec013846d0f4a03cc19f8351069600a416685951cc2099420e83c308361b1438d83db07da1434675912f0fae32e4672450d9cc21654014849b03f62f8c44f8cb917c10f6e241848507f50b362f9811b1a1d0ad63e4881a817713dc05d427788a6206a0b8cf4707b23d3a079c79501e500ee280803b0dca0f6a079c0f302e21de419f835106aa00a415a8f43095242ec14890b300761eac3d290b504ee42da15ac35106aa03cc2868f4d02e21de486d802921ca0f6487f829121ea0ad419f807b0f561e9487c90fd059a154c08d843f0917122c66b450d86d20ad222fc20b04c10f6e2a9845e859b0f6c859836921e90ad607981710ef20d441aa834b00523d143d587a50f2a431c86490cd10860a44862803b04ef154c13b40f38b760ad4373833f06a20d541a58029108612e425482cd0072544406388832482143409f8f13023603ca286c02906a216ec19f84a90696210c1aa84b9056a0da40b8807b0dce0b34a88888511c61c843bb8779004e0fbc40484c7272e12b43928653274a1c2c9e2938f0a1a1bca2ddc2b502e21de419f834b00520a442dd87ab0f2a191c38e83d5236a44e41b4915e8e3b455c8ca83692265191e373827d110a238c39587250a021c34323470fa0be0f5483646f38f561e548928f530de644822ddc07b02e220fc15a872106a20d2c2ca82b30e42372c9d985bb0e390ad60b88351069601ec15a87a50e1e0acc3ac883f1b9616ec38e88d91e060b2477c471d8ef20a443bb8771004e011470286d10e3a5a0ca8c81bd2a121eac293475980521cd48de83dd230d1c3e3d2870f00521d641ee834b22fa0cfc8a783690f2a47523acc7a5067e0d2c8ac913506d21e548ce473587aa0f8c8cf470f8f4a05c43bc833f06aa0d2c01482910e6a0f548ac91350e1e1e5c1b4919c8e6b458c8d98f6b22761bcc8db879718b11c3e8cb8f6523261bcc8ac4699804e0fba2ddc02700e601a417d85bb124e209c3df86c48b77006c00785fd0b3b196c0e642b58f4a0d2c01482b522b20f548b142b580520ad488783d5222d0ad62dd81710eee1de419f8029056a1a643798363226a0f742ce46f382a200e4379855304fa3c4c441811b248203e234cc33f06aa3d641bd87951eed16ee3d2834b0ec616ec8bd91768b7716ec3d591228b770cfc1b1836f22961e5c8a643db8a021b94518429d803201d43c241718d3201ec0b896830f820a7419f8c5508d905c614e93af0d621a6441f8351069601ec01380290fc2194c36285bb03ca05c44938251087e29d41ed45bb86a2194c1a587710ef21a6441f829d00f6009c3f086c50e6a1cbc11e80290f563f8c21f81a904c21c3c5d08bab16be16ec32f80b117351c3e24283b88d7311f427dc485170110565cb8b95171a2e4c20a8b8e853b1eac14e846c89c7052c0a28ea083bf05240ef44e19e42054c631429d80520a7412d835103510a7634c883f06a20d2c03d8027053a07a427183ef0ab2196c27d8d3b1b961382271c25d25950a761a886b90e1e0d441aa834b053a373c67f89a4853b00a41ed818b1d26) (q (ReplayFast.packedGroup 6 0xc2a277c4b916d9138e09f810c89c315d4bce44dd8086012c10944d9897231dc25c8c7309722db4004849b17811336068830e897f04fcbce44b9823612145b944ada662153c95e441f885219a2205c41f081512a6214881687db0f6c1f64493874625c223fd6d506ad11d601a897886270e9c18943ab874a0eaa228c2550fa508c6170823086931f241a4444182c21892128c26d04a1092e137824a886b1dc437b431d863a0d6a1abd45506ad10a6220802688271e0c013427184e21f0c2ec432d85660cb2077c26d01dd0f7606b89588787586426e4361a3220d821d6c0051c620c6c73c439984de1b3c36b8755097d0da609f834b023617da1acc82b049a160a1aad4550f5a0d7a031c3d300c50d464598973113a160a1a5c5c911110d2622d86aa867f376c73c83251c610c7e0028e79063e376a19ec04f02190c0e032802485ff159417f8f1902a23e0217fc14b2de5093e3d490511f12051c76540e5a3ee039441841df83be087412784e31d590abe142836083bf077c27042779e163bcc1928edc833341340cc8f3484cb035c470887684af00245a94251819a01bc015424f849e270410e424f9382319a125c7130fc501f61db807c847b0edc1ff420183d21fe432d825682e31fe426340f3992a00245bb40e19572002453e408d88aa239a001c23d000605c46dd833d09520d241b288428007000c6dd80f301c20804254835b0496435c12790db1b7603cc86c90dd07be0e941d1808d0f6e0d62046c70d0dd2155473b8911120e0dec046872321423b6427b9742849f36ec07980e104021e841ad424b800636ec0798201095203841ad824b0f3a436a125c38106f63e4c75390a08403000c6dd8331108608041b990da840336ec19888430006437407990d90dd21e6486b82d704021e7c1ac42018aaa0544100839f023603e4425884f120e245417f42019122223c48388c705fd000e00181711b7608f40798a0307aa0f8c1ef84cd0402456c19884a9018e092c7d5824f1dfa0b3c3bf887b245a5c0c224846c849f0f541f1824f05de0b8c39a84ad2221093e0328169008a0f541f195871be2081c10784f718724444549873f0e69092e1f183d501e6280c100915b07aa0f8c12582d10f661cd2125c84d0702466c3d191a284030804125814d20d2117c77e424b8dda0b2401c849d1e25080637682c92a22220c9208039027e3c4c08d80f9244a41a42aa8fab02de466a001cdbb047a0f541f183df06920cf442184a9000608041b38fab02c241a2100c62506ce3eaa001cdbb047a11b46dd854b01e6280c19e84a90e9a0d2442182c90dda11243b582011222000c43f8948847b11cc6dd423b84760f8c1ea8e52847737ac1ec8dd482e312e40b842399cd60f746ec41bf84421a54a0d8028819711b403d802706ee0306236807b001a196c0f4822b0ff200a421380cb280a4b2c06080452d9a036441340cb84ba0e940d081e90ff217bc03d800d0cb608ac12e80cb037e3454166422bab3a2fdc10c41bf83d2109c2f781a1019608641ad8839104d032e0bf817306b5030622983c10f861fe40f4861b084e17bc006865b00f6009ca0292cb01825c9c03480450c0629143f2802b019619ec0df8265069237bc06f41bf80d2003415640cb8d1a249c2a385d8801b1f34014800d0062032c30a812b092606ac97e963903f504ae57180d389362ca2065cad317262e5c1d68b948063046c241847f15960fec1d68b4a801b200c006803101a61ffc1d182510cb617ac0f18029259e067406c89272e9236740d291ed2f22008415987cd034201ec35b864308da1124095833d28da152c2e387b91246498c065870f055e252c48d84ff00c62eac2fc8ba88197406480986eb201208040658f7a82570e8c0d0835b0bde558a06ccd991b560f546d340d3806200340f192cf0376066c03d968b0f8206fa018c00d100600c4069822b0cb60a9c1d181a100f6009c11c40d3874601ec013812b0d5e196c15381a1069e1f3c12882fb295e02a4a36974501a611b42d586f7253e5c9c686835d0fca1972018c00d0cb60a9c1d1880300f6009c11d834f067a1f3c1288d8105f652bc05487ff00f60034018865b01b207a46d288528477003432d82a70746200c0d0807b004e08ac11cc2fb06b602a4015830508d908ae006865b050a03643fc81e9280a0b7c21340d980f63fe4006865b054e01ec013802b08da0c1430f83a3100606844b8823908ce046406680d90bc20d6c3fb822b0256541c277878f0b5a40a438f81d32f2a01ec0d28f0f17d608ec42883ec8477185435a850b099108ae115813884730e8c4b8865b054e01ec013802908da230430f830508ce19f434380df069e09440d482fb040e526a115c65b054e0e8c03d80272f2202b411c81d3128e301c08c85ad04760fb430a850b0ab608ac5f3423b8236120c258853b07f608ae29a8544806319e43188635259e1b0c8f6400d9006097412d865b001a13f40f487f9074202b409f81f50566068403d82f905f60a8c19b834f0e0a230423684490456190c4ef866f0cf636741258277047a093c0b7879f047600c41818e4306d23a5a181c9351c6a0da474542779d2a388474289351aa9093e7488e831c3a24d46a9423d8d5e34a45a184830b5e330a115c3a100f608ac3cf85bd24c61684a2d813d00423c3a115c6370742) (ReplayFast.packedGroup 6 0x1b2c2d7848a803b009c00e92cf033a188a03bc25d00ee086c26e80bc81ef11cc03d80270c76067c07b81e503d2079cb7f87cf0c460b3412e810f11bd03de0cf807b004e49f430d80c703de188a063c02904c201fa044c19b0d1901de014825d1b8e36641f18daa805b01ec3a0802d100e40f4b678051043207a4239821303ca09740e98803116649241a1834f034200a43d896712d1a08ec08c83db0bea3314288937d11da4adc1dc8601073207ea016c08900f61d04b6780130022003c459847306860d3c0d08337207a1ce40138807100200b412d86b10f621e64b38872f00ee062c6de84f512b900b6401807b0e8222ccb6780512492022409f802d08e60d0c1a78337207a068401480f71f9a40e4799907320da41dc06380fa81ef03dc7ec8ed320b206bc16a81f902362b3207bc3e51e4a3f1c7eb8fd1018e1d342ab80f71096213c91e89150ed90226130807b0e825b3c02888b308e60d3c0d08337207a00a440187b12ce20224236823d1d7e3b3c7648449126910667e483651f8d08ee0c581df09f2120c1a540858a9a02143b08c150d6e073a042d6cd2d6a02140e54239847608e21eac25b00071064292901d07aa08ec001461b8052096c03f42398472392207dc55701f50abe08282ae8c2b4ebc3c088110f0917de679849b03f5177e1ba8fb88a4b0f8c1ec85248bb7035c066831c81b7036c91045d3a0f24204763907d209a21e47c240cb81962a122e4cc2302362d720dec7e9004e1f843f281bd09e617622ddd15d07b245521b4c26b04de024a1a5ca7d15722af4004849b151508f67518e9d07ca3aa2044c369069608f453f811b0112273a1ffc3ad07fe13622d5c7b70f5a2dd22cdcc5b01c2002451784888b030b1c8034565890a2a122adcbd1239d153e9f48641098d153633987d88a5b0974089452984c2044a287c40109b10b6e75d82db202d0c06180805d18ae05247c6425784ae308a282d6f90b82597a25ac0cb15790e665f3839917c112ae16282db1da90f360688114875b2f24ad743998fae0f3a11eca71023629a211ac0650055069e32d87f9095607a49f4969f076e08f45f282df008e258403487368197069c23680cb0732098495e84f9090629c40df8a7c8197121455d81a7046a0024014880d096a2adc1cc847301950e660d38235090a002463c84f8846b121453e41a78c2a2a0a045c09d0055001e56b811b163d001600385e5000a01ec47d834f0342141438385e90c66189cb914005846a200c3188627079a14bc00385e52b3e1c1c13586810bd218cc338808b105623fc0d382df000a30941cc858513061762045c0070bca18c431383cd0a5e567c13585eb075a022c3e7809f0ab50eb611a80070e0e17a42f287eb07fa0eb41e6c235000e147431a83cd07fa482400385e50aca567a1e6c0070bd63c3c00385e52b3e174c28e86352412156a1d6c00b0bca567c34086310ce2189c2ef83450b0900162f28005075a135c2cd41a78c62189c2e995b4800f069c00383fd046b18cc9cb41f79a9a08d471841c985c222f2003c1a70c6a001c90486270c6214a40e4807b1c6236bc0c28260800f07240d3807b000e2a4471840078392001c38281a700f607dc47f8e3083ef07240d380070e0a01ec27b8e6d1c6239e41a28ec30dd6353400285570fb61d3445b89130ed507260d3807b03ee072400283cd04d628a42d543cd834e0e2c00541c9834e0e2c0e4800a83ef001c3138631100614b2003c1f7000e153c3188627135e0d1429681752f3907de0d381f700f638c20fbc007034e01ec57581f7079a05ec6d743cd84d617ac31886270a52149c461808a83ef069c03d826b0bca18c43138ab703ee14a47388a29029635b20fbc5e5156e07241c88005034e01ec13586310c4e0d4c14783670bb635b4514852c8393153ca76408b8136188a003c1a70016189c31885c9034e001c548800b80f62bda003c1a70a9e01ec2f281c912fe022c6ab800700161edc720408b811635320e4c1a700f62baa0d3c6330c4e1534287826b0b76153402386310c4e40f429381c9066e186c00281a1034e07dc34286830d0217a42f586330c6a11b42fb82990d8e160404f802b01be119c1e6925b084d186e34286810bd6026c0b585f981be00aa2fbc0b30162160613085808393189c2a680470c6617dc05981c9053117de31886270a9a40f42938daf030209822a6c5f703ee17e42dd854d03420cdc00285810c4e18c429686fb1181153631386310a5a200c0fb85f92a9e15322fbc6270c6217dc296454d8bca2bac2a68a428bf307dc31386310a521a1431a920904b609840b782528bef1d1448e45db8f361cc46de45c98a5a1ed429445819a7e36fc6d985570b0116ee31886270b7626bc1a288a10a5916ee02686310c4e16ec29687452db516ee3188627207a149c0bb854f2f3a0d3caea800504d628a4718834f0b570d9c6b645a1800a166e6a683191c6116062f28d3f1b6637146bf80c701f5153e2e8854e8acb174c2adc2611b5d153e34086310ce2189c2bf85810a52149c46183528a8f297c7b4429f8a1a0a7c0ce853b9b761362292d0d11baa000a291d141189645a2289c69f0d3a2ea2250c2db0941143620488d509b1007e18886c90dae007a285cbaf1f7113fe8e68f0b05b646aa08fc11f06ad13f63aa87010ef5045e47888f5022e))))) (q (q (q (ReplayFast.packedGroup 6 0x1fa43e6808503662e9c322956907362e220d9c80d090232f423d8645170a4b145bd40859756120425292c5010903a63f487cd0236002432783c719d20f3c49d887102360d2c074800919d20f1ca1d81dd258a125c0794113801a044a064c00d1b76143a046c00d011a06cc0648093001609a641987b883670034064808d0a1a002c02581b31c6e007a0d9c00d07520acc0258e371146098422f8bb9169e2f2c28581f50a12052445d40c9801a0d841af80c90a1a002c20083a90a5a14a426381710fea0f2c9bf809508be219c17b40c9801a0324087850d0016131c0b89442821f003429440c9801a14ea046c00d0b5a02342d58360811b1edc04640bd801a1f9a046c00d012603444a8850c803f003481b400b801a1cfc3a08429001622f4286829f00961ec440088070f663784049833f01a200ac533808d2c22073c1eb82a103ce032442980bd0816007a05ec00d102a0ae44d2408d801a1cbc39c80d10f0e1d0445e850d009610a414f802b021e13646dd80bd08b2023441a410f81a2100441a88e70d46115422c81168017002c00687390e82004c14b891d00a2100c1db810e80171ce43a081b3052e24740058051080506ce00680138f660d82005c73908521cbc3a08297123a004c0288767036609a43d9810f07a2002c22c83bf0bb21d7c34687b11056160c3524269801a1ecc190410f8f66043a125c00d11c9043e006810f116a0c82087c00d05d60c84087800d0df60bac190824b05c2003419088770351073632981cc820b0414134427387460bea134cee104d211c476d426985a6251212fd0710b323b120e3c0812a25065e0e38197039d08d602180cd046908f60ba83a88477096c06e8260847318dc38c860c83df00cc62741bf8ade013c46241af915a28120d4c1a90da609ca0d4c6d90ccd06860f7818e82573dcc572916a81df003482640c19e6a1d3c826407ba0fe41341938f34806f0fc4b1640318f4a1e54adb86f0805b00340cc402987ea0b54623401d81961954153400d806e03bc12d8473005a00740958029066e003420c80312f4a4162018c03107ca3212018d05906ca411a016c01d006e0eec016801d10ea003601880ef001900b600e80c108da00742398031050e014401b807b03965ad40168030818311cc19b402d8ca6107c233401d818211cc018812b01de00dc00e82fb008a0034014807b005a000c1e4889b12d50306014846d0182113c0d440c1818211cc0d0812b00523f241f0904a83430d9401880ef0052003411c40c18256402c060846d089e0d9480440c1835200a2018c46d00620304239812b01de00dc00e807b04b606fc7ef8337116656745fb8821100a1ffc722866f0cea19dc2f28cb92b2a106c233403181821f3423981a1025603bc01b801d005201ec236844904b6072c01882cd035e3f7c7e4834f066e22cc11d40c188e604ac0778037003a08f4236802d834201ec30d802d24fa030211ec46d00f622cc19b834f034200a4224825b047a072c12f90731e6640e449a906c84bf226c216423d84b6112403d88b3066e0d3c0d08029249208ec82c97a51f9108ee12d823d1f8e08ec792423d805206bc08d83930be508ee7eb89351fa106fe28f85f3037e113211cd04707ce3f1a095c473074604ac11c41bf890606fc579412b805200dc07782cd086e10ec095423988e60cc407780370f420e9412f907506fe40e20b6c6310bd21862077c03700f6009c00e846d08e608bc0d0823903e21fe495e9331249617bc1e0842704c203bc0b7816d024a04a41ad87b900560a14716423980f610fc35c83b8820b3b8416884aa81df058407f81050f010306227835a806f030403d843f006d0306239801d018200dc077822d82363182077c03700ef046c5e3849707f500de00e80ef090611cc01b80c1167a12045a6403780ee03bc01b84b080ef08b403b807b004e114203bc22d08e60684077807b004e08e403b932311524b84b5c9693090a2e843ba8b9a847300dc077823d005108b601b80ef005208b46148239047608f621584fa847701dc1cb8c528473296c077422d806e11b4077802909ce5ccc53a8c53148d00de00e817108da1fe4925807b004e08b40f2842708a608e44078f2b266201bc1e08b0f0bde196c23981a1006e08ec3de80a90746197a11dc06f117e523c10c82e306b508e699887f90cb608bc0f286b10bca1afc113846b024e180c4b140ef972e00740778b4108e609a4060c0c102e103be2369733172e11b45ca807b004e03bc0798497172d03be0f2822f0d62203432d8b930d2605c46a287f90f9a1f0cad1928b197a24ec32292e11722484409380ef0b3507e62f1925a83df22b43dc41c1913216420cfc0ad1281043e36b8b1a81f7017c443903481ef2b4c0048b248197070422b40c7809a1bec14d40bd8032006cb558310810b11ec0ee40778196046c25a402d87aa00a200ec02d0e7201ec01380291006201c40087990f4a1ecc39f872f08da11cc2f0801d07be08e497685d908d20214025831c803b11b4397873f0e821ecc3d287990f6220044038803005a1ce403d8027089e36f418e80f7003a49f430d80c723ce05849e3401d88da113c18e807b004e007435893c70c8626342ed807104320674025802a803b11cc03d802700ee041407f8109003a30b40b08219033a0b3441883db065a) (q (ReplayFast.packedGroup 6 0x341d3916d056604fc0488283012a136413e8f0b235610e483f817b0452472460b91cc84fb00345fa4091801a02445fa8f0a81230034048829323850246006827d03fe0e9c00092530bae0242149c00d03fe47341d3916d052605947dc879f01f10a4e00681ff04fa0e9c048d16d0f7220cc8a2836701223ee213ec00d074e0e3c8b641ff801a0e9c0ff916c814b1e641b791ce812b0034000809529da45141d3916d014a0b841b1911e814b00341d3916d027e0acc1cf8891120e025407f8287009a00048e680a51e1606ce395819f801a13dc28384d3238502960068c2d20fd025600683a722da0da41598001027e43bc049836101a202548e686e7033e3c4c0198f0b015a02940af8c2d135606220cfc00d012a47341d3809306c203448b6800112ce04540488f0b009e3ee44198199a38603e643c91ce812b00341d3916d0122067c7dc4091801a0e9c8b682b3000204fc04a839f112221fc04890ef06c209f4a5791c31e161b7c8e6874301d902460068095074e45b409f82b3073e224448380f9000253b40cc816702de3c2c8e48229012247320ccc00d074e45b409f82b3073e224448382af00020c4c2a191c303321ec43cf816b239a473c7858507129906660068f75239206442a982ed198614048e640f9801a0e9c0d08320812b00341d38001012a0c84049804d1285025600683a722da22b48e78199012a22b4433887701864af40c440c3801a0e9c0b0816f136e0d8204ac00d115a473c06b83a722da0dbc88f886710ee01bc581813d0b9e41fc3dc816105c20d82000c00d0baa00044748095018645b404982690f3203e40d0c16120fd03e600685df239d031e610811b16b1030e0068bff012b003406180951e16000487785d5239204fc1b087a10f66473c8e6870d0a120b4c37381890e4e07d441740c3801a000487780951e1600cc47485d52392152c09f80c71eea0d841af83a70f66473428482d30dce1bbc12b911f023624840618fb8818f0034000809511d2175407c916d0126031c0b08fb904d2067e3cc8375239d03e600680951e16000487785d523921e841d381630f66473ca098fb9239a16341698c2f00122d62063c00d11d2175404981b303410256006809502fe41fa04ac00d00022fd41b04001801a037406383a5012a45b40008188818f003406e854b027e031c78580f91056470caf888bd031247340fa84ff13b103e600680c71e1603742a5813f05660e9c8b680f9031207d4000810123862764083c1ff239904062ea826b074e041c080819f124a49420cfcaf10e8654cc92195cf037249da07cc00d074e031c2ea8e791cf60c84af88be9035e50a402a87b915e25c34351840e818f037406380ad0311031e00680470baa2fd41ac4095801a03744808283012a031c8e695010d465d740c440c7801a037404a83a522da042419089010baa1c843dc80c71f720db4723911e818f019406b813d031217345974095801a0e948b681090baa50a406387b92a420252063c00d0f325c440cf4001801a07d42ea91c90a9604fc0638109127e3dd415980ad1e1608a48e6850900022104422882d112603e408d839e845300340ffc79905c2067e8e7819986de447a063c00d03ea17542a5813f11f6067c1a891c32be23c2c15989d9018d06260068aec812b0dac88f4089801a5332018c00d10ea00c41ab87550dfa1dec61f952b0f56022427b8d9d17620664006887500620d5c3aa830f001a21d401883570eaa1bf43bd80d714260254a1480848113003443a803106ae1d543d586fd0ef630fca9580891b3a2ec40c481998c06216a0c4c00d011200c443a87a529d2151c04a82fb094203a65aa811b183d0256006887500620d5c3d580e9121a080c0c6820b29b502260068189012a03a401888750f4a53a42a384a101110626006887500620d5c3aa87ab0dfa1dec61f952b0c0a180c5d8885a811321d401887a50f9a069404a808901d20bec2e4800912362d6a074c00d10ea00c422f8198812b003443a803106ae1d5404a80af29b60c3a04ac00d10ea00c41ab87550dfa1dec48694288113003412e8198806300341a088751af20c5c0c4808903fe1b5437e877b00961ffc4029589006208a40158709019a02540744229801a067422e40318daa1b4401841ff8daa1b4437e81890ef615f4025928323be066c01587ff100a00c6ac9803083131d443b7835d10910226006834110ea1bf43bd8569062e15f46bc87a5009606242ec86110f821f8404481ce831309b4457859508dd05b616f863302d903a612e80e8818f00340268293018e062416e81ff0452228c7db422983fe38dc00681192ea107fe006817920f9062600680c711f64704a2491cd009a0a4c159916b0452471c15081ff02c205cc7db8bcf1e1200d4495950d03110a860069449018e47348b5831b184a450a114c00d018e51248e6916b0636450c1148c248537003483e4229801a031c0bd907c83ff0034026829b0d92133426141fb801a07fa0d9c803001503a60068ac4810b1fa43e6808501d206cc67981fb090e2e520d9c1b304522d242438baa845308a432284e4845332f44068483169903a608d834b0c9e17dc0748be310ca33a2074d1e50c8a23b465e9293045102160748085052f33cc2428b94810b03a43f487cd010a06ce5c98b9717222034497408581d2) (ReplayFast.packedGroup 6 0x3401791cf0f3e00ca01ac00d009a042c45680928067003401791cf006645b48e481511eea052c7dc81531e1641fc1b48235000239e473d845f1252098412e91ab275e12743cc91cd05ae095c05992630a0a2ccc3c6878f0f8e1764143873b083a0bca019c00d005e1e848e7402f806a00e4017800100660b741d44033801a00ca01ac00d006900e6006802f06e645b4197837f228900be006802f00670dcc8b6402f8f6e003401790ef235600cc16482d1056e45b48e68ea7223d00ce01c800d00663c2c01782e7006900e6006804521de00e47ff803d005e00cc78591ab00c201948e48001239a1b9c38696e909b22204442840910ba238c39384f70a02470c024870309aa4f8401285ed03ea064c0da4045801a43bc01c8fff007a104c01780331e1646ac03091c900020d7c02182350326023c8e686e70e1a5ba426c8881110a102442e88e30e4e13dc28093dd238607d438184d50bda06d201cc00d007247340198f0b008a00bc8d5806100ca023c1738025223e13640068045005e00040dc836f2b0e0bbc8b6408f801a00bc8a280931d4e0dec88f4039801a00bc0198f0b2356018487786e70e1a4f0400690ef04f609fc01c892d1ee90186006806521de0f4c48583e1004e3ffc022819d004a08d41af4033801a00bc877837322da00cc030800d239247343738a10806700341b9916d005e00cc00680619d4e00d61c2911e806700348778033239200bc3be8001239a1b9c38682d30a121c9c482887d11625ba41e9806106be033401a91aa80c300348e680011cf239ec06b886110ee23c436486d7011a06dc117840f0fd617b42ff861d2385017e02788a2805f00347dc802f06ea45b201ac3e112a23ffa017c00d005e3ee40478034805f003402f8f0b006a3ee411e82e3005d017e00680351f7243bc000809107525e74159854b012a017c03091cd23861b9c38685072e5e171204ac00d1f721df400091c92caa05242c68ab502362a02048c00d011f0ccc052405f801a0b940174035801a43bc1b0835f006a01660068094807713dc6ce4035801a09bc7dc8f750efa00048e481450b1a00d47858059239a00ec8e1804923560b441c3911f05c6039454a4059801a00d47858fb914b200ba01ac00d1f7247247ba80350dce1c341698509153100be1c3911e802722f419c4001801a0004009805f1e1600bc8e18059011e472428180c322da5c84295809102c63dd42a98cc302362e62048c00d0026024402c80c322da38b48e782ad0d9e00bc0479721239a470c8e4813f1f72163401d8f7507022abc8a240c3811e016400980911a720e2c2a4408f801a00bc8e1805f1e161ec48e687b70f3e45b48e788791f7205bc83f4059801a00bc8e1805f1e16004c0378fb900b21ec48e687b70f3e03e48b64059801a017c009806f00b245b48e48fb900ea00bc7858091011e1e648e789170b1a03b4063408f801a3c2c8e191c90a06473429582d901d10166006801300de3ee43d08389239d00be006805f1e16004c0488001027e00bc07d91cd00b20e941da816302fa43bc7dc91c900660b4c373805b0a12023c42388e30e4e1c2c49e82ac80b303ec009809100b2041c2a44059801a017c07d916d005e004c000813f00b201bc03a80731f72030c0068f0b239a45b416c8e7b239205ac877809304d207ba0b5d2532b3e14e49064107801a2b0401740fb8026024469c800d0f6645b43cc91cf002601bc2ef40ed801a0b548d540a587024512017c00d00be004c04880a5005e47343d997110315029600680010bae494c04ac7b706c100be0068721002602440178fb92a421ee41d2882b12420d7a017c00d00be3c2c8e485091eea00bc0098091027e046402d818b074a20ac877835f05a61b9c4b6808f153a473a02fc00d00260244000813f00d2017c0bf8175074a05a490d972103060ab46e792191eea3ee48e791cd23921b1c2c688ff06be20a418692bd0076470c26980af0311017e006805f030241fa02fc05f002601a40488d390f71017e0098069012238b2009c00d223e004c785805f020e45b202fc00d223e004c78581691f721e841c391ce8027003400982bf058e45b401ac7b32399004e0068091000200d402f84f7012a470c9298013239a14248e487b715820d82009c00d0002494c0768012812b003409f84750a0647343d891c8806b003401a8033005e470c8778f7529da0ed48a2836322d9017e006805f012204fc047884711c602548e68475032a1bbc07d91c321de1b8c02a91d1103e5b1204ac7b3001a02948b64091801a02443a091cc812300341d3809106c22fd40068721012a3ee41d3809106c2024c068916d00023c2c0b582691066175c8e7887923864fdc364830e82d7003404a8fb900b6024487783a722da0acc09f81ef2392030e1ba879f239d025600683a7012206841b04091801a07fc8e6800d02d63c2c04a83a701220c848b680010e420be40618fb90316175c92981af0331030e1d388ad10ce21dc06187b9257a173c8a8416b801a02541d38091064245b416f82ed223e0db47dc88ad02d61ee204ac00d074e45b404a8f0b05be447c083c36d1f72059c83f4095801a0a1c1d382af22da0acc000813f012a0e7c44889070366041a04ac00d074e0abc8b68001027e46ac006828309b20a1c1598439045247340cf88ba8123))) (q (ReplayFast.packedGroup 6 0x20ac04685d50ada0ea41b0408d80ba20ac046831f07521ecc3d6835511e2161412b86710d460c2c13a896902260412185c25727aa20a4082427584ae1eb441587b308a2130c1aa87a1075204fc2a580e709aa13dc18584d904ea00041ae86e10e1a1c8c48488d32e0e12940b4892102090c2e12b87b307520c2c057847a8617095c1aa826f0f5a10243d984510f420ea41eb84130616119c089895b0209044e0bf811288cf1fe41db86211a75104e367825700320ab423f43d784de0c3c58d86dd29b60ffc1db83bf12b6559c2ec431f88260d842339272811b01745f687ad01190c4630287ea81cf195ca2c408d80ba2fb441583570063232422d803080bb15e42bd808d00ba1e2c073882b062205e4412801e84d309b4aca8621104d039e02e857b0ade0e9c07387070df209a404940e780ba0e9c2bc857b0f1602340738311904a024a073c57b00ba15e4046856f11f62fbc33e8683074e0da43a087b9241612a43f4861123ea1c644bb405d811a19f4341857b0ade15e4188826b11f61c1c415831f184a0f5c2f084a1135e0b7447f808510561c1c47d804f08022024905853924a2039c451805c894319f4341828924165624200c74109510f5e188870710560c7c47d86cf0e660f4604284a880bb098402e86652dfa40ba18fcbef062315ec02783d70af6013c71b810d019a13e4268408d8af6159c2b7804f0af2170c1e886310bd61794002833f063e0c4413780d1011a0ea401591f50142527a188c3d1062200162f2800524a10c462bd833f02f20c421e8c57b0ace15e4346876711f60f9c250876711f60f9c02783d11c6e1002296c3a7011914a65cb800919d1149605780a48a47208412b451f8c221aca006c00d0a2314ac05240b381660292287c53d28060292286c59504ad142e7558f870a0e3e2a282c7ab001913e65ec8bd6814b13e405244ff99c659b2052c0a52c162d0a27dc3a704ad09ce3a0828304e513e608d8485173513d655191ea84af095c08d848516bd095e12b8d0e89df0a840d085030775139e28383ce878f010c0238360853f0f1c5ca41cd89b2131c14f8429039a12a2106c3270f620b9c1b085d724a60eec10684ef0236139c5cc44ef841a0c9c3d882e706c2175c92983bb1986139e28381a1030201ea106c3610a961554106949d01c112265c68009091103860708000897312e43db8320894305e418644198832122c2c684a089cb079c5fd44dd83c606e410c40c184b6030216cc4dd057e0b6489144dda2ee0b1c883420d8aae0c9c1dd403187fe00c40644205841a598c1028926801b00345e741a9801a06a2014c00d0051047e006811e81830034060407b801a01ea269c00d0b4113460068628899b00342e944c5801a16ea095c00d02550da60068368853f003414f43ff801a0ffa19fc00d067d130e00685aa8973003460644b7801a148a25ac00d14d9069e00681a68963003429644ab801a2e7218fc00d063d12960068bbc894300342ad449d801a2b1a13bc00d04ed122e0068b4e84cb00341324355801a0d52243c00d0fd9120e00688dc88ff00342c4447b801a2f0a23ac00d0abd11ce006853288e3003426240b7801a02da1fac00d07e90f5e00683d688df00344b7446d801a2cd2133c00d04cd0896006822483b300340ec446b801a2cda234c00d1881119e0068c3e88cb00345744463801a2b7a230c00d146d117e0068bf288bb00344cc43c3801a0f0a22bc00d0e6d1156006861288a700346014451801a1342227c00d14dd113600689ba889700344bd443f801a11fa21dc00d1b750c860068320886f0034225442d801a5c3a214c00d11a90d860068360883b0034230441b801a586a1d6c00d07591066006850a88270034a95440f801a2902204c00d0de910060068a7887cf00346f043e5801a53a21f1c00d29450d5e006835687bf003495f43d5801a4c921e9c00d1ea10f460068ddc879f00347b943cb801a44721e4c00d1edd0f06006913e877700348b343b5801a41e21d9c00d22310e7e0068fb4873700348e24399801a472a1c9c00d22dd0e3e0068f0c871700347dd4379801a46b21b3c00d21010d7e006918e86bb0034878435b801a3d221a8c00d21d10d3e006835e868700348084341801a3b7219bc00d21bd024e0068092866300348c5432d801a3fb218ec00d1c610c5e0068ffc862700346d64311801a36ba186c00d1b610bbe006846285cf00348b542e5801a46a2166c00d22e10ae60069104855f003486142a1801a45a2149c00d223509fe0068f7084fb0034752427b801a3cd211ac00d1e0d08a60068f9a83ff003481341f7801a444a0f7c00d1dcd06de0068ec6836b00348d341b3801a41aa0d7c00d1eb906860068ef2833f003478f4199801a11920c9c00d08b906260069140830700347d0416f801a40ea0b5c00d2285058e0068eec82970034757412f801a3eb2083c00d1f0903ee006915c81f300347b440ed801a3bfa074c00d1f490396193800081c300340978f70818f00340fb40c3801a3dcc193916a814b33240048b8a812b003483d4091801a0d5c2ba809280e713cc32180730e3d023e00692e8811713bc25c800918e501860068378808b00347868f071d4a1d241d9403d801a12da01cd55101150006006800120fd00be4069652800300bc000825d01c200ce08d8564805f) (q (ReplayFast.packedGroup 6 0x5e744ab89510ae60f7419680e900b6017c0f7847508c6229440c405f858200d405f808d2f3a09dc04980d112a20cb42a58001055e06fc1dd83f507c258bc44188b70976200c22e403d807a0bc412b4035811a00c405f849d00be5e744518035119e17c206ac1b702a603ba02fc0bf011a00c424e80cd014a017c499848680bf023402f8031017e12740668153126609da02fc031093a02fc02f84ee818703dc571408d811a005405f815f28b6030a046c0dd017e035404687b90e86057a046c0bf011a035406e80bf0202567c41588fb0ca20acc3a180f50f720aa43a18cb527590406006945b117903762ea85d701ab02fc061804f24a60d72061c0a5017e057c00080c30baa00342778799064a03540008325014a05942818399090e0b841b782928187029405f815f0002030c3d8879909de0c9418d810101ba058c0b2c39b06a20b841b783b282c702fc28194ed090d037619280d586820b8416a8161036d030e05f800d02ca05ec3cf84cc817f030c05f8001035e035406e80a502c657c410687b109ce0f220b1c0dd014a035405f8001035e03842778503064e0f2206ec0d505ee59c206ac0c301aa175c06a80bf06c220ac061818b0e86037206ac0bf06c2005492940bf83120d5c05f82ff1a820bfc0528189033e04ac0f780d50a0e058a17fc0bf05ef175c061419f8f4e02fe3d280be82c709f418c816281ab0f2418c83c0817f06241ab8701033e0034acf92530ca2134c25a80c3031614e405f92b903221dec06a87530bfe4e5a06ac0d5048e04f2163c6750ea225d20cfc015001906260cf80c30f5606220cfc0c3121a1e9c0c540c380620cdc0614183829a09ea061c321018600c423081830b8e2a8c0cf40c386aa0d84190800100620bdc23081830f62067c0618aa30b960bfa0cfc19f00020bdc0c187b101ea0b1c061435580620cde3d5818285ff029492981ef0a0e05341e442f7830606bc3d58000857317440524229836e0a6c28383b483df06841aa82e6835f0684193827c833f07bc15c814d07a506260c5890d01b903d607a82f904ad05be07781ff06c605ba0c1c18303120a840a781ae8313054c0a6827e8307068411a815104f903d63d984fb00621edc00687a101ea0ea401182f711f6567c92994b90ca214bc154863f0d7606240cf890f05aa060c0a4838a833f00c4130845e83130a4c1cc837b03120e1c3dd839e830700c40a4814f0452067c1bd804f2afe060a16ac1ef071e0e1c0a542cb831a0bfc0184187830e218c018415f85aa057c0b98257075e1194009816100c20b540af817304ae0ebc23282cb0e2a22f407f89c70ece004c37d804d06d2201c40087991b7a09a216ac15f075e095c0b982c0859726a4160c2c10596068416782ae85970b541648340858303b419b82cb01f5057e12b83af01de057c4d48343059206ca0afc3af01de095c1e581b702ee057c3dc829b0582391c0ff415f875e0f2c0db82570f320d9c0af80131a8611b20afc15f020e0e040b743cb875e03bc12b82d503650ebe0bc817502fa06dc12b83af074a1ecc0fd800d01a2013c00a8114875f26a41a182cf03650eae23583ca86bb0f34049423d847a0d12162c2d7058a0ae2172c2e501f60b040fb43558a0e0eea1a5c095076a140414d433d85420b9c28083ba863f1e9428243158bae0292050c0a101490c3e1a38582861713a405242fd802a1de2169d52507562a8a14ccbdf02362d1a0b5c8eb11da232c2d8812328d24ed4221858e82030f040c485030a02058c0b588c30f4a040213ac3a514f90786023841113721b1c3b38298821f053c0cf410d974a046c66f4101812605d41a740f58746095a06ec7b9115a0c82042c3af05ea095a02ec755061e24340088021106100cea7382d30b0100c6019834a805306ec35180cb0f9e491200ac0310cee1a1433f868b004600a42bd876f002a216c1ab401580521dbc37f856d002a23ec415874117de1b7420087950fd2184492884eb25020b7c38f4029804600c40148be906c2174447d870700aa13541b081e1047601ea014c023006219fc3428677010a024c01480dd00b9023641980928053008c0428031011a03d400a8257019e04040cd860f005209da080c093020211641ff4101812619fc3428677022d03d60118085012615bc419828881bb08bc08b408d8062033c19e4085905623ec018856f009e008c042828901ea07ec0b9810104750216067810c804700c4011804f019e0214046882a810b00c401180cf009e04343d9802302ea0e9c23d825680471eb406e8030802b02143d6826b04de021400a802304da00c4344834f0ade1ecc3d089650fbe0c541d385a7083204144e540dd8f6e2fa2046c3a7021902161b4857b016d017612d80bc8063017404680850ada1bfc3b787ad0f4a02dc01888fb17de10043f4861124a20f4405892808063021402e87ad063e0d543d68030810b017408788fb000a1d9c04285d50ad6158434685ad0e0e23ec3d884b90eba2fbc1e84085821e023402e8085074e037419085bd115a0a22042c10f0e0e23ec046805d0e822fbc0428401101214fc31e85850d464944bb78b2b11fe098403d410f811a0174204834f06c20e9c29688f10e0609d42c2810f09621a8c0f287b3010a196c3ff82fd085e203c3f58c3505ee2c6c53b82b084eb017402c408d80ba) (ReplayFast.packedGroup 6 0x4bf447692b7252623ac326825b0d4e01dc0288bcd102650ec061808a80a301dc03181d3002e00240288b09196a1fa408d8be300ae02a497e88ef25ea19340078299076e205420181a503fa01e40008435019d018e00b800900a22c242f2810102362f8c02b80a925fa23b494988eb0c9a096c353800f05321abc03b86530fd232d40318bcd02ae204ca1d808b835e594c189847880c71fe41db881508064a1c69d40518202046c004801717c6015c054864d136201dc2f68135035a1f346638bcd076e205420194db00a2188496040578cb6046c004801717c6015c58486450d2a003c14c807723ca23b439684b3034e0edc5f2871107fa254c0b88231112e10d202bd4f300ed005e08d8a97093601dc04581e900c6046c51d80d318ee015c04580770236034c63b94f30c9e4794475813b0ff2005c018811d091e090c1db8cb281a701dc3fc8101011607a403182210012161c32794ab014a005c325825d20564f9a00bc11b002d022e08d8a970236022c06992fd093623b463b92931129034e08d80d2811701dc03180090236126c5948c4302ba12cc08c8031258247ac00b89e703e64be41564063801e046c24d8cde8013002403140578b9623cc3fc86570e7e147c26f92b4801f015c01881210b1601dc08d800f0116097409187a11f020e541b2836b04ae3dfc7be82a5151d022e007807700124cc40e0400f8116015c2c58139001203c4123800f0f760bbc0e0400f80ee003c00c806f081503c602b858b0272002403b92bd0381022e02b80310242162c03b868b01161d5c3c88b050e3603c46fb813881e313e412e8f7d06d61e847c0408b8d16015c2c5807702d6098412e800917b20704078808a82d71a2c02b80310b1601dc08d95410272048e0908f8f0f120dcc6748f810b72062a078c4f510b1030e08d93a311b61f340d296732596328c06140af8e8a029202bc11b00ae03c400480af002e0fea057c0f10d2a015c05294ff11d64b2446585b509b601142c587892d664c2409181af0baa02ba078c11b19d2067c031c11b19d201dc24881dd00c64b1426c405780ae0402057c37106fa0e0c8bc912b2a4a441a02bc11b0d4202bc32780f10a5233a451d83fb0442048c6218b2900ae335c2d8816b0d5903c603b80af0c9e03c403184d90e7e32d20cfc49b17c503c640687890236002424d8259136206bc02b860701e2030a057c04500ee046c0cf873f037e19243228b2500c607a4057920902e213641fe80be837f1cfc32b880d00ee215c26c86b30f9a126c24881bf00124b140ee41bf82362f8c5e68135258e030a0d7c11b091215120cfc077023614a467483fb0c8a088409185870c0213640e9848f258232ca0c5c7b71f1101de1168a65001201da056c0ad0061022e031808a83130be4291417f83be05a60c5803082cb0c840128186811f023c18b416380fe13620afc43b08e6347a0accec10e7a053c79741418d0200142bf40358a5602940a08159006a3bda0acc5010a123bd20a0c52b028202920a6c3c906a20c8c1dd4115848a04520a0d1771df2140c8ba4115848e177200fc13f0752007c174830082272e342df8b9281cb0f2407283ba821f0b9c07283ce802f126c12080a5020201141fc88eb1196005c08681230b6a136c202859719ae0dcc1bf83850baa3e9c8959151220d005e080849b021e173c05283f911de4bd402280170cb6194c0898ce4802f02941fc88eb0276125464c87f90b9e23bc97a80450482192c00b8ce5113e31dc08981150232090c1db84b2822b173c02289e7022a4e0c9f8818a822b07a43fc80ad1c0a109a089c24104b62ca462181d72af2326a00bc0a507f2125464c8a3b044223b4949824102262ca448c84b318ee005c1db83d5088d044e2f286af014a192c0f493e7034a1564100410f89362e5a080c29702360a7c2fb40fd8ff6011c01083c501f903e617282c507560b9a07bc0e726ee513207ac19d01ea2024359944281eb194c2ce40e9851e0d8206ec6590149033e13586fb0e5e19b205fc2fb08c6095a054c0c302362b2a030c2f30a1901161d287ad0f661edc02280a900c200340bf824a80c31e841d28061249a00040bf816906ce07fc1c3810680c30e9402287ad00c102a61d287ad008a0e9c415806182260002022c3a702bd00f600a8bb0807302a401c4035a2e6141c8bb402381f603e40a680ec8003000401a80230f6e0032011c7b300690006011803500c20ea401e8001019e0d3a000c023006a01841d482b3006200f400088f1019e1edc3d084c301ba0ca405f804481bb0d6c0a78340819f0acc16e82eb01e902fe01887b30f6e1e8407a83cf04fe142404680a5081a2a8a046c149021d017e11a805f073d008e01a80232f3a018601a83a704ae00d41d3882b0f6611ea02fc149028209fa01ec7ad006b02fc01a803d009e15ec42a84d70bca194408a80cf00be18f431b8515058e05642ff880880bf02fc01a803d0af65e7442a84d70ca225dc0af405b99b6046c5d1403d807a00d418f84a7014900f601a803d0f4a003201ec03509c202fa01ac05f00c202fc01e805b039207bc05280350ba20234bce80be80c300d404680bf0ade5e7202fc08d072200c202dc0bf007a01340468c251146018201ec08d00620e4404980bf007a20cc1c98035011a06fc1dd82af01a209dc1f3833f0002)))) (q (q (ReplayFast.packedGroup 6 0x5560048990828300245c740cd80122b62064c00916ed023e0048ad280e700245cb406d80122eaa026c0091681012e08e815d03bd009e0368132803f01343d9804d09b21b44363814100e6306400f816b0da21b1c3518154803f1b1c0268141183201cc3678aaf008a1b44013808f0d4615fc33d8541009600040a980cd003d012e02586c7183213641d182570192179421d85fd0fee09a425540c980961b443678027033a476c0cb802b0c4206f2047c6d10d8e1fac0a0886f019101ce0a0804d09b21b443638bd3011e01cc3f5886f087501ce0a08015009e013404796cd0746095c5e98045144e136409c85fb0c0a016c043859304aa1e8405c84f300e61ff40af408f97a6011451384d9011e2f4c26c86d10d8e05ae3f58428828301340228a2709b21b1c2c18bd302820eb404796990851023e09c805b011d0506026858317a61b4436383110d8e014c3fb86cf0399013636886c7004e1cbc3dc87170e3201342c18361049600545f78055028205ac0c586a30b0a120c33d85410c86188413c8452809b1b1c39787b90e3608cc17986c7144e1cbc3dc871b0466009c38c871711f205040268109020605ac02d82150cb609ba0b5c0c302d604e420b423384661432125c24b0b0509be3c2826daa52025212ac0090d6255341958d7280b716dc02d424b91660d8210ac1db012905969ff821503c60592104c0dd0caa062a0c1c4e5030507860ed802c815702ac0f041f38c7e082405241e1813e00aa0d1c0af098d06568f288ed0e5a246c34b81a501ba4a7c9c1952903a505e60f381f282971c044b040438b5a010c0f08009171e01ae242810c808716b4021805b017201ac2d4414587461ecc2db85b3028a052c1a283331af635f47df8f991f461b843a6876b122221fc48386df032a3acc7cf826d00d2373c71f824b1c09052e2dc80090f122eaa0a2c3a3068a1ecc7de8f9704ae0b447d8411184fa05140a540cd8086033462281110a7a541c00a876482a705e425f81530322076c3db87ad0f4200040d1892d0166122cb2a841900b7170402d4187819e02920a9caa9000100b60a9801304ae00b40c1c7b105f100b60a987ab005905662b68ac8805b061c037801304ae00b417081b702a60c8403d80d7050e0a1409b85c702ba2b240c18c68805b061c0098257005a0d5c06b815900de11bc09992bd187505660a9801304ae0bd43d3836082a7025412a815902a600c2130d01b212e0aec818407f8c5e18fc0b5400380fe0674001425d80122e4a125c0dd0496249a127c0c3014909160698a67014909060048b8c8447095c009c245002609043cc82228027004c12781b684ab3a7c760803102a23b2a127c24503fe0b0c15f904a82b305640184013802609541279355201d0966068953c84ab004c12782452049093e122824f20420b24803424f857a0adc8054013848a093c0098d9b1b460af46d4424f900e0902009c2b30482004c023903d0ece093c12a821706061ec4165425584820acc05d880114cd093e08e8240842f06e40f18216848b090412782410e2a0acc92d82410f620912127c71505663812125c04303d2188405a80fe848b093c0c7424380120fb2120c0ef03660b5c14d4193886e064c0fe423d8012223211bc109008a072412d803084630ae43dc82fd0a2107560ea8389080900f65f6803d0ef108b629e81dc844301a405c41fd919a07f210fca670c8602e409141ef823a07ba106c1d70a2107f60048b8283e7034c32141ef82ba0c2c0b541ed819e05aa0f0c30b0b51077e061830b0149077618585a4827f04fcbcd40b9827e02e205ac13f0169044609f8110826f04fc09b40c5827e03120edc13f04c1064609f83a880630644018418d831a00c20c7c18f0061029e053803083af0c5401840b1816200c204dc09b0061074e29280308213042401841c98baa00c20bdc17b006106160c2803082f305e4018416182c200c20bec17d006106060c0803082eb05d4018417782ee00c20e0c3a10061026604c8030825304a4018412d825a00c2092c125006103fe07f803082e705cc0184097812e00c20dfc2550061028e051803082cf059c0184045808a00c20d7c2df03c100ce03c803280bb09bc02e41ad845e1e02093d69f024d05063388140835713f419d41a78d22144a0d1c2e9047902e627b80b8833f13dc267418b89ee1352052c52f014905ae29380a482bb172c05241578a36029209dc51d014904e625e80a4826b130405240a7814e0292091c5170149048628a80a4823b1cfc05240b18162029208dc731014903c629080a48137026c052409f813e0292055c0ab014903ae32880a481a713b405240cf89d60292061c657014902a601385d88117323c08d8b7880ef2c4c08d8ad080c7335c08d8ba080af0a545944051891a3262017c9f10236261a00bc9f50236262a007d66d0c9a076c219883c801707b40d140098236003c004801705322f8c4d880511782015c0808063179a002c12d80a925fa193407581ab11da087c33592932ca608dc25181af099215542e78094801701dc02b811b002e00240318bcd0ff21794007829913622f8c0f49757014a192c08095db11da4adc1fd802f2cb61d8c3e6817100160dda031c0090cc5015e00b80091612046c00b800900a22f045f1889f02010146080811b0012005c5f180570152) (q (ReplayFast.packedGroup 6 0x19eca9481090b09007e0048017003e22cc02a870704d6012c0c5803b0d461f849eb802f015204241a287cf03c658049f4952905da1ac49d787b902b6098a025c0091166005c38380550412001409c80b3015e5a2c0ef80a50f8218dc14693f3039e066c5ea804b2cc61ee4a928320809700245e9402f803e161429f80a8802f0024459870700aa2b24057804b0166567c08084d904120acc1d1808327d20a4407a889b0952131c3a3863d014a075c3cf80170361008e24b80c8802f0a4406f87d5098a1f4400b80ed0046051c220812e802f10ac1ec802f002e0d7c1f4833081bf0e5c166408383ca07cca9481d680ef0a8c152861f0785012e00488b30e0e015456480b3015e4cfc263829104250096004870700aa22cc2578079015a0ba40598ac90202009403b869321ee012c2e3814080ef0974025c39701dd009605680b305d202542e0841b04b90026025832f068e0094acf80090e0e015456480eb2eba1fa408e87a10a9a12a2025c0252b3e00243838055159203ac1418767000a208c3f494f304ae5654025952903ca02ec40080f880970094acf870700aa2b2400481c30fd2074c08e854e80130094141825700960024062959f0fd21c1c02a8ac901d61d9c00280770ff207c405d407781e6125c03940098012023c0ed81130106025436081b680970094141825700ee012c045c1db036501de38380551592567c21e843100ee047465a404b804a0a0c38380551592567c045810104ae03ac022811d03ae32d4242806d00ae01440078079009602940868d2d0b620b62045c11d196a022c240806281b701cc21e8056818b096c009403d84b6091c0928614804b009411d803d008a0a0c111403d850600f4111802503b500f601281db065e0d1c1418025007a1d9c06d80550e0e039c002826b018a02d409d8a6717da1b743d0969c81b7095c02a870703260fcc1f896730316117c0ab844c817720240908642807b0d14071402585061d9c02a8707000a09ac10480df004a02ec09d81d3013e036c10581b9040e00f43e7821f0a8208742c240db84d6015406f80250176027c07881d302761c1c10482830ece001406d8353068a1f3c3dc81e3043e4b3c08d86a881b7009405d80f10276037c383805504120a0c135824d0b0a2fa429f8541015632741f984a881771c1c02a89250315009606f870700aa08241418767000a09ac1268149004a062c0e181ad0426137410c87cf0056079406d9529008a0c82012c149050601541268707041200943b3800504d60ae405d87a10f3204a405283210c7e034c0848bd50436046e08a952881770ae41418055049a037c383820901760d143d985850a82046a0a4c28300aa093438382090496053c0c582b917da0d140a480ba829f070c109821903ca54a20a4c68b0506015412680df0e0e08240128767000a09ac3ab82b52b12206c64e860b0f8a062c15c81790f9e2fb2094c3392a5a05fa08dc26b014a034c26e802a81bf1c1c02a82830cea15ac2bb86a30316046c19780df0f421c1c02a82092d3a09ac3d986dd014a061c31f85d9043256743e540df82360cbc01286750ad615e42bb86a302521c1c02a818b0cee19cc1048767000a09ac09187a12d3a052436e80df0c86078c0554149ad3a1b742d1864303ca553208dc0250ad615e42bb86a302520c8408d95010f7254b4234411b86421c1c02a818b023504a638380550316074c0228321023705fca9680bb823a08c201ec70700aa082410b8128804b046c19783e302360cbc05d95510e0e01541048025007a1d9c002826b26a600ac09481e72a5208bc0cc83f307e2182c10c818b0155046e05d955105060154126811b0252040c182832082531c1c02a820904d600ac0f3821b015636540c5411b8506015412680bb2aa21c1c1048025007a1d9c002826b2a5208bc5ea8321060e0c14015876704d6046c36e8a66823707941178d1d043102ee01282830176038e12b80cf83b6004a05dc0bb004a00f41418345068e0cbc02a870703b6033c0c586a32c961edc02d8214819f1e84b4e826b05722fa404a81990f660efc1db85d9030e06dc3168149029e3a4c78c40bb804a00f414180c5027602ec1a2823281770a0c0128055016a019400c826b01760ec411140bb83b6071a012c28302d20114012816704450096084828300aa09340228321060a00f413580cf004a05a40948236804b0a0c01e810902d201140e48055049a0c8405d830717d21d9c383800504d6074c1049551004a01c494a80a5023617643e3841c81770154383826b03161a8c05d82092aa2070c1818537043102ee05d803104b6038c12481290f5d02ee03280ba82d307240b441ad80aa1c1c10481e723f505a6084828300aa09ac122818d02d2093419081d9060a06b412d4245821200f4119c347065e2fa4177421d8ee61b720ecc03d00aa554404b81d8819f038c015403d84961c1c13585e1043a033c141876700aa0014119824d023600f41a281030f721c5c07382450f0a029405a87cf2a525d1a119c2b9043b1a2c33a828300aa1c1c135818b04ae08cc251824b010e016c10e856f0fd2182c3db81e084671c1c02a818b050608cc125c109039200f2119c9250189002600482748227002408941cd801224e20dec009082906c600483b8832f00240d8416b80120caa0afc00910d5) (ReplayFast.packedGroup 6 0x40c01080f72a5203ec01c809d005604542f580f281f7006413940f780320e8c14180f7003200b4081810b0aea0e8c1b4809d2e8e00aa07bc7b105f5004600c8010804b00940fe407780ee07f207ad2c303f900e601c81fc81e7112415540f1895a07f203ec07d03f9002e00581fc81db11241de40eb866a07f2073c12703f9038e224815e81bf0f0c0fe40d594ee07f2068c45703f9033622a81fc818f254c0fe40c1a58a07f205ec66d03f902ee9e381fc816b107c0fe40af8e9607f2054c61f03f9029e99881fc813708bc0fe409985de07f2045d1e703f9020e689801280f7088407c402d8b8e01ec00c80210ef21edc190802d002e041c077814304f501ee00c87790f6e0c843d880110842171c010952903b62f6400b82d3031101d632d864327d2060c102860880b3078cb0081bb0c86105c28c401f94ce02e200cc7b70002007c023826b00420164a9481db03ca01d403d84e3125a00642ee407b8f560c8203ac021003e230ca9481db03ca01ec2b8814b0eaa1c043cb816d00e901ee010801f03b6247c2e380172a52079410880c7035e1e7c0d4407591e21ac408b93c9045e09949e3401f8122247c00f405980b21eac03d40598042138c068857503f500860e48045004201d402780152d19008603a804f002a160c04180b70042000402c80470296022c056823b0319022e0328167024a51f40154083804201d402780150b065a3402c8001029602b412d80c1121a0632010c07500420114027c779009d01fe002830e80a70c1c0fe4021808a01d400a858301061e941ab8053041a01fc101890d0136074c01087af04b60632041c075002a5a34029820d01620d6203ac10900ea05cc0004075810601d4084808b031e230c3d280bc811704244968000810704240ba800080eb042400a800102e6020c022825700ea0e3401a4075808a01d2041c34b0161013e027858280eb05cc11140598112053428083e480ab0c140fe4053814e04d4288404f800a0d8201eca67027d00ee03381e50169009630f85f8803706dc12f82cf05b5004601280110f56095c1d1801a80634af40fe40278102009a017c27309b100a67c78ed1028e415a008c005002204ec0ab87b708c500960eb8011800a0044012817b030a007a012c005005e013c3db801f8f560d82008c011000a009400f804f023d007e00f8093069e05f42b7953c804b00a40028025006200f4381819f0fd21f8401d845b07be090a01ec029000a00f412b87b7002500f6439816280770eb426c87e9080d00960088005004a013cac68058804b004400287b704ce557a008c011004900ce01981b6804b007c002802f01fe0092014c053003e00a40298031274e007c002804506c205dc05f4031800a1edc133402f803e00a63db801b800a099c00d4025808a0d8200fc6ff02b1006e1b08093009e096200bc0d70013019409b400780ca04fa002c01b000e005c00488b3074600140ed80d50429001600b80070036002445983a3003e0a243a082f90e36009402a870701ce001413581092b3e2b24052863f0c7a18dc03a80bb0fc217fc0548239275a187c36d8422804b0784190803102fe2a3c096825a803f002445987410746015438380e70036001c00b800504d60d4c3bc877107de0784018817f159203dc254803d030e09c200dc009002e007c017826b000a00244598017000e007c02a870701ce00a440180250ffe076c0e082f900360a7401582250479006e358801b03d6526a017c197036500960cb80248053005c004801f032e136402a802904b611c4216883720b500a63588007002e002400f819700aa1c1c07388b3000a0e8c3d8879f05f2202432080fb06f20dd4140812e803f0154383800901ce001c459826b07461ec417c86b302be01dc3f096492b3d001e004801711660154383800505da0b7c00386c10276062c00f819701ce1fe444d87e1005212b4ac04029832e1fe412d830d14ce04fc0e4402584b606ca00fc08b0391001e38380091166005c02a8007042a02c4564818b0d46007c01281970369009608484ad0905007e12d8094800f1c1c00488b305da005c02a801f032e1fe40738809000e02c4564818b02121a8c3f08779005d001e00f800909b2005c0128113087203342df8006804b005c0ed8009003e065c3fc870700aa039c45982ed1012009402d898f027d009600488b305be0ba426c801704d604e405081cb2d163cac07e844f0f9e054413d401f802e022c383800911660b7c174805504d602c404c8ac903161a8c08487792c9616142a0802b03ee03ec1b6812f02ce51f409e4017805200244598017003e15842b5856f0ada1c1c02a800504d60e8c0e482b90642062c01d93d7004a54a402581e5022a0d244be87ae804b00a400f8017057200ec00488b3074615bc2b6870700aa08240128164809754a435881150d1900a600488b3002e007c2b5856f0ada1c1c02a8209000a09ac1d181c905721d04190818b101212a4b398639060e0c24155801d041654a41238460803f007c3838055041200244598029016602bc0d1863d014900a600488b3002e020c00f870700aa0824135818b0d464c84014809d054e012c06f86d7005e04241a287412cc601bc24e40df801222cc383800504d61b74254929505d605fc24e810881071de400b401f802e1de400f404b8d62))) (q (ReplayFast.packedGroup 6 0x3c2984007800600240078241000e011405b8001004e038c3a080bf05f20014143828500ee083406380eb00171f3449b85308013000c071800f0482001c0228001004e095c039800904b6029c0968119001500260f4865b019a08ac0048360801714d40a040098f4a118a003c16701c6003c003800f02ce011405b800101c606fc05680970416028c054800d001600ac02a843f004a1a1c057400784b6029c0d84001808a0044000818102e6059c1e3800706c20c8447888c30f72043c00480b112c21b1c0ee8a8e8023000c0078027008a00040c0817302ce001c00e83570f2a090402e8010803b000c0a588c30356011c38080b102562b24280840e801f003c00e81bf07b500762428056801f000c007848500c5003e007801301c607d412d80a7025a01aa009c48508fa0142007c027020259b447588cb03aa009c080966d11d6232c07181f504b601140eb80c3023a00740078001002602940c3800501a60ac4042400f80f2003c2428050803b029c078811907ee029200cc77701d1005e02987710641005606181ee8027047410640118b620502006c073009a1264064400980060d8428080e50e0e2b22003c003096e02240d580e08007001c0068003009e1e84004800d0ef2000c003804f0746008412b826d042a0044043801527aa02e45b78012802b000c11a4013801a1de40038003009e01fc1a78be9002a0082008c00300420024136800d0ef2004410a81e50d62001c02783a304ae01fc1a78be90a1e037400980a5002b005c5ec4013801a000c003804f074601fc3bc8583002218f43188123104e1112004c00d0006001c02783a300fe0044010800904ae54a4009954d02d63dec7c582d11f05004e0068779000e000c027807f069e0084a0993bb01ae0062004c00d0ef2001c001804f07462fa42c180210012595402d8135002600ec12940138042000c0038012801300340018007009e0e8c12b8779002201fc2c180210012289c28786bd0262496c00a84cb0172041200ac00d0006001c02783a304ae1de403f85830022062c0248104801300343bc80070006013c03f834f01ae0044010805b002e04dc038824e800f003400e8021000e016c00f8103001200543bc8369021600a406781db04ae02843e789ab02d6041a014c0090166027c055825703c617740414007803e000c0088015144e001c12b8e0501f1001e00f801d0042001c05985c1004f097400dc48500d9001e0018015001a1de400d878d0d5e007c1b481030216008400380290ffe009c145822d0c6200f2013c6af004e28a49274007804218ac0618007051500a600680110d66124c254401f80220054006801f000a02fa00fc01d002a00440018021006a14442e0839704b900760018021001a09b43bc8215001a040c085801506d2020400d801101c602ec045809b003a0ce400f952100c1007e17980bf15f20944105800a803b003400180990126001401f401b8006005400887b9001a1de200cc4f10265005600683450022000c01083a304ae00540ed801910be00cc3668a2724b500660068021002a076c1d183450022006471f801b04ad00660068021002a076c3d08003012a0e8c12b834d068a00440198261008616340a24015802a00341d18257068a004400c8dcf08f5006600683a304ae0d1400884aa802b00341d181030216005435880190402102c2f582508033038c053401583d21e8400683a3069a000c0108d6f04da00548f6888b2caa010c0b58144802b00341d18257068a00446b78728801b008400c81910022000c00a801d001a0ba41718011000600842a581db03fe0ed41a1834b00820a6a00ec019004200540c8801100060034059801d0f5a160a00ec003002a004400c8153069500660088003002a0064288801d0166037404f825703da0ab407c401d803a00840ed80ee803b0e44010401980420e44001801500220cf2009c05f011a0442008c7b30006008400886b10e821ce408e8257010e033c32d80130542170402d899b0d36068418e87a527aa007a009c39500410046010952900261d0412b40038042000c12b82b9010e1edc1ca81a1004200b400c810b00061edc12b82b90f6201ea001c02d003215d408183a306d200a401c80030022084c00e859f0cc1004600c802d021615d41d1836902060084a9480810d62000c01c802909b20ae42e381010ac615cc11f874127d206940088a53009601d440587f92eb2275a008c2f9005a0064085857506d2040c04093e90cb6004447380cb0ffe0a72001c039005a0064014857507460da42b185730216040c0088021013a00ac2f580032a52082c108804b20824ebc3a083490f92024cb45828701da02d2001c039005a00640818575021600a42e383a306d2027401584d900060ce416f83a302dd000e2f580030896083c0ce80d90ffe016201cc02d003200a415c83a30ae6042c0088021007204fc0348091027e019c2f3806903b61364143842d0c2e5ab40d987f5084a065a01cc7b10042076c15c8011045100a6016857500320e8c1b482b90b8e042c081801100420a0c01c80650f621e7c014802b026e076c4d5816b0a1500a617a81db18d201bc2858375005101960168019004200e40ed810b07460ae409f806900ca1e7ca4840918f620bca01cc01907460a0c0488767005a15d41b485730216) (q (ReplayFast.packedGroup 4 0x125c06487f90002002407387410016131a003c005001a037403980070045003610a8000800f000c0f4830b0d5e047400a81df0ff21acc02486bf129e10ba002c01b002612140018001000e0404031855d001a13641418257073a0014b5c88f71156127c06d90431a8a2554795803702e21ecc22e400d80020e5c001800702020004031855d2d7223dc455800d04ae0a1c1d184ff01de015ca9481e90aa2038c04d80d501bd003654d8000800f11dc003800107d600263fc86b103e200c407a80a7044e076c213865b03f1001e001800100c65ae447b9347020215742df874107460bec03c923f2bde11dc1fd8119014d000600383db0002001c07180310025001e0d880e300060004080825d048201cc003876900124e6c0e9898910d223b2004c003020201cc406824104ba023cb4b8bc4800f000c000810100e62034018804d0482069c12e8155008a001c04780c5178a095c47687410e5a002403c802f05f60be49f28287050a14c40758076801307140e881a500fa1362003c0030ff20554120939b015a025c0e980a32596196c0d280d1189214c406580ff00aa10fa000c0e30002058400380a7048500060008007801e06c2000c0e30002001c0228019002e02dc0078027018202f43978cb50012000c3fc824104b606543e684c68013) (ReplayFast.packedGroup 2 0x600141208007028201cc00081cd0a6a0972003c0e3000a01cc0048001000e076c018849b0099002600281b0800f002c003815d000a01cc24d804d01c60022005c003000a044c000400780060014039800702821e240de4007800a0034039800104da001c24880098006001412e824100e6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40350 : (runProg 6 (evenMask 217) (s40350,get4 s40350 0) p40350).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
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
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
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
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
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
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1848 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2170 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2305 := (m.upC 44 0 [46, 12] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [20] [40, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6233 := (m.poolC false [15, 17] [40] 0 0 (by decide))
  have Z6235 := (m.poolC false [15, 17] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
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
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6365 := (m.poolC false [18, 29] [40] 0 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6509 := (m.poolC false [24, 39] [40] 0 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 39, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h23 h30 h31 h56 h64 h78 h87 h92 h96 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u95 := (R u31 Z1572 31)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u127 := (R u128 (R u124 (R u120 Z3295 120) 124) 128)
  have u126 := (R u128 (R u124 (R u120 Z3301 120) 124) 128)
  have u112 := (R u128 (R u124 (R u120 Z3307 120) 124) 128)
  have good : Claims4 f s40350 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u128 (R u124 Z3083 124) 128),(R Z7263 u30 30),(R u1 Z3 1)⟩,⟨(R Z590 u16 16),(R Z4496 u112 112),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R Z1355 u92 92),(R Z5342 u96 96),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2199,Z6382,Z2199,Z2199⟩⟩,⟨⟨Z156,Z3493,(R (R Z7367 u16 16) u30 30),Z156⟩,⟨Z908,(R Z4761 u78 78),Z908,Z908⟩,⟨(R u31 Z1579 31),(R Z5642 u127 127),(R u31 Z1579 31),(R u31 Z1579 31)⟩,⟨(R u109 Z2322 109),Z6630,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z277,Z3774,(R Z7492 u30 30),Z277⟩,⟨(R u23 Z1045 23),(R Z4956 u96 96),(R u23 Z1045 23),(R u23 Z1045 23)⟩,⟨Z1849,(R (R Z5852 u126 126) u127 127),Z1849,Z1849⟩,⟨(R u113 Z2555 113),(R Z6842 u92 92),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z397,(R Z4124 u78 78),Z7685,Z397⟩,⟨(R u23 Z1164 23),(R (R Z5137 u78 78) u127 127),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z1991,(R Z6172 u16 16),Z1991,Z1991⟩,⟨(R u23 Z2802 23),(R Z7056 u16 16),(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z3180 u30 30) u64 64),(R Z7308 u16 16),(R u65 Z28 65)⟩,⟨(R u45 Z622 45),(R Z4552 u127 127),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1408 u92 92) u95 95),(R Z5375 u96 96),(R (R Z1408 u92 92) u95 95),(R (R Z1408 u92 92) u95 95)⟩,⟨(R u43 Z2223 43),Z6432,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z177,Z3589,Z7400,Z177⟩,⟨Z960,(R Z4828 u96 96),Z960,Z960⟩,⟨Z1678,(R Z5697 u127 127),Z1678,Z1678⟩,⟨(R u45 Z2339 45),Z6719,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨(R u23 Z310 23),Z3843,Z7549,(R u23 Z310 23)⟩,⟨Z1105,(R Z5014 u96 96),Z1105,Z1105⟩,⟨Z1879,(R Z5992 u92 92),Z1879,Z1879⟩,⟨Z2628,Z6895,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4186 u78 78) u127 127),Z7728,(R u65 Z449 65)⟩,⟨Z1239,(R (R Z5171 u78 78) u127 127),Z1239,Z1239⟩,⟨Z2041,(R Z6244 u16 16),Z2041,Z2041⟩,⟨(R u128 (R u120 Z2875 120) 128),(R Z7098 u30 30),(R u128 (R u120 Z2875 120) 128),(R u128 (R u120 Z2875 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3352,(R Z7327 u16 16),(R u1 Z45 1)⟩,⟨Z724,Z4592,Z724,Z724⟩,⟨(R Z1435 u60 60),(R Z5454 u96 96),(R Z1435 u60 60),(R Z1435 u60 60)⟩,⟨(R u107 Z2240 107),Z6478,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z194,Z3665,(R Z7424 u92 92),Z194⟩,⟨Z996,(R Z4882 u127 127),Z996,Z996⟩,⟨Z1770,(R (R Z5752 u126 126) u127 127),Z1770,Z1770⟩,⟨(R u49 Z2495 49),(R Z6767 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z354,Z3884,(R Z7599 u30 30),Z354⟩,⟨Z1131,(R (R Z5063 u78 78) u96 96),Z1131,Z1131⟩,⟨(R u109 Z1925 109),(R Z6040 u16 16),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u124 (R u120 Z2672 120) 124),(R Z6930 u16 16),(R u124 (R u120 Z2672 120) 124),(R u124 (R u120 Z2672 120) 124)⟩⟩,⟨⟨Z500,Z4263,(R Z7777 u30 30),Z500⟩,⟨Z1292,(R Z5237 u96 96),Z1292,Z1292⟩,⟨Z2067,(R Z6280 u16 16),Z2067,Z2067⟩,⟨(R u113 Z2924 113),Z7167,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3420,(R Z7347 u16 16),(R u1 Z92 1)⟩,⟨(R (R (R Z829 u78 78) u96 96) u112 112),(R (R Z4704 u112 112) u126 126),(R (R (R Z829 u78 78) u96 96) u112 112),(R (R (R Z829 u78 78) u96 96) u112 112)⟩,⟨(R Z1515 u95 95),Z5590,(R Z1515 u95 95),(R Z1515 u95 95)⟩,⟨(R u45 Z2301 45),(R Z6552 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z247,Z3721,(R Z7447 u92 92),Z247⟩,⟨Z1019,Z4926,Z1019,Z1019⟩,⟨(R u43 Z1801 43),(R (R Z5774 u96 96) u112 112),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2523 49),Z6788,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z381,Z4056,(R Z7646 u92 92),Z381⟩,⟨Z1147,(R Z5089 u78 78),Z1147,Z1147⟩,⟨Z1970,Z6112,Z1970,Z1970⟩,⟨Z2731,Z6978,Z2731,Z2731⟩⟩,⟨⟨(R u43 Z532 43),Z4428,(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1321,(R Z5271 u96 96),Z1321,Z1321⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6332,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u124 Z2975 124),(R Z7193 u30 30),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u124 (R Z3102 u92 92) 124),(R Z7294 u16 16),(R u1 Z9 1)⟩,⟨Z596,(R Z4513 u96 96),Z596,Z596⟩,⟨(R Z1359 u92 92),Z5346,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2203,Z6394,Z2203,Z2203⟩⟩,⟨⟨Z161,Z3517,(R Z7379 u16 16),Z161⟩,⟨Z923,Z4773,Z923,Z923⟩,⟨(R u31 (R u23 Z1583 23) 31),(R Z5661 u126 126),(R u31 (R u23 Z1583 23) 31),(R u31 (R u23 Z1583 23) 31)⟩,⟨(R u109 Z2326 109),Z6642,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z289,Z3799,Z7507,Z289⟩,⟨Z1078,Z4982,Z1078,Z1078⟩,⟨Z1856,Z5903,Z1856,Z1856⟩,⟨Z2574,(R Z6851 u30 30),Z2574,Z2574⟩⟩,⟨⟨Z401,(R Z4142 u78 78),(R Z7695 u92 92),Z401⟩,⟨(R u31 (R u23 Z1168 23) 31),(R (R Z5147 u78 78) u127 127),(R u31 (R u23 Z1168 23) 31),(R u31 (R u23 Z1168 23) 31)⟩,⟨Z1995,(R Z6194 u92 92),Z1995,Z1995⟩,⟨(R u23 Z2807 23),(R Z7062 u16 16),(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z3232 u64 64),(R Z7313 u16 16),(R u65 Z32 65)⟩,⟨(R u45 Z634 45),(R Z4564 u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1412 u95 95),Z5382,(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u107 Z2227 107),Z6440,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z181,Z3618,Z7406,Z181⟩,⟨(R Z983 u87 87),(R Z4848 u127 127),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5709 u96 96),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6729,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z331,Z3854,(R Z7569 u30 30),Z331⟩,⟨Z1114,(R (R Z5020 u96 96) u127 127),Z1114,Z1114⟩,⟨Z1885,Z6004,Z1885,Z1885⟩,⟨(R Z2652 u60 60),(R Z6917 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z466,Z4208,(R (R Z7736 u30 30) u92 92),Z466⟩,⟨(R (R Z1248 u87 87) u96 96),(R (R (R Z5185 u78 78) u112 112) u126 126),(R (R Z1248 u87 87) u96 96),(R (R Z1248 u87 87) u96 96)⟩,⟨Z2047,(R (R Z6254 u16 16) u92 92),Z2047,Z2047⟩,⟨(R u120 Z2879 120),Z7114,(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3373,(R Z7332 u16 16),(R u65 Z65 65)⟩,⟨Z755,(R Z4604 u112 112),Z755,Z755⟩,⟨Z1466,(R Z5466 u96 96),Z1466,Z1466⟩,⟨(R u43 Z2246 43),(R Z6496 u92 92),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z201 1),Z3677,Z7429,(R u1 Z201 1)⟩,⟨Z1000,(R (R Z4903 u126 126) u127 127),Z1000,Z1000⟩,⟨Z1775,(R (R Z5756 u96 96) u112 112),Z1775,Z1775⟩,⟨(R u113 Z2507 113),(R Z6772 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z360,(R Z3970 u127 127),Z7613,Z360⟩,⟨Z1135,(R (R Z5068 u78 78) u112 112),Z1135,Z1135⟩,⟨Z1939,Z6056,Z1939,Z1939⟩,⟨(R u49 Z2682 49),(R Z6937 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4274 u96 96),(R Z7783 u30 30),(R Z507 u78 78)⟩,⟨Z1301,(R Z5253 u112 112),Z1301,Z1301⟩,⟨Z2079,Z6294,Z2079,Z2079⟩,⟨(R u113 Z2937 113),(R Z7176 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3439,(R Z7351 u16 16),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4733 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1550,(R Z5607 u127 127),Z1550,Z1550⟩,⟨(R u45 Z2310 45),(R Z6562 u92 92),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z261,Z3756,(R Z7454 u30 30),Z261⟩,⟨Z1027,(R Z4932 u112 112),Z1027,Z1027⟩,⟨(R u107 Z1815 107),(R (R (R Z5782 u96 96) u112 112) u127 127),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2527 49),Z6800,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z385,Z4078,(R Z7654 u30 30),Z385⟩,⟨(R u23 Z1152 23),(R (R Z5101 u78 78) u127 127),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z1979,Z6124,Z1979,Z1979⟩,⟨Z2754,(R (R Z6992 u30 30) u92 92),Z2754,Z2754⟩⟩,⟨⟨(R u107 Z548 107),(R Z4452 u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1330 u30 30),(R Z5280 u112 112),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6342,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u124 Z2988 124),Z7227,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u45 Z3113 45),(R (R Z7298 u16 16) u30 30),(R u65 Z20 65)⟩,⟨Z609,Z4520,Z609,Z609⟩,⟨Z1364,(R Z5353 u96 96),Z1364,Z1364⟩,⟨(R u43 Z2210 43),(R Z6410 u92 92),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z165,Z3547,(R Z7385 u16 16),Z165⟩,⟨Z929,(R Z4789 u96 96),Z929,Z929⟩,⟨(R u31 (R u23 Z1587 23) 31),(R Z5665 u96 96),(R u31 (R u23 Z1587 23) 31),(R u31 (R u23 Z1587 23) 31)⟩,⟨(R u45 Z2331 45),Z6660,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z296,Z3813,Z7520,Z296⟩,⟨Z1093,(R Z4990 u127 127),Z1093,Z1093⟩,⟨Z1862,Z5962,Z1862,Z1862⟩,⟨(R u49 Z2587 49),Z6869,(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z405,(R (R Z4150 u78 78) u96 96),(R Z7703 u30 30),Z405⟩,⟨(R u23 Z1204 23),(R (R Z5151 u78 78) u96 96),(R u23 Z1204 23),(R u23 Z1204 23)⟩,⟨Z2017,Z6218,Z2017,Z2017⟩,⟨(R (R Z2839 u87 87) u127 127),(R Z7066 u16 16),(R (R Z2839 u87 87) u127 127),(R (R Z2839 u87 87) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3322,(R Z7317 u16 16),(R u1 Z37 1)⟩,⟨(R u109 Z663 109),(R (R Z4571 u96 96) u112 112),(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1418,(R Z5402 u127 127),Z1418,Z1418⟩,⟨(R u107 Z2232 107),(R Z6458 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z186,Z3633,(R Z7414 u30 30),Z186⟩,⟨(R Z988 u87 87),(R Z4859 u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1742,(R (R Z5715 u96 96) u126 126),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6742,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z344,Z3873,(R Z7578 u92 92),Z344⟩,⟨Z1123,(R Z5041 u127 127),Z1123,Z1123⟩,⟨Z1889,Z6012,Z1889,Z1889⟩,⟨(R u120 Z2660 120),(R Z6921 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z477,(R Z4214 u96 96),(R Z7748 u92 92),Z477⟩,⟨Z1276,Z5196,Z1276,Z1276⟩,⟨Z2051,(R (R Z6260 u16 16) u30 30),Z2051,Z2051⟩,⟨(R u128 (R u120 Z2883 120) 128),(R Z7133 u92 92),(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3392,(R Z7337 u16 16),(R u65 Z69 65)⟩,⟨(R Z775 u95 95),(R Z4630 u112 112),(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1498,(R (R Z5472 u96 96) u127 127),Z1498,Z1498⟩,⟨(R u107 Z2270 107),Z6526,(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3690,(R Z7434 u92 92),(R u65 Z226 65)⟩,⟨Z1004,(R Z4909 u78 78),Z1004,Z1004⟩,⟨Z1779,(R Z5762 u96 96),Z1779,Z1779⟩,⟨(R u113 Z2512 113),(R Z6776 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z369,Z4000,Z7630,Z369⟩,⟨Z1139,(R Z5076 u78 78),Z1139,Z1139⟩,⟨Z1955,Z6076,Z1955,Z1955⟩,⟨(R u113 Z2712 113),(R Z6950 u30 30),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4329 u96 96),(R Z7792 u30 30),(R Z511 u78 78)⟩,⟨Z1306,Z5260,Z1306,Z1306⟩,⟨(R u120 Z2087 120),Z6304,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2953,(R Z7181 u16 16),Z2953,Z2953⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3456,(R (R Z7357 u16 16) u92 92),(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4741 u96 96),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1570 u78 78) u126 126),(R Z5611 u96 96),(R (R Z1570 u78 78) u126 126),(R (R Z1570 u78 78) u126 126)⟩,⟨(R u109 Z2314 109),(R Z6578 u30 30),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z267,Z3761,(R Z7458 u30 30),Z267⟩,⟨(R Z1036 u92 92),Z4940,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u107 Z1828 107),(R (R Z5810 u112 112) u127 127),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2531 49),(R Z6819 u92 92),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z389,(R Z4083 u96 96),(R Z7658 u30 30),Z389⟩,⟨(R u31 (R u23 Z1156 23) 31),(R (R Z5122 u78 78) u112 112),(R u31 (R u23 Z1156 23) 31),(R u31 (R u23 Z1156 23) 31)⟩,⟨Z1983,Z6144,Z1983,Z1983⟩,⟨(R u120 Z2764 120),(R Z7003 u30 30),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4473 u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1341,(R Z5302 u127 127),Z1341,Z1341⟩,⟨Z2172,Z6356,Z2172,Z2172⟩,⟨(R u43 Z3015 43),(R Z7239 u30 30),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u109 Z3151 109),(R Z7303 u16 16),(R u65 Z24 65)⟩,⟨(R Z615 u92 92),(R Z4536 u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u31 Z1372 31),(R Z5362 u127 127),(R u31 Z1372 31),(R u31 Z1372 31)⟩,⟨(R u43 Z2216 43),Z6424,(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z173,Z3566,(R Z7390 u16 16),Z173⟩,⟨Z933,(R Z4798 u127 127),Z933,Z933⟩,⟨(R u31 Z1591 31),(R (R Z5671 u96 96) u127 127),(R u31 Z1591 31),(R u31 Z1591 31)⟩,⟨(R u45 Z2335 45),Z6694,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z300,Z3823,(R Z7532 u30 30),Z300⟩,⟨Z1098,(R Z5002 u96 96),Z1098,Z1098⟩,⟨Z1870,Z5978,Z1870,Z1870⟩,⟨(R u113 Z2613 113),(R Z6885 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4168 u78 78),Z7720,(R u65 Z434 65)⟩,⟨Z1213,(R Z5157 u78 78),Z1213,Z1213⟩,⟨Z2022,(R Z6236 u16 16),Z2022,Z2022⟩,⟨(R u128 (R u120 Z2871 120) 128),Z7079,(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3327,(R (R Z7322 u16 16) u92 92),(R u1 Z41 1)⟩,⟨(R Z693 u16 16),(R (R Z4585 u96 96) u127 127),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1425,Z5435,Z1425,Z1425⟩,⟨(R u107 Z2236 107),Z6469,(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z190,Z3641,Z7419,Z190⟩,⟨Z992,(R (R Z4863 u96 96) u112 112),Z992,Z992⟩,⟨Z1755,(R Z5731 u127 127),Z1755,Z1755⟩,⟨(R (R Z2459 u16 16) u64 64),Z6758,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z350 u87 87),Z3877,(R Z7590 u92 92),(R Z350 u87 87)⟩,⟨Z1127,(R Z5057 u78 78),Z1127,Z1127⟩,⟨(R u45 Z1905 45),Z6020,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 (R u120 Z2665 120) 124),(R Z6926 u16 16),(R u124 (R u120 Z2665 120) 124),(R u124 (R u120 Z2665 120) 124)⟩⟩,⟨⟨Z488,Z4232,(R Z7756 u92 92),Z488⟩,⟨Z1283,(R Z5207 u127 127),Z1283,Z1283⟩,⟨Z2058,(R Z6270 u16 16),Z2058,Z2058⟩,⟨(R u120 Z2889 120),(R Z7141 u30 30),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩⟩,⟨⟨⟨Z88,Z3401,(R Z7341 u16 16),Z88⟩,⟨(R (R Z825 u78 78) u112 112),(R Z4676 u112 112),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1509,(R (R Z5508 u126 126) u127 127),Z1509,Z1509⟩,⟨(R u107 Z2277 107),(R (R Z6536 u30 30) u92 92),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z233 65),Z3712,Z7440,(R u65 Z233 65)⟩,⟨Z1008,(R (R Z4916 u78 78) u112 112),Z1008,Z1008⟩,⟨Z1784,(R Z5768 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2516 113),Z6782,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R Z377 u16 16),(R Z4044 u126 126),Z7638,(R Z377 u16 16)⟩,⟨Z1143,(R Z5081 u78 78),Z1143,Z1143⟩,⟨Z1964,Z6092,Z1964,Z1964⟩,⟨(R u113 Z2719 113),Z6966,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u43 Z521 43),(R Z4368 u127 127),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1311,(R Z5267 u127 127),Z1311,Z1311⟩,⟨(R Z2097 u112 112),(R Z6312 u92 92),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2968 u60 60),(R Z7186 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩⟩,⟨⟨⟨Z141,Z3464,(R (R Z7363 u16 16) u30 30),Z141⟩,⟨Z904,(R Z4756 u78 78),Z904,Z904⟩,⟨(R u31 Z1575 31),(R Z5624 u127 127),(R u31 Z1575 31),(R u31 Z1575 31)⟩,⟨(R u109 Z2318 109),(R Z6586 u30 30),(R u109 Z2318 109),(R u109 Z2318 109)⟩⟩,⟨⟨Z271,Z3765,Z7476,Z271⟩,⟨(R Z1040 u92 92),Z4946,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1840,(R (R Z5831 u112 112) u127 127),Z1840,Z1840⟩,⟨(R u113 Z2551 113),Z6824,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z393,(R Z4104 u112 112),Z7675,Z393⟩,⟨(R u23 Z1160 23),(R Z5130 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z1987,Z6156,Z1987,Z1987⟩,⟨(R u120 Z2776 120),(R Z7037 u16 16),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z579,Z4480,Z579,Z579⟩,⟨Z1351,(R Z5317 u96 96),Z1351,Z1351⟩,⟨Z2178,(R Z6365 u30 30),Z2178,Z2178⟩,⟨(R u124 (R u107 Z3035 107) 124),(R Z7251 u92 92),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u128 (R u124 Z3089 124) 128),Z7272,(R u1 Z4 1)⟩,⟨(R Z591 u16 16),(R Z4508 u126 126),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1356 u92 92),Z5343,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2200,Z6386,Z2200,Z2200⟩⟩,⟨⟨Z158,Z3495,(R (R Z7368 u16 16) u30 30),Z158⟩,⟨Z920,(R (R Z4763 u78 78) u112 112),Z920,Z920⟩,⟨(R u31 (R u23 Z1580 23) 31),(R (R Z5646 u112 112) u127 127),(R u31 (R u23 Z1580 23) 31),(R u31 (R u23 Z1580 23) 31)⟩,⟨(R u109 Z2323 109),Z6632,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z283,Z3793,(R Z7502 u92 92),Z283⟩,⟨Z1067,Z4958,Z1067,Z1067⟩,⟨Z1850,(R (R Z5856 u112 112) u127 127),Z1850,Z1850⟩,⟨(R u113 Z2556 113),(R Z6843 u92 92),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z398,(R Z4126 u78 78),(R (R Z7688 u30 30) u92 92),Z398⟩,⟨(R u31 (R u23 Z1165 23) 31),(R (R Z5138 u78 78) u96 96),(R u31 (R u23 Z1165 23) 31),(R u31 (R u23 Z1165 23) 31)⟩,⟨Z1992,Z6174,Z1992,Z1992⟩,⟨Z2804,(R (R Z7058 u16 16) u92 92),Z2804,Z2804⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z3181 u30 30) u64 64),(R Z7309 u16 16),(R u65 Z29 65)⟩,⟨(R u45 Z625 45),(R Z4556 u96 96),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1409 u92 92) u95 95),(R (R Z5377 u96 96) u112 112),(R (R Z1409 u92 92) u95 95),(R (R Z1409 u92 92) u95 95)⟩,⟨(R u43 Z2224 43),Z6434,(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z178,Z3613,(R Z7401 u92 92),Z178⟩,⟨Z970,(R Z4837 u127 127),Z970,Z970⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5701 u112 112) u127 127),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),(R Z6721 u92 92),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u23 Z320 23),Z3847,Z7552,(R u23 Z320 23)⟩,⟨Z1107,(R Z5015 u96 96),Z1107,Z1107⟩,⟨Z1882,(R Z5994 u30 30),Z1882,Z1882⟩,⟨(R (R Z2649 u56 56) u60 60),Z6898,(R (R Z2649 u56 56) u60 60),(R (R Z2649 u56 56) u60 60)⟩⟩,⟨⟨Z455,(R (R Z4188 u78 78) u127 127),Z7730,Z455⟩,⟨(R u120 Z1240 120),(R (R Z5173 u78 78) u112 112),(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2043,(R Z6246 u16 16),Z2043,Z2043⟩,⟨(R u120 Z2876 120),Z7104,(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3353,(R Z7328 u16 16),(R u65 Z62 65)⟩,⟨(R Z746 u16 16),Z4596,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1436 u60 60),(R Z5463 u127 127),(R Z1436 u60 60),(R Z1436 u60 60)⟩,⟨(R u107 Z2241 107),Z6480,(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨(R u1 Z195 1),Z3670,(R Z7425 u30 30),(R u1 Z195 1)⟩,⟨Z997,(R Z4888 u127 127),Z997,Z997⟩,⟨Z1771,(R Z5753 u96 96),Z1771,Z1771⟩,⟨(R u49 Z2496 49),(R Z6768 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z356,Z3885,(R Z7600 u30 30),Z356⟩,⟨Z1132,(R Z5064 u78 78),Z1132,Z1132⟩,⟨(R u109 Z1930 109),Z6048,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u120 Z2673 120),Z6933,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z501,Z4266,(R Z7778 u30 30),Z501⟩,⟨Z1293,(R Z5246 u127 127),Z1293,Z1293⟩,⟨(R Z2072 u56 56),(R Z6284 u16 16),(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u113 Z2928 113),(R Z7173 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3432,(R Z7348 u16 16),(R u1 Z100 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4706 u112 112) u127 127),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1516 u95 95),(R Z5597 u127 127),(R Z1516 u95 95),(R Z1516 u95 95)⟩,⟨(R u45 Z2305 45),(R Z6554 u92 92),(R u45 Z2305 45),(R u45 Z2305 45)⟩⟩,⟨⟨Z249,Z3724,(R Z7448 u92 92),Z249⟩,⟨Z1021,(R Z4927 u96 96),Z1021,Z1021⟩,⟨(R u43 Z1802 43),(R (R Z5777 u96 96) u126 126),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2524 49),Z6794,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z382,Z4072,(R Z7647 u92 92),Z382⟩,⟨(R u23 Z1149 23),(R (R Z5092 u78 78) u96 96),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z1973,Z6114,Z1973,Z1973⟩,⟨Z2734,(R Z6982 u92 92),Z2734,Z2734⟩⟩,⟨⟨(R u107 Z542 107),(R Z4430 u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1322,(R (R Z5272 u96 96) u112 112),Z1322,Z1322⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6334,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u124 Z2976 124),Z7196,(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3105,(R Z7295 u16 16),(R u1 Z12 1)⟩,⟨Z602,(R Z4514 u96 96),Z602,Z602⟩,⟨Z1360,(R Z5347 u112 112),Z1360,Z1360⟩,⟨Z2204,Z6402,Z2204,Z2204⟩⟩,⟨⟨Z162,Z3528,(R Z7381 u16 16),Z162⟩,⟨Z924,(R Z4774 u96 96),Z924,Z924⟩,⟨(R u31 Z1584 31),(R Z5662 u127 127),(R u31 Z1584 31),(R u31 Z1584 31)⟩,⟨(R u109 Z2327 109),Z6644,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z292,Z3800,Z7508,Z292⟩,⟨(R Z1089 u87 87),Z4983,(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1858,Z5956,Z1858,Z1858⟩,⟨Z2575,(R Z6852 u30 30),Z2575,Z2575⟩⟩,⟨⟨Z402,(R Z4143 u78 78),(R Z7700 u30 30),Z402⟩,⟨Z1201,(R (R Z5148 u78 78) u96 96),Z1201,Z1201⟩,⟨Z1996,(R Z6198 u30 30),Z1996,Z1996⟩,⟨(R Z2808 u56 56),(R Z7063 u16 16),(R Z2808 u56 56),(R Z2808 u56 56)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3317,(R Z7314 u16 16),(R u65 Z34 65)⟩,⟨(R u109 Z657 109),(R Z4568 u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1414,Z5391,Z1414,Z1414⟩,⟨(R u107 Z2228 107),Z6442,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z182,Z3619,Z7411,Z182⟩,⟨(R Z984 u87 87),(R Z4849 u96 96),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5710 u96 96),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6732 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z333,Z3861,Z7572,Z333⟩,⟨(R Z1116 u30 30),Z5021,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨Z1886,Z6006,Z1886,Z1886⟩,⟨(R (R Z2653 u56 56) u60 60),(R Z6918 u16 16),(R (R Z2653 u56 56) u60 60),(R (R Z2653 u56 56) u60 60)⟩⟩,⟨⟨Z471,Z4209,(R (R Z7737 u30 30) u92 92),Z471⟩,⟨Z1254,(R (R (R Z5186 u78 78) u112 112) u127 127),Z1254,Z1254⟩,⟨Z2048,(R (R Z6256 u16 16) u92 92),Z2048,Z2048⟩,⟨(R u128 (R u120 Z2880 120) 128),Z7126,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3375,(R (R Z7333 u16 16) u92 92),(R u65 Z66 65)⟩,⟨Z772,(R Z4616 u126 126),Z772,Z772⟩,⟨(R u31 Z1477 31),(R Z5467 u96 96),(R u31 Z1477 31),(R u31 Z1477 31)⟩,⟨(R u43 Z2247 43),Z6506,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z206 1),Z3680,Z7430,(R u1 Z206 1)⟩,⟨Z1001,(R Z4904 u78 78),Z1001,Z1001⟩,⟨Z1776,(R (R Z5759 u96 96) u126 126),Z1776,Z1776⟩,⟨(R u113 Z2508 113),(R Z6773 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z363,Z3976,Z7618,Z363⟩,⟨Z1136,(R (R Z5071 u78 78) u126 126),Z1136,Z1136⟩,⟨Z1943,(R Z6064 u92 92),Z1943,Z1943⟩,⟨(R u49 Z2687 49),Z6942,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z508 u78 78),Z4286,(R Z7784 u30 30),(R Z508 u78 78)⟩,⟨Z1302,(R Z5257 u127 127),Z1302,Z1302⟩,⟨(R u120 Z2081 120),Z6296,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨Z2942,(R Z7177 u16 16),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3451,(R (R (R Z7353 u16 16) u30 30) u92 92),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4735,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1566 u78 78) u96 96),(R Z5608 u96 96),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u45 Z2311 45),(R Z6564 u92 92),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z262,Z3758,(R Z7455 u30 30),Z262⟩,⟨Z1028,(R Z4935 u126 126),Z1028,Z1028⟩,⟨(R u107 Z1818 107),(R (R (R Z5788 u96 96) u126 126) u127 127),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2528 49),Z6801,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z386,Z4080,(R Z7655 u30 30),Z386⟩,⟨(R u31 (R u23 Z1153 23) 31),(R Z5115 u78 78),(R u31 (R u23 Z1153 23) 31),(R u31 (R u23 Z1153 23) 31)⟩,⟨Z1980,(R Z6130 u92 92),Z1980,Z1980⟩,⟨(R Z2757 u56 56),(R Z6996 u92 92),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4466 u127 127),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1338,(R Z5284 u127 127),Z1338,Z1338⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6344,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z2997 u126 126),(R Z7228 u92 92),(R Z2997 u126 126),(R Z2997 u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u45 Z3115 45),(R Z7300 u16 16),(R u65 Z21 65)⟩,⟨(R Z612 u92 92),Z4524,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u31 Z1365 31),Z5354,(R u31 Z1365 31),(R u31 Z1365 31)⟩,⟨(R u43 Z2212 43),(R Z6414 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z166,Z3550,(R Z7386 u16 16),Z166⟩,⟨Z930,Z4791,Z930,Z930⟩,⟨(R u31 Z1588 31),(R Z5666 u96 96),(R u31 Z1588 31),(R u31 Z1588 31)⟩,⟨(R u45 Z2332 45),Z6664,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R Z297 u78 78),Z3816,(R (R Z7522 u30 30) u92 92),(R Z297 u78 78)⟩,⟨(R Z1094 u87 87),(R Z4992 u96 96),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1863,(R Z5968 u16 16),Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6870,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z406,(R (R Z4152 u78 78) u96 96),Z7713,Z406⟩,⟨(R u23 Z1206 23),(R (R (R Z5152 u78 78) u96 96) u112 112),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2018,Z6222,Z2018,Z2018⟩,⟨(R u120 Z2867 120),Z7071,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3324,(R Z7318 u16 16),(R u1 Z38 1)⟩,⟨(R u109 Z664 109),(R (R Z4572 u96 96) u112 112),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1419,(R Z5407 u127 127),Z1419,Z1419⟩,⟨(R u107 Z2233 107),(R Z6460 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z187,Z3635,Z7416,Z187⟩,⟨Z989,(R Z4860 u96 96),Z989,Z989⟩,⟨Z1745,(R (R Z5716 u96 96) u127 127),Z1745,Z1745⟩,⟨(R Z2456 u64 64),Z6745,(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z347 u87 87),Z3874,Z7581,(R Z347 u87 87)⟩,⟨Z1124,(R Z5046 u127 127),Z1124,Z1124⟩,⟨Z1890,Z6014,Z1890,Z1890⟩,⟨(R u120 Z2661 120),(R (R Z6922 u16 16) u92 92),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z478,(R Z4216 u96 96),(R Z7749 u92 92),Z478⟩,⟨Z1278,Z5197,Z1278,Z1278⟩,⟨Z2053,(R Z6266 u16 16),Z2053,Z2053⟩,⟨(R u128 (R u120 Z2884 120) 128),(R Z7138 u30 30),(R u128 (R u120 Z2884 120) 128),(R u128 (R u120 Z2884 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3395,(R Z7338 u16 16),(R u65 Z70 65)⟩,⟨(R Z776 u95 95),(R Z4632 u112 112),(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1499,Z5473,Z1499,Z1499⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6528,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3694,(R Z7435 u30 30),(R u65 Z227 65)⟩,⟨Z1005,(R (R Z4911 u78 78) u96 96),Z1005,Z1005⟩,⟨Z1780,(R (R Z5763 u96 96) u112 112),Z1780,Z1780⟩,⟨(R u113 Z2513 113),(R Z6777 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z372,Z4004,(R Z7633 u92 92),Z372⟩,⟨Z1140,(R (R Z5078 u78 78) u96 96),Z1140,Z1140⟩,⟨Z1956,Z6080,Z1956,Z1956⟩,⟨(R u113 Z2713 113),Z6956,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z512,(R Z4330 u96 96),Z7818,Z512⟩,⟨Z1307,Z5261,Z1307,Z1307⟩,⟨Z2088,Z6306,Z2088,Z2088⟩,⟨Z2963,(R Z7182 u16 16),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3458,(R (R Z7358 u16 16) u92 92),(R u65 Z128 65)⟩,⟨Z883,(R Z4750 u127 127),Z883,Z883⟩,⟨(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R Z5612 u96 96) u112 112),(R (R (R Z1571 u78 78) u96 96) u126 126),(R (R (R Z1571 u78 78) u96 96) u126 126)⟩,⟨(R u109 Z2315 109),(R Z6580 u30 30),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z268,Z3762,(R Z7459 u30 30),Z268⟩,⟨(R Z1037 u92 92),(R Z4942 u96 96),(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R u107 Z1830 107),(R Z5822 u127 127),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2532 49),(R Z6820 u30 30),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z390,(R Z4084 u96 96),Z7667,Z390⟩,⟨(R u31 (R u23 Z1157 23) 31),(R (R Z5126 u78 78) u127 127),(R u31 (R u23 Z1157 23) 31),(R u31 (R u23 Z1157 23) 31)⟩,⟨Z1984,Z6148,Z1984,Z1984⟩,⟨Z2770,(R Z7004 u30 30),Z2770,Z2770⟩⟩,⟨⟨(R u107 Z558 107),(R Z4474 u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1342,(R (R Z5305 u112 112) u126 126),Z1342,Z1342⟩,⟨Z2175,Z6358,Z2175,Z2175⟩,⟨(R u43 Z3018 43),Z7242,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z3153 u126 126) u127 127),(R Z7304 u16 16),(R u65 Z25 65)⟩,⟨(R Z616 u92 92),(R Z4546 u126 126),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨Z1400,(R Z5363 u96 96),Z1400,Z1400⟩,⟨(R u43 Z2218 43),Z6426,(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z174,Z3581,(R Z7392 u16 16),Z174⟩,⟨Z934,(R Z4803 u96 96),Z934,Z934⟩,⟨(R u31 (R u23 Z1592 23) 31),(R Z5679 u127 127),(R u31 (R u23 Z1592 23) 31),(R u31 (R u23 Z1592 23) 31)⟩,⟨(R u45 Z2336 45),Z6713,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨Z307,Z3830,(R Z7533 u30 30),Z307⟩,⟨Z1099,(R Z5011 u127 127),Z1099,Z1099⟩,⟨Z1875,Z5980,Z1875,Z1875⟩,⟨(R u113 Z2614 113),Z6887,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4170 u78 78) u112 112),Z7721,(R u65 Z437 65)⟩,⟨Z1215,(R (R Z5164 u78 78) u127 127),Z1215,Z1215⟩,⟨Z2029,(R Z6238 u16 16),Z2029,Z2029⟩,⟨(R u120 Z2872 120),(R Z7086 u30 30),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3328,(R (R Z7323 u16 16) u30 30),(R u1 Z42 1)⟩,⟨(R (R Z694 u16 16) u30 30),(R (R Z4586 u96 96) u127 127),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1427,Z5437,Z1427,Z1427⟩,⟨(R u107 Z2237 107),Z6470,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z191,Z3649,Z7420,Z191⟩,⟨Z993,(R (R Z4866 u96 96) u126 126),Z993,Z993⟩,⟨Z1756,(R Z5742 u127 127),Z1756,Z1756⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6764 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨(R Z351 u87 87),Z3878,(R Z7592 u92 92),(R Z351 u87 87)⟩,⟨Z1128,(R Z5060 u78 78),Z1128,Z1128⟩,⟨Z1913,Z6022,Z1913,Z1913⟩,⟨(R u120 Z2667 120),(R Z6927 u16 16),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z489,(R Z4236 u112 112),(R Z7760 u92 92),Z489⟩,⟨Z1284,Z5210,Z1284,Z1284⟩,⟨Z2060,(R Z6272 u16 16),Z2060,Z2060⟩,⟨(R u49 Z2902 49),(R Z7142 u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3412,(R (R Z7343 u16 16) u92 92),(R u1 Z89 1)⟩,⟨(R (R (R Z826 u78 78) u96 96) u112 112),(R Z4688 u126 126),(R (R (R Z826 u78 78) u96 96) u112 112),(R (R (R Z826 u78 78) u96 96) u112 112)⟩,⟨Z1510,Z5587,Z1510,Z1510⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6542 u92 92),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3713,Z7441,(R u65 Z237 65)⟩,⟨Z1009,(R (R Z4920 u78 78) u127 127),Z1009,Z1009⟩,⟨(R u43 Z1789 43),(R (R Z5769 u96 96) u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2517 113),(R Z6783 u92 92),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R Z378 u16 16),(R Z4046 u127 127),Z7641,(R Z378 u16 16)⟩,⟨Z1144,(R Z5082 u78 78),Z1144,Z1144⟩,⟨Z1965,Z6102,Z1965,Z1965⟩,⟨(R u113 Z2720 113),Z6967,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u43 Z522 43),Z4422,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1315,(R Z5268 u96 96),Z1315,Z1315⟩,⟨Z2102,(R Z6314 u30 30),Z2102,Z2102⟩,⟨(R Z2970 u60 60),Z7190,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩⟩,⟨⟨⟨Z147,Z3488,(R (R Z7364 u16 16) u30 30),Z147⟩,⟨Z905,(R Z4757 u78 78),Z905,Z905⟩,⟨(R u31 Z1576 31),Z5626,(R u31 Z1576 31),(R u31 Z1576 31)⟩,⟨(R u109 Z2319 109),(R Z6588 u30 30),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z272,Z3767,Z7477,Z272⟩,⟨(R Z1041 u92 92),(R Z4951 u127 127),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1841,(R (R Z5837 u126 126) u127 127),Z1841,Z1841⟩,⟨(R u113 Z2552 113),Z6833,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z394,(R Z4116 u126 126),Z7678,Z394⟩,⟨(R u23 Z1161 23),(R Z5132 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z1988,Z6158,Z1988,Z1988⟩,⟨(R Z2785 u126 126),(R Z7053 u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R Z586 u16 16),Z4484,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1352,Z5321,Z1352,Z1352⟩,⟨Z2196,(R Z6366 u30 30),Z2196,Z2196⟩,⟨(R u107 Z3041 107),(R Z7255 u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 (R u124 Z3090 124) 128),Z7275,(R u1 Z5 1)⟩,⟨Z592,(R Z4510 u127 127),Z592,Z592⟩,⟨(R Z1357 u92 92),Z5344,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2201,Z6388,Z2201,Z2201⟩⟩,⟨⟨Z159,Z3496,(R Z7377 u16 16),Z159⟩,⟨Z921,(R (R Z4767 u78 78) u127 127),Z921,Z921⟩,⟨(R u31 (R u23 Z1581 23) 31),(R (R Z5652 u126 126) u127 127),(R u31 (R u23 Z1581 23) 31),(R u31 (R u23 Z1581 23) 31)⟩,⟨(R u109 Z2324 109),Z6636,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z285,Z3794,(R Z7503 u30 30),Z285⟩,⟨Z1076,Z4960,Z1076,Z1076⟩,⟨Z1852,(R (R Z5862 u126 126) u127 127),Z1852,Z1852⟩,⟨(R u113 Z2557 113),(R Z6849 u30 30),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z399,(R Z4139 u78 78),(R Z7691 u92 92),Z399⟩,⟨(R u31 (R u23 Z1166 23) 31),(R Z5142 u78 78),(R u31 (R u23 Z1166 23) 31),(R u31 (R u23 Z1166 23) 31)⟩,⟨Z1993,Z6178,Z1993,Z1993⟩,⟨(R u23 Z2805 23),(R (R Z7059 u16 16) u30 30),(R u23 Z2805 23),(R u23 Z2805 23)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z3182 u30 30) u64 64),(R (R Z7310 u16 16) u92 92),(R u65 Z30 65)⟩,⟨(R u45 Z627 45),(R Z4557 u96 96),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R Z1410 u92 92),(R (R Z5380 u96 96) u126 126),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u43 Z2225 43),Z6436,(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z179,Z3615,(R Z7402 u30 30),Z179⟩,⟨Z971,(R Z4839 u96 96),Z971,Z971⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5707 u126 126) u127 127),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R (R Z2381 u78 78) u112 112) u126 126),(R Z6722 u30 30),(R (R (R Z2381 u78 78) u112 112) u126 126),(R (R (R Z2381 u78 78) u112 112) u126 126)⟩⟩,⟨⟨Z328,Z3848,Z7554,Z328⟩,⟨Z1108,(R (R Z5016 u96 96) u112 112),Z1108,Z1108⟩,⟨Z1883,(R Z5996 u30 30),Z1883,Z1883⟩,⟨(R (R Z2650 u56 56) u60 60),(R Z6901 u16 16),(R (R Z2650 u56 56) u60 60),(R (R Z2650 u56 56) u60 60)⟩⟩,⟨⟨Z459,Z4192,(R (R Z7734 u30 30) u92 92),Z459⟩,⟨(R u120 Z1243 120),(R (R Z5177 u78 78) u127 127),(R u120 Z1243 120),(R u120 Z1243 120)⟩,⟨Z2044,(R Z6248 u16 16),Z2044,Z2044⟩,⟨(R u128 (R u120 Z2877 120) 128),(R Z7109 u30 30),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3357,(R Z7329 u16 16),(R u65 Z63 65)⟩,⟨Z751,Z4600,Z751,Z751⟩,⟨(R Z1437 u60 60),(R Z5464 u96 96),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u43 Z2243 43),Z6484,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨(R u1 Z199 1),Z3672,Z7427,(R u1 Z199 1)⟩,⟨Z998,(R Z4893 u127 127),Z998,Z998⟩,⟨Z1772,(R Z5754 u96 96),Z1772,Z1772⟩,⟨(R u49 Z2505 49),(R (R Z6769 u16 16) u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z357,Z3926,(R Z7601 u30 30),Z357⟩,⟨Z1133,(R Z5065 u78 78),Z1133,Z1133⟩,⟨(R u109 Z1931 109),Z6050,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u124 Z2674 124),Z6934,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z505,Z4268,(R Z7779 u30 30),Z505⟩,⟨Z1296,Z5247,Z1296,Z1296⟩,⟨Z2076,(R Z6286 u16 16),Z2076,Z2076⟩,⟨(R u113 Z2930 113),(R Z7174 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3433,(R Z7349 u16 16),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z4708 u112 112) u127 127),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1517,(R Z5598 u96 96),Z1517,Z1517⟩,⟨(R u45 Z2308 45),(R Z6556 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z256,Z3733,(R Z7450 u92 92),Z256⟩,⟨Z1022,Z4928,Z1022,Z1022⟩,⟨(R u43 Z1804 43),(R (R Z5778 u96 96) u127 127),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2525 49),(R Z6796 u92 92),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z383,Z4074,(R Z7650 u92 92),Z383⟩,⟨(R u31 (R u23 Z1150 23) 31),(R Z5096 u78 78),(R u31 (R u23 Z1150 23) 31),(R u31 (R u23 Z1150 23) 31)⟩,⟨Z1975,Z6118,Z1975,Z1975⟩,⟨Z2742,Z6987,Z2742,Z2742⟩⟩,⟨⟨(R u107 Z545 107),(R Z4432 u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1323,(R (R Z5275 u96 96) u126 126),Z1323,Z1323⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6338,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2986 124),Z7200,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u45 Z3108 45),(R Z7296 u16 16),(R u1 Z18 1)⟩,⟨Z604,(R Z4515 u96 96),Z604,Z604⟩,⟨(R u31 Z1361 31),(R Z5351 u127 127),(R u31 Z1361 31),(R u31 Z1361 31)⟩,⟨Z2205,Z6404,Z2205,Z2205⟩⟩,⟨⟨Z163,Z3531,(R Z7383 u16 16),Z163⟩,⟨Z926,(R Z4783 u127 127),Z926,Z926⟩,⟨(R u31 Z1585 31),(R Z5663 u96 96),(R u31 Z1585 31),(R u31 Z1585 31)⟩,⟨(R u109 Z2328 109),Z6656,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R Z294 u78 78),Z3810,(R Z7512 u92 92),(R Z294 u78 78)⟩,⟨(R Z1090 u87 87),Z4985,(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1859,Z5958,Z1859,Z1859⟩,⟨(R u49 Z2576 49),(R Z6853 u30 30),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z403,(R Z4144 u78 78),(R Z7701 u30 30),Z403⟩,⟨(R u23 Z1202 23),(R (R Z5149 u78 78) u96 96),(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨Z2006,Z6206,Z2006,Z2006⟩,⟨(R u120 Z2816 120),(R Z7064 u16 16),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩⟩,⟨⟨⟨Z35,Z3318,(R Z7315 u16 16),Z35⟩,⟨(R u109 Z659 109),(R (R Z4569 u96 96) u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1415,(R Z5396 u127 127),Z1415,Z1415⟩,⟨(R u107 Z2229 107),Z6452,(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z184,Z3620,Z7412,Z184⟩,⟨(R Z985 u87 87),(R Z4857 u126 126),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5711 u96 96),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6736,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z335,Z3866,Z7574,Z335⟩,⟨(R Z1121 u30 30),(R Z5028 u127 127),(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1887,Z6008,Z1887,Z1887⟩,⟨(R (R Z2654 u56 56) u60 60),(R Z6919 u16 16),(R (R Z2654 u56 56) u60 60),(R (R Z2654 u56 56) u60 60)⟩⟩,⟨⟨Z472,Z4211,(R (R Z7738 u30 30) u92 92),Z472⟩,⟨Z1270,(R (R (R Z5192 u78 78) u126 126) u127 127),Z1270,Z1270⟩,⟨Z2049,(R (R Z6257 u16 16) u30 30),Z2049,Z2049⟩,⟨(R u128 (R u120 Z2881 120) 128),(R (R Z7128 u30 30) u92 92),(R u128 (R u120 Z2881 120) 128),(R u128 (R u120 Z2881 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3378,(R (R Z7334 u16 16) u30 30),(R u65 Z67 65)⟩,⟨(R Z773 u95 95),(R Z4620 u127 127),(R Z773 u95 95),(R Z773 u95 95)⟩,⟨(R Z1491 u30 30),(R (R Z5468 u96 96) u112 112),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2249 43),Z6509,(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u65 Z221 65),Z3682,Z7431,(R u65 Z221 65)⟩,⟨Z1002,(R Z4905 u78 78),Z1002,Z1002⟩,⟨Z1777,(R (R Z5760 u96 96) u127 127),Z1777,Z1777⟩,⟨(R u113 Z2509 113),(R Z6774 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z365,(R Z3980 u78 78),Z7624,Z365⟩,⟨Z1137,(R (R Z5072 u78 78) u127 127),Z1137,Z1137⟩,⟨Z1949,(R Z6066 u30 30),Z1949,Z1949⟩,⟨(R u49 Z2688 49),Z6943,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z509,(R Z4310 u127 127),(R Z7787 u30 30),Z509⟩,⟨Z1304,(R Z5258 u96 96),Z1304,Z1304⟩,⟨Z2082,Z6298,Z2082,Z2082⟩,⟨Z2946,(R (R Z7178 u16 16) u92 92),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3452,(R (R Z7355 u16 16) u92 92),(R u65 Z125 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4736,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1568 u78 78) u96 96) u126 126),(R Z5609 u96 96),(R (R (R Z1568 u78 78) u96 96) u126 126),(R (R (R Z1568 u78 78) u96 96) u126 126)⟩,⟨(R u45 Z2312 45),(R Z6574 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z263,Z3759,(R Z7456 u30 30),Z263⟩,⟨Z1031,(R Z4936 u127 127),Z1031,Z1031⟩,⟨(R u107 Z1819 107),(R Z5795 u127 127),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2529 49),(R Z6809 u30 30),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z387,(R Z4081 u96 96),(R Z7656 u30 30),Z387⟩,⟨(R u23 Z1154 23),(R (R Z5117 u78 78) u96 96),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z1981,(R Z6134 u30 30),Z1981,Z1981⟩,⟨Z2759,(R Z6999 u92 92),Z2759,Z2759⟩⟩,⟨⟨(R u107 Z554 107),(R Z4468 u127 127),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1339,(R Z5291 u127 127),Z1339,Z1339⟩,⟨Z2155,Z6350,Z2155,Z2155⟩,⟨Z2999,(R Z7229 u30 30),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u45 Z3121 45),(R Z7301 u16 16),(R u65 Z22 65)⟩,⟨Z613,Z4532,Z613,Z613⟩,⟨(R u31 Z1367 31),Z5355,(R u31 Z1367 31),(R u31 Z1367 31)⟩,⟨(R u43 Z2213 43),(R Z6416 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z167,Z3553,(R Z7388 u16 16),Z167⟩,⟨Z931,Z4792,Z931,Z931⟩,⟨(R u31 (R u23 Z1589 23) 31),(R (R Z5667 u96 96) u112 112),(R u31 (R u23 Z1589 23) 31),(R u31 (R u23 Z1589 23) 31)⟩,⟨(R u45 Z2333 45),Z6676,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨(R Z298 u78 78),Z3817,(R Z7525 u92 92),(R Z298 u78 78)⟩,⟨Z1095,(R Z4997 u112 112),Z1095,Z1095⟩,⟨Z1866,Z5972,Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z6871,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4156 u78 78),Z7715,(R u1 Z414 1)⟩,⟨(R u23 Z1207 23),(R (R (R Z5155 u78 78) u96 96) u126 126),(R u23 Z1207 23),(R u23 Z1207 23)⟩,⟨Z2020,(R Z6233 u16 16),Z2020,Z2020⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z7073 u30 30),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3325,(R Z7320 u16 16),(R u1 Z39 1)⟩,⟨Z676,(R (R Z4582 u96 96) u126 126),Z676,Z676⟩,⟨Z1421,(R (R Z5411 u112 112) u127 127),Z1421,Z1421⟩,⟨(R u107 Z2234 107),Z6466,(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z188,Z3637,Z7417,Z188⟩,⟨Z990,(R Z4861 u96 96),Z990,Z990⟩,⟨Z1746,(R Z5724 u127 127),Z1746,Z1746⟩,⟨(R Z2457 u16 16),(R Z6748 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z348,Z3875,Z7583,Z348⟩,⟨Z1125,(R (R Z5050 u112 112) u127 127),Z1125,Z1125⟩,⟨(R u45 Z1892 45),Z6016,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2662 124),(R (R Z6923 u16 16) u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z483,Z4220,(R Z7751 u92 92),Z483⟩,⟨Z1279,(R Z5198 u96 96),Z1279,Z1279⟩,⟨Z2054,(R Z6268 u16 16),Z2054,Z2054⟩,⟨(R u120 Z2885 120),(R Z7139 u30 30),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3397,(R Z7339 u16 16),(R u65 Z71 65)⟩,⟨Z808,(R Z4648 u127 127),Z808,Z808⟩,⟨Z1500,Z5482,Z1500,Z1500⟩,⟨(R u107 Z2272 107),(R (R Z6533 u30 30) u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z231 65),Z3708,Z7438,(R u65 Z231 65)⟩,⟨Z1006,(R Z4912 u78 78),Z1006,Z1006⟩,⟨Z1781,(R (R Z5766 u96 96) u126 126),Z1781,Z1781⟩,⟨(R u113 Z2514 113),Z6779,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R Z374 u16 16),Z4008,(R Z7634 u30 30),(R Z374 u16 16)⟩,⟨Z1141,(R Z5079 u78 78),Z1141,Z1141⟩,⟨Z1959,Z6084,Z1959,Z1959⟩,⟨(R u113 Z2714 113),Z6959,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u43 Z516 43),(R Z4331 u96 96),Z7846,(R u43 Z516 43)⟩,⟨Z1309,(R Z5263 u112 112),Z1309,Z1309⟩,⟨(R u120 Z2091 120),Z6308,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2964,(R Z7183 u16 16),Z2964,Z2964⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3460,(R (R Z7359 u16 16) u92 92),(R u65 Z130 65)⟩,⟨Z894,(R Z4752 u78 78),Z894,Z894⟩,⟨(R u31 Z1573 31),(R (R Z5615 u96 96) u126 126),(R u31 Z1573 31),(R u31 Z1573 31)⟩,⟨(R u109 Z2316 109),(R Z6582 u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z269,Z3763,Z7471,Z269⟩,⟨Z1038,Z4943,Z1038,Z1038⟩,⟨Z1833,(R Z5827 u127 127),Z1833,Z1833⟩,⟨(R u113 Z2549 113),Z6822,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z391,Z4088,Z7668,Z391⟩,⟨(R u23 Z1158 23),(R Z5127 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z1985,Z6150,Z1985,Z1985⟩,⟨(R u120 Z2772 120),(R Z7005 u30 30),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z565,(R Z4475 u96 96),Z565,Z565⟩,⟨Z1343,(R (R Z5306 u112 112) u127 127),Z1343,Z1343⟩,⟨Z2176,(R Z6362 u92 92),Z2176,Z2176⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7246,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3163,(R Z7305 u16 16),(R u65 Z26 65)⟩,⟨(R Z617 u92 92),(R Z4548 u126 126),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1401,(R Z5372 u127 127),Z1401,Z1401⟩,⟨(R u43 Z2219 43),Z6428,(R u43 Z2219 43),(R u43 Z2219 43)⟩⟩,⟨⟨Z175,Z3582,(R Z7393 u16 16),Z175⟩,⟨Z936,(R Z4812 u127 127),Z936,Z936⟩,⟨(R u31 Z1630 31),(R Z5686 u127 127),(R u31 Z1630 31),(R u31 Z1630 31)⟩,⟨(R u45 Z2337 45),Z6714,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u23 Z308 23),Z3837,(R Z7534 u30 30),(R u23 Z308 23)⟩,⟨Z1101,(R Z5012 u96 96),Z1101,Z1101⟩,⟨Z1876,Z5984,Z1876,Z1876⟩,⟨(R u113 Z2617 113),Z6889,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4172 u78 78) u112 112),Z7724,(R u65 Z440 65)⟩,⟨Z1218,(R Z5166 u78 78),Z1218,Z1218⟩,⟨Z2032,(R Z6240 u16 16),Z2032,Z2032⟩,⟨(R u120 Z2873 120),Z7091,(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3339,(R Z7325 u16 16),(R u1 Z43 1)⟩,⟨(R (R Z695 u16 16) u30 30),(R (R Z4587 u96 96) u127 127),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1430,(R Z5444 u96 96),Z1430,Z1430⟩,⟨(R u107 Z2238 107),Z6472,(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z192,Z3654,Z7421,Z192⟩,⟨Z994,(R (R Z4867 u96 96) u127 127),Z994,Z994⟩,⟨Z1768,(R (R Z5745 u112 112) u126 126),Z1768,Z1768⟩,⟨(R u49 Z2490 49),(R Z6765 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3880,(R Z7595 u92 92),(R Z352 u87 87)⟩,⟨Z1129,(R Z5061 u78 78),Z1129,Z1129⟩,⟨(R u109 Z1918 109),Z6032,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2669 124),(R Z6928 u16 16),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z495,(R Z4248 u126 126),(R Z7761 u92 92),Z495⟩,⟨Z1286,(R Z5212 u96 96),Z1286,Z1286⟩,⟨Z2062,(R Z6276 u16 16),Z2062,Z2062⟩,⟨Z2916,Z7163,Z2916,Z2916⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3417,(R (R Z7344 u16 16) u30 30),(R u1 Z90 1)⟩,⟨(R (R (R Z827 u78 78) u96 96) u112 112),(R Z4690 u127 127),(R (R (R Z827 u78 78) u96 96) u112 112),(R (R (R Z827 u78 78) u96 96) u112 112)⟩,⟨(R Z1513 u95 95),(R Z5588 u96 96),(R Z1513 u95 95),(R Z1513 u95 95)⟩,⟨(R u45 Z2299 45),(R Z6546 u92 92),(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,Z7442,(R u65 Z239 65)⟩,⟨Z1016,Z4921,Z1016,Z1016⟩,⟨(R u43 Z1792 43),(R (R Z5772 u96 96) u126 126),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2521 113),(R Z6784 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R Z379 u16 16),(R Z4048 u127 127),(R (R Z7643 u30 30) u92 92),(R Z379 u16 16)⟩,⟨Z1145,(R (R Z5083 u78 78) u112 112),Z1145,Z1145⟩,⟨Z1967,(R Z6108 u16 16),Z1967,Z1967⟩,⟨(R u113 Z2725 113),(R Z6973 u30 30),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u43 Z528 43),Z4424,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1316,(R Z5269 u96 96),Z1316,Z1316⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6316 u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2971,Z7191,Z2971,Z2971⟩⟩⟩,⟨⟨⟨Z150,Z3489,(R (R Z7365 u16 16) u30 30),Z150⟩,⟨Z906,(R (R Z4758 u78 78) u96 96),Z906,Z906⟩,⟨(R u31 (R u23 Z1577 23) 31),(R Z5631 u127 127),(R u31 (R u23 Z1577 23) 31),(R u31 (R u23 Z1577 23) 31)⟩,⟨(R u109 Z2320 109),(R Z6590 u30 30),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z273,Z3769,Z7480,Z273⟩,⟨Z1042,Z4953,Z1042,Z1042⟩,⟨Z1847,(R Z5842 u127 127),Z1847,Z1847⟩,⟨(R u113 Z2553 113),Z6837,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z395,(R Z4118 u127 127),Z7680,Z395⟩,⟨(R u31 (R u23 Z1162 23) 31),(R (R Z5133 u78 78) u112 112),(R u31 (R u23 Z1162 23) 31),(R u31 (R u23 Z1162 23) 31)⟩,⟨Z1989,Z6160,Z1989,Z1989⟩,⟨Z2787,(R Z7054 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z587 u16 16),Z4492,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1353,(R Z5326 u127 127),Z1353,Z1353⟩,⟨Z2197,(R Z6368 u30 30),Z2197,Z2197⟩,⟨(R u107 Z3045 107),(R Z7259 u30 30),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u128 (R u124 Z3095 124) 128),(R Z7293 u16 16),(R u1 Z8 1)⟩,⟨Z593,(R Z4512 u127 127),Z593,Z593⟩,⟨Z1358,Z5345,Z1358,Z1358⟩,⟨Z2202,Z6390,Z2202,Z2202⟩⟩,⟨⟨Z160,Z3498,(R Z7378 u16 16),Z160⟩,⟨Z922,Z4769,Z922,Z922⟩,⟨(R u31 Z1582 31),(R Z5653 u96 96),(R u31 Z1582 31),(R u31 Z1582 31)⟩,⟨(R u109 Z2325 109),Z6638,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z286,Z3795,Z7506,Z286⟩,⟨Z1077,(R Z4981 u96 96),Z1077,Z1077⟩,⟨Z1853,(R (R (R Z5868 u112 112) u126 126) u127 127),Z1853,Z1853⟩,⟨(R u113 Z2558 113),(R Z6850 u30 30),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z400,(R Z4141 u78 78),(R Z7692 u92 92),Z400⟩,⟨(R u23 Z1167 23),(R (R Z5143 u78 78) u112 112),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z1994,Z6182,Z1994,Z1994⟩,⟨(R u23 Z2806 23),(R Z7061 u16 16),(R u23 Z2806 23),(R u23 Z2806 23)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z3184 u30 30) u64 64),(R (R Z7311 u16 16) u30 30),(R u65 Z31 65)⟩,⟨(R u45 Z628 45),(R Z4560 u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1411 u92 92) u95 95),(R (R Z5381 u96 96) u127 127),(R (R Z1411 u92 92) u95 95),(R (R Z1411 u92 92) u95 95)⟩,⟨(R u107 Z2226 107),Z6438,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z180,Z3616,Z7405,Z180⟩,⟨Z982,Z4843,Z982,Z982⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5708 u96 96),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6725,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨Z330,Z3849,Z7561,Z330⟩,⟨Z1111,(R (R Z5019 u96 96) u126 126),Z1111,Z1111⟩,⟨Z1884,Z6002,Z1884,Z1884⟩,⟨(R Z2651 u56 56),(R Z6908 u30 30),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z463,Z4206,(R (R Z7735 u30 30) u92 92),Z463⟩,⟨(R u120 Z1246 120),(R (R Z5182 u78 78) u127 127),(R u120 Z1246 120),(R u120 Z1246 120)⟩,⟨Z2046,(R Z6252 u16 16),Z2046,Z2046⟩,⟨(R u120 Z2878 120),Z7112,(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3359,(R Z7330 u16 16),(R u65 Z64 65)⟩,⟨Z752,(R Z4602 u112 112),Z752,Z752⟩,⟨(R Z1439 u60 60),(R Z5465 u96 96),(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u43 Z2244 43),Z6488,(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z200 1),Z3675,Z7428,(R u1 Z200 1)⟩,⟨Z999,(R (R Z4897 u112 112) u127 127),Z999,Z999⟩,⟨Z1774,(R Z5755 u96 96),Z1774,Z1774⟩,⟨(R u113 Z2506 113),(R (R Z6770 u16 16) u30 30),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z359,(R Z3934 u96 96),(R Z7602 u30 30),Z359⟩,⟨Z1134,(R Z5066 u78 78),Z1134,Z1134⟩,⟨(R u109 Z1936 109),Z6052,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2681,Z6935,Z2681,Z2681⟩⟩,⟨⟨(R Z506 u78 78),Z4270,(R Z7782 u30 30),(R Z506 u78 78)⟩,⟨Z1299,(R Z5248 u96 96),Z1299,Z1299⟩,⟨(R u120 Z2078 120),(R Z6288 u16 16),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u113 Z2934 113),(R Z7175 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3434,(R Z7350 u16 16),(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4732 u126 126) u127 127),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R Z1518 u95 95),(R Z5606 u126 126),(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u45 Z2309 45),(R Z6558 u92 92),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z258,Z3735,(R Z7451 u92 92),Z258⟩,⟨Z1025,Z4929,Z1025,Z1025⟩,⟨Z1807,(R (R (R Z5781 u96 96) u112 112) u126 126),Z1807,Z1807⟩,⟨(R u49 Z2526 49),(R Z6797 u30 30),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z384,Z4076,(R Z7653 u30 30),Z384⟩,⟨(R u23 Z1151 23),(R (R Z5097 u78 78) u112 112),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z1976,Z6120,Z1976,Z1976⟩,⟨Z2743,Z6990,Z2743,Z2743⟩⟩,⟨⟨(R u107 Z547 107),(R Z4450 u112 112),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1327,(R (R Z5276 u96 96) u127 127),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6340,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2987 124),(R Z7205 u92 92),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u45 Z3111 45),(R (R Z7297 u16 16) u92 92),(R u65 Z19 65)⟩,⟨Z606,(R Z4516 u96 96),Z606,Z606⟩,⟨Z1362,Z5352,Z1362,Z1362⟩,⟨Z2206,Z6406,Z2206,Z2206⟩⟩,⟨⟨Z164,Z3546,(R Z7384 u16 16),Z164⟩,⟨Z927,Z4786,Z927,Z927⟩,⟨(R u31 (R u23 Z1586 23) 31),(R Z5664 u96 96),(R u31 (R u23 Z1586 23) 31),(R u31 (R u23 Z1586 23) 31)⟩,⟨(R u45 Z2330 45),Z6658,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R Z295 u78 78),Z3811,Z7517,(R Z295 u78 78)⟩,⟨(R Z1091 u87 87),(R Z4986 u112 112),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1861,Z5960,Z1861,Z1861⟩,⟨(R u49 Z2579 49),Z6863,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z404,(R Z4148 u78 78),(R Z7702 u30 30),Z404⟩,⟨(R u23 Z1203 23),(R (R Z5150 u78 78) u96 96),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2008,Z6214,Z2008,Z2008⟩,⟨(R u120 Z2819 120),(R Z7065 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3321,(R Z7316 u16 16),(R u1 Z36 1)⟩,⟨(R u109 Z660 109),(R (R Z4570 u96 96) u112 112),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1416,(R Z5398 u112 112),Z1416,Z1416⟩,⟨(R u107 Z2230 107),(R Z6456 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z185,Z3632,(R Z7413 u92 92),Z185⟩,⟨Z986,(R Z4858 u127 127),Z986,Z986⟩,⟨Z1731,(R (R Z5712 u96 96) u112 112),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6739 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z341,Z3868,Z7576,Z341⟩,⟨Z1122,(R Z5035 u127 127),Z1122,Z1122⟩,⟨Z1888,Z6010,Z1888,Z1888⟩,⟨(R u124 (R u120 Z2659 120) 124),(R Z6920 u16 16),(R u124 (R u120 Z2659 120) 124),(R u124 (R u120 Z2659 120) 124)⟩⟩,⟨⟨Z475,Z4212,(R (R Z7739 u30 30) u92 92),Z475⟩,⟨Z1275,Z5195,Z1275,Z1275⟩,⟨Z2050,(R (R Z6258 u16 16) u30 30),Z2050,Z2050⟩,⟨(R u120 Z2882 120),(R Z7131 u92 92),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3380,(R Z7336 u16 16),(R u65 Z68 65)⟩,⟨(R Z774 u95 95),Z4624,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1497,(R (R Z5471 u96 96) u126 126),Z1497,Z1497⟩,⟨(R u43 Z2251 43),Z6518,(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u65 Z225 65),Z3684,Z7432,(R u65 Z225 65)⟩,⟨Z1003,(R Z4908 u78 78),Z1003,Z1003⟩,⟨Z1778,(R Z5761 u96 96),Z1778,Z1778⟩,⟨(R u113 Z2511 113),(R Z6775 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z366,Z3984,Z7625,Z366⟩,⟨Z1138,(R Z5075 u78 78),Z1138,Z1138⟩,⟨Z1953,(R Z6068 u30 30),Z1953,Z1953⟩,⟨(R u113 Z2708 113),Z6944,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4312 u127 127),(R Z7791 u30 30),(R Z510 u78 78)⟩,⟨Z1305,Z5259,Z1305,Z1305⟩,⟨(R u120 Z2085 120),Z6300,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨Z2952,(R (R Z7179 u16 16) u30 30),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3454,(R (R Z7356 u16 16) u92 92),(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4739,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R (R Z1569 u78 78) u96 96) u126 126),(R Z5610 u96 96),(R (R (R Z1569 u78 78) u96 96) u126 126),(R (R (R Z1569 u78 78) u96 96) u126 126)⟩,⟨(R u109 Z2313 109),(R Z6577 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z265,Z3760,(R Z7457 u30 30),Z265⟩,⟨Z1034,Z4939,Z1034,Z1034⟩,⟨(R u107 Z1827 107),(R Z5806 u127 127),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2530 49),Z6812,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z388,(R Z4082 u96 96),(R Z7657 u30 30),Z388⟩,⟨(R u23 Z1155 23),(R Z5120 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z1982,(R Z6136 u30 30),Z1982,Z1982⟩,⟨(R u120 Z2763 120),(R Z7002 u30 30),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u107 Z556 107),Z4472,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1340,(R Z5298 u112 112),Z1340,Z1340⟩,⟨Z2170,Z6352,Z2170,Z2170⟩,⟨(R u43 Z3011 43),(R Z7238 u92 92),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u109 Z3150 109),(R Z7302 u16 16),(R u65 Z23 65)⟩,⟨(R Z614 u92 92),(R Z4534 u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u31 Z1371 31),(R Z5358 u112 112),(R u31 Z1371 31),(R u31 Z1371 31)⟩,⟨(R u43 Z2214 43),Z6422,(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z172,Z3555,(R Z7389 u16 16),Z172⟩,⟨Z932,(R Z4794 u112 112),Z932,Z932⟩,⟨(R u31 (R u23 Z1590 23) 31),(R (R Z5670 u96 96) u126 126),(R u31 (R u23 Z1590 23) 31),(R u31 (R u23 Z1590 23) 31)⟩,⟨(R u45 Z2334 45),Z6692,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z299 u78 78),Z3818,(R Z7526 u92 92),(R Z299 u78 78)⟩,⟨Z1096,(R Z5001 u127 127),Z1096,Z1096⟩,⟨Z1867,Z5974,Z1867,Z1867⟩,⟨(R u113 Z2612 113),Z6872,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z429,(R Z4166 u78 78),Z7718,Z429⟩,⟨(R u23 Z1209 23),(R (R (R Z5156 u78 78) u96 96) u127 127),(R u23 Z1209 23),(R u23 Z1209 23)⟩,⟨Z2021,(R Z6235 u16 16),Z2021,Z2021⟩,⟨(R u120 Z2869 120),Z7078,(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3326,(R Z7321 u16 16),(R u1 Z40 1)⟩,⟨(R (R Z692 u16 16) u30 30),(R (R Z4584 u96 96) u126 126),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1424,(R Z5433 u96 96),Z1424,Z1424⟩,⟨(R u107 Z2235 107),Z6468,(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z189,Z3639,Z7418,Z189⟩,⟨Z991,(R Z4862 u96 96),Z991,Z991⟩,⟨Z1754,(R Z5730 u126 126),Z1754,Z1754⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6754 u92 92),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z349 u87 87),Z3876,Z7586,(R Z349 u87 87)⟩,⟨Z1126,(R (R Z5056 u126 126) u127 127),Z1126,Z1126⟩,⟨(R u45 Z1904 45),Z6018,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u124 Z2663 124),(R Z6925 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z484,Z4224,(R Z7754 u92 92),Z484⟩,⟨Z1281,(R Z5203 u112 112),Z1281,Z1281⟩,⟨Z2056,(R Z6269 u16 16),Z2056,Z2056⟩,⟨(R u128 (R u120 Z2886 120) 128),(R Z7140 u30 30),(R u128 (R u120 Z2886 120) 128),(R u128 (R u120 Z2886 120) 128)⟩⟩⟩,⟨⟨⟨Z87,Z3399,(R Z7340 u16 16),Z87⟩,⟨(R (R Z824 u78 78) u96 96),(R Z4672 u127 127),(R (R Z824 u78 78) u96 96),(R (R Z824 u78 78) u96 96)⟩,⟨Z1501,(R Z5487 u127 127),Z1501,Z1501⟩,⟨(R u124 (R u107 Z2276 107) 124),(R (R Z6534 u30 30) u92 92),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3710,Z7439,(R u65 Z232 65)⟩,⟨Z1007,(R Z4913 u78 78),Z1007,Z1007⟩,⟨Z1782,(R (R Z5767 u96 96) u127 127),Z1782,Z1782⟩,⟨(R u113 Z2515 113),Z6781,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R Z375 u16 16),(R Z4012 u96 96),Z7636,(R Z375 u16 16)⟩,⟨Z1142,(R Z5080 u78 78),Z1142,Z1142⟩,⟨Z1962,Z6086,Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R Z6962 u30 30),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4332 u96 96),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1310,(R Z5266 u126 126),Z1310,Z1310⟩,⟨(R u120 Z2094 120),(R Z6310 u92 92),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨Z2965,(R Z7184 u16 16),Z2965,Z2965⟩⟩⟩,⟨⟨⟨Z139,Z3462,(R (R Z7360 u16 16) u92 92),Z139⟩,⟨Z895,(R Z4755 u78 78),Z895,Z895⟩,⟨(R u31 (R u23 Z1574 23) 31),(R (R Z5616 u96 96) u127 127),(R u31 (R u23 Z1574 23) 31),(R u31 (R u23 Z1574 23) 31)⟩,⟨(R u109 Z2317 109),(R Z6584 u30 30),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z270,Z3764,Z7474,Z270⟩,⟨(R Z1039 u92 92),Z4944,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1837,(R (R Z5830 u112 112) u126 126),Z1837,Z1837⟩,⟨(R u113 Z2550 113),Z6823,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z392,Z4100,Z7673,Z392⟩,⟨(R u31 (R u23 Z1159 23) 31),(R (R Z5128 u78 78) u96 96),(R u31 (R u23 Z1159 23) 31),(R u31 (R u23 Z1159 23) 31)⟩,⟨Z1986,Z6154,Z1986,Z1986⟩,⟨(R u120 Z2773 120),Z7028,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z573,(R Z4476 u96 96),Z573,Z573⟩,⟨Z1350,(R (R Z5312 u126 126) u127 127),Z1350,Z1350⟩,⟨Z2177,(R Z6364 u92 92),Z2177,Z2177⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7248 u30 30) u92 92),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3179 u64 64),(R Z7307 u16 16),(R u65 Z27 65)⟩,⟨Z618,(R Z4550 u127 127),Z618,Z618⟩,⟨(R (R Z1407 u92 92) u95 95),(R Z5373 u96 96),(R (R Z1407 u92 92) u95 95),(R (R Z1407 u92 92) u95 95)⟩,⟨(R u43 Z2222 43),Z6430,(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z176,Z3585,Z7399,Z176⟩,⟨(R u23 Z941 23),Z4827,(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5692 u127 127),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2338 45),(R Z6715 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨Z309,Z3842,(R Z7535 u30 30),Z309⟩,⟨Z1102,(R Z5013 u96 96),Z1102,Z1102⟩,⟨Z1878,(R Z5990 u92 92),Z1878,Z1878⟩,⟨Z2626,(R Z6892 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4184 u78 78) u126 126),Z7725,(R u65 Z446 65)⟩,⟨(R Z1227 u56 56),(R (R Z5167 u78 78) u112 112),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨Z2035,(R Z6242 u16 16),Z2035,Z2035⟩,⟨(R u128 (R u120 Z2874 120) 128),Z7092,(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3351,(R Z7326 u16 16),(R u1 Z44 1)⟩,⟨(R (R Z697 u16 16) u30 30),(R (R Z4588 u96 96) u127 127),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1434,(R Z5453 u127 127),Z1434,Z1434⟩,⟨(R u107 Z2239 107),Z6476,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z193,Z3661,Z7423,Z193⟩,⟨Z995,(R Z4875 u127 127),Z995,Z995⟩,⟨Z1769,(R (R Z5746 u112 112) u127 127),Z1769,Z1769⟩,⟨(R u49 Z2493 49),(R Z6766 u16 16),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z353,Z3881,(R Z7598 u30 30),Z353⟩,⟨Z1130,(R Z5062 u78 78),Z1130,Z1130⟩,⟨(R u109 Z1924 109),(R Z6038 u16 16),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u124 (R u120 Z2671 120) 124),(R Z6929 u16 16),(R u124 (R u120 Z2671 120) 124),(R u124 (R u120 Z2671 120) 124)⟩⟩,⟨⟨Z499,(R Z4252 u127 127),(R Z7776 u30 30),Z499⟩,⟨Z1287,(R Z5221 u127 127),Z1287,Z1287⟩,⟨Z2064,(R Z6278 u16 16),Z2064,Z2064⟩,⟨(R u113 Z2921 113),Z7164,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3418,(R Z7346 u16 16),(R u1 Z91 1)⟩,⟨(R (R Z828 u96 96) u112 112),(R Z4692 u127 127),(R (R Z828 u96 96) u112 112),(R (R Z828 u96 96) u112 112)⟩,⟨(R Z1514 u95 95),Z5589,(R Z1514 u95 95),(R Z1514 u95 95)⟩,⟨(R u45 Z2300 45),(R Z6550 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z244,Z3719,(R (R Z7444 u30 30) u92 92),Z244⟩,⟨Z1018,Z4924,Z1018,Z1018⟩,⟨(R u43 Z1793 43),(R (R Z5773 u96 96) u127 127),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2522,Z6787,Z2522,Z2522⟩⟩,⟨⟨Z380,(R Z4052 u78 78),(R Z7645 u92 92),Z380⟩,⟨Z1146,(R (R Z5087 u78 78) u127 127),Z1146,Z1146⟩,⟨Z1968,Z6110,Z1968,Z1968⟩,⟨(R u113 Z2726 113),Z6976,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u43 Z531 43),Z4426,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1317,(R Z5270 u96 96),Z1317,Z1317⟩,⟨(R u45 (R u43 Z2113 43) 45),Z6330,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R Z2972 u60 60),(R Z7192 u92 92),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩⟩,⟨⟨⟨Z155,Z3491,(R (R Z7366 u16 16) u30 30),Z155⟩,⟨Z907,(R Z4759 u78 78),Z907,Z907⟩,⟨(R u31 Z1578 31),(R Z5637 u127 127),(R u31 Z1578 31),(R u31 Z1578 31)⟩,⟨(R u109 Z2321 109),(R Z6594 u30 30),(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z276,Z3773,Z7486,Z276⟩,⟨(R u23 Z1044 23),Z4954,(R u23 Z1044 23),(R u23 Z1044 23)⟩,⟨Z1848,(R (R Z5846 u112 112) u127 127),Z1848,Z1848⟩,⟨(R u113 Z2554 113),(R (R Z6839 u30 30) u92 92),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z396,(R Z4120 u127 127),Z7682,Z396⟩,⟨(R u31 (R u23 Z1163 23) 31),(R (R Z5136 u78 78) u126 126),(R u31 (R u23 Z1163 23) 31),(R u31 (R u23 Z1163 23) 31)⟩,⟨Z1990,(R Z6170 u16 16),Z1990,Z1990⟩,⟨Z2801,(R Z7055 u16 16),Z2801,Z2801⟩⟩,⟨⟨(R Z588 u16 16),(R Z4494 u112 112),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R Z1354 u92 92),Z5340,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2198,Z6374,Z2198,Z2198⟩,⟨(R u128 (R u124 Z3079 124) 128),(R Z7261 u30 30),(R u128 (R u124 Z3079 124) 128),(R u128 (R u124 Z3079 124) 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40350 ok40350)
