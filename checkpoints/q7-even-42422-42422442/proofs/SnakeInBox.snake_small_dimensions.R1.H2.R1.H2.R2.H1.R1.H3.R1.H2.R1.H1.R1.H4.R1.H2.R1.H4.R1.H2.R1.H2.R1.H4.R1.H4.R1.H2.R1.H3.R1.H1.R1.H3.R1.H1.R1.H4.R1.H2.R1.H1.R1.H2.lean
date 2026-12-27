import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s37184 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473695) (lf 1071960076548161574) (lf 57349)) (node (lf 10551960982613777367054) (lf 83572547584016) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15369674949) (lf 113262583201856) (lf 15369674949) (lf 15369674949)) (node (lf 15638241445) (lf 846770197829599244) (lf 15638241445) (lf 15638241445))) (node (node (lf 92918464454791) (lf 3375457) (lf 855787295239290930) (lf 92918464454791)) (node (lf 57728185999399) (lf 954846689523630104) (lf 57728185999399) (lf 57728185999399)) (node (lf 100948774286038799349235726) (lf 122608164077576) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104396091627) (lf 10738630676) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1187857) (lf 1135014318145765392) (lf 1187857) (lf 1187857)) (node (lf 1071961176731369638) (lf 810740295393411100) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 680007) (lf 1098994319501459506) (lf 680007) (lf 680007)) (node (lf 68727329415253) (lf 765703206855852070) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 83418980840614172431630340) (lf 864790095440904244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 7986470969) (lf 7600923336363444011038) (lf 7986470969) (lf 7986470969)) (node (lf 6510321749) (lf 6494001586253917896712) (lf 6510321749) (lf 6510321749)) (node (lf 139104664395965) (lf 846768000416923684) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 7158066364012550996100) (lf 3178801) (lf 103365501976618) (lf 7158066364012550996100)) (node (lf 106113677910161) (lf 1134986279256293392) (lf 106113677910161) (lf 106113677910161)) (node (lf 48933166948361) (lf 139651802185806) (lf 48933166948361) (lf 48933166948361)) (node (lf 16040911047) (lf 103363488710668) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793297612932) (lf 3342697) (lf 1098982770468175928) (lf 7379454317793297612932)) (node (lf 128104984289447) (lf 6641584554839210524696) (lf 128104984289447) (lf 128104984289447)) (node (lf 62127843434513) (lf 116009215361044) (lf 62127843434513) (lf 62127843434513)) (node (lf 16175194343) (lf 8707628896098669903892) (lf 16175194343) (lf 16175194343))) (node (node (lf 79724190736521) (lf 1144021517937393688) (lf 79724190736521) (lf 79724190736521)) (node (lf 11216124835161333628944) (lf 15033171996) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2023647) (lf 122609506680912) (lf 2023647) (lf 2023647)) (node (lf 16980549845) (lf 1062942981286101034) (lf 16980549845) (lf 16980549845))) (node (node (lf 2080579607) (lf 15033720928) (lf 2080579607) (lf 2080579607)) (node (lf 12886450356) (lf 9372080983420424912926) (lf 12886450356) (lf 12886450356)) (node (lf 1843423) (lf 1044938476770623496) (lf 1843423) (lf 1843423)) (node (lf 1148555360443547838) (lf 8560081973902582349860) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 10000375941) (lf 3547567) (lf 801737494453698608) (lf 10000375941)) (node (lf 417827) (lf 98965710602256) (lf 417827) (lf 417827)) (node (lf 8560262142083443769480) (lf 9371846814931498893376) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 132506789404873) (lf 134149814779916) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1155085) (lf 3449251) (lf 13154877508) (lf 1155085)) (node (lf 3288686605) (lf 105563317338136) (lf 3288686605) (lf 3288686605)) (node (lf 132505178595473) (lf 950357388916310052) (lf 132505178595473) (lf 132505178595473)) (node (lf 62129722695761) (lf 103364025581588) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 97317584773257) (lf 131952334995484) (lf 97317584773257) (lf 97317584773257)) (node (lf 1089970077883973778) (lf 1135020364117164060) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 14564368537) (lf 16376291444) (lf 14564368537) (lf 14564368537)) (node (lf 17114783975) (lf 1062947379332612146) (lf 17114783975) (lf 17114783975))) (node (node (lf 10330573028832560971784) (lf 927847081589628992) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 35738356228145) (lf 9298023796645367906344) (lf 35738356228145) (lf 35738356228145)) (node (lf 843877) (lf 846758103201513484) (lf 843877) (lf 843877)) (node (lf 3227913) (lf 11006312484) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355835527) (lf 3211601) (lf 1098981674983522352) (lf 13355835527)) (node (lf 8412526037914533249156) (lf 7600923328666862616592) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 14832771213) (lf 9298239987019668127816) (lf 14832771213) (lf 14832771213)) (node (lf 7449976939) (lf 936852086116188174) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 3539327) (lf 129756331606096) (lf 87420906365067)) (node (lf 11879637135) (lf 8855337958876459368472) (lf 11879637135) (lf 11879637135)) (node (lf 1728659) (lf 14161330214) (lf 1728659) (lf 1728659)) (node (lf 132507057660081) (lf 114359142055956) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12013723795) (lf 1008913529518686238) (lf 12013723795) (lf 12013723795)) (node (lf 134702322573477) (lf 7379508364282998194206) (lf 134702322573477) (lf 134702322573477)) (node (lf 104576584825608356753915930) (lf 765699906710355976) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980599027) (lf 134153036365940) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378259) (lf 1008922875703066708) (lf 1946378259) (lf 1946378259)) (node (lf 106115489988768) (lf 8265006135112823734324) (lf 106115489988768) (lf 106115489988768)) (node (lf 1990851) (lf 10738565132) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 134151425392676) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1204357) (lf 3195173) (lf 6567833617236861780010) (lf 1204357)) (node (lf 88521357582479) (lf 8264825971336519286800) (lf 88521357582479) (lf 88521357582479)) (node (lf 5302198343) (lf 138551351017536) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 9002776796880513089548) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261111943) (lf 3490145) (lf 104465550524466) (lf 110512261111943)) (node (lf 57727649128485) (lf 1143997876691763224) (lf 57727649128485) (lf 57727649128485)) (node (lf 131405666967695) (lf 14966390792) (lf 131405666967695) (lf 131405666967695)) (node (lf 16175177957) (lf 738671706507608084) (lf 16175177957) (lf 16175177957))) (node (node (lf 26939175854089) (lf 810737553325326360) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176328683662) (lf 927833887449874460) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 581655) (lf 122608297689144) (lf 581655) (lf 581655)) (node (lf 68727329169461) (lf 103365234393126) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 99516071190661) (lf 1080962877555081268) (lf 99516071190661) (lf 99516071190661)) (node (lf 4362543157) (lf 7600959365160463040542) (lf 4362543157) (lf 4362543157)) (node (lf 6241820701) (lf 91268592222216) (lf 6241820701) (lf 6241820701)) (node (lf 1139548161054572732) (lf 6494019616045590200356) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 2483101701) (lf 3195187) (lf 855787294702420010) (lf 2483101701)) (node (lf 123705863905425) (lf 7084261372214724771856) (lf 123705863905425) (lf 123705863905425)) (node (lf 99135164195684672269221896) (lf 139652204838996) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 882808890453426188) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1006739467) (lf 3285391) (lf 1099008059235991608) (lf 1006739467)) (node (lf 128104447385737) (lf 8264898033328603856920) (lf 128104447385737) (lf 128104447385737)) (node (lf 62128917192721) (lf 1062965520469164052) (lf 62128917192721) (lf 62128917192721)) (node (lf 17114718443) (lf 846773496901402644) (lf 17114718443) (lf 17114718443))) (node (node (lf 88520417992841) (lf 107213658325020) (lf 88520417992841) (lf 88520417992841)) (node (lf 12953460881) (lf 900825483422728220) (lf 12953460881) (lf 12953460881)) (node (lf 2023575) (lf 130856045215854) (lf 2023575) (lf 2023575)) (node (lf 16443416757) (lf 96767761121328) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268893331) (lf 16912449571) (lf 10268893331) (lf 10268893331)) (node (lf 138551351550132) (lf 8855247895680004816936) (lf 138551351550132) (lf 138551351550132)) (node (lf 1843297) (lf 104462731952136) (lf 1843297) (lf 1843297)) (node (lf 3162371) (lf 801730897383931940) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221666949) (lf 3260741) (lf 97868346441776) (lf 13221666949)) (node (lf 1466531) (lf 8855247882485865283600) (lf 1466531) (lf 1466531)) (node (lf 1925323) (lf 9371873836529263165504) (lf 1925323) (lf 1925323)) (node (lf 128108608430249) (lf 765699907113009166) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 1946296333) (lf 3391869) (lf 13960183888) (lf 1946296333)) (node (lf 7315218445) (lf 123155503644696) (lf 7315218445) (lf 7315218445)) (node (lf 16175079633) (lf 116011094540324) (lf 16175079633) (lf 16175079633)) (node (lf 13577312605488510992464) (lf 1098959680723943444) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 6493974569610265067656) (lf 139651063988252) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 31339638579221) (lf 1080987063388209180) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777865) (lf 7231754255613330292744) (lf 1777865) (lf 1777865)) (node (lf 16510779624) (lf 104464342564920) (lf 16510779624) (lf 16510779624))) (node (node (lf 88520954912905) (lf 1080969474624847936) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926223028272) (lf 9371900844932887904296) (lf 175926223028272) (lf 175926223028272)) (node (lf 1892581) (lf 81373255860236) (lf 1892581) (lf 1892581)) (node (lf 3195149) (lf 1044938478649671716) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3375445) (lf 107763951239216) (lf 1122313)) (node (lf 11342766215) (lf 9371810759746200797200) (lf 11342766215) (lf 11342766215)) (node (lf 15906414733) (lf 8855446078252865290324) (lf 15906414733) (lf 15906414733)) (node (lf 16846266603) (lf 12617629710) (lf 16846266603) (lf 16846266603))) (node (node (lf 9731956871) (lf 107212047613968) (lf 130857722298476) (lf 9731956871)) (node (lf 16040468623) (lf 9298086838244058185752) (lf 16040468623) (lf 16040468623)) (node (lf 102762089264516544363790356) (lf 122607358115888) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8892402629997261095088) (lf 747687708834709540) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 46730922074131) (lf 1135014319085289502) (lf 46730922074131) (lf 46730922074131)) (node (lf 134702859460757) (lf 8855247890182446678046) (lf 134702859460757) (lf 134702859460757)) (node (lf 2056413) (lf 103364831543304) (lf 2056413) (lf 2056413)) (node (lf 1144052860663513322) (lf 1062957274937262148) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 10671579275) (lf 1144030866671910996) (lf 10671579275) (lf 10671579275)) (node (lf 1630403) (lf 7600959377255090946100) (lf 1630403) (lf 1630403)) (node (lf 7315726437) (lf 738667308461096972) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 7674638259462424887334) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204359) (lf 3211559) (lf 8707655929791062081578) (lf 1204359)) (node (lf 8191075032088930599054) (lf 756683904920027152) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13490512007) (lf 123158724870216) (lf 13490512007) (lf 13490512007)) (node (lf 7047274535) (lf 846773496364531724) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001325701) (lf 3195235) (lf 104466221613112) (lf 92919001325701)) (node (lf 31339370061833) (lf 7084261376612771282968) (lf 31339370061833) (lf 31339370061833)) (node (lf 8781650092566125265038) (lf 116007872430092) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1957999) (lf 9002749779680795328532) (lf 1957999) (lf 1957999))) (node (node (lf 44531361882121) (lf 878307490654584856) (lf 44531361882121) (lf 44531361882121)) (node (lf 7583703081) (lf 1144006672784883740) (lf 7583703081) (lf 7583703081)) (node (lf 1827033) (lf 134154579509304) (lf 1827033) (lf 1827033)) (node (lf 13724936101521842143284) (lf 1098969579281874982) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 810731505810817156) (lf 12886237248) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 4362543129) (lf 8855364983772758523934) (lf 4362543129) (lf 4362543129)) (node (lf 16980386013) (lf 8560081958509419560968) (lf 16980386013) (lf 16980386013)) (node (lf 2089087) (lf 7010528450110397169700) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4630618117) (lf 3277113) (lf 1062952877561839658) (lf 4630618117)) (node (lf 1008894837821472912) (lf 9297870661063897497616) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128106595147913) (lf 138554572243056) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 1071960074803331084) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 10403029131) (lf 3457393) (lf 936853188714823742) (lf 10403029131)) (node (lf 1044928033423917192) (lf 98966247473176) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 14027448521) (lf 122606956314666) (lf 14027448521) (lf 14027448521)) (node (lf 9372026984762366017742) (lf 96766955749396) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114909770817679) (lf 1597468) (lf 114909770817679) (lf 114909770817679)) (node (lf 132504104607913) (lf 1135012667535654940) (lf 132504104607913) (lf 132504104607913)) (node (lf 5973385289) (lf 14966833214) (lf 5973385289) (lf 5973385289)) (node (lf 9298262528114529304756) (lf 1044931881311469616) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671546503) (lf 17046683683) (lf 10671546503) (lf 10671546503)) (node (lf 69823350956063) (lf 123156577386536) (lf 69823350956063) (lf 69823350956063)) (node (lf 1585320401457348688) (lf 720654015100207116) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3285391) (lf 9002812838871671652388) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2617319431) (lf 3424585) (lf 1062946276330897456) (lf 2617319431)) (node (lf 6778429477) (lf 109960827043856) (lf 6778429477) (lf 6778429477)) (node (lf 15906513099) (lf 9298167925027583557696) (lf 15906513099) (lf 15906513099)) (node (lf 15638241481) (lf 6494001589552452780046) (lf 15638241481) (lf 15638241481))) (node (node (lf 79174300680324) (lf 3506557) (lf 1071986466303623276) (lf 79174300680324)) (node (lf 7315169293) (lf 7379562404179991855128) (lf 7315169293) (lf 7315169293)) (node (lf 123709085524113) (lf 1062965521542905892) (lf 123709085524113) (lf 123709085524113)) (node (lf 13577312604388730732592) (lf 936852086518841364) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 7674638256168252850312) (lf 10940039198) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 64324987412501) (lf 1144046255204073500) (lf 64324987412501) (lf 64324987412501)) (node (lf 761931) (lf 720657313366704136) (lf 761931) (lf 761931)) (node (lf 16376463576) (lf 134151156957240) (lf 16376463576) (lf 16376463576))) (node (node (lf 720660063086346376) (lf 1144019869408149568) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115691421857) (lf 113261777895476) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876131) (lf 792721504743063564) (lf 1876131) (lf 1876131)) (node (lf 3244303) (lf 12617809956) (lf 3244303) (lf 3244303)))) (node (node (node (lf 40134926082057) (lf 3539285) (lf 129754184122416) (lf 40134926082057)) (node (lf 26940786663461) (lf 9372026932528314974224) (lf 26940786663461) (lf 26940786663461)) (node (lf 1062963874826322060) (lf 9372026969911710318676) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 16040943819) (lf 792721505279934484) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892722831) (lf 810737552788455440) (lf 13892722831) (lf 13892722831)) (node (lf 12819193999) (lf 9298167903037351002136) (lf 12819193999) (lf 12819193999)) (node (lf 9003002018649834406084) (lf 950367285326413872) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1990771) (lf 90170691354660) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496389) (lf 13087604776) (lf 15944596496389) (lf 15944596496389)) (node (lf 1098981675319574676) (lf 109961766567966) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1826971) (lf 1098966279136378888) (lf 1826971) (lf 1826971)) (node (lf 1711436586065756252) (lf 1062977066146562152) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 1279072873654468628) (lf 1135030264486920288) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11953940559313576148996) (lf 8265069185507607035956) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7315693637) (lf 8707601870102859120652) (lf 7315693637) (lf 7315693637)) (node (lf 3391773) (lf 103365233541158) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1335435) (lf 3195179) (lf 846774597889441834) (lf 1335435)) (node (lf 8191210140077751713934) (lf 900799095143366672) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1646665) (lf 116562057658446) (lf 1646665) (lf 1646665)) (node (lf 16577798375) (lf 96766418878476) (lf 16577798375) (lf 16577798375))) (node (node (lf 110512261243017) (lf 3211625) (lf 129754989428792) (lf 110512261243017)) (node (lf 97318121824421) (lf 8264852997332330070040) (lf 97318121824421) (lf 97318121824421)) (node (lf 62127843434569) (lf 14966423564) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203907735787) (lf 6494019607249497178132) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10035389073414974177288) (lf 1080953530968047640) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 35737416572945) (lf 12885426204) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728711) (lf 116011228954686) (lf 1728711) (lf 1728711)) (node (lf 139104664576213) (lf 93469226237994) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954862087049461892) (lf 13825761358) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638497305) (lf 9298167906335885885470) (lf 31339638497305) (lf 31339638497305)) (node (lf 794719) (lf 9127264264) (lf 794719) (lf 794719)) (node (lf 14093884494345342271550) (lf 6567833613938326896676) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 8707718980185845383210) (lf 9463472261)) (node (lf 1008911880453030032) (lf 7084306408210998558736) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262142083443769540) (lf 7822320312737077985344) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 114358605185036) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11476787339) (lf 3195253) (lf 936856487249707076) (lf 11476787339)) (node (lf 1342130965958639626) (lf 8264952076524132401176) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 123709085573321) (lf 122608298491966) (lf 123709085573321) (lf 123709085573321)) (node (lf 62129856946225) (lf 7674647256766074994708) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114908697043081) (lf 116559171977244) (lf 114908697043081) (lf 114908697043081)) (node (lf 11289920812058490978322) (lf 1135017065582231580) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 5973286937) (lf 15571083368) (lf 5973286937) (lf 5973286937)) (node (lf 2023667) (lf 97867272749106) (lf 2023667) (lf 2023667))) (node (node (lf 10330428896601853558792) (lf 900825489529700416) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 140200686117023) (lf 7379562412976084877352) (lf 140200686117023) (lf 140200686117023)) (node (lf 8302034753247350751392) (lf 6272559594774731063308) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3514795) (lf 936838887815708708) (lf 3514795) (lf 3514795)))) (node (node (node (lf 10134560903) (lf 3440975) (lf 936852088397889584) (lf 10134560903)) (node (lf 125906229436549) (lf 131951059927056) (lf 125906229436549) (lf 125906229436549)) (node (lf 15906463885) (lf 9372081002112122585152) (lf 15906463885) (lf 15906463885)) (node (lf 16175145129) (lf 846773496498749454) (lf 16175145129) (lf 16175145129))) (node (node (lf 43432789811215) (lf 3408255) (lf 16376103028) (lf 43432789811215)) (node (lf 12819243179) (lf 9371810764144247308312) (lf 12819243179) (lf 12819243179)) (node (lf 696403) (lf 14966620196) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 12617678868) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10134659219) (lf 900827138461597726) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 8855193846986918133790) (lf 64324987297813) (lf 64324987297813)) (node (lf 679963) (lf 7674512142180183867400) (lf 679963) (lf 679963)) (node (lf 8389615723) (lf 114361827065936) (lf 8389615723) (lf 8389615723))) (node (node (lf 972865490711134344) (lf 1144024267454660680) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 106115624304816) (lf 138550545711156) (lf 106115624304816) (lf 106115624304816)) (node (lf 1892515) (lf 882793497290637324) (lf 1892515) (lf 1892515)) (node (lf 3408145) (lf 127554355527716) (lf 3408145) (lf 3408145)))) (node (node (node (lf 79791760605869319544422404) (lf 3473751) (lf 936846584397103154) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 10200776728) (lf 31339370061863) (lf 31339370061863)) (node (lf 1695823) (lf 9372081019704308629600) (lf 1695823) (lf 1695823)) (node (lf 1941613) (lf 936836693356052500) (lf 1941613) (lf 1941613))) (node (node (lf 10671480967) (lf 878307490117713936) (lf 10671480967) (lf 10671480967)) (node (lf 16040583335) (lf 9372080980121890029592) (lf 16040583335) (lf 16040583335)) (node (lf 9003002017000365523092) (lf 116010422566962) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577880243) (lf 1062939682751217700) (lf 16577880243) (lf 16577880243))) (node (node (lf 46732801155093) (lf 1008913530189774888) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228325427) (lf 131951999451166) (lf 4228325427) (lf 4228325427)) (node (lf 2056395) (lf 846766899026231304) (lf 2056395) (lf 2056395)) (node (lf 139105067245805) (lf 15973220462) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 15369576645) (lf 9371954894725486215220) (lf 15369576645) (lf 15369576645)) (node (lf 6778560549) (lf 91268860657676) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 855787294433984550) (lf 3522845) (lf 3522845)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3490079) (lf 12617826342) (lf 77978150488493595035746308)) (node (lf 86441664369572064459407374) (lf 7084234350616960499728) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 14295801989) (lf 116561118134336) (lf 14295801989) (lf 14295801989)) (node (lf 16443613413) (lf 7010528436916257636364) (lf 16443613413) (lf 16443613413))) (node (node (lf 110510650499207) (lf 3408225) (lf 1098981675117740082) (lf 110510650499207)) (node (lf 57727112241161) (lf 1008889885857382424) (lf 57727112241161) (lf 57727112241161)) (node (lf 100949364644900102929465358) (lf 1004407179635572744) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16175177963) (lf 6272631656766815633428) (lf 16175177963) (lf 16175177963))) (node (node (lf 9346855575561) (lf 1144021517400522768) (lf 9346855575561) (lf 9346855575561)) (node (lf 1071953479747289230) (lf 11274616860) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 778311) (lf 1099000916571226162) (lf 778311) (lf 778311)) (node (lf 68727329415221) (lf 792724804620124198) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 99516071190675) (lf 878307492533633076) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228276263) (lf 7822284265248361283614) (lf 4228276263) (lf 4228276263)) (node (lf 8389402717) (lf 846767998537875464) (lf 8389402717) (lf 8389402717)) (node (lf 139104127525053) (lf 7674593222366639472676) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1089541) (lf 3244337) (lf 1062942977796014122) (lf 1089541)) (node (lf 123705863954577) (lf 1143993478645252112) (lf 123705863954577) (lf 123705863954577)) (node (lf 57729259970569) (lf 123159530176596) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 1062926485121597452) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793767399558) (lf 3195245) (lf 12751192120) (lf 7379454317793767399558)) (node (lf 128104447402121) (lf 92369177608216) (lf 128104447402121) (lf 128104447402121)) (node (lf 62128917192777) (lf 950356288330924052) (lf 62128917192777) (lf 62128917192777)) (node (lf 140203907735759) (lf 9002776801278559600660) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 88520417992845) (lf 89620801110044) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953460905) (lf 16107044892) (lf 12953460905) (lf 12953460905)) (node (lf 1826967) (lf 127557510332520) (lf 1826967) (lf 1826967)) (node (lf 16980549813) (lf 1098971778305130538) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910023) (lf 15033983072) (lf 1677910023) (lf 1677910023)) (node (lf 138551351550132) (lf 98967321215016) (lf 138551351550132) (lf 138551351550132)) (node (lf 1827023) (lf 1062952875280138248) (lf 1827023) (lf 1827023)) (node (lf 1148555359906676926) (lf 8707655926492527198244) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 11074117765) (lf 3178821) (lf 846774598292095024) (lf 11074117765)) (node (lf 1351843) (lf 7084360451406527102992) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443753096) (lf 8265069192104676802624) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 132506789404841) (lf 6272559595874242691086) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 15944059559947) (lf 3187075) (lf 1044949475376562256) (lf 15944059559947)) (node (lf 7315267627) (lf 109961363914776) (lf 7315267627) (lf 7315267627)) (node (lf 15101206729) (lf 1004400584444756004) (lf 15101206729) (lf 15101206729)) (node (lf 62129722695729) (lf 855765297222058004) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 114909770817673) (lf 131954482479132) (lf 114909770817673) (lf 114909770817673)) (node (lf 133052920774802) (lf 1144027563506122780) (lf 133052920774802) (lf 133052920774802)) (node (lf 15101272265) (lf 16376389748) (lf 15101272265) (lf 15101272265)) (node (lf 16577896681) (lf 1098976176351641650) (lf 16577896681) (lf 16577896681))) (node (node (lf 88520954929301) (lf 954868685058244672) (lf 88520954929301) (lf 88520954929301)) (node (lf 1441187619047669808) (lf 9371810772940340330536) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876645) (lf 7010429357724455305228) (lf 876645) (lf 876645)) (node (lf 3293449) (lf 855787294299766820) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3244369) (lf 12617908272) (lf 11208417415)) (node (lf 1026919682161262724) (lf 8265006115321614434320) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906513037) (lf 9372026963314640552008) (lf 15906513037) (lf 15906513037)) (node (lf 7315742763) (lf 1044938477173276686) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 734170311808974864) (lf 130855843250256) (lf 9731956875)) (node (lf 16040468647) (lf 9298059816646293913624) (lf 16040468647) (lf 16040468647)) (node (lf 1744981) (lf 14161362986) (lf 1744981) (lf 1744981)) (node (lf 132506789224625) (lf 9003074038853966594068) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013756563) (lf 1080953531370700830) (lf 12013756563) (lf 12013756563)) (node (lf 134702322573461) (lf 7600869293167915466782) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827037) (lf 792721504474628104) (lf 1827037) (lf 1827037)) (node (lf 16980599019) (lf 1540256) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080595987) (lf 1008922877850550356) (lf 2080595987) (lf 2080595987)) (node (lf 565315) (lf 8855301945472603127860) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 6272631652368769122316) (lf 1597603) (lf 1597603)) (node (lf 3326229) (lf 846770199574429734) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1335429) (lf 3309861) (lf 792726996664057898) (lf 1335429)) (node (lf 105014166282391) (lf 8855121781696298680336) (lf 105014166282391) (lf 105014166282391)) (node (lf 5302181895) (lf 139650862661696) (lf 5302181895) (lf 5302181895)) (node (lf 16443547813) (lf 93467883945996) (lf 16443547813) (lf 16443547813))) (node (node (lf 84122371432581) (lf 3514795) (lf 9003074055346641010738) (lf 84122371432581)) (node (lf 31338833158153) (lf 6198817661073102192664) (lf 31338833158153) (lf 31338833158153)) (node (lf 8781650092566125297862) (lf 950340894631034892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980517101) (lf 846766899831537684) (lf 16980517101) (lf 16980517101))) (node (node (lf 44531361898505) (lf 10939990040) (lf 44531361898505) (lf 44531361898505)) (node (lf 1450033) (lf 954855485616750620) (lf 1450033) (lf 1450033)) (node (lf 974871) (lf 116011630624824) (lf 974871) (lf 974871)) (node (lf 13724936101522781798452) (lf 936839992696242214) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 117108257235077) (lf 1080971125033140276) (lf 117108257235077) (lf 117108257235077)) (node (lf 3825639465) (lf 8855337962174994251806) (lf 3825639465) (lf 3825639465)) (node (lf 8389369885) (lf 846770197561163784) (lf 8389369885) (lf 8389369885)) (node (lf 1139548160517701820) (lf 6567806592340562624548) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 4630585349) (lf 3359031) (lf 882808892466692138) (lf 4630585349)) (node (lf 123708011454617) (lf 7600770206279531741200) (lf 123708011454617) (lf 123708011454617)) (node (lf 99135754491495030974873608) (lf 131956428636256) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 1908841) (lf 936852085981970444) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3342703) (lf 15838576696) (lf 2885787659)) (node (lf 128104984289417) (lf 8855193843688383250456) (lf 128104984289417) (lf 128104984289417)) (node (lf 12396644407632502259728) (lf 14161182740) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 17114718439) (lf 7010555462912068419604) (lf 17114718439) (lf 17114718439))) (node (node (lf 97316511015049) (lf 286748) (lf 97316511015049) (lf 97316511015049)) (node (lf 16174817457) (lf 927847081589604380) (lf 16174817457) (lf 16174817457)) (node (lf 9076798002143725928598) (lf 134154580099188) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664461525) (lf 103365905481776) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10671562903) (lf 16912769148) (lf 10671562903) (lf 10671562903)) (node (lf 1564735) (lf 9371756729744811786280) (lf 1564735) (lf 1564735)) (node (lf 12986944728738600517712) (lf 114358336749576) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3195139) (lf 846774597486788644) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221798021) (lf 3293509) (lf 103365904629808) (lf 13221798021)) (node (lf 1351717) (lf 9297969740255699828752) (lf 1351717) (lf 1351717)) (node (lf 1663115) (lf 8855392024062220468288) (lf 1663115) (lf 1663115)) (node (lf 16175145189) (lf 792721504877281294) (lf 16175145189) (lf 16175145189))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 1062977068025610344) (lf 9887580933094851559428)) (node (lf 3288637453) (lf 131951596797976) (lf 3288637453) (lf 3288637453)) (node (lf 15101206673) (lf 122608164306980) (lf 15101206673) (lf 15101206673)) (node (lf 13577312605488510992432) (lf 9932570644) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 7674566190327676371080) (lf 810734797835231262) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64325255864371) (lf 1135030259721961500) (lf 64325255864371) (lf 64325255864371)) (node (lf 14564270233) (lf 76974940848136) (lf 14564270233) (lf 14564270233)) (node (lf 16510779608) (lf 114359947362360) (lf 16510779608) (lf 16510779608))) (node (node (lf 119307817394325) (lf 1080971125838446656) (lf 119307817394325) (lf 119307817394325)) (node (lf 1441187619047669808) (lf 8855446054063609479208) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1925349) (lf 738678309214519308) (lf 1925349) (lf 1925349)) (node (lf 3244301) (lf 1062952877159186468) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541666230281) (lf 3391829) (lf 114361021104176) (lf 22541666230281)) (node (lf 15503532199) (lf 9298086833846011674640) (lf 15503532199) (lf 15503532199)) (node (lf 15906611341) (lf 9298167936022699835476) (lf 15906611341) (lf 15906611341)) (node (lf 15906726091) (lf 738678309751390228) (lf 15906726091) (lf 15906726091))) (node (node (lf 113809185431687) (lf 734173610343907344) (lf 134156257230956) (lf 113809185431687)) (node (lf 12819194023) (lf 8265096191712208519192) (lf 12819194023) (lf 12819194023)) (node (lf 102762974726248130400632852) (lf 116011094638640) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1085498367919390896) (lf 765702107344224292) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 29139004465171) (lf 1144003926154002462) (lf 29139004465171) (lf 29139004465171)) (node (lf 134702322458773) (lf 9297969747952281223198) (lf 134702322458773) (lf 134702322458773)) (node (lf 1810587) (lf 936836692550746120) (lf 1810587) (lf 1810587)) (node (lf 2072701) (lf 13154648132) (lf 2072701) (lf 2072701))) (node (node (lf 86871821664394) (lf 1080987066810892384) (lf 86871821664394) (lf 86871821664394)) (node (lf 1663171) (lf 7822320306140008218676) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 846766899294666764) (lf 7047258181) (lf 7047258181)) (node (lf 3473689) (lf 8560081975002093977638) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1335431) (lf 3227943) (lf 9002803834970951778346) (lf 1335431)) (node (lf 8191210140627843104918) (lf 810727101253779472) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503843527) (lf 131954818023496) (lf 15503843527) (lf 15503843527)) (node (lf 7449927719) (lf 7231916387398939181068) (lf 7449927719) (lf 7449927719))) (node (node (lf 92919001391241) (lf 3309923) (lf 107764756545592) (lf 92919001391241)) (node (lf 57728186064937) (lf 7379409281792660979736) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 116011094343692) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 69826572574799) (lf 90169885884436) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 44533509398541) (lf 900827138058944536) (lf 44533509398541) (lf 44533509398541)) (node (lf 4362477585) (lf 12080021532) (lf 4362477585) (lf 4362477585)) (node (lf 1777863) (lf 134155384815672) (lf 1777863) (lf 1777863)) (node (lf 16980549875) (lf 11141382182) (lf 16980549875) (lf 16980549875))) (node (node (lf 954846693886673028) (lf 12885450816) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825541145) (lf 9298086841542593069086) (lf 3825541145) (lf 3825541145)) (node (lf 1810645) (lf 96766150443016) (lf 1810645) (lf 1810645)) (node (lf 14093884496544902529118) (lf 8707628904894762926116) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 1071960076816597034) (lf 2483200005)) (node (lf 1008911880453079192) (lf 9371657637358869921808) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 128107132035269) (lf 139654083887216) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282160193960349040712) (lf 1098981672567603212) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 11476770955) (lf 3482023) (lf 1044939579771912254) (lf 11476770955)) (node (lf 1044931881915957384) (lf 7379508360984463310872) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 15101206735) (lf 122607358967856) (lf 15101206735) (lf 15101206735)) (node (lf 1974385) (lf 801722101290909716) (lf 1974385) (lf 1974385))) (node (node (lf 114910844559503) (lf 105564055535644) (lf 114910844559503) (lf 114910844559503)) (node (lf 132503030800529) (lf 1144019866924613660) (lf 132503030800529) (lf 132503030800529)) (node (lf 5973385241) (lf 1062965523690389572) (lf 5973385241) (lf 5973385241)) (node (lf 2023543) (lf 1062946279820984368) (lf 2023543) (lf 2023543))) (node (node (lf 711652314142883974) (lf 17046986878) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 8523341855) (lf 131952670539816) (lf 8523341855) (lf 8523341855)) (node (lf 1585320401457315920) (lf 846754804666581004) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3293443) (lf 97867541135396) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617368583) (lf 3457353) (lf 1098975073886732336) (lf 2617368583)) (node (lf 88255274414891845003001860) (lf 113259361976336) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14027415693) (lf 9371954901322555981888) (lf 14027415693) (lf 14027415693)) (node (lf 15638241449) (lf 846767998940528654) (lf 15638241449) (lf 15638241449))) (node (node (lf 1171471) (lf 3539325) (lf 1099008064067895404) (lf 1171471)) (node (lf 1351139265060618276) (lf 7600923333064909127704) (lf 1351139265060618276) (lf 1351139265060618276)) (node (lf 132505178546321) (lf 1098994318561935396) (lf 132505178546321) (lf 132505178546321)) (node (lf 132507192107241) (lf 1044938477575929876) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7674638256168252833928) (lf 13087522846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 31339638464533) (lf 1144052852273938460) (lf 31339638464533) (lf 31339638464533)) (node (lf 1007709) (lf 6051198663690790535176) (lf 1007709) (lf 1007709)) (node (lf 2056315) (lf 1310776) (lf 2056315) (lf 2056315))) (node (node (lf 7969714099905612644488) (lf 1144021520621748288) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 106115691323553) (lf 116560312827956) (lf 106115691323553) (lf 106115691323553)) (node (lf 1925351) (lf 801728703997820940) (lf 1925351) (lf 1925351)) (node (lf 3293455) (lf 8707718976887310499876) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79790579942186610048679940) (lf 3359063) (lf 130853695766576) (lf 79790579942186610048679940)) (node (lf 31338833174565) (lf 711652306021744664) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472298791052) (lf 9372081013107238862932) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 16040943787) (lf 801728704534691860) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671480971) (lf 10939924496) (lf 10671480971) (lf 10671480971)) (node (lf 16040583339) (lf 9371954879332323426328) (lf 16040583339) (lf 16040583339)) (node (lf 8117540287063797563540) (lf 1098994319367241776) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7852679219) (lf 103365100175396) (lf 7852679219) (lf 7852679219))) (node (node (lf 29139004497941) (lf 864783498371137576) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 113260301500446) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728715) (lf 10738532360) (lf 1728715) (lf 1728715)) (node (lf 1711436586065690716) (lf 1099005863165591656) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1279072873654468620) (lf 1144037461594194016) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 97926681115941660810297348) (lf 8855364995867386429492) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315693605) (lf 9002749775282748817420) (lf 7315693605) (lf 7315693605)) (node (lf 3440925) (lf 936839987327336486) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1597579) (lf 3309867) (lf 8707664936990316838954) (lf 1597579)) (node (lf 88521357598865) (lf 927820693310242832) (lf 88521357598865) (lf 88521357598865)) (node (lf 40136939708425) (lf 123159127523406) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638257863) (lf 846774595876175884) (lf 15638257863) (lf 15638257863))) (node (node (lf 6198790635083801870468) (lf 3228009) (lf 130854501072952) (lf 6198790635083801870468)) (node (lf 92919941079177) (lf 8855148807692109463576) (lf 92919941079177) (lf 92919941079177)) (node (lf 44535523123217) (lf 116011094360078) (lf 44535523123217) (lf 44535523123217)) (node (lf 132507192090831) (lf 6567806583544469602324) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10035389090457605750796) (lf 1080971123154092056) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 62126769446953) (lf 13422362652) (lf 62126769446953) (lf 62126769446953)) (node (lf 2023635) (lf 122608298721342) (lf 2023635) (lf 2023635)) (node (lf 139104664576181) (lf 103365502828586) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 954862087250813060) (lf 13826023502) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 35737953443865) (lf 9371954882630858309662) (lf 35737953443865) (lf 35737953443865)) (node (lf 778319) (lf 855787292420718600) (lf 778319) (lf 778319)) (node (lf 115457101795695841518534718) (lf 792723698129174564) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 8707746001783609655338) (lf 10000343173)) (node (lf 303139) (lf 8264898028930557345808) (lf 303139) (lf 303139)) (node (lf 7969930299079227113608) (lf 8265042170506912530496) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 13282160193960348811304) (lf 127552744914956) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 11476885643) (lf 3277173) (lf 1044942878306795588) (lf 11476885643)) (node (lf 15771984011) (lf 8855247886883911794712) (lf 15771984011) (lf 15771984011)) (node (lf 132505178595529) (lf 1826976) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856913489) (lf 8707664924895688933396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 97317584773261) (lf 116561319460892) (lf 97317584773261) (lf 97317584773261)) (node (lf 98968060313746) (lf 1144024264971190300) (lf 98968060313746) (lf 98968060313746)) (node (lf 15101272277) (lf 1099008065611399276) (lf 15101272277) (lf 15101272277)) (node (lf 2089207) (lf 103366039699506) (lf 2089207) (lf 2089207))) (node (node (lf 10330573011789929414664) (lf 900827140743299136) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 7600923341861002149928) (lf 17114325151) (lf 17114325151)) (node (lf 1013431976714764448) (lf 6493920523659648335884) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 1044925280483213348) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208302727) (lf 3457359) (lf 1044938479454978096) (lf 11208302727)) (node (lf 810740302977712260) (lf 138548129792016) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 15906513093) (lf 8855365006862502707272) (lf 15906513093) (lf 15906513093)) (node (lf 132506789159081) (lf 103363622928398) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9961376916589078724614) (lf 3441023) (lf 130854635290686) (lf 9961376916589078724614)) (node (lf 11879669903) (lf 7600959361861928157208) (lf 11879669903) (lf 11879669903)) (node (lf 1745107) (lf 1004399485067329574) (lf 1745107) (lf 1745107)) (node (lf 132507192074417) (lf 8707718968091217477652) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 10403094675) (lf 927831144039825438) (lf 10403094675) (lf 10403094675)) (node (lf 103915996995749) (lf 9297915704756752678942) (lf 103915996995749) (lf 103915996995749)) (node (lf 1007691) (lf 8559955857719852957704) (lf 1007691) (lf 1007691)) (node (lf 8523833459) (lf 127555966599272) (lf 8523833459) (lf 8523833459))) (node (node (lf 972865490711117960) (lf 1144024269602144328) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 106115624304800) (lf 139650057355316) (lf 106115624304800) (lf 106115624304800)) (node (lf 1990891) (lf 1044923083876270092) (lf 1990891) (lf 1990891)) (node (lf 3457297) (lf 9003074047650059616292) (lf 3457297) (lf 3457297)))) (node (node (node (lf 79791760605869320014209030) (lf 3490135) (lf 1062947375842525234) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 864774695634042904) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028331806735) (lf 9372081028500401651824) (lf 61028331806735) (lf 61028331806735)) (node (lf 68727060930661) (lf 1044923084413141012) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 113810124955783) (lf 1008913528579162128) (lf 113810124955783) (lf 113810124955783)) (node (lf 16040386703) (lf 10603446300) (lf 16040386703) (lf 16040386703)) (node (lf 729159) (lf 122607492333618) (lf 729159) (lf 729159)) (node (lf 16846315699) (lf 1071946882005975076) (lf 16846315699) (lf 16846315699))) (node (node (lf 29139004465157) (lf 1134999476013858856) (lf 29139004465157) (lf 29139004465157)) (node (lf 3825623079) (lf 138549069316126) (lf 3825623079) (lf 3825623079)) (node (lf 1663131) (lf 7231862342004387381256) (lf 1663131) (lf 1663131)) (node (lf 139105067245757) (lf 16375873652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10551960965571011592206) (lf 684626310076760080) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13490495621) (lf 9372026952319524274228) (lf 13490495621) (lf 13490495621)) (node (lf 15906709733) (lf 6494019602851450667020) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 882808892198256678) (lf 3359007) (lf 3359007)))))) (node (node (node (node (node (lf 1106053) (lf 3522847) (lf 107763280150566) (lf 1106053)) (node (lf 88521357615247) (lf 7379382255796850196496) (lf 88521357615247) (lf 88521357615247)) (node (lf 8412670170696942895236) (lf 123158187999296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906676933) (lf 7231889365801174908940) (lf 15906676933) (lf 15906676933))) (node (node (lf 92919001325703) (lf 3440993) (lf 12617924658) (lf 92919001325703)) (node (lf 31339370061861) (lf 1080947480969052184) (lf 31339370061861) (lf 31339370061861)) (node (lf 100949364644900102929432590) (lf 950367282642059272) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16980484331) (lf 6493992585651732906004) (lf 16980484331) (lf 16980484331))) (node (node (lf 26939175854093) (lf 107212584484888) (lf 26939175854093) (lf 26939175854093)) (node (lf 1071961176731369614) (lf 864783491727163420) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 778263) (lf 14161428530) (lf 778263) (lf 778263)) (node (lf 64329148440629) (lf 801732003874881574) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 117108257235091) (lf 927840490224205876) (lf 117108257235091) (lf 117108257235091)) (node (lf 11437512784544570687510) (lf 8855301933377975222302) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 6510321693) (lf 7010510420318724866056) (lf 6510321693) (lf 6510321693)) (node (lf 1139548161054703836) (lf 8560036937906308562980) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 872488965) (lf 3309873) (lf 1098971775351849002) (lf 872488965)) (node (lf 123708011454623) (lf 6641539514444890226704) (lf 123708011454623) (lf 123708011454623)) (node (lf 57729796874249) (lf 131955623329876) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 9395699724) (lf 16577781927) (lf 16577781927))) (node (node (lf 7379454317793767399556) (lf 3162479) (lf 13959299128) (lf 7379454317793767399556)) (node (lf 97318121808009) (lf 7084306412609045069848) (lf 97318121808009) (lf 97318121808009)) (node (lf 53331750363153) (lf 116011094409236) (lf 53331750363153) (lf 53331750363153)) (node (lf 17114734831) (lf 6567833605142233874452) (lf 17114734831) (lf 17114734831))) (node (node (lf 97316511015053) (lf 107212987154460) (lf 97316511015053) (lf 97316511015053)) (node (lf 11879653521) (lf 16912449564) (lf 11879653521) (lf 11879653521)) (node (lf 2023623) (lf 129756533588076) (lf 2023623) (lf 2023623)) (node (lf 16443547861) (lf 11409817642) (lf 16443547861) (lf 16443547861))) (node (node (lf 204823) (lf 16107462768) (lf 204823) (lf 204823)) (node (lf 16913006781) (lf 7084360464600666636328) (lf 16913006781) (lf 16913006781)) (node (lf 2089183) (lf 1071960074534895624) (lf 2089183) (lf 2089183)) (node (lf 1148553160883421374) (lf 9002803831672416895012) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 13221601413) (lf 3195205) (lf 8707664940288851722288) (lf 13221601413)) (node (lf 1368227) (lf 7379508356586416799760) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 8855365002464456196160) (lf 1663051) (lf 1663051)) (node (lf 15638257865) (lf 846758103335731214) (lf 15638257865) (lf 15638257865))) (node (node (lf 1140957195) (lf 3219847) (lf 1062963873886077008) (lf 1140957195)) (node (lf 2885984269) (lf 113259898847256) (lf 2885984269) (lf 2885984269)) (node (lf 16174948553) (lf 116009483042852) (lf 16174948553) (lf 16174948553)) (node (lf 62129722499121) (lf 936830091722686484) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 114910844559497) (lf 138549404860444) (lf 114910844559497) (lf 114910844559497)) (node (lf 1482805) (lf 1080980466318344220) (lf 1482805) (lf 1482805)) (node (lf 1843417) (lf 720652915320127496) (lf 1843417) (lf 1843417)) (node (lf 16443580633) (lf 11946688562) (lf 16443580633) (lf 16443580633))) (node (node (lf 84122774184073) (lf 954870336271843392) (lf 84122774184073) (lf 84122774184073)) (node (lf 1441187619047669808) (lf 8855364989270316662824) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 942183) (lf 8707529812508821061644) (lf 942183) (lf 942183)) (node (lf 3326217) (lf 882808892064038948) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3293521) (lf 104465416306736) (lf 13356032135)) (node (lf 1368103) (lf 8855301925681393827856) (lf 1368103) (lf 1368103)) (node (lf 15906611397) (lf 9298239990318203011150) (lf 15906611397) (lf 15906611397)) (node (lf 7449960491) (lf 1062952875682791438) (lf 7449960491) (lf 7449960491))) (node (node (lf 113809185431691) (lf 878285499884830736) (lf 129757942218856) (lf 113809185431691)) (node (lf 12819243151) (lf 9371846792941266337816) (lf 12819243151) (lf 12819243151)) (node (lf 64327135043605) (lf 14966669354) (lf 64327135043605) (lf 64327135043605)) (node (lf 1085498367919587536) (lf 129752305074196) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1220629) (lf 1080971123556745246) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 7822230222052832739358) (lf 103915996881045) (lf 103915996881045)) (node (lf 1810643) (lf 801728703729385480) (lf 1810643) (lf 1810643)) (node (lf 17114816755) (lf 1098982773421408318) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080595979) (lf 1080980471888609364) (lf 2080595979) (lf 2080595979)) (node (lf 581699) (lf 9298023803242437673012) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 6493992581253686394892) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3375385) (lf 792724797640802342) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1597573) (lf 3326245) (lf 846773498377797674) (lf 1597573)) (node (lf 105014166282383) (lf 9297843639466133225488) (lf 105014166282383) (lf 105014166282383)) (node (lf 13893181639) (lf 113263120072776) (lf 13893181639) (lf 13893181639)) (node (lf 15369543845) (lf 6567833600744187363340) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454789) (lf 3539297) (lf 129754318340146) (lf 92918464454789)) (node (lf 57728185999397) (lf 6641539518842936737816) (lf 57728185999397) (lf 57728185999397)) (node (lf 8191291231262545068174) (lf 116009215295500) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484325) (lf 7674584206371291693076) (lf 16980484325) (lf 16980484325))) (node (node (lf 44533509398543) (lf 13087473688) (lf 44533509398543) (lf 44533509398543)) (node (lf 4362477609) (lf 1008898681950502940) (lf 4362477609) (lf 4362477609)) (node (lf 103367511432038938879508502) (lf 127557509644344) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 13724904574675183108148) (lf 1044926383753330726) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 117110136316053) (lf 1144021519816441908) (lf 117110136316053) (lf 117110136316053)) (node (lf 3825639449) (lf 9298059819944828796958) (lf 3825639449) (lf 3825639449)) (node (lf 15101305045) (lf 792708304966385672) (lf 15101305045) (lf 15101305045)) (node (lf 9335178535360133824700) (lf 765702100364902436) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 936852087995236394) (lf 1409392645)) (node (lf 123708011454609) (lf 8264852992934283558928) (lf 123708011454609) (lf 123708011454609)) (node (lf 99135754527527676485877768) (lf 138553498501216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129454243913) (lf 1044938477039058956) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 2885804043) (lf 3375473) (lf 16375513144) (lf 2885804043)) (node (lf 792726454291169416) (lf 9297915701458217795608) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 12396716465226540187664) (lf 116009483894820) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16040911055) (lf 8707655917696434176020) (lf 16040911055) (lf 16040911055))) (node (node (lf 114908697059465) (lf 1335324) (lf 114908697059465) (lf 114908697059465)) (node (lf 16174686353) (lf 1008911876090232860) (lf 16174686353) (lf 16174686353)) (node (lf 1777753) (lf 1728700) (lf 1777753) (lf 1777753)) (node (lf 139104664461493) (lf 882802294725836848) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10268893319) (lf 16912449603) (lf 10268893319) (lf 10268893319)) (node (lf 4362592287) (lf 105564391079976) (lf 4362592287) (lf 4362592287)) (node (lf 12986944728738600517712) (lf 127552476479496) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3227907) (lf 7674647265562168016932) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7231862348606289805445) (lf 3342661) (lf 936845484885475376) (lf 7231862348606289805445)) (node (lf 3557105701) (lf 9371756716550672252944) (lf 3557105701) (lf 3557105701)) (node (lf 15772278987) (lf 9371900858127027437632) (lf 15772278987) (lf 15772278987)) (node (lf 132506789388489) (lf 103364831592462) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731940491) (lf 3441021) (lf 1071984267280367720) (lf 9731940491)) (node (lf 7315267621) (lf 138548666662936) (lf 7315267621) (lf 7315267621)) (node (lf 16174948497) (lf 1004407181514620964) (lf 16174948497) (lf 16174948497)) (node (lf 13577312605488510795824) (lf 855787293226024980) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 7674638247921714299016) (lf 810737553727979550) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 29140480991253) (lf 1144037459110920220) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777817) (lf 720654014831771656) (lf 1777817) (lf 1777817)) (node (lf 135256306680024) (lf 127554087092280) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 119307280490633) (lf 1135012670153392192) (lf 119307280490633) (lf 119307280490633)) (node (lf 175926222979120) (lf 105565196386356) (lf 175926222979120) (lf 175926222979120)) (node (lf 1990885) (lf 747685508469276684) (lf 1990885) (lf 1990885)) (node (lf 3162383) (lf 1071960076413943844) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40133852274697) (lf 3424597) (lf 127555160834096) (lf 40133852274697)) (node (lf 1035920284480454790) (lf 8855446040869469945872) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1062970472298791108) (lf 9371954912317672259668) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 15906726059) (lf 747685509006147604) (lf 15906726059) (lf 15906726059))) (node (node (lf 10671497359) (lf 878288798419763216) (lf 10671497359) (lf 10671497359)) (node (lf 11476983951) (lf 9371900836136794882072) (lf 11476983951) (lf 11476983951)) (node (lf 134704738771141) (lf 122608164405296) (lf 134704738771141) (lf 134704738771141)) (node (lf 1085498367650955440) (lf 792723705108496420) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 46731190509587) (lf 1144021518340046878) (lf 46731190509587) (lf 46731190509587)) (node (lf 846776247694688404) (lf 9371756724247253647390) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1827019) (lf 1044923083607834632) (lf 1827019) (lf 1827019)) (node (lf 14020088513050675347548) (lf 1062963872007028816) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1279038238836817932) (lf 1080987068958376032) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1613893) (lf 8265042163909842763828) (lf 1613893) (lf 1613893)) (node (lf 7047258149) (lf 7010501415318493364236) (lf 7047258149) (lf 7047258149)) (node (lf 3522841) (lf 96768163708966) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597575) (lf 3309863) (lf 96768432144426) (lf 1597575)) (node (lf 8191210140627843104910) (lf 9663905808) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13893165191) (lf 138551887888456) (lf 13893165191) (lf 13893165191)) (node (lf 6912794663) (lf 8707655913298387664908) (lf 6912794663) (lf 6912794663))) (node (node (lf 110511187435657) (lf 3342691) (lf 114361826410552) (lf 110511187435657)) (node (lf 57727649128457) (lf 7600770210677578252312) (lf 57727649128457) (lf 57727649128457)) (node (lf 1712209) (lf 1098994316951322636) (lf 1712209) (lf 1712209)) (node (lf 13503584177088541573222) (lf 747678905762365460) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 44533509398537) (lf 1008895936929988632) (lf 44533509398537) (lf 44533509398537)) (node (lf 7583834161) (lf 864790088797028380) (lf 7583834161) (lf 7583834161)) (node (lf 2023641) (lf 1728568) (lf 2023641) (lf 2023641)) (node (lf 16443662549) (lf 792727003643379754) (lf 16443662549) (lf 16443662549))) (node (node (lf 954862087250813074) (lf 13087801408) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737953542185) (lf 9371873817837565493278) (lf 35737953542185) (lf 35737953542185)) (node (lf 16980353237) (lf 7010564463514253410312) (lf 16980353237) (lf 16980353237)) (node (lf 14093884496544902398014) (lf 9002776810074652622884) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 1098981674580869162) (lf 4630683653)) (node (lf 1008911880453079184) (lf 6641584550441164013584) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 128106595131529) (lf 139654889193596) (lf 128106595131529) (lf 128106595131529)) (node (lf 13282160193960349040680) (lf 12617613324) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 13624254603) (lf 3506545) (lf 1071961177536184382) (lf 13624254603)) (node (lf 1044931881915941000) (lf 7600869289869380583448) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 16174948559) (lf 14161510560) (lf 16174948559) (lf 16174948559)) (node (lf 62129856946281) (lf 846774596413046804) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 88520417976457) (lf 107215269134364) (lf 88520417976457) (lf 88520417976457)) (node (lf 132504104607889) (lf 927851479636181020) (lf 132504104607889) (lf 132504104607889)) (node (lf 6510288969) (lf 1099000917779185732) (lf 6510288969) (lf 6510288969)) (node (lf 8523800679) (lf 1098975076840013872) (lf 8523800679) (lf 8523800679))) (node (node (lf 1253401) (lf 17046683715) (lf 1253401) (lf 1253401)) (node (lf 12953575583) (lf 138549740404776) (lf 12953575583) (lf 12953575583)) (node (lf 123709622460577) (lf 720657313635139596) (lf 123709622460577) (lf 123709622460577)) (node (lf 3326211) (lf 103365099323428) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3539273) (lf 11811618864) (lf 4765048839)) (node (lf 99517145063557) (lf 116557896908816) (lf 99517145063557) (lf 99517145063557)) (node (lf 15906463941) (lf 9298239982621621616704) (lf 15906463941) (lf 15906463941)) (node (lf 128108474212521) (lf 846770197963816974) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 17043571204107) (lf 3359103) (lf 15839232108) (lf 17043571204107)) (node (lf 1351139265060569100) (lf 7822284261949826400280) (lf 1351139265060569100) (lf 1351139265060569100)) (node (lf 132506252353681) (lf 1099000915631702052) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192107217) (lf 1062952876085444628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1204243) (lf 864780749256523806) (lf 1204243) (lf 1204243)) (node (lf 64325255864357) (lf 6641584558137745408030) (lf 64325255864357) (lf 64325255864357)) (node (lf 761883) (lf 6272559592575707807752) (lf 761883) (lf 761883)) (node (lf 8523849851) (lf 104466222415934) (lf 8523849851) (lf 8523849851))) (node (node (lf 972865490711134356) (lf 1080973872671359048) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 106115557105825) (lf 123157382692916) (lf 106115557105825) (lf 106115557105825)) (node (lf 1990887) (lf 87970325921804) (lf 1990887) (lf 1990887)) (node (lf 3326223) (lf 104464611000356) (lf 3326223) (lf 3326223)))) (node (node (node (lf 79791760533807327459983364) (lf 3408215) (lf 134152230699056) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 756688302966538264) (lf 22542605918217) (lf 22542605918217)) (node (lf 1062970471896088716) (lf 9298240000213807661152) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16846250155) (lf 87970862792724) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124955787) (lf 13087408144) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040419471) (lf 9298239960631389061144) (lf 16040419471) (lf 16040419471)) (node (lf 9003002018649834406036) (lf 14161412144) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846332147) (lf 936838893184614436) (lf 16846332147) (lf 16846332147))) (node (node (lf 46731190542357) (lf 878307491728326696) (lf 46731190542357) (lf 46731190542357)) (node (lf 9002857884217955877012) (lf 116558836432926) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 2056403) (lf 6125057697579801018376) (lf 2056403) (lf 2056403)) (node (lf 14020088513050675347548) (lf 15570567272) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164980977407000588) (lf 1144037463741677664) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940565910645915652) (lf 8265096207105371308084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 90169349013516) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 1044926379994841126) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335443) (lf 3391789) (lf 9002812842170206535722) (lf 1335443)) (node (lf 106113677910169) (lf 1008885487810871312) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729796874309) (lf 131955220676686) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 8707664920497642422284) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379382255801213173892) (lf 3260777) (lf 134153036005432) (lf 7379382255801213173892)) (node (lf 128104447402149) (lf 9297870665461944008728) (lf 128104447402149) (lf 128104447402149)) (node (lf 62128917192783) (lf 1004407180038225934) (lf 62128917192783) (lf 62128917192783)) (node (lf 16175194347) (lf 765693304271880212) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389090457605750792) (lf 1134996726496591896) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 62125695639569) (lf 13825064988) (lf 62125695639569) (lf 62125695639569)) (node (lf 1728663) (lf 116011631607876) (lf 1728663) (lf 1728663)) (node (lf 134706483601589) (lf 882798996190953514) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1237015) (lf 14228414548) (lf 1237015) (lf 1237015)) (node (lf 11511056563710483300376) (lf 9298239963929923944478) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 1040479) (lf 882808890184990728) (lf 1040479) (lf 1040479)) (node (lf 140204578824383) (lf 846773497975144484) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 11074084997) (lf 3506497) (lf 9003074050948594499626) (lf 11074084997)) (node (lf 319523) (lf 8855193839290336739344) (lf 319523) (lf 319523)) (node (lf 8560226109437932765320) (lf 8855337980866691924032) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282160193960214593576) (lf 9003074034455920082956) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 13624500363) (lf 3342709) (lf 1062957276816310340) (lf 13624500363)) (node (lf 128654337392778) (lf 9297969744653746339864) (lf 128654337392778) (lf 128654337392778)) (node (lf 114912858284177) (lf 1004393987374891044) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129856913457) (lf 9002812830075578630164) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 114909770817677) (lf 123156241842204) (lf 114909770817677) (lf 114909770817677)) (node (lf 133052988022946) (lf 1008919572671741980) (lf 133052988022946) (lf 133052988022946)) (node (lf 14564368585) (lf 1099008066416705644) (lf 14564368585) (lf 14564368585)) (node (lf 2023655) (lf 936846589766008882) (lf 2023655) (lf 2023655))) (node (node (lf 10330573028832560988180) (lf 927847081589604387) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 139650863194270) (lf 8265006128515753967656) (lf 139650863194270) (lf 139650863194270)) (node (lf 1013431976714698912) (lf 6567707499954620760076) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3178761) (lf 1062939679261130788) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355786375) (lf 3490127) (lf 1062952877964492848) (lf 13355786375)) (node (lf 1026919682362613922) (lf 139647641436176) (lf 1026919682362613922) (lf 1026919682362613922)) (node (lf 14027366541) (lf 9298086864632337252424) (lf 14027366541) (lf 14027366541)) (node (lf 15638012073) (lf 855787292823371790) (lf 15638012073) (lf 15638012073))) (node (node (lf 9961593089371192508422) (lf 3473791) (lf 130855037943876) (lf 9961593089371192508422)) (node (lf 16040468651) (lf 7822320290746845429784) (lf 16040468651) (lf 16040468651)) (node (lf 1728707) (lf 122606687027238) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 9002866873271107174420) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 12013707411) (lf 954870333990141982) (lf 12013707411) (lf 12013707411)) (node (lf 103915996995733) (lf 98966650126366) (lf 103915996995733) (lf 103915996995733)) (node (lf 614427) (lf 738678308946083848) (lf 614427) (lf 614427)) (node (lf 8523833451) (lf 129754989854828) (lf 8523833451) (lf 8523833451))) (node (node (lf 1269787) (lf 1080977171206242382) (lf 1269787) (lf 1269787)) (node (lf 869299194305052832) (lf 7600923348458071916596) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925315) (lf 1062937482385784844) (lf 1925315) (lf 1925315)) (node (lf 3522833) (lf 129753378816036) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760605869320014209028) (lf 3391835) (lf 1098976173398360114) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 900803493189877784) (lf 57727649128487) (lf 57727649128487)) (node (lf 61028197556295) (lf 116007603994632) (lf 61028197556295) (lf 61028197556295)) (node (lf 8389533805) (lf 1062937482922655764) (lf 8389533805) (lf 8389533805))) (node (node (lf 13892706439) (lf 1080953530431176720) (lf 13892706439) (lf 13892706439)) (node (lf 16040583311) (lf 900806791724777500) (lf 16040583311) (lf 16040583311)) (node (lf 974937) (lf 116011094655026) (lf 974937) (lf 974937)) (node (lf 9224480056519836713138) (lf 1098968479770247204) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 46732801187861) (lf 12080930868) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228325415) (lf 139648580960286) (lf 4228325415) (lf 4228325415)) (node (lf 2056347) (lf 8560027915313891016712) (lf 2056347) (lf 2056347)) (node (lf 139105067180221) (lf 6494001601647080685604) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 10551960982613777399830) (lf 5829855753602429288464) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 125908377215173) (lf 9372080995515052818484) (lf 125908377215173) (lf 125908377215173)) (node (lf 16443580645) (lf 6567806579146423091212) (lf 16443580645) (lf 16443580645)) (node (lf 3408159) (lf 936852087726800934) (lf 3408159) (lf 3408159)))))) (node (node (node (node (node (lf 1138821) (lf 3178789) (lf 127554489745446) (lf 1138821)) (node (lf 105014166282395) (lf 7600743184681767469072) (lf 105014166282395) (lf 105014166282395)) (node (lf 1630279) (lf 131954281152576) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 8707628891700623392780) (lf 15906676901) (lf 15906676901))) (node (node (lf 110511187370119) (lf 3473761) (lf 8707718984583891894322) (lf 110511187370119)) (node (lf 26940786647049) (lf 1134990677302804504) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644899552838074382) (lf 1044951121154342920) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 139104396091621) (lf 6567779561946705330196) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 44531361898509) (lf 878288798956634136) (lf 44531361898509) (lf 44531361898509)) (node (lf 1071961176731336846) (lf 900812289282998300) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 974919) (lf 14161510456) (lf 974919) (lf 974919)) (node (lf 68727329300533) (lf 91270202982438) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 117110136283283) (lf 1008913530995081268) (lf 117110136283283) (lf 117110136283283)) (node (lf 11437512784544570589206) (lf 9298023791147809767454) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 8389369941) (lf 8560036922513145774088) (lf 8389369941) (lf 8389369941)) (node (lf 1139548161054703804) (lf 91270471270436) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 11408965674) (lf 1409359877)) (node (lf 106113677861009) (lf 86871082516496) (lf 106113677861009) (lf 106113677861009)) (node (lf 99135754527527676485877828) (lf 138552693194836) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 855787292689154060) (lf 15503777959) (lf 15503777959))) (node (node (lf 1138699) (lf 3244399) (lf 15570108472) (lf 1138699)) (node (lf 128104984289445) (lf 7379454317788934766616) (lf 128104984289445) (lf 128104984289445)) (node (lf 62127843385361) (lf 950367283447365652) (lf 62127843385361) (lf 62127843385361)) (node (lf 16175194319) (lf 792714902036152340) (lf 16175194319) (lf 16175194319))) (node (node (lf 114908697059469) (lf 92369915805724) (lf 114908697059469) (lf 114908697059469)) (node (lf 16174686377) (lf 17046683676) (lf 16174686377) (lf 16174686377)) (node (lf 1630359) (lf 129757338894444) (lf 1630359) (lf 1630359)) (node (lf 16443547829) (lf 801737501433020464) (lf 16443547829) (lf 16443547829))) (node (node (lf 253975) (lf 16107724912) (lf 253975) (lf 253975)) (node (lf 16912982196) (lf 8264952085320225423400) (lf 16912982196) (lf 16912982196)) (node (lf 1826975) (lf 12617580552) (lf 1826975) (lf 1826975)) (node (lf 9408965512754617893054) (lf 96768029491236) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074183301) (lf 3227973) (lf 9002812845468741419056) (lf 11074183301)) (node (lf 1400995) (lf 8264952072126085890064) (lf 1400995) (lf 1400995)) (node (lf 1695947) (lf 9298086860234290741312) (lf 1695947) (lf 1695947)) (node (lf 15638257833) (lf 738678309348737038) (lf 15638257833) (lf 15638257833))) (node (node (lf 15944059559941) (lf 3375485) (lf 1071971073140834384) (lf 15944059559941)) (node (lf 7315218469) (lf 116558433779736) (lf 7315218469) (lf 7315218469)) (node (lf 14027399313) (lf 122606552809508) (lf 14027399313) (lf 14027399313)) (node (lf 62129454063665) (lf 1062930883168108564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 114910844690577) (lf 138551552344092) (lf 114910844690577) (lf 114910844690577)) (node (lf 31339638579237) (lf 1144030862041055260) (lf 31339638579237) (lf 31339638579237)) (node (lf 15101272217) (lf 846753704886501384) (lf 15101272217) (lf 15101272217)) (node (lf 135256306680024) (lf 12617777208) (lf 135256306680024) (lf 135256306680024))) (node (node (lf 88520954929289) (lf 1008913531800387648) (lf 88520954929289) (lf 88520954929289)) (node (lf 175926223028280) (lf 9298086847040151207976) (lf 175926223028280) (lf 175926223028280)) (node (lf 106994141370981130044981282) (lf 9002677717688710758412) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178765) (lf 936852087592583204) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3342673) (lf 8707746005082144538672) (lf 7305658333200028598407)) (node (lf 10847144904496058220550) (lf 9298023783451228373008) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14832672909) (lf 9372026966613175435342) (lf 14832672909) (lf 14832672909)) (node (lf 16040960235) (lf 1071960074937548814) (lf 16040960235) (lf 16040960235))) (node (node (lf 87420906365063) (lf 89619861569552) (lf 130857453863016) (lf 87420906365063)) (node (lf 16040583345) (lf 8855364980474223640600) (lf 16040583345) (lf 16040583345)) (node (lf 102762974726248130400632900) (lf 116010288349232) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587504) (lf 134150351650836) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 15944596496403) (lf 1134996726899245086) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460773) (lf 8264952079822667284510) (lf 134702859460773) (lf 134702859460773)) (node (lf 1810635) (lf 87970057486344) (lf 1810635) (lf 1810635)) (node (lf 17114816747) (lf 12751994942) (lf 17114816747) (lf 17114816747))) (node (node (lf 10671579283) (lf 1135023667417153620) (lf 10671579283) (lf 10671579283)) (node (lf 1614019) (lf 9371810779537410097204) (lf 1614019) (lf 1614019)) (node (lf 1876069) (lf 6567779557548658819084) (lf 1876069) (lf 1876069)) (node (lf 3408153) (lf 846773498109362214) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1138823) (lf 3162407) (lf 7231916403891613597738) (lf 1138823)) (node (lf 105014031999119) (lf 9371630615761105649680) (lf 105014031999119) (lf 105014031999119)) (node (lf 15503794375) (lf 116561655005256) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 792710503989641228) (lf 7449944167) (lf 7449944167))) (node (node (lf 110510650499205) (lf 3162467) (lf 134152364916786) (lf 110510650499205)) (node (lf 57727112224777) (lf 86871619387416) (lf 57727112224777) (lf 57727112224777)) (node (lf 8781650092566125297806) (lf 122606285062156) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1135039063399416036) (lf 8707601874500905631764) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 26939175837705) (lf 864780748853870616) (lf 26939175837705) (lf 26939175837705)) (node (lf 3288670225) (lf 1134999473395925020) (lf 3288670225) (lf 3288670225)) (node (lf 1777875) (lf 129756532932664) (lf 1777875) (lf 1777875)) (node (lf 112434676543674628493180980) (lf 1062940782262845478) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 117110136283269) (lf 12885426211) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543145) (lf 9371846796239801221150) (lf 4362543145) (lf 4362543145)) (node (lf 1843421) (lf 846773496096096264) (lf 1843421) (lf 1843421)) (node (lf 1139544861982818492) (lf 846770199440212004) (lf 1139544861982818492) (lf 1139544861982818492)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 1044938479052324906) (lf 2483134469)) (node (lf 864779649745617040) (lf 8855148803294062952464) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 99135754527527676485861384) (lf 139653010145376) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 62129454227529) (lf 1062952875548573708) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 9597722763) (lf 3408241) (lf 882809993186279486) (lf 9597722763)) (node (lf 1044931881915957412) (lf 9371702677753190219800) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 12396716473473078722576) (lf 122606553661476) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 17114718415) (lf 9002803822876323872788) (lf 17114718415) (lf 17114718415))) (node (node (lf 97317584773263) (lf 548892) (lf 97317584773263) (lf 97317584773263)) (node (lf 106114751733905) (lf 1080969471201902620) (lf 106114751733905) (lf 106114751733905)) (node (lf 6510288981) (lf 1827004) (lf 6510288981) (lf 6510288981)) (node (lf 139104664330421) (lf 936845490254381104) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10671546515) (lf 16913031292) (lf 10671546515) (lf 10671546515)) (node (lf 8523358271) (lf 116559507521576) (lf 8523358271) (lf 8523358271)) (node (lf 1585320401457348696) (lf 130851011411976) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3252619) (lf 8707664933691781955620) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006706695) (lf 3375433) (lf 1044931877552980016) (lf 1006706695)) (node (lf 6778331173) (lf 105562780467216) (lf 6778331173) (lf 6778331173)) (node (lf 13893197963) (lf 8855446067257749012544) (lf 13893197963) (lf 13893197963)) (node (lf 132506789388457) (lf 846766899428884494) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 9731940485) (lf 3473789) (lf 15570796648) (lf 9731940485)) (node (lf 7315267597) (lf 139648178307096) (lf 7315267597) (lf 7315267597)) (node (lf 132506252353737) (lf 1044951123033391140) (lf 132506252353737) (lf 132506252353737)) (node (lf 13577312605488242360368) (lf 882808890990297108) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 7674638256168252850316) (lf 878300893987373086) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 64324987412517) (lf 1135039055815114780) (lf 64324987412517) (lf 64324987412517)) (node (lf 761939) (lf 846754804398145544) (lf 761939) (lf 761939)) (node (lf 16510681304) (lf 129753110380600) (lf 16510681304) (lf 16510681304))) (node (node (lf 119307817394313) (lf 1135014321366990912) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115691421873) (lf 109963242962996) (lf 106115691421873) (lf 106115691421873)) (node (lf 1876163) (lf 765699906978791436) (lf 1876163) (lf 1876163)) (node (lf 3211535) (lf 1098981674178215972) (lf 3211535) (lf 3211535)))) (node (node (node (lf 40134926016521) (lf 3490133) (lf 9003074054247129382960) (lf 40134926016521)) (node (lf 1384489) (lf 9298239956233342550032) (lf 1384489) (lf 1384489)) (node (lf 990906280788394124) (lf 9298239993616737894484) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 16846282987) (lf 765699907515662356) (lf 16846282987) (lf 16846282987))) (node (node (lf 113810124972175) (lf 756694357259911184) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040419495) (lf 8855446045267516456984) (lf 16040419495) (lf 16040419495)) (node (lf 134704470204565) (lf 1004407182319927344) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085497268139327664) (lf 801730904363253796) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 46732801122323) (lf 11275624488) (lf 46732801122323) (lf 46732801122323)) (node (lf 1098981675319574692) (lf 105563719991326) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 2056415) (lf 1062937482117349384) (lf 2056415) (lf 2056415)) (node (lf 1711436586065756268) (lf 13959954512) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10478164980977407000588) (lf 1135030262339436640) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953868501719538221060) (lf 8855337974269622157364) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 7852630117) (lf 7231862344203410636812) (lf 7852630117) (lf 7852630117)) (node (lf 3375389) (lf 846774597621006374) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1204363) (lf 3326247) (lf 801734195918815274) (lf 1204363)) (node (lf 8191210140627843072142) (lf 864770297587531792) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8486430125394151096454) (lf 139651399532616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040927463) (lf 9002803818478277361676) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261177481) (lf 3178857) (lf 127555966140472) (lf 110512261177481)) (node (lf 57728185999369) (lf 7822131139562495524888) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 14161117196) (lf 53331750412361) (lf 53331750412361)) (node (lf 13503521126143666995278) (lf 7010510426915794632724) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10035244958226898321416) (lf 1008913529116033048) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 7583703057) (lf 1135006070465789980) (lf 7583703057) (lf 7583703057)) (node (lf 1777815) (lf 1826872) (lf 1777815) (lf 1777815)) (node (lf 16443662517) (lf 801734202898137130) (lf 16443662517) (lf 16443662517))) (node (node (lf 7822230218758660702340) (lf 13423370312) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 35737953542169) (lf 8265096195010743402526) (lf 35737953542169) (lf 35737953542169)) (node (lf 2072797) (lf 103363220275208) (lf 2072797) (lf 2072797)) (node (lf 14093884496544365527102) (lf 93469494558756) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 12617859114) (lf 4630814725)) (node (lf 8265006124671624741008) (lf 92368640737296) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 128107132035209) (lf 7600959383852160712768) (lf 128107132035209) (lf 128107132035209)) (node (lf 108807456308923179341512744) (lf 8707718963693170966540) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 10403045515) (lf 3178869) (lf 12752224318) (lf 10403045515)) (node (lf 1400875) (lf 7822230218754297856024) (lf 1400875) (lf 1400875)) (node (lf 14027448465) (lf 14966816928) (lf 14027448465) (lf 14027448465)) (node (lf 62129856946257) (lf 7010564470111323176980) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 97316510998665) (lf 109964249595932) (lf 97316510998665) (lf 97316510998665)) (node (lf 1080969475564830864) (lf 1080973869248479260) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 6510288921) (lf 14161576004) (lf 6510288921) (lf 6510288921)) (node (lf 1040503) (lf 11812470832) (lf 1040503) (lf 1040503))) (node (node (lf 31337759285257) (lf 17047249022) (lf 31337759285257) (lf 31337759285257)) (node (lf 17114341567) (lf 139649252048936) (lf 17114341567) (lf 17114341567)) (node (lf 1013431976714764496) (lf 6051198665889813790732) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3350935) (lf 855774093315080228) (lf 3350935) (lf 3350935)))) (node (node (node (lf 9597689991) (lf 3359055) (lf 882808892869345328) (lf 9597689991)) (node (lf 125906229469349) (lf 123154966773776) (lf 125906229469349) (lf 125906229469349)) (node (lf 13624713357) (lf 9372026958916594040896) (lf 13624713357) (lf 13624713357)) (node (lf 16175145161) (lf 6567833601843698991118) (lf 16175145161) (lf 16175145161))) (node (node (lf 17043571204103) (lf 3383707) (lf 15973449838) (lf 17043571204103)) (node (lf 11879669927) (lf 8855301930079440338968) (lf 11879669927) (lf 11879669927)) (node (lf 8855446076609906933904) (lf 14161313828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 132507192107185) (lf 1098981673104474132) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 3422724115) (lf 878307491057238046) (lf 3422724115) (lf 3422724115)) (node (lf 64325255864341) (lf 92369580261406) (lf 64325255864341) (lf 64325255864341)) (node (lf 680011) (lf 846758102933078024) (lf 680011) (lf 680011)) (node (lf 8389615731) (lf 107764757299268) (lf 8389615731) (lf 8389615731))) (node (node (lf 972861642219094152) (lf 1080973874818842696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 869299194305052832) (lf 131953475846196) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1892547) (lf 103364831576076) (lf 1892547) (lf 1892547)) (node (lf 3375377) (lf 114360215797796) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760605864921497911300) (lf 3424599) (lf 103366038847538) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 810731499300290584) (lf 57727112241189) (lf 57727112241189)) (node (lf 1062970472298741900) (lf 9372026976508780085344) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 15772246187) (lf 103364831641620) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892706443) (lf 864780748316999696) (lf 13892706443) (lf 13892706443)) (node (lf 12819161231) (lf 9372026936926361485336) (lf 12819161231) (lf 12819161231)) (node (lf 9002984002601856041108) (lf 14966718512) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16443662515) (lf 1044925284241702948) (lf 16443662515) (lf 16443662515))) (node (node (lf 46730922074117) (lf 1008898686447255592) (lf 46730922074117) (lf 46730922074117)) (node (lf 1098981675319459988) (lf 123155906297886) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1728667) (lf 6493992579054663139336) (lf 1728667) (lf 1728667)) (node (lf 1711436585663037532) (lf 15839002732) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1279072873654419468) (lf 1135039060579942512) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 14295834821) (lf 9298167918430513791028) (lf 14295834821) (lf 14295834821)) (node (lf 7852564517) (lf 846767998806310924) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 11140530214) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1597587) (lf 3457325) (lf 97867943788586) (lf 1597587)) (node (lf 123705863954585) (lf 1080943082922541072) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535120437257) (lf 138552290541646) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 97865930522636) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454313395251101828) (lf 3309929) (lf 1540152) (lf 7379454313395251101828)) (node (lf 97318121824393) (lf 9371657641756916432920) (lf 97318121824393) (lf 97318121824393)) (node (lf 53331750412305) (lf 14966439950) (lf 53331750412305) (lf 53331750412305)) (node (lf 140203907735783) (lf 846770198366470164) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10035389090457605734408) (lf 1144003925751349272) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 62126769446929) (lf 14227767324) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827015) (lf 116012436914256) (lf 1827015) (lf 1827015)) (node (lf 16980549861) (lf 1044928582776586282) (lf 16980549861) (lf 16980549861))) (node (node (lf 1677910035) (lf 14228676692) (lf 1677910035) (lf 1677910035)) (node (lf 139101174472885) (lf 9372026940224896368670) (lf 139101174472885) (lf 139101174472885)) (node (lf 778271) (lf 936852085713534984) (lf 778271) (lf 778271)) (node (lf 1148555360443678942) (lf 7674638258362913259556) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221568645) (lf 3522881) (lf 129753781469226) (lf 13221568645)) (node (lf 352291) (lf 9297915697060171284496) (lf 352291) (lf 352291)) (node (lf 8560262138234951729288) (lf 9298059838636526469184) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145191) (lf 129751768203276) (lf 16175145191) (lf 16175145191))) (node (node (lf 7453250302387237781643) (lf 3252619) (lf 1071964476071067716) (lf 7453250302387237781643)) (node (lf 3288686629) (lf 9371756720948718764056) (lf 3288686629) (lf 3288686629)) (node (lf 123709085573265) (lf 1004399484933111844) (lf 123709085573265) (lf 123709085573265)) (node (lf 62129856716849) (lf 97866467393556) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 114910844559501) (lf 123158389325852) (lf 114910844559501) (lf 114910844559501)) (node (lf 1089970077883973778) (lf 1080977167783411740) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1777877) (lf 15839518828) (lf 1777877) (lf 1777877)) (node (lf 17114783987) (lf 1044932980823097394) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560988168) (lf 927847087293972544) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 1581121) (lf 8855301938875533361192) (lf 1581121) (lf 1581121)) (node (lf 1013431976446263456) (lf 666609714423037964) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3211529) (lf 1098968476816965668) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208351879) (lf 3539279) (lf 1071960077219250224) (lf 11208351879)) (node (lf 1026913085091496068) (lf 7379562399781945344016) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15906611409) (lf 9371873840927309676616) (lf 15906611409) (lf 15906611409)) (node (lf 8855486620552901755048) (lf 882808890587643918) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 9961593097067841052678) (lf 3506559) (lf 127557308317776) (lf 9961593097067841052678)) (node (lf 12819243175) (lf 8265042148516679974936) (lf 12819243175) (lf 12819243175)) (node (lf 1990867) (lf 116011094556710) (lf 1990867) (lf 1990867)) (node (lf 132507057856689) (lf 104463537258516) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 10403111059) (lf 1008895937332641822) (lf 10403111059) (lf 10403111059)) (node (lf 99517816152213) (lf 7084360459103108497438) (lf 99517816152213) (lf 99517816152213)) (node (lf 1007643) (lf 747685508200841224) (lf 1007643) (lf 1007643)) (node (lf 17114833147) (lf 130854501482606) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612379) (lf 1135020366734786638) (lf 2080612379) (lf 2080612379)) (node (lf 106115624206496) (lf 7822284277342989189172) (lf 106115624206496) (lf 106115624206496)) (node (lf 1925283) (lf 1098966279404814348) (lf 1925283) (lf 1925283)) (node (lf 3195157) (lf 130852890460196) (lf 3195157) (lf 3195157)))) (node (node (node (lf 84122371432583) (lf 3318163) (lf 11945836594) (lf 84122371432583)) (node (lf 31338833174537) (lf 927825091356753944) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465414) (lf 116011094310920) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13429788193594314408036) (lf 1098966279941685268) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 13892837519) (lf 1134996725959720976) (lf 13892837519) (lf 13892837519)) (node (lf 855780697633505422) (lf 927828389891653660) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 729111) (lf 950363986925699122) (lf 729111) (lf 729111)) (node (lf 2007157) (lf 11007164452) (lf 2007157) (lf 2007157))) (node (node (lf 83417800140907063963435012) (lf 13087703092) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228325399) (lf 7379562407478526738462) (lf 4228325399) (lf 4228325399)) (node (lf 9224371956932425629850) (lf 90169080578056) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 139104664527037) (lf 747687701855387684) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10551960982613777399822) (lf 6641512492847125954576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 117111478853765) (lf 109964048269376) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638241477) (lf 765688906225369100) (lf 15638241477) (lf 15638241477)) (node (lf 3440927) (lf 1044938478783889446) (lf 3440927) (lf 3440927)))))))
set_option maxRecDepth 524288 in
private def p37184 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d5491e90f2a4ab14d425285aca4a7165427a525181e24432927c8d711aa47428e5c585239549360768238a40720d441e88d711161fec444920303f945ae26d916aa497472c0d0888d03fa20164208804a493163c26585b8a48f0e14416c8c1105949162c28537239606f4921c885248323043f4523f8e7a1ce42f2523d83b6473291dc8cb11921dca91cc755238948de28687e511ae21ca91ac835107a235c44587fb111207f42aa85aea31b46340fe51c5875e47148e85189a3122352919c835078948c62528f6ea42b16742c29214a45f16941dc82130afa1e828f4d1e90ff548b63b387650bc948ae26f87650df920a626d8828a453235c3fd90f8a44f136c2c984f4a44b136c27a44f187ee13c2911c4b7088e11ba910c5830b3220d444088c7079216c43628772a43f17ec347521d818207ca90dc4db09e148664458888a42f057419d52158a6e47842d75213834a06f2908c1f1241f46543f3520d83be06848c081fca20b44140de520b87560f22052c5a507761a943d240a38146001405252098b221e228cfc64b233d481e3fd88d7240b20d41e447b78c2e17ec3db520389fe16ba900d0851fa20d1c84f51ff8c561d3a8fec7150e4a47ee35486ab0bc947e638b87270bc947de352879ea3e31cec2d287130e3e1d7c8f851f582ea469e26c91a6a3e717f439851f18f3e47be34c869f0bc947b62cc90f51102235c3fd90f2a3d715340ea51ab8b3a46aa8f4c8d7110146ae2d7888111ae1fec46a91aaa36716748d951e78b16470a8d6c58b235947262d091c8a3cb07a40708210a35f14cc26c91aea3c743d48f0c3c71112222c41e51cf8b02473a8efc5490cae1d3a8eec88123b7235c46a51d98cae1bba8ebc8d711aa47328eac5970d161e2a8e9c75523a3167439b83af0f29473e0bc91b4a39b167439b83b30f2946b61d891aca39714dc2d751c98a7e16342dd51c78f2a471646a88d7106a0f1a8d9c583230a46cc46484fd1196220c2d751c38e6e0ebc8d951a98b4246a28e0c8cb119146fe466886d09d546f644190f4a37721bc44588d10ee146e62c785baa2271dc488990f4a34b15348d2486d918221b28dbc589236b136429784eb223643d28d9c59d0eaa46143ca91b19192232c46c51af89d606f4435c86b11961f9a8d6c59d0eaa461446488cb0ffa23648d5c1fd0a161e528d4c5452325469e275886d11821fcc0f851a5843a06ac0ea51a38c2e1e7a8d0c7710b5e444e88988c8a33f1cec2d2863f0bca1d9c34c879ea33b036408e519b89b61c9433885e4a3331c4c38f85e49007222c4015197a22a07c28cac8cb0fe1464e2c885baa32314a43a5518f875a43e48c6c3c723171fec8c4c8d71069461e2d2873b0f4146163aa8770a307077c87c918183e245fe3fd88d70fdd44de2d09136a2fb1cec8bdc72922f314fc3a5517783d2084a407c59307ee13ca313c077101e230c3de46258c4e18942954065848a189c0325175877e0e928b7c24722dd45ce09280d0a2e319b48b7c0b3057945b605d857e86c709241b1512d8a261454896436382ba0d8c1a0516b8b1a13d28b4c5490cba1d321fac3e307e9212e43f884a900f4514403516788b211ac2bf5165881e11028b1c15d22c301040c8515f882200821f9c3e309ca0fca6bdc2491af545762fe865e917b012427781988f6f1b4c32f406580ca09b23a8c7b711791d263a485150ea1226e45f889aa2b7199c34747c9918a1f228acc5970f111ea63d480028f571eac00151578c0e1a3a8aac7830efa43b28a1d1430641454e1f185f509ca0fd28a8c243008e0d94131514f88ca11542bf48279186209a3f6c1bf0f771eec3f6478f8af211ca3c3c7870ad21e3a8a6c6170cbd1c3e1f183f50e1e452e42488bb915222ea8a4c6f30f6321243d888bb0e19451e121804304b544e61219138a28b230c40748138486012c30682608f5f1ebc40948958b8e1edc44a466b8cd219ac2bf5143901e230c410513b848644ea40cc8c5103145063bf868ea27f0f9c025860d080920a629f84f688ef2314414447188ee159c238513d8f96211e45f88468cef090c025860d04bd02f633b80bd05790d0637b8340a277182c37b83410012098a89cc33b067a00242e68262a26f163429d85b8a26b08fc0298266a2671f5c898c8d70ff544be028861104cd44b62d085b50f3e15e424548539166214a6bec27d04e235f2895c5a10a8a16ea894c5a10966111c24651278b46442a892c0b301a1448e33886b0a24343f410c844383d2008221ec4430a2610f2338c6710cde15fa88fc54b03ad44762a581d8a237220c31ec8cb10d518ee31e85c10c7544660f480bea22f16140f785ad222b1fc4889c8cb11054446227849290bb1cf439c87630bc90ac6121824505611ee63dc885ca21f0eec61445058a1614143ca510d8b46103422384b10919442e2068490a2131684261858f0b6d441e223846ca20b1fec46b87e4a20715340ec51018f2a076e401888b11bd07460ed851703a1218605d82bc895f107c1f884af108a231443050ff8c1e199434b50fd835e079c10c50fb8d0a1a342f250f98b3e077c1d690f2a1ef1aec35b90caa1eb166429785810b5d43ce0d381fca1e3166425485370b6543be29b85aaa1db02c405a857e9bdf177c2e5804704c535ee0ae833e9a9335ec01780291a9135ee6f780251af5) (ReplayFast.packedGroup 6 0x21de46088768ac3232c2b0481d91962072419c833115521fe41988a090cf20cc433484d90662132432c87f10c91f4e43f87d28f8721fc3e14831915220c23f0c8a90fc1171e46185c68f53230c3d4487d918622923e6c8c30f99171e44785c690f7224c2e348799122171a2b0c87d0ac1143643c850c90ef21dc286487590f614323dac8750a19000e3da80028f5b1eb400145ab8b3216aa9b8c1a703fb167c0fe536f8a6e16b62cc85ac89e314f42c984f0a6db06ac10947998b3a1e628d1c5a5234549262d09248a64b12ec99251778b4e45da90bc249242d454e01a9152868309241a0513b86c244ea888c5a32221098e121826284c3090c130440587ce101237ec4df0df92186123886084bb090c12e425f8486097a12dc24304b509b6122826c8b7b16842de45bb8b4216ea2dcc5a10b7116de2d085b689f3136c27c44f389b613ca27bc4db09ed12362d1848c8b7f16842df441787d2105a15ec2470579123e2d1848e8917168c24544918b461242249c5a309251e9e2d287a68f3f16943cf47a38b4a1e8a1a1c24906850cfe124833e8677092419d433d84920cf210bc5a7042d08462d382108427169c10942158b4e08523d0c5a50f411e962d287a4a69f150c9a751878ebe461a915c73f245545c61239170817b091c05e50fd8b4e43f29b5c62b0e9149963a58749258a1ce493253698ece1d9434f919f23f21d2210cc5a704314d9e207852aa6cb07ec2ae8480a6c70694877c5370b3206fc92190eea6c314dc9ae90f4a6bf111c239535d8fda22329adc03901354d660a180a2a3471d048d153578b4610342955355880e128c318842ca6a70d5c1ac8fb4a6a307540ec8185252547962d391e4a5430e4c0d291aea37f139467948d78e1246fa3fdc7fb11ae4a829a7c5a10b1e130c2dc51098a924422267c5a10a92133c2df534d82ea4b0e2cc839325854d2e294874ea6731c2499c534983be48f28dfc4d90b1646fa9a3c86f11a146e62d091b8a68b1bfc3a452678b42499a9a1c1df03e14d06300865ea67f1d542c58770a34316648d051bf8ee205f48df533d8e761d2c3a78717233d472e2cc91caa67703840738020a673162c97545af8b3216ba464c8cb11921dc299bc4cb045d4cd62cf81a103f94cce24b92fca4af090c92b518982ca48921e2d18907894cc63b187610bc94cbe25b846ca65b15ac2be878c90a3230442852dfa5be1d22995d24303714ca62f291990e721d1a420c3c3259e06fa3fcc8410ff14a1e2c89286a64f077c87953258d4e442a991c75f23ed235646b859d11aa1e528c9c5a123254c3e2d286a5261d47de2d291f6a6431334988531f8e461d2a98ec75f2637169439d91f6a63315343a551aba35613fc27e9100a62f1c8c3a453158d161e1a989c723258a1d2c3a487390b2e4992988c21b0356169c19680ed02a2084403f808b03ce110a93ac54124e94c3e1dd87a2a61b169c2b583bb0425442e2d3910aa617033c010510b81fe442a274c4d909d14afe2d385910a8e087c2dd47e9a57e1fa2984c5a10b7616dc26a822ea60f1624982c175235d4c0e037811ea537167c94d5301a32a20da97fc58925614bf6204842ca5f7215c3eb52f982ca494e29f9252a5ef0eb497451a78b12469a97ac38f06360f2a979c24306dd4bc63a7861b0a554bbe39d874aa5db05f40f852d986de4b641b852eb82fa469a3d9c00310fe1eca974c58503be492e2cf924aa4eb1cbc93a52e78bf61792972c1a1037913d626d859509e94b8e1d883c6a5c302542698150a45348a444052df8da61e1a879c59f076643ca96ec2971afd4b6e26c816509d51fc644188cb0fe207ca96cc04704bd4b5e8ca87d8a5ab214c3f552bf91824afa437c88b10dd1f7642087dc90af235c42b41c1807203420dcc1c109fe06e2965c5a525954b4e2af855303e14b460de92cfa48220e2929c4db24a54b3627f84fd070d13c626d84f0901f136c40752cb8d4a1e8a458c8b31161464628b9190a593165c963c68b0f094b1639e863f0e8d4b0e0d29244a583165c3c252bf90720f3295ec16503ba07c295dc72325731e1c95c874aa4a71c84929527d8a6649f293ac4db0b2a49d295ac1ab0b4e086c10881d903aa038495a52b98d0e1a0491f52b78b2e1e2a95ac18325252226444888b107a0f32959c31907994ac60ba81f0a31b167c8c652af89b649d2956d1c1106d44062ce9100a38f16748e352ab831e061c01052a98b2a1e32953c32b07b14a96223857e8e331c642f252a3888e1a2c23952778b32160c3aa9276a5431fbc0f9529f8fee222c4685101a20207f294ec54103a94a6e0fe918ba3160f2a94cd18907914a5e0b281f0a52b025488e5293811601fc0105291866a0f82415c8d710554a3e354928aa51b1024439c8d710e61432945c73f0e821792944c55f239913d62a084f4a50f168426785430b6d20fe420883ea50b237442dc8b310b54a0e34584cd08e54a0603681bea4ff0c7c1e6527d82ea06f291ec59f076648f293dc39f07c149e634986c8a4ef1e548ee85aea4eb063427a527386ae06ea2d5c535094616aa938c0ef221949be30e865ea4db43b4010526b8ec21e22934c7552399499e2c784c90b6d499632592590bc9498e0b981f0a4c306940dd525f8a1206ea92ec5a10a8a46e292dc06d0375496634087630f09495e300825ca47b)) (q (ReplayFast.packedGroup 6 0x532e3fd9326918b05cc46254c98e760292a63c3b325d1522e0b9948aa7ab4a1c2c884c90d164f548ea51078d16441aa62c6910dcd530e920927ca98348440dd54bf91aa2202a5ec63f0e9146f68ca91bc8337165c345846c832b066c0048194a97705d446254b9a2624c9aa5bc68b0ddd52d607f910ca967152432b8438a35f069438491aea963069446253698e761e849b487a4a95f467c3a454958b12525487a54ad899a0532a55c007013952a60ba85890766167aa53c6ff1191000e06183f1109a000aa52c04301a1528e2fd8786a94318ac18586d0a93f0ee48c354198d225062a4ec0ff0925526e3aa88d6a75f4ebc31c541981fe5062a4cd1910431525e3369156a92b220c8ca9342a7bb4f7424251af871a46baa49c54524cd5246a428786a62b0e7c3919314a91f12d4375548d82f2522e1c681bca91343d4a43d3c911014d6e02d935aa90b1b7c3a4548387d615faa40c6a50f4951fe1d583d8a8fb16042d6547b8d46122aa3cd1e921e951de0ed8798a8eb18ac3675473876e1abc3d254718c2e48b2a37c647245920be3d087a525de1d3c3b387650c2e17f42f2482d905e20b440188db251151b602182628cab192432a85e4a8d7180c33385e4a8d30edc3d0540b81b2502c24154678cba1d3a9e1d3c3037d519606c81faa8c70c8c1ec546184be1874002826ca8bf0a1c82a545d80d6480a406c84d101941a683484e51d6151563cf87a10d220eaca2a848481eb07a407a8210a80f1a4c3aa91db280e1e5c06983ab042d516e0ef81fca8b3105c295545782fa3b62a2ac85f100a07faa07d40f03f5514e87680d0a8a3112c23a5115a22a16baa27d2190b5d51360d6809ea89702bc0685449881a122aa23d0fb288b4cc43c2544391064e268ca91c12711510690c85b0a87f02140d69416a87b1a2c26686eea87714a40ea54398af611caa1bc659262d50d60228609080950ce2a686590e9d4e4e9c984eaa8631014302847281e703cc07c8020a73712d4223939aa7cb10249f2534ba696505a883c4b5220d50be1348066a85b47a42d6542b81260742a14c75f284f1cec3cf542581260762a10c5a70a4a1464a105423890a042436754218f4e081c2bf541f8a26149c0eb541d8e6e4e328a4c6932291506e32985e4a833111c24954178a9a075aa0ac52903b1504e42d8886a82306ac0ec540f8a121202a06c693090a120c284940b8aba07eaa04c3ab0f41501e8ed88570eaa1a4c3c985070909501634887a6a8071aac3549198a803149424948758b3a069439b887511be1e4a9ffc6a709154ff623f92850f2521660d080d90376490442c53fb8a52084a9fcc6590e914fde20480d910b2214421653f590a210a292fc42f085a139492f53f38b0e05e438484eaa7e31c8490d53ef8a1206fa9f6c57908e94fae0608474a7d3034c10c53e7a78649f29f2c0d922414f8e04e93e1802206429efc8db034a21da9eec85b10014f6e998857ea5b71bfc96d53d98eaa1e4a9ebc5250e9d4f562bc847308da011420253d3808203429e8c4490bc94f3e224846ca79b156c3c953cb8abe1e529e4d13123b64a2694490f28a1b1434429842ca78f1bfc9125237a46e06ea9e2c01703214f0e3dd88e090b31ffc42c9120a7470ecc9d191cca78314fc929872102ca486c0dd83ed277f142421453bd801e02728c4c6ff23114eee206848ca7734b149dbd3310f114ed60d2838d037d4ece225846ea763102424053af90f222629d6c6030e994eae301868ea75311242bf53a78b224e829d2c54524914e8e46f880304014e862a285b6a73f03c4247539d8342077c0fd539b8d4e123a9ccc77d0afd4e5e2c285af03be220489881faa72b45fc0fd53938c7a220c2d748b589d218f444185ac8f7311fc36487b911694e460ad8210a71f06bc010538d8eaa1e529c5c57b09254e269698770a70f0eec8c353658a9219749b2843e919b23343b853858c561d32930c53724c14e0e223848aa70315142df537f8aba120288dc5ad223613aa9bec3ab043121ee3d9887aa6f719cc15e53798096183413153778ebe1e7a9bad19511494dce2c2936ea6cb14943a653638e9a0fb43158426a4c34dbc442924124c14d46228857ea5d715740f852638a8a49562c785b6a48b0eac8c35235881a10e28cdc53f233548360b29226a4070e4c9b151f5807600fc279405d80ba14aa8dac4012435466e2c685b6a2931cdc3c9476d8dfe19e43b6512f8e2a466a890c59b26c9445e2a09350895f0f8c25751138a9a4cf26bec58925d5232e2c19112918b166492248c38b3248d22cfc59f241923062c491f4917f1664901470f8bea1c3a45cc34b229122ce2d391209157166488b48a98b0246d2452c58b24c5228e2cc9254914317c41fa489384f635f2445c283225d07fe2cf81fe8b6716642d9433984820ce2133c23d04cd0ae611f82b887e30f8c1f843ef87c60fba240c59b090113ae26c84ea89cf136427345b18b3216c23cac59d0f29080e2cf820283f7167c0fd42018b3e08023cbc59d0f2d1e4e2ce87928f3716743cd44878b36121a242c59b090911fe2cd847e8907166c24142538476094a43ac88b10e91fde44587f68f5b22fc3d647c1917e1f0243cc8c510f11eae46287aa9123231445c4845918a21123efc8c50fbd20264628808911f2314451481f9166207a3edc8b30fb5) (q (ReplayFast.packedGroup 6 0x8d40978c9e99bb56cc1df8cdd1971346e1df8d1aab8f1bcc19c4d1b99ba346a672c3690e95326667b8c9905823392404c3bf1976572c4044d399a72094a4bcc3670e9925de4bc8977252545063009140ab67169c2d283bf077945061548d43807a097a151c2a32bbd202664c88091a6334c469fccf70782345a69cc04f191357a44054809877e56bc08081411a5e56cc68b802f077e0d14644828b009e571c03987bf1012094c16882c50bce17b42fb8d3f19ca34e46a1866d0dbe4502ae3c5a10b4e571aaf4c7c300e556ce66c83bf0b42148c2d385112b65579e36f8336abcb188c13655e39a120a1466655e1846a04d40eb55c98c3a09b2674c05b00ae0c0a66ec5a50b4e573c66dd5c9181532f665e8ce9197e09cc66d4cbdabc232f41428cdcabc309e41388cc6abbf1874aeec05b04d9570eae18cb8a1ff11ec87f55db8076027aaecc103009e01caaebc1db0f35575640395bcaba756bc65c55d18a6a30e2ae7c3af0b4a169c1d68b7cab9b161429a9548ab9716942d383bcab930ecc5b755c7836a08caae2c0512b71570e2d085a7028208d2ae0c6bd2b7f183c31b55bd80a656e2addc05304cd56e63098266ab6f014c3088266ab6b077c2c281eeab670d940eb8232ab631d3c3a5863f23f151f6297947cab5f16842d38234ab5b1cdc2979276ab5721fc40b55a98a8e16eaad3c54d0e9d56961a98fcea27b00c41f8913d0195568e03b95a1909a1f1283cc3b520f1567e2a38229249154162048497090141e611095049f5b0ca411383d69d8b14a43cf82f90f413a367468ec51f720d3483c420f841e08241ef4eb986a60d247cc4e8d9d1a3ae41a98fac9d1b0d1c1a48e8cab3b3a0477f83531ea542961a990a4a7e314fc2ca93f0ab37100423653db8b2e4f6aaccc4070d22124a21ac4350bfe00fc20255978bf64eb2acac535092e16b2ac9c15b016e0082a09c5350b6513ee24e869309f61e4c27e85070b5a504c23f44fb91ba237c42d921908fe13ec2d655918a82022c0c581d2ab1f38447ce82d120b95636329874cab1704d40a1846ea0fb22c44434d81801600640684d778c0a18243c34d759aee0a2413e82951ae935de6bb828f04ee360280cd01920c535de83e8d76a0333f441658e349c373eac80c82c51c3555d6aba8fd0ab133f1c1628e2aab0f0ddcac2c15d068555b6ac2956d1c020b1c6f5556d859255b2ac2ce2f1f960b14818558385924312ac0c007002e064aabfc1c9013555f6303825ea23714bc88d557b8fba2232abcc21d042555de25985b6aaeb38d4ab9c2c5206d55c61159192aadf182c12e556d85a23e3aab5c67322dd41268328379209155a687693d2aacf412482a834b06920d1c83a8eb129ba3e9aab2c243048e3e5aab1d1970b5d3f6e7ca8fdb05863e92ab0cfa71bea0b3c7ee555f817a19ccaaec8610afd556e1c18ff6a0fb0a0c7be4fb1854a096a7c5cf8b1f62411415f8fae9f630b0c1638f989f53005c0cc4f8ba03640241668f8a9d7b43b4a9680d09d0f3ea475e8fb106ae3a1a75ec35506a63af27d4d07d1d660d647d45559aab2379c15f8e0caab30b141608f98aaaf37f480482cb1f155556303825caaa701040cc41f78192295a0f6c1ed0aaa07da395c5950d0e1cac3c255518aa216b2aa7c3b92675553602384f8aa97011c02584f2aa93521c2d754b7898a52daaa3c3ab25d1551632186a10dd9550e2c185acaa830eac9b852d5a5aa10baa9fc55b08fd54f610b857b0a4e124aa9dc53b0b1a54de90d9537244954e6912921b02ba54de0248190a8ef0ecca3b9326aa6b196c220553384d618a2a98c803264d54be2278020901f14f4407552d80820114279533baa2e4ceaa95c26905fd4cee99d928baa2e085c10a81b1088503a694587a481c7038c0748020aa5302340408020aa4f010ca685525a45a4a3e3d0928f0f4543be25290eeaa4714dc2d7550184425402a3cc1a703be0ecca3c81fcaa4315e4236551f8a2e149c21f551d87e221143e740eb882a03ac246551baa2e0ceaa75c09729d547a68f4936eaa331cdc93b551783ce06bc10955158e1222a29c9c5812725203640683f0aa27134c0a940c783422312001c0c70005544631b80772a1f1f0c44f550d834a2312a85c1e70afd54262bc87a2aa0f1a4c3cc538f83624e3aa82c0ed0429540e0ba853303be4412a80c3b529ff03b410b53fba7f616ec28a8517245d4fee2b5856907724feca7ec3b90f4153ee0b98e80a9f30ed410b54c58cf25312946c59b251953de2a184d10b7d14362cd84090a1953d60ba8e80a60b16240d29304a9e7077c99a54f181fe08528d7c179235d080e9ee8202a9df0edc3d24859881221628ddd1bb09d553b670b82c5202553ae32d84d3087953a628b85baa9c7538ca7594e9201953ae15f82cb1c0153a61628e10a9c73e74a718f8ea9cf0afc1669030a9cb0b1c82e54e3858237aaa70c2bf05963822a6fc1590365537602394db8c16098a882c1a1220a4cd2877c06d21dd21660368858a9b3154c2d751dd8f3247742d6461b8c36186429554d78b0213aa56fc52f0a6614c456f54d58d5a123aa51c5fd2945534e86c9085069e3f42a5fd4bf0b5953463038262a68f4d1c8c251af8b0e46ba7b5c4231ed5491e39b924711b536c66d88d4d021e392aa67c4a90b614d0e2c29342a99b0eb40d388c3078d) (ReplayFast.packedGroup 6 0x5b4e94b9224ada305240a980d3092a1202b67c837232a4b4ab66d07d0d9d5b2e91490f4ad931cbc8b556c784f65712b62c58924fa05d490852a98e5e4aa2b61c75f25915b062b487a090a7214c97e405f80be09b2b5fc6050c06486ab5ec04103255aee302868ead7315a48fb56758a4a145432d9674ad6f174c3474c0d981a128c24b8c1c981b303424e8c12ad6b19b443056b381c60522b58c6792bda0b24167900aad07161cb4156af898e0fdc237408d811a0522b56c4cd02a54c061e4930103e5469e0ef91a6a86350c423756ab83e24c041e456a9812206240e8529b875a069c94d48b7899644da2e3c5c7116d5a9e26684708803100427c56a5907e0f22b51c31f07910c361868313062a28f2b50c31307915a7e06481f2a40f0c541e651f58cfa1dba1ffc3ff23ea54b4aa5804c8a7b481c0fe408387ee14f48af80830875475e8eb8770ac2b0c7c06c9614ad3b12cc2dc569b8a8e16e29fad3f511092b9e2c185ae95b72b9c25084a715b52b9e5028499140d2b865708ae70936282ab4cc3151a795a5e1df83a31ec55a5694f81f2919f22c4467569389a61bbab48c31b07991cb6396871b0bc95a3e3d787caa317462c0ff516b8a7645aab46c543081a12e421d515f87d2457ab45c7c90f7d5a2641c83caad0f47bc3cf5685897e44dab41c17923755a0615f8fd0acff1d54605567d834e4632b3dc88b00a2189a23bc8370abe48ea19cc81108ee0ce2b3cc72d0e3647ea3d9c7b3102959de25e9126aceb025c22050779f6a41dc1a68ec0ace7188c15946258c4a09b2b38c2f90925544e04a9512acdf476c3cc566d80da35cab35c04704c159a602394d0ab0f561c1b75667817a15fab32c66d0579598e1d98c2eacc30c8c1eb565f8dea1da2b2ec411011210fab2cc3b314b93d3eb2c8f4eacb7182c67756599cfa06dc6b756578eaa30bab2ac5110afd594e301860509f1594619583e0aa5f03c4a9741bd876606f2b27c33507bd5936409843cac97105424944918d4e1242b24c0b9060d591e07e8020ac8b09347e854c586565312b21c40f0c511cfe39f9480ac830edca40563f81b23082b1ec32b07b958ee1db83d8ac7307ec069849281cb1034072563784860db2b1ac60b0f1958ce211811eac6347d40e9562f86360c7c51f562d8d9e22c441d562b875e2df28ebd2ad079144168fd879e837b06940de91050fca157c8eb56298c86193c9165627857a172c131503b87d213742954fdb9fb640ec16682bf207940ee83782c72025385e70b84e51b75403e80782cf058240ea807d0670592403ab12c50f0a3a0752a1dc515287550be0d68066a0c31044a174ea9aaaa09743058784927737146db82cd1b7524e682b906109ca3aa203ec9391276008203dc07b000201f2b11c37706da1bdc1a1562181ee4442b0fc96712d20082a74c215042e15aca7453bb897a4eeab0ec217042a145c2b585b8ac3712fc2dc85130a2e12342bd8210ac331614aa4548b834a522a9d1c1a7274555fe01d957ea237160488d55a586ae5692a72c2bf29c946b60ef91acac1b1694b065609873e5822ad9c6092b6532e614f8cb8aaef163cabb5579835655e27d8c03d1f61585e2a292eea7e714cc9f948a18062228245ac52f0b0222d2ae1c53b2b8555c62a39570a7f708949fd54dd86d65372a9fc6932a7e1e5aa4ac17d292946ae3aa83b12355585690381feaa5f124424784152a5d1d062d584a3110e22c4368473f8e821cfc91691ef0f45584e24b840908fd584699c855f11ad583e10d81ab03b24794949560d89ba0fa42a6873b0a55582e1db9186ac131c8c3c356078126197ab02c5210afd46ee38491baac0714ec2c6921aac031cecad355f3876e0f7a764c4c72be53a463aa89ae9b233a1c76483471d21361e152825e9aeb15f43c548939aea36444498f85050e361aaffd51f22395626ac4902cabfb1e54afdc50b03f957e6006801b01a2066e266819aabef57d481182cd201557d615f82c720a1066e1f383eb033557ce1f383e9012a152c21d55f1898257aaaf7c3e707d6165c3458474abdb383c71182c31bfd57ae1f583e928f536466ba8d911f4209d47f554b387ce0fa4a5947f18b021fc4a3e55e9854e4b62af1c2a71a7d578629f84f2abbf06ac8f555d382fa16248c155cf8e46113e2a692ee81cb0394227848cab9712ec91a55c38b1a13caad9c4ef0809537ea6f8159000a0642a0dc6472835230629988c0a90f185c33785e4a6b71514925c73b105d1dde18b8d3c8edf1dbc2a987769a7b19f43664d398132197415a4d35a90e16c2698c5530abe492a693c3ab2a31346e202846c9a131a8434e85e499bb0a9c12f4ccd85ae18a2665c2f90565222e11e888a9977201c1294cb9826e4d6a659c13901a120261df85a50b4e0ef44044c9f848e0af42ee8020993b349c67682cd1995320e021957c9013346c40483bf068a573c66e81b51a620d941b495b31a12333465d8c9f1966040465c81350246320c64e80291a7132c66588cae996717e42fb85f31a6a11a469e4cb199660afc6584c9fabc6327a66ec3bf0b42169c1198cdc9a7f1804677c04304bd327e6668cef0516327c6414d318b42148c2d385112bc2075265dc3bf2ba5327e1df95c2901320241df95cb1a61202665d83bf2b5e327c404812f2b96327264fc809197634fc2d085a7077e)))) (q (q (ReplayFast.packedGroup 6 0x152c2c983f7101e131c1ff843b030a457c06693b2a89b0754a2681d08fc306043f083f4afcf1394387c6f30e1d3afe75f8353069a41fa75fcecb068e3afa0bfc15702fd5f9613a82871fd95f8e74097e1869a3d12befcda708464302874c6bd0d8643a2beec15b03d55f6e0ef91ecab6b090c12282aca72b077c9ca95b4afb3465444185b0afaf089cbeac09503a15f4eabd811aab4356841f8522f843a06ac39d922eafa315340ec81d500ae00ecac957cf9e260e0c7a257cd8c020982be5d42b0126454415657c989c2136c0cc5399876a0f7a86fc783273141ae86f906d0d7641aa86fc6bf0d7a437aa7cc1ab043a53e2b18c541031658c2be3c6f706795f160d59500af8706ac8f2821102a2079c94947198b2a1cac38c8784acd70dacb3557c1809e00940818076af7f17a430884250d8218dabdec5eb2f5a222abddc84510215db624f978eab1f563cbb657b989fe14242165649ac920af2957c541255d5ede33a82bcaf17127cbc548d58eaa0ec40ef853d0792142c46a57b590ae476c24157358e7a1ce42f291992e695eceaf08730af630d6cbd5833f002e589a7ddcf9b1f7609f47bf57af9d120d447df558faf5e563c1658e2eaf5f0b441668e10aedb3f2cbb6958e870f1cdc1c357019a121b9ab0dc1730b3d554642b91312e0148d625892349dcf3b9c85683531fc115860ad81908a0f136c26f87308a031294aa8447d8a0211f42b04483890a120c28393cc8f3703bcb0d82230ace15ac24685270421121e10081ff0a12142c2ae855f090e4a143cd570391025c0abd6c811108a0fc2bd5c009000e0af42ed833eaf5300942f497a788460fc261dc1012e4e30ec2538c4ea5330ebc94c91d2af4b0eb40d397a383be14f2bd0c4d527014ad695a81e72c1d5e7e39d9432af3b0c7c44494ce91af14c446b579b87620e5c1e35799875647b2bcbc5850b5d5e560ba859e8a0b0ec42825639833a149cb1c56f181fa5bc2b61c73b28e547c68f896c28ca31944322922c8a0b476c8988504af27131432b868b0dc95e466058693180d5c0e10081ff09fe5c0ab87c85722625c3abc7c5830b615c3606c913110ae4dfc1d587a50d225c328dac7250a7e46d2830c08920c15e361d6962aac37088cb0d52cb876e4b2aa6bc52f29ad5c76297971caceb134cb3a53c18b2a4f0292fc53924bd508e25094229d7b136c75e51ab8b0646aa4bbc09312ed559e1a29566a7cb126c9f244af805612babc5c4a9094a316ab5dd6bb08dd590639d9640a80350043d257898dda116c37344818a6a129406c8480af0f1c8427857858cba10fabbec3610dee1cc29ebc51327ad5d060d39740a817036424f977d0b620eac44087a72262215c348940aaf070e241e356a5ad4a2232bc0c4a91a6912062048480aeff127c9bf450583fe08042af8504a8271294a09577d893e16c49bf8880aef7191420784388d5b1ab4249577982f2446abbbc6890ddd448624f80d90a6a228c20488810902215c89054cd87125332b4cc49d2d312326464883691ab235441a5775a262476c3cb87990abe57eabb9c6912e4553668ed922091870ec441a883d1186476c90c94d90a095dc63aa976f871247123a0c6310e8158862099620aedb0b3c6f5576b8e7a1d3abb4c70923e95d9e08385b0a377160c29791baaecb1804bb1c04704c55d8613582b2aebf19143a7575da48606eabadc66d0d1d5cee277973a8803536c2008262aeb30fac1f38474aeaf1d543b95273a4e606fabaac6ff23095d4e27084df067d5d4635797228c5b18b443d45c78b8e1c2aba7c7990a0e54faba6c53707225332ba5c06926c95d2688682e92e095bc6223964a986f30dcb788c3c986f128c61b573980d65ce2ba3c4a928b95d1690c88032a46155499a57438a6e06841d987372a9234c42aa9100ae831cdc880573f8a7e489ab9ec65708795cee9d58474a40701c49015739872606fab9bc60908d95cd63258748a6ff215c89880d9040207fc284937eae67068410057318a6e2b9a072c4bd01c95cbe326972eaa3f152ca8f81d6ae5f19042f240bf889602faa41c4dd29055cb625485b2acdf59bc4405727ae4e297c2548c3cae5711d4238844709ad5ca67cb8fdd059237d2b93c4a509462992b92c583230958de1249636ae4703c4b90c4b72e3f111c24747e18fc22122b8ec58109cd5c6e27084df06855c6633e8772ae2f026488f571580d2075a952c5a32549503e24f80d910ae44c42af855b281d5c2e20184f2a81b0364a06564781ee591aa05d70b28155c4e1f89711908a2262a05c49f28155c3e06c970da8165c2e2848484ae130c5c368570780de10b2b82c44709625122aa8c06d02391206400913110b62204aa88480ae0715542d6570181b2503aa3dc447096a51ea941c59725054fd624b93f52b295bc625196f0ad670c94b5956ff8b0a4454ada4c37893a30da936c51d035a49b2b7ec24d1f81505628a9414adf71a4c59556f982ea13aab7bc0c103d95bd60ba9342ade7002c00e8190ade3125c62256ef8012173419f56ed858e3c6ab75d1c72d9f5b3c1e355b3809256cab74c31507915b9e1688f32adc3128cb7056e5894616ca327c2b3055a193c13156e38c1a1012b70c88128255b7e4198816adbb513c41e56db87622c9ab6cc04704b55b5e87d878cadab35cc77f82751e250ffe2a5818b07fd) (q (ReplayFast.packedGroup 6 0x62bc137829b1e02184431a8897228a56ec72498bf8242512ac57c03d314e3c8c33b825b1e3a0d6c1b28f171cde3c6427288b922a5228673e8eeb22823c7c2f4803d0cf23ec46c382a50c1618347918f1d30d262b46e7835b06ca2282c34c1371f560342a29c77b0f02514a937c2a124dd571e308805130d145ce0ab95c69e8302bc8b94f0f80f201ec02781012896392273ec2c71e4935be77882c71e311ea6ab794dd0c16536ca36826f0046012c01e98bf314a35bca24829931823c8473e8f69315e3d3c787823f01560f8c02880790f7a1ea40ab913b1e8163061648e6f1e3a3c7c78c8f0108465ea40db8051109a1f1403c58bf84de36d4c518ddd1bb23514a2482990be2376c6e68dd5084601440db95a100f162b6c568dd6addb5bb47ae58bd8c2261a2450ce6f1e2e3c6427288b9114135be6b782c91ac1361e01e8d86b1773c941628efeb1733c6c1628ef2b16f176c39858b5ab5618e2c59c7bd3163451444558358c2260d2c57cf7108463da2c56cf5d05923c6ac55d8ab1b9e0afc6e558ab85960b0477558a9ae2218eac53c36729b56296c5282cf05923c52c52cf2105823ccac51cdd11bba0b0c6e758a18126440ac4fc3c71072490490957b99072214492097b92501627607988b2918b0e5c462589b8cee13dac4cc53f24495dd61d8977489072014470880110b603643498482aa9b012caa65503875a0e44a815897a71e14aac4ac32f01260522c49c40909361212a6cd4d928f962460ef853d0792142c41a883723b646549698794a79b4f34b0958718b0a03241899870b11f05d4274588d87624ba2b37d66f2395622e116912ab1130594c4258878b125be2466c86d0abe2332967d2cf037154262af81f2a8035424a0040c381861ea442183f4b10b1ca4b9f5883813a36aac40c58f096611ba0f7c58902ea07bac3cc65d30d5612639d9168a35b08948c951ab89364ec2429c62b10a54606955922491ab077c8d541ff8b160ec40ef88d5309246b4c3c810506ae46040ff54458a8e16442db872127e24c643a4873d0bfe116ca22587fa262516ac3ec229235161ee2a692b4b0f3077c1d881f30fde44c48ed945b0a164e32b4ad695230961de19483dea6070c3c98158758122075ac39c729255d61c6be985b0ad5f5c5408e530d8356087c986482f876e15344175689a4825a229abc54926ad020ec37857b0ad6131c40796af07fe056c2b080cd01064aaac37c57b0ad6131c1fd80cf08dd61b60ef947f266961ae2a48440acd7182cb3544318a5610c40ec56c18e765b0489557a78bd65e9a28fc51f0a26149c28c861b055610c432f586984ce56ac31a50dd9b5e439c21190dc9a9300ac6a458678b260fdc2365865877603fc3d385790afa124c2938218a23b026488e58638352060c8f5532ba65616bac30c0bd2abb19b4aae585f873e1cbc8cd960330bb116c3c351e1a3c2472ac2dc53723962214920948ab0b3040c0dd585789e2135aa50c39f2c121d241f08679294161560b2916ab0a70aac0e8430d861a614c5df83171471614e187831114c961466e881031ac5613e0d6805cb09b09dc841584bb0963bb27c4c2c91f115ade2e496b6b0973c541628dd0a4db06a493658498762077c3aa91c729cf142c8c654e58a7e101287bd4e521ee430c35a90c4a9cb431c86686c121a13f2e09d812504213e767ce94e729ca40327cecf9d1f960b0c7c75847a64e1fee06487faa723427c7e88273200504ae0d581d92c1e04ac9c8584583d20842c21c59721d961060048342a6a70a2c13f8f80a13b3b049a9909ca8930a9c92b469b8d365122101c40909360364101583fab4e17f4227564d8712463a449c4d30cae593444952ed8b124bb2c1ec21f0b7d60ee2a69466b07316148c158378db2605ac1ad7110c7160ce29b9276ad3b163cb4e58318b165c62c17c393213d58f61da963cb05b15142c8839f3057582439198010c315f46be88216b05308948d4561b8b16586ac13d0a3079e415295dc54d257560961c89214b0475b741e4544f89fa513ac10c88123b6474ac0fc6ff267d4c3698695a8b03b1d54c07581b872e05ccc0cc737075e5baac0bd19f0eca509ac0ac6ff2c2d604e1d1909e872b0e54b485811876e4d6aa01c73b28064ddaa6cd7b511014f2ea6c941c918720d446188bf23b613f49e546198f121d243a586192661603e1c891c4b01b4354c05cfd12e6f0b1c81b53d589921a2c2c8878b0f0e4f542bc9736b01314dca45580785d20862c02d1c12ead600e34485e4a7eb14d420493f4b0031c9cbffc5fb0e914936109924d04315ff639d87a4aff711a427c47118bea1c42bfcc6510f4d57562ff8404a297107c1f845bf8a8e16fa388c4e507e6452c38847b189ca1ec41f944ad8d6e11ec2564751869a0d4477e470d8ba6197a032c7510e19018e032826d00c614aa841d5d504a53f3e06880b104213eae0078007013d3ad675a8e8b1f9e0d447d54eb5a1063ad41a78ed6a1070d641a6908280675fe401980371d9d5fe674580351f895fde09b97f58072449240dc0dd0fa6206abf9c00704bd5fc62f68252afdf09cc12952138722484a100c1a704015fb626885438a8616dabf5c2292b514a0629c9280810f152c8af8021010e10eaa78c3b529e104b60d581d92c1e04b4bf4c1e704214ece11595a88f3712fc3cd43ff812a) (ReplayFast.packedGroup 6 0x107402d823f104e32b46578eed1b96357477a854b00820344a258461001e005c7d58e47013a09bc14f8053039a1844133881110f20d741b49453074d0d7677e921b0de606641ae8eee904f011ca6e8365104e37446b18f2f02720344230800f002e02740cc81cd2435209e1b294dd008e3ec46a28d6b0a960344230801703320644136c5412435016e0e2842308323d8c03282c9058639f41368e6b1aa239d46da8e71054a00f47d88137013e0d6c02d8e7306f639b23f1c37b053d09b673e806504da07141648dcb083a108c1618eed0a96357420c862b00720344007809d0f5350ecad3426d8cf209b43d4936a8c6b1ccc439463390522ada136c1c5084610647b1806505920b0c1b3826d1e6a35c41f98dde84db0714211841900ca0b24161826d1ace3ca46ea83f3854a00f4c34426d89ca3d8c1ad8035038a107421184190be2019416483f30c6609b46e946338086152c2e28d65054a027c05181ad23d5171627280350be209b22a5c137027e35aa1f9c4e5006a17c403282c31e4e09b645c83f4838b3d8c03282c9058639f42e281c51dda37440219147314e0d141b28f350fc639c20e2c5c51ec60194331823f038a09b402191472cb6097c1a2836506b617241f995dd0a9618cc7a1837b1ea118ce2f883e30fc639cc73a86f30c220a049d743f3838a3d8c2e2826d228e0d6c1b283452cb60fcc6b386331ae10fce0e28f630b8a09b48a38365068a596c1f988490a950fce2e281c504da596c7b1914706b60b7c1f98f651e860de47a843f38b8a0714136965b1ec6451c1a2836506b618d42f8863307e63ce44218639904e45ca31ace7f0c6639d2136c0651ec617140e285f1059219e431a87a904b63ec412e8ddf000a011c6a285c91b6a0fcc4219145111609b46e64635868a0d941b38db50fc6377a319c7e31aa239cc37986348a9739b43f18f10838b39f42e280650592372c31c8ee9195e32b42f882e31df618cc1f88023005600d46ae8e6b026e016c65c809f038a152c31246338c1e1ad442586328c7339f431c88491ab918e631c8e7d00ca0b246e581371de20b246e580390c220a046a691352896391a31cc6111cfa01941648dcb0be2008c0158d5d026e512c7238d6f050218e22e2c5f100ca0b2473e826f0b8a008c0158aa7053e184445d8dcb1aba04dca2586391c8d22ee553829f0c2209bc2f882c905860a9431c88ba954f09bc2f882c905863bb46b1829b154e3c0c3088639b16a44d22e2cf6300ca0b241618e7d0c7217143088d5f1dda374478180430536629c7948d631e6a18d41a28357069651b47388d611e4d357e31c86110b8a3d8c03282c91cfa0a7c6af82991e0e373402198a71e2218d41a28357069651b47368f051ac317346bd4d5f9cfa18e4308860f1abd18e62f8971304de17c431c4d5f9dd20b8c77d429f853e357c14c8d5c853f0a7c1528ee89a9b17c4bd64beb807204dca254aa79dda3744725803d317d22ee6ae8d631a8a35340218f409143227c31c4849884600acbde47e3806a17c41f987110f62212c33e85c50c67227c31946358be200ac14b83f11092212c45d889f0e1619f431d40659e3218d478e85f100ca106473e8eeb0cf222845538f231e361f8c12d825d008e00f43008e6f1ac257fc78f8357052e06dc5504aa78f52182c3f1825f008662b2450cf1b04de18d478e85f100ca106473e8eeb0fc62284a248fb105323c7c6b08f010c222a9a450ce7d1dd618d478e85f100ca10643f1826f0cf2629478a98a30086629c791946d0c023c7c361863b113221141f98e6f0302358404c84f103290fce01a83f28fc71f8c1b280351cdd18d673e8eeb0c1a012c33b82631e3222846b0829b0c6a3c02450cf191cfa3bac025860d0cee09bc03284190cf222847808299053a629478a8f1f31461b0c78d863b22a2227c73787c3004e06dc78748a19cfa3bac025860d04c618d61bd8f1706b63c6a032ce7d1dd6019445082991e023c6431a8f1d0c1a2fac8a88f1a97d7012c306826317d65cfc2024beb86c20dec78b463580ca39f477588a1054e3c7c14c8f010c2218d42f4826f1ac2108c553c639113221140c047e386ca0d9c7378f230fc60fca450c0651cfa3bac33c86771e3a17c44508f1f0c02512469f825f315a011c1b38e6f1e461f8c8a948a19cfa3bac450804704b60d9478d48a18c6a358473e8eeb0cee3c74211802b0be219e473788a1315a373cbd48aa700121f8cab7825d1e4617342728beb06a20cfc78b4beb97d6164caa647e386ce1f8a553c6771e3a096cc5387e39e4613943f148a18cee3c742f880432cb6096c79184e507e63c6c3f1c35b1e2e22e478c40658c6a358473e8eeb0cf2629478a98a300863c6c0328d3f0cee096c78f8f1d06ca108c14a8e6f1e3207440db8aa680cb39f47758f151e3618d46b0826f00ca4544300860d1e3e3c7421186c3080362a40c0c02b2f4d019673e8eeb0cf26294c5180431e36629c79185ef0c6a3584737802711423c74b71846709c610041a2835b1e2e3c640ab86f3036e060403287e29143009c1378e7d1dd619e4c5298a300863c6cc538f230bde1394450884d0f8a3c640db88b91e1e3c5c211835b1e3e3926300946c914339f47758679314a628c0218f1b314e454c79146359cfa3bac33c803d22823c7c2f488a1314a3c54c5186c31e36))) (q (ReplayFast.packedGroup 6 0xd3cbd7577784423752a77c73b29dd587e10e8dd4a85b50b4a2d495d87ce003400f801b002a25749f8961e80fb01f449f858b0b125dda03ec58300f957ce11385d70b9e580432f832f2be5600619495f2afa70b9c3d057cd8afa1e12bdec3b52af15ea62a297a7845a4922bcac5450b421cec6b155efabf257babbfc709238545ce1119248a1b7086c8b949f78d26436a489d5950b62244c24a849d2966246a03ec5850b0201f24f2c3e713ca4fc44fb577d89a652ca7b5cf6b1ee95dde1f389f127e2278a03ec3e7001a007c00d801500fa4fc44a3574f87ce003400f95c32c065ce63948190a423077c90892e4ad0714ccb41571382ea484a27bc53f09ed5c0e0d5960c9f7f0ebca8c4f438e5215047a14d919d0e36441a4834d1f7d5bf62d0854520755bb6b768ef2adc70ee41ed5689876a0884c3b539984424e62b27c1751db157fe2989338abd315d42b7852aa66714d499955ab819e023c0a94c6794e22e7c06c8c669bff37a46ff82c71c454fa6be985ac9aeb15ac6ba411983e604640ee93e8aa97552cbe6554d8b2a486a787c1a11e1d542e3849778a94316442db41c58cc20712a48c66b243d520e023836504b551c62a28746a887472c0b99442a8d7182cbbe545386b6589aa12c2f107b14fde0828e68a7c71c8ca504d45820a35129eece0f1bd20afc6ff529d831a4a72414c82927730f9c9f853af95ce13f49c6476d8e921db43735399873e4e62414c53f10514e66391960907c260043a48dcf065e4bce66e92d9a5e64b6292dc38b2df9018e2d380ed20f2540419492430aee07a428b852900c6174c31182bd0609490e076907906520bfc18381e926f53fb61428feca467186c3a65173835662828acc5972549441e24e869329b1413e11191a8a09b008407998449feb14ec9334ff38996466a7f4c31f075e3cbc9194fe5877a5e347b34fb981fe4e6a7cfc273209d171ec43988f0bea171a7c1c57b08d93dce1c891e089ef1ca427b4f658cf24faa218c4310e993d2e1c4979c9e87063427b4f3f831a6212416c1a7105a0e1a796c4a11e593cf62a295769e73151411291b89e631ca48b54f2fa3b6215c34984a12e9d3cb61d88f229e5306ac07682109e471a4c24180d9090d3c7e43887bb24253c7617483de9e37088cbd04f1988121a4c06c93dd28c9135626a93a69e2f14e492d4f158b1e4eca788d54b29b53c3e29c8f0d80da4fda785c24504860aba782c39126093c0e0ef88c09e03077c9a1917f03f93bee270950a9deb033caea4eeba866196419397350d021a743734ee98b2e441a73ec2bb060539ee25a84709973161c65c4e6f9e1a0a34774448181b21204bbf97028c7f1cf431f874e9cdb0d9cab74e478e7a1ce47234e4b9c9641347f982711f71392e7258f9f04f23e0a725c273050a3fa2723c6ef28d61bb26edd20f0375375619593988bdf165426d93f10e42494c3a4917907ce17fc02496f30a421cf439c85610bca4cc42f74cddab0a0d0c1bb800919b9374eaf4836e9b9f1d848ac4dcd8e4652426b7c7231add35de01d93e29ae3165429f872124c935bea4883e09adb089c9484d65844e5092326c64d2eed358e00a801f036640ea6b0c53f0e9d357e0d283912d124a026aec73b0a9219443a74d4d9fea0a247f24cb98a6213aa55bd3531b052a9e113964e9177131c23948b98e765ff4a3887a0913b1cecc0b95a6905f1cec41748918a6e20c60d2973890534fc439085951aee4ee2413c217042a14a42be94fc9037006c00f81eb29051f8eaaa956f0f0d1f862c497948e17125437646398e2a47ba319d243242517be3358784873b17ec369868e853f013c21180772a1e18ea032c0ad08f6206c15c405b9cfa3bfc02d806505920b0c319829f1e5a37641aec043314e578c3a4429f8c66019416482c31cfa1834025867722a2098cc53834506b60a7c6e88f291e6a39c4793845d1e5e0d74798829d07390d762f7826f0d820d746b1829b073b0dec781435d8de610940db863b1132227444888310e160e743b59174853f012c306826306b619dc1648299053e0d7422e8dd51ba60dec6e6435d9e963cf41bd8f0a853f19dc14c82a70c1a012c131835b053e3cfc7a6837b1e190a7e33b82990c1a361c025826306b60d1413798a722a21b041ae829f1cda3c4478284250c7618e444b435d84de0d746b387e31ac90d761ae97be8c67016c03282c30cf262b47ab8f2b1e8e183433b8d8728da09bc15382991ad23d6c784805108ba3d6421297bf113e1f0c1bd8f3b06be39dc2e2c1b7004e01e20e6c6110399152e307863706bb62c444b41cd8c6e56ac89a41c58d6e184c23d80dd0d2e20cc3ea405b9cfa3bfc0e2805b1ec6019416482c306ba3cc46ed8f4d039a45441b285cd228e0a647868d7b06f63cfa0e6c043314e3dcc7a6802b00d20fb473d81d1036e0d5c27281cd1e7e0d6c31941cd89ca17c40e6435d838a00ac7b185f100ca0b2416186790c0245442a598a31baa36d4a2481b7068a0d9c1ad8ddf06ba374a2a5c60122a200ac2f880431a7e51b4c5382a7068a0d6c7948e711e6a3c9c0db835d89ca07360ab87e0838b016c7b1806505920b0c0e281cd1ac63514af18d6c839b450401e8f311e9a629c7d88f7306ca0d6c73d85c51e7d071673e8efe80b73d8c2f883ed07c601941648663058639f40e284190846) (q (ReplayFast.packedGroup 6 0x3c360d08f0ca373077cb4f5075863e4a6c1e58555107a41a690c94ce9fd706acac8933a9f77494c0b28fa1834e3c027cfc039289532ce01c80b319653e16736989a9b970b341678dca9eff164cb854f7da0d241d26f4d1b909ad0fee7de82cf1bd1083e1fd856b076a085410982db041d1ec62fa87b09a9b35347cf8fbb04f20a047d04d4d9efa3534142828d1fd53df67bf8f7d05263e127cfc27104ee3e7a1fdc3fb076a091ca8b8dbf193e005407c928a87f7490c1fd826f017a001c15e866d08ea19dc01f96d4a4870fec05983b52486034401c80432da953a66cc82751f8143862cb83a69faf172cc5b4dbf848e001c00d80b9251536f612e825b0b96001c15e4b0b9b7e371c1a58dbc87f70fec1da82db07bd0fee1da9517017a169c10a82170ad607742bb857d03d25ad428b81ab0362557c64f830706520c8c19594e907f654b4022803908da12548c886ff17662a8c7a7867d1fae2c3c5868b0b073e446c0bc8b009faf23045d743fb817a149c249847309ae0fec23a4e399c7243841688fd6916f22dc2c7934f1a3554163579864a8030eec35780ff28014e2e35781ab077603fcc3282190a4a4e2aa6cc22309965872a61c53524ed4f9e292986aa79b153410e9410a727066401081ad222d4dde2c9973a90b3126c42c4f238a2a4dda08dc0c902353b2690d836b09e53a460ba939293ef06acc6249978a5249320cdc19b132e254a4cdc22d2f41265e4fb8e910a8a266c4ca89311e2a2434ba7899f0a6605d42c7988b0b6e23d424a88592212265a73cc5330b121ff431e98152df135462508f2293ef0efc748819b13360eb46a883bd292626dc4cd85dd0bae269c35889f69aa315142d0873b1ac661dc49889af03be43e42c59131230620d40b293cd075a585497a88f512e227a6114942a931b161cbbf492187661cdcaeb932691cb4c9c3fe919525d9120e25084828337066c4d193cd24ba087cba78ec91aa2266c4c689210d2627a452a88e511d20ebc39b8391034a4f9c3cc49e9843e4d14486498dae9e1cecb7e88f5126224344cf819d063e0e4473c83cc92435d3c481894913d2248418f898d0a6652ce1c887e92425503e1dd96c0a79b524c4d3534587223fa2764ce911e722652748c19b134535460cd8d509cf3530c41c4d51b162268a4b6c549087d1db632c876c92271cdc764477582ca5c520cdc19b133623d424f87751aa2265c73c88852482244c48685370a920f9c1f481a5112225c432e843f00d206ec0b298cf133e05d449849139336066c47a8775134e127c73c888110ae44c41f3891327e2165c4cf896d136e1a4ca068f2f29b2254c1d580d30356085c10e83af132925b62d4807d0f22169439d97030ebe502c4b649139262127c73c888112264d1444149139d22503c48989b6a68b26bc8e098309cf30f9ca3e899f27e25e3c4d74d518b52269c4cd88f50832135c73c890d1aa22204a094d518812127c42b9345090a541434995f30aa226dc4ca8d5112254d168ed885701a603644a9970329f226dca9f89949ecb047435e84849cf3106447a849f001a00540da806d31051dd60cd899b154e265c3ba89309aa3354444080d9224214140ce960d136d354624f83e72eda4f32553c4c529651dd647a849f0b52003400f8015083210243ba8995154e2434b9c809d047201b40c9899f02ea3542553c5851146221442888832382220489885351cf21bfc5534e79abde26bc99f89b721f2244eb8189528eeb1614451888510a2220c8e091950a6a102424f83e707d6244c4868aa70dfe39e40b2911b133e4fc42c989af25a607b47b287749cf31614451888510a222048988535093e39e497e862b2c02569c4db943b264e08744a94e798a9a01a403781d712e214a4a194aa78e924fe4315970712e1244e2c288a3110a214429a849f036a01b4b9c92fd133e18ac0ba93452235066e4cd800d003e066c4868aa712265df4266899712625ce424b93730326267c4418175232a39e49a1822112a5244e0cd890d1336003400f89a7093a244c4cb84c712625ce40c9899f02ea3b82489c91312614f36a3e89af27e2267a489c99b154e269caf9819b121a161448997391102220c4cf8857232a05d49e655f38d221a4ca7789b6a79b4bacb094aa7954e2652764c69327992a9e498819b121a0e440d297392976267a0cdc5a913363b244cb84090a6a125c498807d154e26542d688812262215c8ed90f912a65c0c4db91d32a7e26bc0cd89a6954f16a403e89311d92266c4cb84970a6a16b4440913131a626dcb81960d2be62a9c4a9819d31ab0eaca2d58d38a6a125c2d6888122624c9cbe28952aa7f0ebca9f58d18c624bf2b9cc3e7001a007c29f859324365ce4c67c5932bc1633611383deb1970e44a5d57af8a6e18ca489d1cb122526360b997af13194dd69ba8882b1930c7cbd252b18b0a4ac2c5ad1b10ee525b6c5a896cb18f0ee4abc54ff843606aca7f5295843606ac94a54ff877653fac62c21b29fd630e26b9430b1830f9c006801f2b86580c3978190b17f3f7471f82c5207d62d63af881ab163088c9d258af85823782c56d03720c60b0c86a58a9ab865374b0158778b4a16443af92bf103561a603698690a9226eac34c3e707d201a403697851375519e2a49466af5f0f9c0b2817509ee27a2743d241301136466c88e870696) (ReplayFast.packedGroup 6 0x6ac2a6821b149e12a42d8888323821dc437f8709180646d491985e4a0d30ff44c4985b15813dce3b291bb07725ff47b988271ece0cf417d97ce9ee748bc1fe879d0ea615a411090690dfe1c247b996f3313226727b9c79d0ea60ff4917822120d21c2437f83b92ffa16a4359857d289e06545638a5502e612a47b98ee109125262834c58b0ee2510c4689069140146ee4a98951105e1e741fe858b0ea62a3c0b9944323761bfca278b74a94f2b249fd8a8e87fb0ff4a538a79126224b441743fd87fa529e4c48b18a8af128c901544f8e7645e27b9c19b1ee63b821fec73b28e60edc1fe819b164224b49ad43fd876e5ff439d94732c822c4c0da879d125a2c8c58e83fd093a542c58f43fd8a7e1aac0cd873b0eca15f42b485a523f644bc1fe92248f3b1d7c3ce8b24a71b5afc74386e6a5d71d94bfe96012bae521a743c5ff0bfa486a3cec79d29de4baa3cec79d0ebe3a1c56653738afa15a429f91790e9e185c897479da5d61d943af857d0ad2169422796012bae185c398879d266e26ac897533787ce58340e195e08f3b1e743af92e6a5d726243af8c089d0f1d7c7438c2d0ebe26ac4d7879d26b50ff62e485750ad254dc90d801102b20ff4a2c4e87a5d61a94357875f183e30c424e93731d0e2212975c75f17b14b9e1d383da98fb161445149898ebe31f44c48bd89ee7357426b498b82ca4baa4c4c56918fa26244c58765067a1d7c1df83a3210a35045ea85831ee60eec85b89f714822f5c1bc979c9ee753244c54d41843e56a24c5cd4118fa2c4c3a9898a9a8331f45ae498b83be162cbd290f90ffa46548e081f3059e1dca4c4cc7d131215a43a9857d13162c4c5588f7317a9262e1df83ab075a2c4c5ae8ab117aa162c1c881a5249a472ca5d8517035e220c5e994a72a6d26262b4912b0eca0cf463e875f077e0e8c4c490851316088c1dd97fd216e290418f906305c60e0c8014d3785ba40da4c5c5690a8a16dc69b912a931315142b4912b18fa3504a648989131646261dd935a9a8316dc69bc3bf266d34ce1198f629a17082c6854d0d8e761514b0b85fd0e9d342e842909f19c30d2476c420b8e761d943b385750ad216940ca96f30a7e33848bc87250bca1d3c30d88b90416537a682d29303a533fe392916a99c3007c00683e703225782464c8c924fd33462c587530ad246548e081f123121dc2667c765067932ae3a795a70a8a08ca64dc61b082d31f63af8389077e604a4bcc093064a0ad232ad5fb27190a7e1e391c7289e20f2144c19528ad00b601682cb19ad00b667f82c119c6146428d865512f200b463e8c86805b25e432a828919fe0b0467185190a36321c33b8ca51a52348c303971b1a3a00b435e825f0c5200f41768c7f1936043c14f4c87859e3492642cca91a7613946994c7daa665c6a4bcc50f12f2195606085730aca1954c1f84748cab0b0467180c10ae61594b8d86550c861b7433b846e8cab0b0467194970ed619b4300824709be137426d8d2d2f620d9cb32800704be195489f8cab005a34dc6a095f31a090a26144827104f23314144827d04f609e463e91411a190a2667082c119c63214144861d19a2091c26f84dd25cd0a266428c87050a0a246864c87999e0a4c6624c8584de321caee82c119c6321cb8d826f1a1619dcbd58c849a170b046718c872e3609bc14886772f56342ac1fc57309b6159489f843308e55c6e12384df09ba19b430385e4990f18746438291052a3432643c61d2e36321c1498c7cae3717241378d42a5cf19b49734d1984fa56da67fcd150582338c17982c119c65c6cc1f84df06f60df468c97b119fd60fe1778ce0ae370b046718673048e60fcb8d837319a2137c26e877f0c0634249d5583f85963322bf3c5750a361e7abd5c0c10aca0fb42b9847499bf0dec66f57a1ae2218da4bcc51b12f15dfe26d84e10a3a143c0cc81d6aefb0a9c3a6573b8c161d32b97c5ed04ee184431b57158bf61b7432f570b809e042403b57078a36143c3a656fd80825f22283c77f0a0d5be60e48196adcb15cc26d856528615b5626d84e12d79595665281b718fd58762879654991309d40148353036e3224bf756138216584a0e2c107038957b630995bd2b4b5b7c34b509d902a1f4c06e505d858638048a88db8a01b417470882c920193e4eb5895ed0582408a703d6b120a137c66f882cb059e0b047c94df19bc637c415f8e069bc70b0c1668de299a30b2c1678cd08a0f180c28345058a0a220276bd09d2b4a3a2c1aa8ed6ac2b00940888076838b014c0e25613a296107c42388630959071605481c49c2f05740c94e139c2e384a9eed3dd2c263e6c1608f8cac270b2c162900a918762acc25411b862e046a388c3b11185140e01a871088fb140c23e554f8442553aaf9c3512fcd576601295d89d2314bc74855ab898e56aa42cc53910b1120624d8480904f0ee441355f1844e6252af5c533311d47c6af791f0a29717c48a555d78e7660faa9fc5f92a7d514e1ad9452a8e31ceca38439d8cce0e726a4c0691a911a6e2999886889b113434d435b86b65eaa8dac59323695646af5819aa81b57c40cd53c18a724f02001c3e300052b86250940c95b72b6c570555f8a6a5b92a9fc03707e94a163c99285312550b6b9784c50dd211b41fc8d089ac317242ea873d0c8e3584398529b898a4762921c5852859))))) (q (q (q (ReplayFast.packedGroup 6 0xe647445499a1560b347e0548f8c1651b2a34d567204e0afc16182c11f8242aca938e24a8a30a7492b544f9c6e2c9a9f7c03d04b54f9e19e833b0bb6005c15e53e18c021d222b1c5630ade1e128c9d00b06a63a641638eaca01757d48054f719d423a641668e829ed31a9ca474f4d8616558416682cb1c7d3c1e7b88f69083a3db20afc01102be516277bcf7707aa41c2737cef71cde3c1a77bd1931e9a09cc77b519384ee0a047784f239e46464a9e2c1d50352588a3fbc8d10fee07b29d7c0471af61734130538992e22ed29bec73b03fa1e829b4c227011607429b2c5930a7e486a99ac21d03565f449b6497196ae4cd458181df176225c44b7923d176e1cec9b2917d175e4df45d9979926d14df629781df247a2edcbcb91ed11060eac8e087a10ea660c29b2c1df247a2edc99cc73b03fa51a299ad33516062ec40ef858b175a0eb48c1816523da62145d7533597462c0cb268baca65f164ca28531f844e024c19797cb055a180415952eb867a5f1c37c9318a5cf477c32b93e6a45f0cd4b56403f8af615ac06784b701de11bc01f814aa377032498151af888e4cba8cfd2d30ee5422604b9364a0ef095445950398b0a5a7cb50987103ba034c9be4fa39f46505a808c1d71f4707440d582349c2b37c47d19011058a38527f0d1db24324eba7e9ce1f1f660b1480f4f91868e0d2c7f04e3787a2461a701d8a5314537b671b8e031f220b246f64e0385a20b1c7014e379c6e3f4c1629038a0a737fc16482d11f19411e8299077208e0d1c7d2507786aa0d2c7cc5053a0a63e6c1a790409c8f4fe41988e470e9d41a6a0d87489fab162c9c44f73843e577a7b2c54d263d10a629c885124824fbc2144f0d807e5b92770c2831d811bf638986fc9da7165c2394ec1804a59ea743c05b1bba3c841628ef89cf3164c9524d618c020a9c32f4d0b8b2e11ba667c19b2a4a1ac2655c5852fb207b24c4c5790ad2566a074c7650ece47ec0744801b04e3f541a390888603091412383008f3b1fbc27f987e8ca300149f0447d895211f2304cfc106923eca23ec58b0b62334444143fd8a5e4ce2105c007278907f64c4820b132a1d944c881fd180e467c39d83fd179a1d7c1d18d5d2b4e1d3c3a48bff158214fc2a286ff0e6205cc6018195180a18247698ecf083a5de2105c1fd07fa1e742be85a5041659044d389a508fa30ac3288b790772631c565873b2ffa4dcc8d78c248ca326944d38651105e2b2a328c73b03be26944d385a50a6e586c99c83ab184a4dccbfe447d83fa59044d289a704160ff43ce856927f64ecc5bc8acb1d82586a105c1fd2c822f5a0fec9890eca15a439d81fd179a25f44bf820b16ba0ee4bfe847d0a7e342a23ec1fd13122f341058b5d27f62f541fe922f1562472c44388b107725ff4348873b0d662f4c0ca8e9102ea3a0437f8221148212a4770847d063a2e8ca00946709ad11f69b586ce841726240fe8bcd0e761e741fe858b0ad2077c10593b30a8a622c5588a41034211f46558bd328e639e4a328bd088fb15a49d98ab10b6e077c3a9933510021f6c42d87fd034212542619577179e2f4429c806d0406036423e8f651e19082e1fe81df03fa25fc4be879d0b162f541058cab25d24dc455891312c02220432885ab179d32ae4bf897d0ad21cec29f8e870eca0eac8fd97fc84170ff40fe8bd503be25fc4be8bd321ea22044419131232a550497592b1156107f61fe879d1312082c0fe8cab1806333ca4a8c04999f3dcc560854d03be1cec2b485b72fd6125452795ff25da2ffc3f784b92e1a3002655c9890f3a0ff410581fd1ee62b042a6875f074607e48348569225626244ca87650ece264439d854d1d0e1794667875f074615d42d2961719564bc46b0954b03862eb41c59076a0d326440ef81f90b1630147b18cd1046a220c2d583ff17fd3dce0ef961b114a0eac3f9886d27e6300c29f899513221cec3b285692ffa342e74391fa83fb0ff410581df0f3a15a40fe93b30a8a342cb0d93710ffa46549768cd1158d342e3ce83fd0e76082c2b481fd2766622c2a285b7092a342c0fc97951d830eac9ad4d0b83be242c47988a50fde5c34a39899883fb0ff410581df0f3a162c3af8d0b134252544ce853f19a21ff444191cb15ce16c448584ff095207f447983ab044e4b9a685c73b1a1651cc0cd4d0b84160ff439d86b30eca1d9c2ba85a51d82342c7b996010a9a575c9758ccf0ca2506c32f8f5307563d149788349033a3c027b9cd0b07fa082c3ce949503be1cec359858b0eca1d9c2bc85750ad216947b9853f1d0e33442f287fd110635749b992f12c7230342d84f73832a53ec5634d0b87fa082c3ce949503be3dcc68597fd0e76162c2d28d5d26e6303c56393750b55342e3b283d1067a342a7b9c7650ece1d7c2b4844f2c021534aeb92eb199e1cc4a0d954b07a24802760c82f07fa1e7410581df0b162b240b9859f114a0eac3f997fd10da4fcc760420b9ee641a48dd820b13424fec4a851bb93464fec4a9420ba0d23dcc1058b77245e2b241dc97fd0f3a46bc760cc2323fa513a105d0691ee60ff42b493b32256529c0b9838d04160f449ad420b84163b02834cf7313122dbc60283bb20d13a1e74387250e8d41a64c4899513224d6a7b9c79d07fa1cec2c589890eca1d9c3af87530aea16947b983a3132226545b78f6320d2) (ReplayFast.packedGroup 6 0x2ddc0be91bd22a9335e9328b7890632f6c1d98b5c87073a347db839f0706167439b8cd71aaa06946c283b317a62d7426c81750a6608841128a4117aa03240f687ef0fe6465443992411106101c0dd8f17106251f40348bcf17461254c3c4d859aaa335c1cf8e8d032a3edc1e88d851d8605d45e94d859aaa0e7c746819509e644e41e88da91b8606dc6e28d8506f636526e2c03d2282536c3a44dc39d6e0dec74b4da99aaa0e7c1e88e8d032a36a40db8ede9b530e7c2798e1507a236a26aaccd7073e2ac266bc39f07a20f5427991391f6e3a340ca8e95158e05f46aa8ec31d563adc1a58edd291e335c1678dc29aab3edc746839f07aa13cc89c819507063a54563817d07662a3c1108a01019237ec6e283171aaa2b2a74ac38d1d1f05cc7654383873e3a340ca8fb709e644e471b83d117b62bb45678c29071a4c147618eb30dfe0e0c3a494511d293a361cf84f326f24fc2721c59526f23c44aa644f98b2a13e2576c17d02e62bb270ac03d0536096a707c2cf201138267048e9d204a0d4480b4e099c123a8c1a4901c9c130d5c1a58e9a9b733a641678db89b8f404c70482cf2079371627983d5073e37ec1618e0f1d8e3aec6e2834b291e371a707c77f2a4e2c2a6ddcdbb05820b247564dbb9b760b0c6e24dc79d5e371c16195271dc5381e7c98e069bf73a9c7528dbb0696523c7574d5589e60f541cf8dc9020251b402194a52896180400780b3296e390c04e81091aa933de788921a99af13cc1e8877f2146537476d8349210d13ce7db8e0f19ee13cc66b83d5073e25f44bf8dfb044e088455885ef16ba1f845e94e0f89e60e7c4be839f1c6e13cc5ed8cf719ae0f541d9897f16ba08846fdca41062e2f5c6f9d3f90efe53ea69cc2bf05863f7268bc2bf0596382a68ad5251f4d33de1ea8cf51a2a34e43bf878309e60f541cf8cf71f4e40541628e191a2e5fec2348f7d17a5379670a8de505a23e226f2cde5058e37ea69ccd1507aa3e9c80a82c71ded345668a839f27ce0f541e89048997f57dc65f48ab9be60b047ca436386c622aa65fcf8d05863ef249dcf7105863a3a455cd7b02ba1becaa985950f09182675f86091d2513ce7db8cd707aa38dc1cf88ab197e13cc49d8e0f044e45548ca88831d1a297463e8d39182d45569a181ed0192289a746ce8912a2254c5138d7124a61c845bc9217062e411a744d44f2685383e4558d53873e17ba49dd2f9115513ce455859507aa0e7c6a9816502e6383c56482270a82295c0fb922509e61dec3bf893b2a963af41a0880f08ba168c6088e8d0936306a707c17302ca32fc455859507aa1684ab8822d22d628043bd877f019252647074d53997e38dc6a991552ae208b45478acf140203247445155985e2b245bb822703ee3a26a2781ec9aa722ac1cf81b50bdd32fe455839f043a17ba455ce371d1222ac0be8c29158e55c410e822718462dd48aa8a5491570f5466b839f1aa606540e482b5044e0874ab886590cba22ac8d394cb1856295c0fb8317197e3792a65d49516f2289c18b8fa69157308c5ba8a55181e077c06484a50a6a22aa8d3d4df18222ddca658531234d537e45494cb86aa3452a5ccb7d14ba30cc0ef80c9095222aa744c3d5073e06d40b994b89aa70f547444cd79c6e0e7c66b8b0317462edc6a98aa3071a3452a5cc1951d133ac47738e930efe0b347724d53aae208741138bb116ae455451b4cd7873e3a2466b8b131aa655c410e822717aa2d7452091558b0a41060ef98469aa7335c1cf8ab10726345266bc3d5073e410466b824d1f360e6453c85ef032a54cc5634cd7a0820e7ca5c8cd7049a34541cc829129be17bc0ca8ac702fa354c09a8db699af0b2c0608cd699b345546624cd787aa409c7a68cd719b2464aa5cd041061e28041cc8d14a0833a24ab8821d044e5504820830f142a289c52b81df0b0a532aa27d4b90fdd4106aa0822701820c3c1888a590d163d3265fc3d51f3632fc113839f2a964104aa98eb91d0a0d041ab8fa4a0830e7c11390e1043a0f542a094990ef61d848238d7b24493a2671b839f17b63a241138a5d061e5502744c39f1c6e2f6c820944f1c6e0934744959b02fa494c576559b849a3a4a744c1731d1141062f781949d733ae4acd8ea7069a4102acdc353068e3a9275ccf9b1d723a12aa5c01700120342aa0c3d5049a0e2c7cd553382fa3a12a92d015058a3862a85d071294f0b4470c54999d7a14ec2a082309f53001c7d4515599a65d4c660c34b1981409e6fa8fa705823e5a68bc77d22aa529c8b34d1587aa34547e090551a2e0afca4c902723271e0c3be986099cf0b3c673493b9276383eab083532932383a850c2b7057e464a773cee721420d541ab8e92a1433b2c1ac8fc0a0a309341cc8fc09f6f4144a2783d507a20e7cbe3921722720cec9f3801700124bac5898fb7071a29e27dbcfb707662bec9ee822101a13ede8508ec306b23eda8a8c60122a141461ea839f162641441c6838b14f22c0cab8821d044e2c8457d8a152a164fe459183172acd542ea27872129122c7a828d05107a2428a828d44f07aa0e7c1d98afb04422854a859055062e2c8c345831716464fe45898b03061e411c8288dbd228e5ac2a85c39f16260f543bf956721565264167948f1c4953ee389871f0cb25c02a6fc399061e29e41138a14a94f55a411097dc9d13)) (q (ReplayFast.packedGroup 6 0x7cc060810f14aa03b4a5641b18d4a267c4ce8529036206bc3d38e470ad21d4c2bc87670eca29543b992810cf250b46074e4781da52b45d7c0cd26151db65638c27133a2c7c4cf91cb110a49047238b75076a3e245d7876d02e230a23b6d1cb110a49047238b751f122ebc44191c10eaa1db4c188c248edb472c44091db0e6e1d543c986910646220c8e085830ed93e261da81a5133e267429b8393112206fc52a8071044241e40768c0f30de4a2a723c99f133a4ba4ba183ab1852391c0b8c73b2ffa1e8435586a90eca05c2723c1a50a6e5d0c61491cb25d20eac4429241133e26745d783930e7606fc3d080711aba303a46dd69f0abe60c239ac8db0e6a2c7a317c3af072214dc3174735958e472c446883f18060e4439a875ba40e309239ac73503470e440d143398eb609ec19c95c483470ebc29b83c70346603a46dc889073e2c7c56391cb110a490446d8b751c8e088452a8891175e0ed4a314e4791b62dd48e5888711624e6498a8c2514aa12a49f148dba3962204898932725d249146144889963e2b1cc2d8bd290f70ee49be483b819207b239ac99d23e230a2383c53723a20e441e281a511b6237c9209219037e04542d9462f878a0f2c0d1c5532db9067e0648e3482e347e483440c3a4fe20ec3ed883924820c7c0368f89250206e408f84290c5e067c0d1817101851c0e32c8e4683c70c7c444402783420ec43aa979b0e061c1c1cb8835106e20e48e3918d22625dd48e0924109fa1cd40f181e52e665d5c93992e50cc2013c013887a878b47441c883c49f1b13149734f8980da5ee41e64f7da1963f241688e2c9ee308b48e448758eaa62d48e64557a7fa155c43a4f338a7201c4c684f21ab863b2e22e919a9277193449d4ea784ee3fc2752cda71fa20a3c8674dff9c6a43546f2c2c9206d2e966f283332a520542550d19924c924ee5d58aa1174a2c04c128ba68c9b0e241c68aa489df111c0754363a0a6408c6ff82c51f7902362778d6d1d4e0cd449d943d22a21a2c277822724f620c41b18f8b09e61334af785970c9a02341a58fdb2b6611b422493f11ba20074aa94e9ba42e1cae395907f1f660d54847493b8d1624ea6f3cde71f320b3c7d7493b899a24ea6eed5e505fd24ee2778ce1066a089c3778ea524f6495c97584f312763e2a670c227285519362778335044e544c93d84d30c9a51b4753868b057d262667090848e573e447e0834f2159193eaac955689df3b2c279864f073e3a9c19a872b0efe5f1c4188f8b09de24ee046834912751cae765864f073e3a9c19a872b032a165492c8f212bf2133434592c91d3626246ee4f218d1620c277ed3dd1dfa411a395cecb09e6193c1cf8d910e560cf277ec347069622aa395c761259113be76587810ef657e41cf8335032a13bc39584cd08da3a6c2248ddc9df346d49984e3d9c7a0d4470e464f9d96193c1c18ef9007a48ba77ccecb073e193c753833529a20e0c701464f9d960e7c1c183350086451ca3695270c021b9c377813907be0be43274eeda9a2536c3c34edf80a21844a884edda28656da6f2c3eb1bc93b2e19a8ecb28793b6e2118ee09d973b2c12194a31db634fcafc86432662475276dc3351d4e38de83182859c6e40da02fc61d00bd09e613c828505463b6c82a82711fed3b6e1398fec84f33f047d3829104f235fc1518f869d973a9c19a8ebe9d870a147e08fa7052235fa142cec31b320a146c94ec38516517a2e1c5c30d2d3afe81b968120c53ade1f483eb0916066a260c3e907d6066c26093fe9d6702cc8b88eafaf6e1e2a755c1430565190635086410dd93a9e19a84cd0d1602f4375956b25053a9637582f52ad6053a74dc6eb0c2e1bba032c66500c937961f48de503353a5e353819b1a113a56005801d032658da746c723297938de1608e349c5f403471b8e8d058238ba746d0311c6f0b3c1618e0092773dc4850893b1d0937760ca96f31bb938561ab8efc9bf74054166903e9be33e5c69c8fa69bcb13042464cbf801600740cc408d997e02326eed3310e3137462a6863f23325cd498c4dcb8d221a4cb918bf09b8702cc64f4da981e64a2a046d00b1f35018e03180ed011936562a08e429b0b3ea4bee4d5584b6520c9b44d53a28a571215fc05b1aa60afc7994d5380b63c8215fc2bf1df1335e66b8dcb1df20b2c6ee4cd79dda5b9c6e8420f85ae083a4bfc0391f3e3f3a418cdf11bc913ce1cf84f316ba25fc4be883115622f461da933490630e7c1c181b51626354c5e9819529e913ce1cf8b1303be0e0c4188a4109e61ff48989195110243849d28bd50b0a4d0c0f9816501822f445e7880f17a64ac4bea8ab097a314d42d684950946125c5eb92a317a120c60ef80c919ae2f4c8e48bd50b0a20c266bc1df0b1220c60f987ef226213ce0ef932726e249145ed4383873e38dc7db8e8d0706087411384f317b62f4c5ae8a410b124102279c8310706089c10e95711d1a3edc1cf84f326f2090c71b8d851aaa36545ba8a2716ee254c0be91550fe646542a690e110da220ca6b947d0dfe12a466b4d95a64e077c3fe919525da07cc2c28c229aab03240fb8a55144e05f47d048318706089c10e95711d1a3edc1cf84f326f238dc4188d551b0b30a452e8c2f16fa05f4064852f2972069c9ca8ee92c7d355671b839f070608747db8831044e55c474683b316ea) (q (ReplayFast.packedGroup 6 0x5abc0eb80d300d2086408c856b0af64faa577ca411232296a365c0fb00c2277c18a81ab0a5e16242d788871162223441f88832382465444085990a9a13644c586cb095240e24c5c3bb0e761e9caf48407079a0f24456c38106fe21ca365d5cf0a9a1cec34886cb14b5018661589df00c222b44c5831f210d262e51695d3148d22b61dd937c8f6b0e3c1c48ba680c3277c07d8061210e0c7c52b441780d2505a030c3bb2716573cb8181ab0a9a1cec2c484170f4e1d4c2be87670eca57a410c80610f6a295c39d87a72bd21d4c2ba85a5134230b45d8838f11921bfc3a68aef19351ed62c4831514ae1ed44d0941b0e9a1bfc1e4883723821dc461647b5880e162426c89a1185a306ca0d859b0e9a1bfc8fc87711192103c8e0838106fe304429887b4882f4e2cb81854d0e76162434886ab0d52105c52b89a118362ec418f91f909424a6c951874c882f1aa4355869127165c0c0d5873b0b4a153452b89a118360c7c8fc84a10e9a45a4315941b18221b3c26f8409115a22bc2958857232a105c23f898b287d277e4ef92e524154b9e2d78881111a44c441f90f92f062da25d4c38f17514b9607d94ff25bf14bc2c485af110244c487c8b78a417277c6154e6f8436436c2a692b5282217442ec824504863ebc737896ea2ab051423849df81f6162418a91550a5e16bc441888d110e470441f88b113be482c9be49df8a9a1cec7b2874b0e9e1bfc393862b07920eac3d287a10d221abc35586a90ea61b3c6678771093a277a8aad7a522a9421ebd28b768d9719f43b790870d954b36a3a874ca53f4a7c3b75225875a069c29e5155a9fe2dda48dc97116b524660be951481f7455407d9225259a0efc48c822f24b9246648d891923114b3691292cd077e08bc8958569284e5b041738f3725af0c7c50052cda44a0eec39d95050336242c9ad52a38c5658b2912c1a507226054983515182ea14cc91240fba2aa454495180fa95df1cec2a497f90e9903ee2c48aef0a5e16bc44088852262490407d4aef94122a64c648aeea54745448aa8acb15924e1c29785890b5e220c8e09195159a21545005151a2aa4544939d1a7185549368d38c2ca2a305d4299915114ae489618f94b2981b30346158c0d1822303424c8c1aa2ab45549128223281d48968aa9225249a2b2c39d83bb270e541456685890e7614bc2d788832382221c4589272a5370e3cb485273b0622b143a99271a80a5a62926d155244a2b22077c0ef2e41491639d87270e2e47ec3d3830704d648b2912c53302ea4544615919f270e30b28cfc67d02ea14cc2c492130fce46548e0919e9e6712647995155a43645549128a8ea45f593455c5225ad962b228aad15524371514903c4cb24a94556a819154a34f0694c65515582ea14cc5bb91518c66472a89cc7232c2d443e1c8989e81f743e4b898a8e81eb03d407d8020a15b01b424d811c908306941c883af1081428e1d78d5e81cf039c03350a18aa65a7a847c391231d21562c588da8187129c06147ed9e6601c43f68854a10f1bfc9c2507f8a9a1c8cb0493172c6e4b7c95c86dd1d6d414e0d681d8a03b2e5c80e8c6aa09306249b45047876a0f62820c567207b15e43c4503184623d8a812c39f0b2e60aa78cc7490e721cc260cc0d90812126ca2a499f82e63c5a4cec7550aaf14e420486930e6e155a116d0230b1e4ecc81194932046309492e8ac7163e408c116822514aa2dd40ef81a1133a442460784a72c1630a478c8f3d183126768118b1f184e08945ba81df133e267491e98111851408e0d88c22a03b4d2463650178d261dda809c0c91bc1233e2a2935b0e76343400985d9048a002c121874f0cbe02741564777b062233c3bb500d83da4b5c08f500b918e60c2804c58b30624a7cb4f4989a13e3b644c48357068243627f6c1130b613f762c294ce9fb7032418993009f4702647d14fbd8ad215e42374fb783fa4b2a7d7c0952c0d1206252920283632c7c0d88481184a3edc60185851f5e3ef452a84a9299e2204441888d2262465441f90f916ea06ac81c4fbd98521614ba88c19093a16c4440913121f22dd488789f69f5f16141d78fbd1f5e29547e7c31f2d4a533a7dec7370b0a51dc3cc8b7511be3ef4a204fb7984a267c4ce8585105e30a47db8a55095216c444093c917a22dd27dbc7372f8a2dd4a3b8faf8d221a4cb918c18890312040d843df87060f7a240c99f133a120461486a5113934260fe94268903267c4ce848116ea3edc601932114aa3ebc6848c269f5f0ebc8e9951911be14d490c8c0f2eda4c9460c4d098a9a26744cf848116ea4c8452a8fb718063ebc3458597075e267c4ce976f2f061d4c41e878524321c7c38994131a125e4c6074fb7933e26745e8448183be48f41d98c270d1615347db8c03065602347b4929b14aa30642408c0e9f7b12a4251849d14aa303c9388c189a9b09e46a64fb783be267c4ce923d2c9a309c7d7d31317a53e6e34198029f330b1c8384f958e4649927c9c835107a20ac90c92cd0b5d3e46300973a9deb1a2c2cb84cd25063bd42364f89846a3d8a723c4930335222631893328edb0c3c82a475b894a46ea39ac3831db106c62d4873511122b1c29b876d184e2c7c6018583034a472c1c8981d11062214446918f23c230a48ca91c1248220fc5ba83ab037e0f343ad830b00d22c7c0d8924d03ba) (ReplayFast.packedGroup 6 0x297278fcc2f1d8a295a516d34914593b1618f92989caf0b6c81b4e518712427a6c6c4a524bd35f611c8f62825b0e3c5ad412b835615348f58cbf025604b407697c295df2ecc5ec475d8eba567c5774d67871e4712577c75d15de359c6868c2d28f22dea6b3caef0eba34349a4898516ed34362a6821b03563d8cb4b91eb06d2504498c87490e7a3ebc2e785d130f52bbe0018c3500061d7461789b71366246487a8bdb110261ec898879ba1f22df23aec75d182634345668c130eba343461883af0e6e540c5d48aef0fca1e6c8ed9507183d3436c0e854522e6326e9a48a8e8ebb000c61a8c1300062b3c2a280032a0645cc3ae4c139826326c9268acc993760744c28ac89827000c6094c198e9645743a74c13985e469c5674bc7a68e13aa4bdc5fb24dd06761d881df312214f40b2819d23d512fe39b94770d224f2441a83af0d264bd4114918302ca27a40e891eb12f62f1c04581a9097e54ba5f9cb6b176705f45174ba98a665c4a577c3af12d22a72554d81d15191d765cf919f153d171e3ae85c6945f0e24c0c4a098e6e5baa4efd1db232a277696991d093172a6454f8fbf153926161d795ac92d305d4299910e92cf165c1d0878892970e848ea4907871e463a480c3ad03be3f6a1e0d0b70782427a47fc52f304523c60c4987491d7624c97d90ac90ab46548e0885490ef12cc9af486b8dfe3a423fdc58924fa21acaf5479d87761e74a8b819b1b511e761dd950501fe14a410b4061853a00761dd83068007000ca49800300c20074158470b802206a4a2c401d8e16069c1df873b0a9a5e7c98c95a723be1c2c0fc91f70af21e748898243003a077cae785890d4a1e941d5945b0ffa46540f88165074a588a3cec3e9001a066ca0695910d4608d436e86e32902124ca2682f106d20dac7ce470baf3e573c39d91df2992246c385895122251c2e1df8015001a50344768959046a027c037838f1acd018600180610a8a1cec1df94c92d724c22030c00300c2040439d83bf264608e41df83a51ec51b2e1c791e280c30184158800289cf0e2455c42b183fa4c6a030c00300c21b2c37f87230e2e1c9c158873b23be2b7c37f8f0303f20efc8fb85790ad208cc0ef858929020eac3858373034e490ca2d84950ffa465431e81f309ce03041f6846e8e171c8c1df83a51e8d1b2e39d84e323ee1b2c3b280fb295d0186030800285631cec8ef86cb0cb20ac48f7879d185a1c2c3fd8a0c8e1705d452d911b06661c2a3ced4270ea61cec8ef8adf0b121e748d0865914121fee19984cd0dd91e760ba8f1f0d350ac600982450016090c15882af06660272365d40d11e90e061c8838f15450dce1c78aa881f70924005801d0486064c1b94061a9922ddc8d389070e7653244a891f70ece1a94c0b80610a261d244a886ff23f218a41358589151e2d5c0ba92a080c353244a8933c800703ec001838100c21b2c3ce81df0e7607f43cf86af2ba62fcc60c910917dd1e769868b788d971b2c0ef80610b121fec87c42038d22102c35789dd040644244ea46cb80c24c344b289630e7615343a796170e2e343408085a5077e47eca1385690aea1d9c9168d5d2256506c30d8b8b16b2071c0378319071e0cdc6c64061a61a1b2cacf80608d97046452c438181f6000c1c0879d11d64c342d281fd0b22206c9be873b0f3e0bf417c82e70d5e21dc4a881df04920c7c9be83ab2c2e1bfc365898501b2462c728837b1cad23ae1c083bf07460c7c9be873b03fa1e7c17390628f3b03ec001838103fa4c342d2879d11d6164440d88f08d97077c36548f1b0fa21dcae988f091d703ec00183810f3a5a5c11495d314811e76986879d30fa23b44758877a806585a3cec73b077e0e040fe879f26fa0e8c173831520c51b2e976879d1af90e061c0831f2c2e1c5cae7930d0b125e9418f96170dfe1cec2a6874f1a1a1694365896712d2102ca1385690aea1d9c9168d5d2256506c30d8b8d16b6071c1c7806f1b311b2e39d895108161e94a1383ab0ea6475a205c6af033647ea1c0c589261a573c68696170dfe046439d854d0e9e1c5c51381df0702240447f91fb244a509ca37962e87031cec87c87fd23821dc447a88f30ea6441208cc73b0a9a1d3c686961704525faca7b856923463ebc32f81d103b20dac76283250559018651795d31491000e4ef80fb00c2000c08c92de86ff48b4a13411982324e1c618852f2c222f5a0b6c3891751046652c938b2e0606ac29785990a9a1cec2c484d90b5e2204446883f06260f241e6838106fe0e3c4d28c1d176621cc4c584090d561aa460991f922d1000e03089df01f6046436583bf046a2bbc18f8003230e50a41738f36800707f439d858900061e9c1d58fce800712a418f852f0b1216bc44388b10a9a1cec34886af0d9a1b3c31585e90a5e16242d78883238218f48ca8881226222142cc84d921f25e747e7838106fe0e243a6887716d6252c5b186ff0ee2102420588a92e3a157c0b6800303e52bbe29785890b5e223441f888122622bbc8c383ab21f25e0c51246cb8a5e16242d7888122621b2c2c4852f0b5e22048988883232a4704ae790f910aa2dea365d0f9144d046603089df01f61b2c0fe81ab0a5e16242d78887116222343ee88830c7a46542a6873b270e0eec3d3869115de0c7c25486cd0d9e19e4315874d0dfe22a4b8e816507da)))) (q (q (ReplayFast.packedGroup 6 0x108c89f90ae9297165caf7868b2582511c2bc80190016090c1238ef501a237b2477c12b2926000c02b88ef2f1a5f6c61748ef80ae000c5be48d9a47e56c23cdd81d1731133e4838aac86370e3c545431983be0eb44ee967c80af000c09587e700ae133c18d92bf0b1223643cd88ef0a5e2ecc1d78ba30632608a477c79b0a9a16241d787b517aa05f45d88319078620dc31e89a10c7e165caf7926515421bfc34e84eb2f2614c4608479b877e26dc4d98dd10b2e1a2c3b183a10f15133e18d858912d215344db89b326250c6e267831b0f35236632c943327f20c9c78585250e721c7c775863b9d2e0faca4e819a899f0c6c0d5821b077e03b4108857d12950d8e1688dd686371534271831b286e57bc34593130032002c121824711de03441c7836286374c5c32b81ab043603b4108857b1de9015e3f3812b0636087cb4b81ab043e35042b58211099e3c6c2a68f732822015caed93f906d23d8a18dc003063625dc31d8aef186918ee2978ae71102476c8e98b62863718ec3f388d906362ea26b3cfb9183d2ea646c854d130a296c4d789ab2569236661688d906264a6246cc8d914ad28162bb82188c77000c5d48c350a5e2b9c44191950fce000c2c48a051ace29742978ae7111a20fc31d8bb69acf06ac10d80ed04224af48f54a058fce06ac2a6812b0006436c32c88f1064e29747858d6701a603fc0cd8a0501e5359e3f3800321b6359c52e4a058356060cb8b852f15ce22343ee88832382465444088571842305c24f8a052d5d359e0d5854d11e214bc5738883232a16246e589b31acd372e2978ae7111a20fcb504c138356086460988b29acf06ac1d590fd043226dcc4e8c1383ba4a5ca1f4ba9800630ba502c49f0b124ec42ae855b0fe207c43b8810f09ca4fd231dc38f256501ee31d950f00f5235e4ff8a050eaa235a3fdc7551acd1f9e09594930256000c60987e70ff62ea487a888123b6372c37f8723115205f45584dcba5921d4c8e84ba98fce2b223fdcacf0fcf1a2c2cb81751e0a06945d483910dfe1fec3f392c907da46542bc96f708e92d8e48c8bda955f0304b534a09872e54324eec391071e2aba480c0d30952046a404c73728ed11ce0b291ea833b165ca23412b88e6067409580030b122024c3e890114b225a61898f46920361f495f8b9f120229c2404c12b000630cc1d78969159506760958003033a30cc615831ba1ea223441f83af2d4106760958003033a0c6c6198bb317ad0c6e619831b0b1230ac297954916f10c6e18d852f0b12202452c431b94da27b44f5987a833b04ac9398aca825704ac23980030636067495f90ad063e16247a3498daf4a2db247fd79d07122f6a3aec4a10eb9067618d812b000623fc4ee831f000616244c683bf020208d40ce8b7693bb1624617898daf1a3f3a47fc00302560c6c4c6831f020216241d788ff075e0f2441a883723b646548e8855f03ee07ca4d4d331247e48ca4c6c1ab185e43d42548883111a465441f9038863704ac001831a8ebb046c34997b50fad0c6e18f858922a23d1c567412b88e6000c3ae812b257e61f4bc68a27034e077c18a853c82571d74001831b02561e6e5208bb314b904ae00189a9025643d444091310f365b2c4c649a994ae04ac4ee89a9131927765fc95d3173504ae27181ab043603b410881e7043606ac2a6812b03aa00340cc497797aa2ecc61748d99342268cc3d431b8eba000c18d90f5111a20fc46c8976901320242a681ab1cde27dc07683e907d6066c81d83ab091a124c39984950d2247724bbc31b21ea220489890f914ba2df44db8e6e8637162418d83152f490c6e5bb8a57035615344fb821b01da47941d5941123d6618c108897702ca077418d96aa935b06b403f81d89353574c39b8dcb28ed263646690f51102476c39b83af1766541c3cc977316c523365d98b668ebb11cc001875d119a4e9c8d483bf131a08bc0a383bf077a5e3418a9064931b413c50048cd88e61d7400188cd2f1a25a2466d04f119a29723aec0030eba2b2487a888d107e2b3c46cc3af2dd121562cb92228ebb000c0d2839112d252ec1d78c2e8b8f481c117447388e630c4239800310aa1d742e34803871e28223aecc33134e26942c4898d23a64d245eb88d916f23dcc8ca81ab043e05940c4818303e203cc0ee82108b8f11cc0018c33303a2b2a239c0030eba215423985c7186a296c18f83af2f4a0f245bd8835106e3dcc8ed919502ca27722e3c003159a30d44d489ad0b8d11ce2398ec5210e11cc42a875d11e623d44c683af23a6290446f88e1100620fc87c92f5144e28dc0d5821f2d52440cc3180852099421e239875d303a2802239d08710aa000c23990ad863e5e945be4473a15a087c239821f176e0e3c7a944738356440c88e8091010a305c239853130c658445ed4473936e26cc82643f988e211cc1fc93d0a15b454456750878eba000c52e4fbf815e0c0a7d7d2db06d91bce25993828d37162434d45c78b3a13640d285330e6e2ea43f28873075e0e4441583870c2a3c141c286f30fce18f48ed85891766171c8e84f47875e0f247ed88350abe493a78fd23f0e9923361d789688fef03243fb98308d372304466869a90ab000c3ae88551862000c6168c350b120ebc7e78a5a90ab215461590f51102476c8e98c3290ab3c7c87a888123b6474c87a888310aa) (q (ReplayFast.packedGroup 6 0x10a439091b502b110a69298165257e25dc3c2842906260e1a214d2bf12ee1e1495f8977318216449d38429123e1dd23cec0c9201910a64bb839127e20fb49298165274e1254bc38c17107601b421487f28f0b494c0b298c10b224e9c52e87751e52238a3bad3f10e4246d422d878510ba45ea273d493270e4afc61484e714a90f161d783c489cf2b1c612980f063e154c7a340c387020ce400180c3043e47246138a5529264c346148ec51849030e1c08775018625dc61a8acd30363ca42738bd881870e043ba80030f3a524c4bb80c3159e3b1456540c392ee607447f8c3317b6030c1c8831f02e61bfc1e68aef106d23fe39480c3936230cc4da8391018613c460b479d92ee0ce4500981d14b91dd61c0949300060e04563910900060ce452a800307220694612927f107249049408c0e87030ce400187750f3a23fc1c0893b12ce49d49298165075e28bc4be93f107ce16147e78d7117ad259e929816524ea28bc520438191fe24ec1c0925302ca28bc5d48ab08703494c0b2896717520ebc39b85851f9e5bac56594370701259e5d48a00927706c447fc8ff1846494c0b28a2f17a923fe1d78c2324a60e140b28ef48f3b1dd419c80030f3a408c47f893b12ce0ebc2c28bd9145e5e0c0b2883d101e48644518c1492cf0ebca8c977123ce14d437f84f1179d24ee47f8a5b2ee2290247fd0231e7e408c39481a3159a068c1d795190a6a13c4561479d80061dd4811879d185a5dc45ea479d9e7e1e72477c53f0e5246023cecf0b15910e1e1d7838707911dd619c80030eea1e745f9893b11de49d42c28a5d27e20f9c390853f077e26cc47f92c5236a4cc44b348ef91de1e7249dc8ef17e624ec92948ef97e630ba0acc15912cd1e769c388ee8eeb26143ba879d077e3cfc1d18e5117b523fe47f8c328f3b26143ba879d1b96621449dc1651a191e764c28c2f0eeb0ce449d879d2e063cfca64938b077627741df83a30e763cfc1dd81fd0f4e4e2ca6497030eea2f5c4d28c1d071247f424f89a88eeb1cec79f83bb03fa1e9cb8185850a7e5e74a678389071e220c4be8ba3232a47f491387751056304a4eec73b03fa1e9c1df83a314b2294c4798a41093a47f41c489a9b0ae42523ced4c913520efc11c83bb2a2e16143ce83a306763d5479d83792f3a2ecc565479d877e08e4c428165031e2ea4485879c93530efc11c853f140223cc5d4879d02ca3dfa49dc93b07763cfc9be493b86720efc11c873b2a0a066c1dd853f13421e7400280070eea3dfc3d392ab03f920ae0c2818b01e5111626d855d088a33442bf4339b1620ce2273c72930a90ce64d4800320463c1419c84e724a64fc41f381650a7e28bc558897d030a583a317c0ed2ced139e9298165075e0e1c93a93f107ce1c842ca853f12164994b748aca870f20d44ef8836870b49d4564433989ce39bc2738339159a16141d7875523865dc48e99519070a1bfc8ed853524422acc1c38aca89cf408c4ee84e7159a0e0491c44e7959a45ec56483af0eaa474ca8c91db0a6a4884561967515950e1eb3a9168870b0ebc3c883bf24721fec49d433995e2139c91c4167a3962214920888123b620ac29b8737075e0e440d2862f17520e1c8e8966f070a06fc0b383389f5f15ac0ee96d29ee74fc4390859522f650dc3a4873d0e7227ac2ff94469e530ebc77ac3911de93c2ec0e8c2c9e0b26a40d1800313523c1478590229deb5b3c77a4f0b8e6e0ebc1c8981d2dd605940b9925317ed3c1600189a920461cdc1d7839131125baa77ad1c7078e142c27e92d098d70ebc1c8981d242a31aa746c21b1e5139be10d96969bdb012c21e4bb3a3962214920980917ad27760d5821b25392766246819a935362c44ec41598ec6494c390853f09b654dcb7981591351276600189dd176657bc6f688ef0e42494cbc3853f236a4b2496281650af24cc494189f313b203042c28535222a07b26f6d1f117e606c44f04bb3a99223bc5d9821b1e7e5a5a5d9cbb31b9730bc5678ba902e62f6a5d9cbb3310934365d48ace9823091412382fe93bb000c4ee83bf1a1a53fc477927504361c84794857d12cd2fce29f872125dd2ece5678165185e2ea6bd791ca96c716148e585af0a6a2b92577cfd51869020e2c991b52e7214fc26d880f07ee2a2cb7985e501064ea2556c1650dfe5cfa545c4c72ef527764ee8acf13ba000c4778c2f0a6e472c4429241242605940b9988517b527764bb89858006408a4bbc3bb0e7645ec9be49698cd61a3a48dc1b115d523be0d88c6c8eeb100c8fe9364822f1dd408b48cd8eaa5a0a3f3c19b01c504ae0b2918280af3ebc1b740038256524c48d88ef0fce015c0958003119a077c1d891ed119a574c5ea494ba92a2f62466d78d119a252c3658b7692972fcc4a58bb316a9252e27183bf28664fe437f894b046a50ec0b28cbf236e2584775494ba7f250cc294854d0cb20ccc04982b529ba075a466c9851199246e09594930fce015c095800309c60efc1de978d123625a44a5978d03be47b46164969a69223ba48dc05700065e341df83bd0fce04ac271891b16f6252e3918f65262e3a3439c86570c96252a48dc3bf0ed6015c00183bd12365e3411a83a51ea9246e477876b00ae000cbc683bf077a1f9c09584e312d21fec48d4969820206d4359826f0cb20ccc04982b5074a42cc6cd807b0832) (ReplayFast.packedGroup 6 0x2a62096d17d2b9e31a45cb8aeb21f20e448988835230e0eac18a83c280f701ec0618003025a05640ff816705620ce4b268a4d11aa292a0ffc1670d920ac414f89dd03fe28b20b3c16703620ac418c858505620c6c5b58ba1075e28bcbc18165107a203c90c88a317190c6e158831b2ee22df21c0c65707ee572a18dcb6d075e46cca8c86ff0a6a13c45b04167856226a20acc003018601ec09681590852059c18d83390b0a0efc87c964d120e460c8988a49146a05944408fa32abe291218dc12d018601ec001815908521ee40b3cb7702ce2af42c283191f9e5e7418f83af0712263218cca3314625dc4512416796ee289c2c2854d03fa059c1c4979d16f1059e39d8b69129e25347e794cf09520c7c1d588870f4e22c434891fd259905660ac8167063225dc2c281df0f0a4df418d83ab25d222fcbc18908863714fc2d2873b1a124bbc6b1831a8633059c0ac838105620c621c0c53f0f36257c4b0873b1a124bbc18dc2650c71059e0b38b65152e28245cb416d875a41d20acc15902da0c6c19cc58503be43e43fe919503e644c44408fed2f490c6e1d6964d25d227fa0b6c97702b32ddc0ac858502da2a6c7a58a8c82db16141c88ba92f3a05cc5b4415993fa2824512412d8186000c09681591e7e05b43c8838082db06c463689e313c2444a0acc1590f2205b40b38729063613c442e431b8f221dd20b6c1590f221e6c0b68729063605b4c0e87910f3613c44ad416d98d62a5a0acc15902ce05b42c29889230505b68be8c7915e60eb42c598890b3d059e0d8908f15d505665ba815922fa238c54f41598e5214fc3cd895f12c21cec13292c502d904b6061807b000604b479f8a5502b25e9418f81b118d105660d88b96825b030c03d8003025a139c0ac81a703be0eb4974853d25ae2bd20acc4e71276056427387290a7e1cec3a681670cba259a0b3d2f712362b2a096c0c30006056447f84408107162c8c1407b825a0ce41d88083018626140b384cf072a0efc1d183bd12f206d4359810100f50ce606189850106059c267812d06720e541df83a3077a5e340da86b302020f1c03dc26f012619646cd90b300f6109426690b0878f16140ef88bf078e0e244838baa86730e5414fd64d17f1099629f87250c961d1a096c0c302ce261404184cf072a26a42c288c516fa58ac14f8b6b025a2d6cbc18893107a099490c85af065a14d419c8b8c853f16143fd875507120a7a462c5850a7e024c1998659056609945be83af112623141c48b6a918b19648d986ff0e9a1cccb3a92770a6a294c5b048939f260f1a267c395099d0e5e0d083972319133e2678785918a25da267c79b06330c6418d977115510c6654f8a0916d9059e4c28f3f130a030c04183950f0a059c42e889306324bdc267431991aa0c62449d67522f5217642e92f715f25734571485d91aa48a45b14167872a059c48f431b83462a720b3c167072a21744498391063521761ca978c82cf0d141ca917b2cea256c42e8167174121761ca917b2cea256c42e83911125256e54985351315224e8f09239153d21761ca83af10ba0e4454f485d875e2a7cc4494b08f0b030c4c28083072a1dd43cd437387220dca3bac77503be463c1c8923d15e50e568be82b086730254449416da45a47da041c0c3130a1e14041885d072a161429f895b2c9a0eb487c92e7226214d4440918f23062fbc2d8816d02ca025432e84950671256e06189850f0a020c42e839512b625e6483938892b7030c4c28785010621741ca80930b0a14fc4ad865d12f2277c095941e92b7593487c91312dc22f3a1cac39512b52af65b48b9f2ee22e72529d771171d1fee5b687fb16a9256e1df83a3077a5e3485b4395872a2de2385c18b1efd0e565ae8585077e0e8c3859389072a20f490c85b12abe1274ba88b8912b60ffa385c1fd01260c94ada870b0e2a1c94205942693bf4de421f470baea2136c29f873b01260c94ada91690e9a191c2d2819b0e160cec91594d3283637bcb9f49dda6922fe24d4cb6717325dc45cd485d81862ddc3c287b9ac9a2f52364d64d17ed142636487b9115e156c91d40838f0a030c1df82330106217428488c593522774c4681a1118a2ff24d4c8d52e9a593455f45098a12247e54e81a3174114262848a8d2ee22a7a284c5850a6e472c4408883111a215c8ca883f123e2da40b98397118a229499581ed079a14242ae806901820c2c0a496d101e22e4248fd1cb111a20fc44191c1232a22048ed88570a6e161448f8173072e2314452932b25a607b41e685090a161574034877301820c2c35c815302925b447bc93d909122e5248fcaa916d921764bb879b95321e6c5cd40838f0a030c4c289a910ba020c56581a1118a2f5a041c0c3130a1e144d4885d123e1c54ba681fd0b4a020c48d491f930a1e1406189a910ba5d3448f49ddac9a2af242ec9a910ba2a745048b6a90bb14fc2c28a8f10ba1bfca218b5c93532ddc4bbd08f245d1e164c28f3f0f09259e483897092772354ba68ace8f0b030c3c2898511fe1ca4ba68acb123f13c448dd0f922625b8456148ff951e238e394853f10bb48345d44785930a110479f84e68eeb423c57844e7a31e0e44564444181862dda214c1b1172e59345fa43818362407219cd41f088105660d8891b211e2e5a061c00306720e0406184e7077e4afcc6085910b4e))) (q (ReplayFast.packedGroup 6 0x1a4cb828b808eef567ca49821f0a8a163cb4e85b9092a1dda1d4c003075224ec8d4821f12a90ea600183a9103e2e1c3aa91c9000608a45148003170e163426d85a1292646d43fd8b84903f16346a04777843e06ac001881f10ee59fc41b89090eed207e0018a6714c229943aa940720151fee33e900903ba25a486a47d99f9a38c4162903283eb21740fa8c2e8f3f15343908e4325d61caa16ac0cd222e06a40d68bae83eb0b5478a81f48aa3077c06c811b0fae1f64aa891950aa25a7a0fac2d5157e07d457c850b929e0e0c8d441f585aa15143cf8abf03be162c285822d15da1c240fa87f310da32e48848ae48f3f032446e450b85aa151455f858d0a161bfcb01953926f21caa285cf711fea283c3cf8af685ab077c0018ad913a2151c28582d512764e9cc3e8c4d092a29a42c481f30fea1f6c3fd8c5702360364abb8c488ff761f453493a7092a274c4e892871dd631049818bc285ab142c0018be703be31641d4858b05aa31340be81f50ff2234cbb4949318ad0b560018c590b1a0b54895450b8006032428542d58a8e16840ef8003045229a406483c30fea1fe440f88d32926315c33e91f520120c5c16a83550ea61fec710485d800621745cd8af301f2314a4aed4dd1fa1217642e8f151e722a7a4adc9dd17ed253e2f78288929b0eccba0493ba7725112472c1df11c92376bd38a0e90b72f949a48be68a17567c534448389061a4ca328ae10a16216c46e93d8923f10a40ec48e1836a238248dc91b147201c452f491b80da01ac5dc4909af223002483c721032923fe0b281752e7e08b2471d3bf1e2d238611681952c9d235624c85569193000c5e648c58006300a07cd1a52f7a53e49e680ff01f2268401d819b2b2522fe0018c04916f0ed4a7880ff2a79224e384933e90ef000c604485d8006302a41cc00316dd20de0018c06905b000c5604289851208b2132c447096e03ac13241178192045c0f64803824202bca5282ac8ff7164c75e479b800e1e6a3dcc4cd0d161ba23dac75530611ec61d795068f4f0fb4267479f8cfa4a7c1e1479b889650c23c2cf9b08d91dd6830989c8e4b01b40378aa28e33086c7f5470b876620b234bc6130d2d00d601a87b08dfb056498846c98e4e5632351c02b2c2518ee1678de28247048ca254639a9063e122e3c6bb21fd156e14197be82b30fa40ac454b86be4eba273c7390df904860908f9e899f1624af544bf8056452a25dc5410e15113625d844c88ff1a7c34c86a303361792222ccdd0679110626588b688570a0c2a544298a4649b21e3c49b1e1d0f0e2c591b8872b36c4c2881091a890e1e23d95ec870b418c86a86c3219d0dce9bc98a886730eec074431b831e3dfa18cd52d1e42552c0c84265975e0532101c68b098a619c043c44b101e0fdc2628185010d07fe0d5821b23ca34120b3c753259105662e785e10c7504b61f483eb1c8d04ae1d787552795046622d90d481d303a494740c3a82a1d32041c721258d01ee39d82650e521c54041400380f6524c00140838e7607f4b43400380f604640618003025604b40ac808313ca2694a228c308107056487c880511c21634c3991d3010659345fd408382b2020c0b2916b0e2a570c1f38cff034e0eb40ef858d30e61cec0fe879f2fd6080c47e91fc82b3069c1d6858d30e65e8cb26831f2fd62902096c58d30e604b44b1896502b2511455e41598b1a61cc4b289630e7607f4b0b91fd0f3d04b6096858d30e605644ae81670e42511412482430e5625320b3c58d30e62e845b58737075e5dbcbc1855f0aa620d48ed95071726059c7ed831882cf08a4b424159825a1634c3985450ed6059c37f91e716da0e240ac97eb063105662c5858d24fe232441a88371072157c2ad8857232a47047ea885103e61dbc0b280c10cf2570c40783ed02b22e3a0b3c58b0ed616342d0916b2c0605941f6959f06320c7c1c38b6d07ee0e24529927f106a20dc41c8857232a47044288faf03da4b4c22280c10ee619e40acc15910ee2e520acc4a708124ec423f81030d6a10aa096d6170e761634c3981fd0f3e44ac99b895123f904ae08c807b018615141df85c72391046603d81190186000c0958b75184a61f4c648a548257030c03d81190a8a0efc2e391a8823301ec061800302562dd408c83ad03be5e940968c6f13ce31cc18f974114aa154c25f412daf4a241c2c59349230631c45e48165063e056208ccb75023204b20acc9e914a904b6b268bd282332dd408c8a552f4a0c7c612412b800604ac8478ac68257030c0018b7480f7030c03d812d130a05642c2812b24a60594390816724ea4fe45f981ff07120a7cc0c896a853f4fc41f38d7083ff2fcc929816516da2d541d7880282cf0efc11983bf263a3f920acd25302ca1c840b3927527f22fcc3da8159075a0c6c9f883e70a7e1c84962859524b227cc3458ef90e31059e0ac85ef077e08cc9f883e70d663dcc98e83732cc60ef47a44159a7e20f9c4af8d70825b030c03d8003025a05640b381ff053d04ae0959252853f2fcc929816516fa28bc5ae416797e6494c0b2829f02cd0c6e0ef94e72dd50a7e5f9829f075a494c0b281df2306154cba0416796ce28bc5cd4159885204b6096815902ce07fe92981653071059e929816524ea2ea45474159836204b60968c2302b2423c1c24159a4ea494c0b28b9b1e52) (q (ReplayFast.packedGroup 6 0x8f6bef81812e2227720bfc6610d7200ac2f883e30c0234fca36829d213e0d14801823d2d8e184c4088817112a223c3ef8845106619fc1f883f50d2a1dac380842109c6161c86c8bc728d606dc0bf908485230a4484f49df9b4e27a480c90631fa20a1c014846308d2432486081150bf2107c1f88ebf109a1f14b8580771cd201444ef49e9a0c63f4416690d493cf171c4e845038ed60a9c6b0944904be19dc20c83450e46011c86090d90a063b624c3c6bd130d262e0978f628db31b644c5413182623d8a4c2c985200527963638edc93c70e1c73449e19b4e4304bef802b0bd65c2ca8795c08d2f5b1cb6f869693bf0bb480149dd8d6a56fa4e9c6071b0d27461708e68935302a468c80532139263620e83f09317185c1549340930f0a5408782c1206e009421185eb2b823b7c44f90030f865f044c2c2ed1cd125e61748e68815702ac05489789303051c7b149799cae39a24bbca1114ea01b4583496b943e2cdc0368a8492cf0a94153895a92cb04d480c4027804e4614956979a92c75bec599495fa16e257658c83af164d256ebef90ce929f280c568806f154924ee1628e3492130b8c80148e5adb62c62471ca1701b22caa470cb710e4a289a46ec2e32721224e36188758bd262f242ecdb51bb213946ef470f8b9a176c34746519b7e59922b0c6771a7e11c2284c06d0a72214492088e28733162cb4a40c38006030c0da87f501f21dac6978d2d0732142442e81950ca25bcc27185951fe62f844c3889300822ebc776856102ba3f44842886d08d2459c8608779006e1c3c86c486da1aa3accb9b485d873203e43fa80c31db205d4929800311c22f7a284c39901f21fd406181b50a12065410593d31c6a03244368a472336116c9f845099db205d442e88e10a12291c0648e35101e21d242ec00317c214245ef439981f21fd406181b502e63b640ca859510ba0e6444980411dda3acc75f88d782763d8a449ce3510da59a4194901887331fd406181b502e63b640ca80f910ba3fccb7986510006271c1cc889300822ebc776815d0e42534a449ce3510da59a4192901890db43543c382d112b921760da81731db2065410593d310da253c42e486d9c6a0dcc7e882d1058a4354b329036895f016c7ae43639e56375c1658ef284a338847da82c5204104667ae83631de503e612884af01861fd447081191ee20ca407c822110da0f7208cc1b50232291c0648e3510ea0ea44074875948e06d45f687fb80da369c264c039277a034208cd19b06e63f44284820b27a638d416882c50232435481b9603099219b49d5450986e63f448cd95c302323c8471a411985a20462257c2510fea030c0da800317c212bc7f981952c9e2f7a257c1b50006290c28480c91db238d40ba8bdf0633163c18c42518fea34b469780c3036a05cc76c819511261fec128832920c621d47e89019059a010486a8593236a15844b442518ff6040444980c3036a1fd40b98ed9032a1acc19a906310ea3f4480c8251059a43542c984cd08d211648648f632182562c2578da690eb082cb3480472c4e62b23fdc893018606d43fa81731db221d4105819527a638d406491b52ec63f443fd90189127030c0da87f502e63b6443a88be87332ef41cc909e90eb082c0ca919b06e63f447f993d3203238d416882c5213e435481b83550dc21144336937721b114260ca83731fa2466c24a853b0416000c9e98e3501920b445348a672212499cabb90d50b1635dc52f8a6514c2116cbef869308121422436c003076a2f8242ec00314c608e40648e770752375a3fac7f5103f0e9c27983a08feb030c1c680c3036a1fd40ca8e8e8feb030c0da85ef074d142e13d8f868753082c9e940c381860ea45ea44fd89e60e9a07cc95b16cd030e07c84fd0a161fd411383a901860cbc1f040c38a9a089c5d880c32c891fd628584fd01f2089c1d3879f0fea338498f832f314263340d4955305ee57c23fac3a90a1613f407c8d5524b62ec20fad3ef04b6011c0e840c3aade4fbc92b80c281f30ea407c87f503e91fee126832314751fd63fa8a5681f313f428583a901f22ddc0d5821d279a295c975897f1b8a032470f8e25068e37d207cc4fd075203e45b345898a824de4788826c8a170ea456444fd917e0ea60fa83a909fa1fec28584f32ae216440ef97a9221227fc55980c91c6a0c6411693d50b122aec0f984a70fde4324898885709662b8455a450baae2142a18cc53b06311fee27e8f150a8a524c8848f3d240e2b6c3fd9349141a154457447fb8a8a481ca4987f5141513f627e95710a8a46a48d68383129e2a3227ecf1509fa08b42a2910924ba524c90382250ff62a3454e8a9b02fa1d543fb47fb91ae283227ec58d1ee247249d08225092a12cca498a9d13fa2a6c54a8755202d0ea60fa83a909fa4e9c8d4854503f2000ca499207096608bc3fd881f17c6290c5ee875d81b21d7240fc7f511ca29523fdc00306e624ec39082490e5626023fac1df279225343f790a08fe70574aa947db8b161dde33e887489fb4d2443b43a983ea000c41683a909fa46a49d3987d043e12545148b5f170603242c4817d03da1fbc3f987f510ae21b43ed88b129262e1418b811f098612cc5bf8b810a62102434984e90846508a27ec3a900061ddc5af8b8717061d54a4d889309fa14c44638b7f23b61e4c3489493170a) (ReplayFast.packedGroup 6 0x432408880ca82df183c6d3846308d2432486097df0d7617acbd0818082ab029c8678031070e014c4e98da70532320c33b8e3521825f7c05585eb227a040c4e840a780620e1c02989d31b4e181c86b95e3054e38d412f86770156009402390c11db2029c81b8155200601440ab8811078257120abc23f07c621143d5915302ae1a5486c415580a60e1c0188607054e5182053c053070e00c430382a70b81014e1c390d700623f440e390cf014e400c0298e6905b640dc1628e3508c611a433f90c92182212c35d841d113e5cba029cfd1038e433c053900304ee17b411d838721ae00c402995bd10221f24422867f1c6a02ac01784370196420c083834521923d8c22d90c107c654fc3d584e302aa05bc76c803b2df119fe2f6846308d2432486080371319029e86b81c7219e3f442f683870062029c81b82c51c6a118c23490c9218200dc20e83f1108621f44f34437a19e369c75281030cfe1094bef845b2191071e7e8838721ae00c436f85fb130e400c0e39037058a38d42318469219243040e78da70a3e0aac9c1939117d639a423d8b08839f17e401b827500a2107cbd695b8838f00c41c38fd1130e400c86b82db1cd226a471a80ab005e071c06587cb0f5e4e44ade41c79a5a34bc08181071b4e43247b182ab086e5c549ac81cf038e186a4d4d171070d261e2fd86df21ae0b849378e6908320b5c81b82c5015a38d423184692192430423d80370bf20fc442187cd10f20a8c6d34879809e042c06e46a3a18211a471a4387a1ae00c486a83870d4640dc16482c71c6a3f44af182a51b0e433c2e485e70e0a57743e3c6ef20051c1686a90d7219e5774801870500a62fac73446a3a1aa1a8c8a08d8705ae433c2f3900305b639a402986ef0e0b1ad4c5e46a3a1aa3f4416897f71c6910ae02985f30cc256e4408842b21821a8c22e86b7219110ae422861304760f8c01b953f10f2420c27187050de20d148f990d8870f435c86a80311b4e0e1c3e39037059238d4af190cf0bd21ad4215823d111f0a5c84f442babc6433c33b845d05324324801842508551f1e6d390d50cc200c416b90030f8e433c2f486b5050608f43518e35004a223c73481030152261a3e3c03105ae400caf18e35004a0b6c73481030152032c3e587af078256f21c3cda721ae435433080311fa217cc16882c71c6a40dc3e3900304ea0e1c86786b5130b08f4351c45d05b6278c8644387a1ae184c13a90d5058e40dc1688e35005217cc330888f1cd2420cade88110d46430422e90c90d6e0e1a351c845068a43541688e350be608ec33083e30d4654fc43c90c909c61c14378846121b221b48f948958166427c1a98ed9064a4f4a447c2db00611f1e86a8fd1058e029c81b423d9b4e08f486046ef8502427a1e0c27f213d099e145909e814f0b5c018d063014e1bbc01890c9111e225401e86070f8e433c363825f04de0a6c8018001218211a471a828502260bd47348d19228a208419082f30781000630886c70bd6107431b889711324514422826700020fc23e3c7c7112b0414377488f8062432437780a720c6435c35f8105007a181c12f826f0536400c44a90371c6e199444748958c0e00f412f829b2006450486791711c6a044c3ef8e6908f626a23efc0b92cc9041680c91711d7d00c637780a720c6116c23190c11c6a00c43ef803d0c0e0a148a0825f219e0a6c801889521ae0bd473480a9020a261468c4895814e1f7c3778607007a097c14d900304de118c71a845b218200c483188951cd202a40828987ab7a2616b4780ca912b029c3ef86ef0c0e00f412f909f0536400c2319063050a0bc4432c37d216d1f7e377870188c64062377d06321aa0fd443290c921aa1f7c86790630d861bbc380900304fa62b417a8e6905e6043468c914510420f04190470185de62b2377c7df10ca1bbc864906321aa433c36180a721ae1984c568701200609f4447c387024239a2380d0d721920bb43804865a1aa418c05383f5106732ccc5647df93d21f1e8a080a68db310dc36c47019cd25c7c23d8b3e8d2f0b4471a45f1859a418a0bfc2f3216d029e8318da713be05fc05390c9022a100471a82850be2433c14a84250cfe39a41768ec1200519fe01280a92f825a2c06545f19b4e418c4ef817f014e43242008e35004a0a1408a867f2006014413d85f121ae1b4c1ce82f51cd2053405480cb0f961f1c3e087cd2c2a037424c8497274e29b22f8c27b080238d401281150d7e5b1c40891450f9220840658321015217c47344401822a11a464190c104de107c34b90cf0d8e100234bc02b04de0a7484f900300a201dc3df884507e217d486c837b0d2b44ec84240a78c0e090c22d8463218238d4142802b021e19b405390d70daa0bd4734804f0152032c3e587c7108e1f340c090cf0c2e037423c82f3199d029e2318e35021e116c860802b130e433c33f90032d8e20443e480cb014e599233fc607053a1706bf99664884301dc3de87bf228a21141f885c104cd05fe83190d502fe0fd61678e3482ff43544ef9063315a0fd46d384212192045436290d70cc205fc33b826f0cfe433c2f4842513ba225c44f914510ca5b1c25689848cff09bc08a829d20065b1c34b914508f6208473483210be30bc41e0442188ba05fc86b83f585de0bcc80190b706fa427a0bfd0c10be2369c0bf90cf052a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x138e01880031dba04240868da7196643220bfc0b320c643540bf86b926f6435a0bfd06302fe50947344387839a62b2093c127100507360e383230001071e86a81c720c60fd434b90cf21aa071c83186c30062000c801800104de07341c398ad153204840808edd1cd10e1e34b81c7055e00020e6c697219e43540e390630d8617a4801800104de571c6d341c7a1aa00040e38e35039a0a941c341cd838e38d48018697219e435400081cd09c6379486790d50d6a0b7486b44e3a13e369c018826f0192156c8648327130208f20e6c3e3038f1a5c86a8001038e04dc1528039224a602a0e3d0cf0bd2400c13787af00863d0473484e3038e18440e68637206e225c16e91452b7a435a271cda72fbe109427147afa19e400c7e887af038f1ad40e390d68f5f17a413782c7038e40dc86b866113091a5e86a869720c60fd486a869720c61ebc36290c90d72435c00086530c8e19644f498ad153219cc25b889f0d611ebe34b90630002196486a870507ea197401880030cb230f4831900321aa09bc0bf89e91cd20aa46d398ad15320bd409390d72192198424b805282ff00c4001826f059a3f441548da7213e0b0c08490370642208c3d796c721ae0df40bf4697a1aa00041538fd1112a1a5a552c4a314c52256000900302aa0a9c7e882ab1b4e00a486a85f304de39a4163903705ba435c44a9082953f39941618e54953b450cb634a99816652924b3c96720b12a5e81695831c551ef63e687bc9127375c0818e4c847b287c0018a64800308f48018a97219e224c831827d21aa27a416786771c6a430441980012191224e8318da704fa014444990d4952f08f48318a3f21a9017602c805c947f0b3c1668e351a7e3f42215c56b1f0508f611e8e35152e2a6451f832921aa0b447e8803100062efc215867d178128fe54c8a97047a38d486a8031147e2a7254cca97047a38d486a82d11fa22a5454c4a3f8cee032451e867d14ce4adc51f4a9d847a0f8a54cc6b31c6a400c86a80311b4e009454c90cf0bd219dc06497df1dbd2a663718a99009611c254cc60104bd2a5e80193910782369c54acd872282182c3a44a939ad2375c0888f58951b14fc2a4913e8f1f15a43c74a6d8e765f4ca134a678ad24fb2529c56b2871235e11a86ef83560862215c7870e461f8a11ec23d0dde235c19490d505ba435c80180b3224a5294022803905b6294c7e890c11b4e39a442482750856433a46bc8d7066d1c16627800316911bbec06900321aa578c0218677219e097c86085e91092071c2e48da70dde1c12529c7870b2e596c436c86d1fa10b9ea1482e7230d292611c8214847b2924801832d05ba435c86a80b3294a03447e88045007217cc8608da704ea08f486786e3039e4322524d80d20060cb433b90c12bc6433c86a94a5038e21243728da7098a3eaa257c235095d291611a96ec94770b8c16f97fc946b18048a64a2facaa341a516d02121320b1c7da4a29ab0e0cf2504ca09156e3fc2504ca0904ea4d4c7da4a099af209cc6cb49e7a7ae61e24e8c9d113ce425c1398fc893ff27fc85d84251b3927fe20e841f1b41277e4ef90ca93e735e46d182c71b15279e4f389d0935326a486248a78f82229a4f3c28104ee3ed24f1ce651b660b4472749df9f920b1c81749dd9c9e0b1c72a49d19ffe3e041468ff0935340b41638fc6931b1d84a519486930f180444f497985361f2a4b3c10b1cb12376544806d1675227e357819b048e0bcc45c40a1801e001c050467f8e2a45e2089c67f0225226669f825b04be1c9c3a448658b4e625a422d38f04311f2e66583d88cff04540878e2a847708ec6cf810d1a9d184e37d83428a3f010c0258474805b00b464941139a8e044c6d54503813e028c2a6984e841b083411b44379a5634742728ca4847f0b34865423b822a042473040a785d60f62029c6132b4a5712018c03100a608ec36b8667014e274c3038da70d1e10dc867823f0506242211fc03100a608ec36b80a70c0e199c3478437219e274c6d3823f1c6a02ac01282e320060144281845b2192044421280cb2d1601da281c03100a608ec05389d31b4e1b5c30386670d1e10dc86782e30d2a400a21bc6170a0508fe4e98da708d2578c64190c1219e0a644b385eb030260d480140a780a600c446e8fd10476014c01880a71b4e10dc11f903712760b8c8018fd108b204dc1748e690a3e433c308867f2f7644d228fc6670dae17ec30b82ab2bce0e7428f960b091a1ac23e3c77929a5198e16e9572814f3f4402980310476029c8018663219208fc81b87c7127505560aa909e8f8f01440148469218217e420f83f1109a1f1403b810b12f1198e7e884378476118c71a823f2ae508ee018805321aa08ec86781c7086e38d20e3c1c705c61f1a0e3c2dd206e198c0e38da705c6400c30882e320060b7481b8beb1cd202b489a87ab9022206415c41c7838e3f4417190030f5643242ad909e8f57117434ac8492181156e028855b084a226444f88450f8606042e2837b21823b64842835f26f1138e22e90c8847743540298031047638d40188053086f0b746f243e39c6a43541c3c2d11fa108fe01882dd00a508ee86a95e31fa2071e16e973682ab0b9443240a780a60b8c01840538062435c1c3805313a6369c05390cf02aa400c141816f1c6a02ac01288492b8a4304408845b0f92) (ReplayFast.packedGroup 6 0x29e30b80010cce17ec73480a7112e02ac12385e50be20e72055c6170002199c83182851d7e0e741218984814f418c30b80010cce17ec6d38109005600c40018ad9048e0e742cb846308b6029c0cd885511f100ae0b7832b02de02ac1708da7000239a41ee80ab02de0b5c81b802b1b4e02b444790ce815b170c0558da7000217eca3082671fa100ae6d380ab02de170c734869721ae00ac867804f015a432421285c7114e2b1a056c5c302de369c0558e690d2e435c01590cf0002118c71a802505f900ae02780010bf649bc20c82d7206e02b401590c908f62b1c3de8878805702b420c80010bf6013c23184331c6a430401597c10f7e0b147e8815704be011c76c469782de0b8c05545c3864605ba1eec10b02060f7217ecda71cd2013c000845b21825f7c554416f9b4e0004831816f05fa170c14382951fa2433c64188930509170e17e816f0156170c73482fb00be1bb41768ad88b870bf40b786b320c6369c01880030212170c86b8321104620843e087cd0d2e433cbc489e08d2f013c00086dd219211ec56380dd083e02a435145c38212013c35980310006000436a86d32192433c2128ac70f8620941904489821e04541eece3508c6432217ec0ab10fe09bc0b790630156000473482fd219e0f7486b86ed07eb116c4f043dd85fa12220b7d0630156369c018800107ea433c14a85c302de034c17d83dd21ae1af45e5889b0d2e28f244dc221044e2d64555887d834214dc9cb416f8b86418c6d383f5219e0a5405580011cd2042443e90d70d7a278451e816f08b6053243ec2ef1d7e00043038c831569170e055887f20c6369c1fa90cf052a00c40018e6902122b6c86b860f0d7a278419088231042226c43e8ae12192109423d85c32b812b8622d800095b70fd424480aa95b3418c4bcc00108c60a12244c2ef12f23afa1fad0631b4e0a4405583f509122b6443f80aa95b3418c86b90c90d7e00042fd861d1cd211ec17e8bc5224e197a43fc2f707b1122600085fb15b20bf614e83d905d63afa055c0ab065602ac35990031b4e00c4001800120c609ec17e90cf0912435cb63914510420c8434bc10f15c112268018da70156418c17e90cf04f61acc018800300021b5486481151dba1a5c73442fd84f600c400180010da61b7486b8abf219102ae8018da700020bf424480ab219e0a0c43f90d715b639a416d90370d2a2b860b78e348d2b0b147e886770d292b6e14180512b7a205c40a90c90f86042c2128ac690ff0ba46d3828300a239a42f390c902161094c598ac68bcf00042318e351b4e040c14180011d82055622d97de81571224801815509120bf48018da71cd2179c86b887f21920f0423d810b00a20004ae288150f861f4c56380dd083e02ac351487f8782205e00084631c6a040c05580512b8a20543e187d32f82037420c84791ec6051c26b45e780020bf43db910d0c2e199c358960b0739122617e90031b4e00c4001800120c609ec24490d72d8e2afc40b90c910fe2b848678adb0bce1814bef95c095c300042fd8adb80022b662318ab595b20002244d00305fa2ad46d390630002122434bc2f51d7e1a5c14244898002122420090c8958f0004b0a80771c6a00a46418fd0956b369c831827b0062000c0008e69158e433c2fd8ab521ae2afc864846315b338dc2e09018958f418c6d3810904f600c400180011a32279455ec81521921f0c2318da71c6a4064be086772fbd2ad600086670f6e185c8868ab485fb0c8c17e47cb884a0144000888b1092205486087c308d2585471a42fd8f9609bc6d390030062000c8318abd21922afc17e90d6957f04544ff4401a0c6000417a8ebf08020a1217ec2fd07b12af63e590630002118ca1282848913199c2448617156b58ec35847cb86461f2a54ec45b0d2927fe35f8a9c8f97418c00082ad2b6a0acc32389ff06061f2c14249ff8cda0af400d8ab5292d0f7617b83dc92cf27fc4b34abb8a2a4e32311c5e9247e477a11dc6670bf60e7431182450f6e12f49dd8549112e159c11d4ab79caa0b14727489f913e351a4c2c6072a4e26142f24ab58be246648344ab3800628e2554d5a3030128feaa581ea93b358dc8fc416182c20cea3e5c3d905fa199c3e595b5073a17c42318897283526163968dce92cf430c6cf84232171227e6c582c51af122660d797e8912f0fa41f589d8912b003ca5548938bf619642e04833999233ac1658c929007001c20247af8b2e40f4685402d805a33aa34bc2b3190518de6e08e2909ca38ca089c1131b1e384408890588c2314740eb45f18e26373a2f4c6032ffd156e7e48e2d058a40ba271cfc320520b14713430db172375a11dd1990c31029e8cc93b68003000411d82ef000208ec16b80a709c60004186829d219e435411d82d70dce418c361883700610c3611d800105d6000411d82d707b20bbc018800321aa0b5c83190d70d72156c5df82ed061a39a451f82cf219e38d414a8da72e4620cc622847b2191156e86a82d720c628fc37344e39fa243542f8823b05ae00021fac2f907b10e1e02188988477000411d980d053262b211dd8ad301a40dc86a823b059238d211dd5e32cb61d22015c02b004a38a20e6c23b12ce363a0e3c8931ad105fe002800f01a1000600090d5038e0734831838707ea400c86a817f04de400c83190cf0d86138c73481210565)) (q (ReplayFast.packedGroup 6 0xc5414881311abe2cea098d0a30d29049e11e8b2f166e2d444b583130a722102053d493014e20b453d8a87151227ec7628a84814f163c2a285b7092a55dca499109014e000c43b8127050a2984534899d0479049e2c580030b1e15142db84952aee524c8848131024e312462083c9189a166c204853900da06940dd94c122f61f942ac8634824f44242a295770b1e16dc24a94930262162c09384218006163c2a285b7092a55dca499109189630f462298850e5214e4036816522f61d24399862b034a14342ac94c08263000c06e8c0b024f000c3aa813081bb05d429984d90006315c61e8c450b3a01b420481a50e6e48da053c5452aee524c33180a7142e607451140a7a926163c2a291092aee198c05380dd310a05942db8495024e2ccc46e895d0841037606e8b2e814f524c88485452aee198c0538a17050a286c5118a550a72102426c8076814f524c88485452aee163c33185b7092a029c5a28127168d029e88494930a8a55dc2c786630b6e125405381271666036c59d41278eaa1a54c078126814f1514abb94932212029a34acb29268a2cd2053c53309b22cbc59f8b37014e2d42331cb3114422d045a99345169d179e06483170cfa38642318ef68783077c0d083c08b8f18c46ad45c3ad92059418b879c8aaf066c4a0833881b70c7c1c880da8a7b258c59744898ede19f4603447780062c8a219c553129910860018a232d460e449674401899611c21fac53302ea376c0f643dd901a094a1e4c16502ea3cc462643c18a664bfc0ba8dda872f12848ce432180062c72183c3ad07910bf62c69872852b000c57d4291949e000c50a428594be000c50c4283871a2c52133c1df16dd08ee9a48b84841352449d6896882df545c6d441578d2222da0aac1a103be5b12098cbff0aae3002093c5571655037e33e83152dd214f42aa847681bb60745a840db834a1fa494040278762009c2aa8396815b12849bf40aba6922a42053c40900ef167439b93df23a50196001805f96224a645874031809e0192000c02b1b4e017c03b803105b640dc00090cf066e0b8409290030d2a38d2000c05f000200c403b802b1316579a018c05f0056369c01880031cd202ac86480a7219e109405690d708f61aec06d40ad85c6400c14187ca814f02ac8648da71cd2029c0158031000602b486b847b01ba298c53091272e4d037605590c91cd202b486b847b1b4e017c053804f2e46037480182d700ca40da06ec031000600ac03b8bbb0782369a056c05f00ee000430b87b70cce0e74ba482e70d6102ae02f807700560cdc4c0805e80ef369c03b80a71cd204040158031000602ac8648c3b02223d8c71a8239046a082405793d3223d02ae000803108c6067a053c3dd000101de02f80a705c2029c02f802b0062000c80180ab2192037486b80771fa20a9c86786bb1316299203bcda704de017c05382db2006037486b95c5102a1f0c05590c900a240dc0158031000600a40568077154a299206ec0a705d2017a056c125127502ae6d3805f0002029c16d903708c638d405590cf02aa3b82055c00108c638d415382c51fa1029e02f802b1b4e00c40018e69014e400c15090cf0156435c05690c90d76109423d80db987a449c62240ad80be029c80182a1219e0a647e88da7005209bc17e40ab80be2424053c26f014e433c6d380ab0f964322055c5e71cd1029e6d38e69009e09bc02f802b054e3f4401480a7219202ac86b847b2b7a20543e187d300e6037c0da8f6303f208ca055ce6900be34dc05390c91b4e017c1538fd100520004027826f058a38d423490c1083e1082053c05f054e3f44000826f1b4e118c40b8e350cc6435a02fcda70002418c24480a720c600ac6d38031000602ac056900305f6435c02f90cf052a1af45df405f8156029c056805f200502b601580310006029c6d3906304f628e45de8bbf015602b4864849d01e22eea056c031000604c451c40ab814e418c0158da70062000c00080ab015a433c14a8bbf0d7a435c1778ebf19060a12056d0631b4e0a4405690c90156029c831802b0062000c0008bbf177a28e435f849d21ae08ec5dd40ad814e00042fd80ab0c3a197c8318da70522029c01580310006131c51c40ab9b4e39a40539063005600c40018001200609ec5df80ab219e34643638abc8157369c831900304f600ac0188003014e25cc4ba80010bf602b433386170f6e02ac179910d199d029e8318da70002122405380db2192418c86786c7005600c40018da7084a279c61e40a7814e037414e82ed1d7d037606d90c9014e09bc8318da70062000c8018abf0802435a06dc0a720c600ac018800301b60bec86b80dd219e1af40988a6481bb029c06d82ed01b60a74000846329c5036e00080a720c61f7c0938284814f418c0158da70062000c0008e690212029c86780db21921b1c2128a65187a0534234843c81b7029c86790631cd209bc00080db07ea435a06dc0db05de2b6206dc0a7219e418c6d38e69021209bc01880030002400c4f28a9d2191029e734826f20c600ac0188003014e435c056829d01b6432435f847b2e3e311206dc701000102b68318e6921ae00046d38109009e00ac01880031a5e34b480195bd13fe20548a290c90f861f4c410832112f219b490f859708c638d418380a92bb20eac06e80db25d26184349875f18a5) (q (ReplayFast.packedGroup 6 0x18be6058c07163218bc39b8f3f0eaa26544c88c0330f614bc5278fdd0b76220437f91db263245243c9852528323002317c7550b061cdc3da8427118e23448ed921922921e4c2d591cb15a61a44568862f14051a560b298850361198e37f88fe8c6b2dbcb0c8b188bcf2b148858ac28b87029c590459d80062becba68a7881f745d407d44878b023f3a07dc0a701f60e942278717090e575ca7789a10815121e1d29641074a121c07d44eb96f2289c2138b7a890f575cb00873b28e60edc0cd88b9090e23cc4d2892d084e26aa17dcead20ce139483741718a5e57420aac27912e103ee2ce96410b3a45f4116817101f60bec0538bb115922c840aa8b7685f753bc348873b076e1e84a3980a70b8613ac56682fb1595170e0cd8c0d1aba269424e899889d7160429780a70b5a220c8ca820905f62c94b7a8b7a85f725c4188859e84132c8cb7a8b7881f716741dc97fd0e7653f43b3857d02e2029ca3985c320f21aac0cd83d50412306460684d70a2e086417d80fb06ce47e4725896e841315f42ba85690e7616942a48d5d0412090c12384ea81f7029c39d947309ae0edc3d085790ad2066ca77917d0e9203ec45c839d0bfe11b22e1c3b71e3a209a2ddc58323411676053859d180905561c981548b3f51f483e8d3c8b3b2b040b8917d1632166e5d6934d1805161e5d6945717fd13ae6c0883082e3029c2ce859f09d627bc0b844eba2fa08b4053859b0dfe13ac5908ac91e062dda275c59b0e4e1bfc8be822d0b0e1ceca3380a715be53f43a9877111a221bc27583b922fa08b42dd8175122e245407445bb927a05c22cfc59d014e30122cec3a522fa08b42ce86ff0b3e16ec5668e91164916ee8be822d0b76242c0b845bb8b021cec7489523110647043b88afb0ea65024698459f874a167439386ff22fa08b439d94fd0772167c2dd8e91123a05c22ddc947128a03a22cfc753119516761d2859ba2fa03ec0b8c73b28e60edc0cd81708aaf14fc9b193648aa349f490792b08a9f085410b85171f5d14360b2818d268646f411644278b16109a243c2273001121602d8f768907077483c8b7a86031a941db83010d4a4b2c1db948101d215a455d44279fba220c8ca91c111b510867129055059e42aa1e4c2070cd50f1e8bf83c286430c844bb806f14f90f061c8838914ed0c860da806b12ed0c1e3aa8b24815b1b8c3a440a7814e163c78a97eb052202b400180a70a8e55dc78a8c01014e3c542c7854724ce16dc24a80ad106e15440538f150b1e350441c80ad814e3c5458c80a70b1e5fac50a80a70a8e55dc58e858f014e151c2db8495015a0f04190831f0e765c3441a83068643029c2a39267164502b61e0858f014e151c2db84952aee499c78a97eb221202b45948b2b11c62ccc29e8409090a217c40283b3090d02b6053858f2fd6285405385472aee0c840538f150a8e499c1e08b23063e239405692048783163c0538d4115f5029e90d80a6847b2d040018c46824f1cec2a2874e81bb47fc1e340dbaf1a336a053c58f22121514a4985b72aee16ec0cd80a7044a0f541c183d1119e036c06e89fb140e27f45068a0f14161a4c3aa892081bb066c46784950a8a037456585e7159903765398a8914fe29f45428a870d261d5406c970f250a120c46387330aaa5d543a540db8b1e15142dd80a707a2524c884957703360f5446783830b52036c06e80f92212524c2c785450b7608941c180dd14a214e42db84952aee296409396590fc253cc11687ff0e52214447f87492c06167c31583ed0b16109c2048a6a824f28cc515823d146103762c785450b760e0cabb94932212288c50c8a1b143e08f451040db8b1e15142dd80a707a2524c884957703360f5446783830b52036c07c80dd00da14e42c785450b760e0c1ea82250b6e1254abb9493024e0f240d083c1045a1ca4b0188ff0e920fb478b862b25a90f262f38b7a847b1d5446a412780da14e40d28b7903be0f04116872911fe2164a60858b18c903762c785450b760e0c1ea82250b6e55dca49910901ba125409381a1047a31749a48c5e847b077c06c94652266046a093c5e7171903765c58c6118c603741d9858b11fe167a06ec6ff1716318462d81df1e0603649ce822d0ffa1ca48ca88a517dd036e2c785450b76029c1e89493221255dc0cd83d5119e44242a295770b1e16ec112838301b62c74a4985450b1e16ec1128b2315f62c9c06c8693024d036e59c8b3516762bf43aa80d92745029e2c785450b7608bc05380db0a8a55dc0cd89912311036e0018a790006163c2a285b70b7608bc053957703361254a49910901b60a1450d8a1f0a720e440d287ed14224e1c00188e70e760e8c364833881b7029c2c785450b6e16ec11784952aee524c88493870746037406d813180062c6a06ec003167e2cdc4b58539072206942ab92810e4e1fac4299470814f029c06e8ac10a8a55dca49800314fe2a2453b89fb150a0e247f440dd814e03742d487f481bb037458c4127862e23aa06ec5452aee442406e895d02610376a498b22814f029c4168a78814f029c39185452aee524c884812701ba0a44884858f0a8a16dc24a81a50192000c11e806d0b860fd4601423d80062ffa06ec0030b1e15142db84952aee524c884823d18ae30f462280dd0a7201b421081a50e6e153c9b5850c824f25740938b190263) (ReplayFast.packedGroup 6 0xd9c0aa8f3f045a2c942c08b7b03be611c52d436789020552055c0e318120554b0f80aa86cb220444191db232a54243ca415582aa000c07184bc82ab038c60480e3164a0554071836516f6069ca5483b30bce3c021b2c58502aa02ac071832b2d12296c0d280c906ca2ed49fc86590e520d9c11682b500d20fd21b2d45d093e359a0aacacd01c7038c07d80a702aa30ba071c0e302aa18ba0d8c93f0006271a071c1b102aa02ac0538b211342268c5e88b7701c60d9452b40e386561534824822730c626b41b486b30546192c0714365878e4c9a071c02101c6236434e8e7c836306c40aa85c283634d240aa80ab014e0e940d88b77014e2b2452b8dd507aa0d945d893f90dfe1ca434d8c2286cb0e4c3b641b1874a055405580a72eee2dda0aac0fb02aa143407d8155181603ec0d8815516fa2c9c0ef89b3136e0d940558f3f1852130435f8a5d07aa03243f8849f092a12946108c17089a188c8ec44c186ca120611384c086cb055407d8acf02aa03ec0d88b7d0b060d942868c0a86cb14dc05580fb164e077c240822d0e524fe45db839311fe48420aac155036202ac1d28755014e153479f83650c7e08b429785bb0dfe4fe44b8832b0da505560d881550156154405382310eaa3d4c64d8537239616ec44186ff232a4fe43a48657014635cc0db934311c1154657d974314f105560d880ab014e0e9419a8155045a14fc39493f90e9225c431c827882ab0cd43aa85830a5e43d42dd88830dfe4704bab867902a906c60d880fb0a1a06c407d8733159e15440558c0b043a1afa399c0fb0362154452e850d015603ec6058b270b060694399822d0e524fe43a48bb70cae0e4c8778c168e6703241fa806900da3e3460b4551836203ec28681b101f65a246054481834a23042a886ff07264fe45db42138812155a0d8c1b101560e9439485831e7e4fe43a486572d12084c53c8b031636120450a42139e7e1ca48bc87330a7e18e48c885830e8214dc8e5927711060eac8ca91c11f5e5d5c10982190cf20f5435e944b008262123a0ca0115861d04abd88a2836302ac0d8961f074906c60d880ab074a1d54116852f0eb629e450a90f50b76221437f885124824fe43a48b030c56195c0358d8d16351d6e116852f0eaa160c87a85bb1106223437f91950c7a47043ee93f90e925d5c32b86790e8205d426781ed07da03040648471146e294424a92028e832a8c500875b15851c4647f81ec8e0b26444ca987a836302ac0d8858321ea220c8e097570cf222048ed8755099a1cdc3c98691065a1baa36ac175099e07b41f68aae8da73534aee8ec286cb0d9c1b287490d9346448a094168d7f1acc1b486590cae45047d581c10656230cb328cd6898302ac19a90490a9a618c359836900fe192c15186c9048e130435f8c9e8d93450446182bf02420e7418146bf8576236235ed5611e9a529c77b4369ab4e1d241b4943a8d671534a0a8ce503a1198e7a6950b2ac1158668a8d17204d055626680a70e924fe42b081548c6b231c7f088d082af382c1688f968157029c0558c2d015603ec0538c2f02ae02ac0538c2a8bcf6224116415782ae02ac0538b210fb62dda0abc0ab014e055c38280a70156055c2f389eb13da2f420abc157015618be05388bf0b85055e2f3821d0156029c59087b52362055a2f3c5e7015618bc0538b2d303a2a0a317c0a7015622fc2f3c0a7015630ac2d387550156029c5648b210cfa179c52b83170fee402477b816502ea0774116859309b6594c4b445e7814e1ed446391db0442055e3aa873722924f640ab8c1a890720d4388913123b615542a995fc8157120c055887701562c9225ec1a3150d120e05580fb186a120c25e80ab1e7e08b42978b252c322dea25ec0ab01f630d424180ab186206ac10e929d045a53e407f80d3220e307a241c0ab186202ac2418b2516f62b342c28694890707e40558b25159a16148e58883111a46543ee83b5090608b4394853f23223ebca8084bd0431120e0ba92b103da120c0648a5a897b240452d431194fa494453f412b8c5e0c42055c0ab0bce04ac3aa91d111be48640d18003097a2a122f3c0fb015614360018b26897b3cfc87a8b44815703ec05584bd062214345bc9349164514362c1850d0eee2bea286c50d1e7e08b429787550b061cdcb0c87b5118e23448ed921922921e4c2d58b730d225c145b8450d8f6a231c468913124324c9c8e58a8e8623160c5938c3316fa19f42138a5d0d2a2b3c113850d28565f5c5db8c1706221d0225ec62f097a26944d38b230bce2b2c0d5821d279a61ec52c897f2025179e3aa85830a6e472c2dd88830dfe465447f81f103da0774064907914b112f63aa8583097a24b449887370cfa5d5c46388d123b648648a487930b562c741da869116364cd407f967714f243c450a44bd8b0612f40d5821d279a469479f8165045a14bc3da88d1243221bca3e84e9076a5ef424a83ed042e15ac2bd812108dd12f639b87550b061ed421388c711a2476c90c91490f2616ac8e58ac50d222b0c50084bd0bcd18be2c189b3136e2c9c619867d084e2974c3d8acf2396220c8ca91c10ee61dbc33192d2815703ec3178c0b01562e149a48b2e81572c6407d8c0b0c5e02ac79f8c030a5e18d2055c0fb181618bc05586a3a3961a5e44191c10f691a560ef95231106465497f86952685)))) (q (q (ReplayFast.packedGroup 6 0x2ac5eb4289835e472c44292410a6e063c07d948b1481084ec0f93f88417136c73c41af81f621ec0d78acb0512063c500821301f60e0410585ef1599082e56787370b0a1d5410588811106476c8e08793298a1dca1c0ca010cae196456180a315461c941c58d9886372b3c3aa85850416220c8ca91c103e22ab43b8420b8a7e5e3c63e849f15860e0456241af85122b3c1da818f14023f7444191c1232a22048ed80fb0b0a14fc1058acd0b2a494c390953702ca06bc18d81f0841714fc486890b0eaa1dc48a486ff158a5cfc7d7936501fe082c0248844863707742ae855f043213ec07f8ac48513084c116817d0a5e03ec0ca8acf29362b3474083830511084e07d8ab083db195cb49418f831e14dcb4491cb110a4904a4581bb81f623220c7d6891059047e0058f6281f7047ca6480fa823f105c07d8003023e002c4c88c0b031e50dc414859a831f472c44191c10c7a4654440853701f6000c08f858518125d5c8c286790dfe3ee4600818f18066214278816517fe07c42ac81a50e6e4a320c7c1750daa07b4064829081f70c6c07d811f00064e1c39d9505082e301c8e5888510a214dc39d800309121ca4c248c371802084c5ff40fb8006047c603811f0636161c20b91cb0a6e1c8c00185a70b32220444188850c7a214492089951322302c0d2873701f6300c26d859524a614fc0c7818701e6101c3bb98610375101e39187610ec61fa4a0d82571e3d06ee001853f0b2a5afc9f884db13222654bc384550d0a11a45ff9119247e128c2ab840710c903ee0018175099e03ec0dd83ed2e962ffa2c3c003001616a40008587180e000c2448ac08b0f1ca433f874922821fa2244c8c52396220c8e09195000605d4969983118110c6e18d811f082e16140018c070b365e1c2c3431b823e000c604811f0636105e08f882c8637002c29b8ae71106470400184890dfe105c29f91b506361b3412f87d30e9a1be451446cd8a7e002c8da84f10636197c12f87d30baa28a220bc0030b350fd619587a6823f047c19583b50f4d0d961b293f8823f0fd408f83b900161cecbfe83650f420f648c8857d300d047e08f83f506ca472c441919501921c4208fc11f2d12296208fc417023d046e18b811b0d9a034c33c932d04311c1e0588a3e810f0fac0434203abde080a1d7c3af0e0d057e2b8815e8bcf146c2f345c3859e170a3f4c00b2b0d1f8600596228fb7002c95d47d380164b62180c32b06010f0600183c08063042c01844fd801613f23e6c00b0fe91f2e2a48a8a8f7f002c74a44ef89de05fa3dec00b1b991ede00594628f4f002c1ec479da4ea365233fc7390cfd1dde00592a88eeb002c870437580160dd21b8c00b06e10dde005837686df002c1b7436d80160db21d3c00b074d0e8600583a08747002c1d141598bc60562273c76109cd141e00585068edb002cb7e475b80163ec23a0c00b2c6d1cce00591468d7f002c69746b3a7260642351cc1124890fe6bac83f88d370d144c44063876a018a31dc56f26e518e60058dd2810f12ec04342038976080a02bc00b00ad18be0058d5482bf13840af45e78a1e1d3a2e1d05d0c75167639e92f08a9f0edc92540838b2a020a1cfc39f20fd13061cf8d6e89070d1466c4481a9c222aa226c0511911106e2c5969e823f106c08f84271869047e20d84a907ea472c44687dd076a16141b2844d135e0c5c064811b1356047c069974700d201b45da8c15064645a432e8529056a418483b444d8d460fd2079c0ff033603ca20dd68907ea02ac52d43f595960fd420bc3b500161c8c98b946307b2528c2f892f287eb5a24500842715990f1e2228dd286d321ac11643678cba279a1b2c6ff0e523a4411640aba396220c8e084270f6a2972005c0a7001602ac59040eb828e04ec529403f888e12dc07592a503d2079c01f80208157002c055839f014e22fa005c0ab00161d7c98d836480170d94005800301560e7ca1b895d164e2c0c0d1838f14f2478c93a8b1e86cb02ac1b292750016000c1cf95cf16462c7c18a852f0b022574c11436586ca002c05593870b390d96005800314f2068c593418983565c5c0c1818901e61dd2005c0ab00160e7c58c40e3a4ea312a005c00b01560e7c5b780e324ea300c87a88812262573c9938c0a81c7002c055839f16de161434a8ac0801702ac1cf836706ca301c00580e286cf02ac1cf8365180e038c4ca899126410d9605580e324ea0e7c601852f035616141b28291019212a418b85ad110622348ca87dd03da047c0b2841686cb02ac1cf8704801702acaf7868b0b2e49d42a68723262e3e5496486570c96002c6c0840514cd038e055839f01c62b04055839f286e2eb42cd92f925850996192952a81c702ac1cf80e3270e302a071c0ab073e029c07182390e4616146038ac105220c5c25485372396032439b93e9110632ac1b280d3232a05d41d5854f1805038e055839f270e302c076858501c614d42d7888524822144441863d1102476c42b841901560e7c2cc8c071322265456084a30b0e244c39b81a5064a300407d8c0324a64f040c3806904c903ee26c8175099e21cc20d81ba81c702ac1cf80e315825e1c8e588830c7a02ac391839f0b36300c3d3908881c702ac1cf8bfe8157038c0538c2d01f6038c0558c3482ab0ec424140ab8156000c0718b248157038c60480e30156) (q (ReplayFast.packedGroup 6 0x8b2055c0ab00f608b401d8b5d144e05f411392eb01cb22a47a9834b1e8902ae03d822d032a02ac87a8883232a5254b7a8ab0815700ec87a88830c7a2a3c5ae817527e62dec39a8e8080f708b4297803b00f602ac513961914b902ae005822701564c5c3918f6524f6528c1448739078d02ae11398632092002c01d80e516fa077c05591ec81cb153411389ad0a5e586401d858516f225445bd895300421a5c2d685ab093a2dc40728b7281570eac7d6407b801608b401d87bf00f64c5c39194a321ea220489880ab16fa2b3cc3686390be21112055c22d007643d444388b1110244c400587232082582433c93170c561efc9938a2712a602ac8128597096e144c3c4898d091502ae5bc8b73093a49e2041d2c316ad01ee01d858500f62dec34a8acc80f704ac11690f5110647048ca803b0f6a0824565403f8e4e0dda01dc0830156153401f81ab0076000c4c8899518161cec08b8c0309b6063c5f983a301ce01ec86498370e8d045e01d803f0006302c9c3803b007e000c6058995132202ac60480e7222624645e640e78106000c01d8c07084e302204fc06f31a1020e055803f0076000c52794ff181500fe01d800313221e4408b808318061c8401f84f117fd00fe01d800313221e4408b80831806494c0b2803f0b0a228c44191951075020e04f94b50105027e01f90f51106465401d800313221e4408b80e70076000c4ca80ab13221f6c603872300162ffc25290f5110e22c444687dd020215340d585a70b2e027c0b288b523762eb4203878d0cf20c5c06496332e11027e2cb87230016153404f8371082e101c37c873d2dad020e01f803b000626443c88117132a02ac2c28c01093e16c4440885723b6020c60193f107da5e1c5ff93f5122601bc6038eeb1759020e2c2803f0076000c600849f0b62220c8ca808301cf2f340be883a8107161401f849f0b62221c458888d0fba220401d800313221e4408b8995015606ac00587db0e46301cbc88f2f0756046a01fc03b000626443c88117132a02ac0d58585149e00fc239821b23ca436c9f89253030a062c38c8e8d102620ac01092930af6020c60084152ce20da2041c791043606ac8f28e8d0afa1cdc4c889950e320eac92981852526062c86d8bad0106039c21882f905be5e4414340838f222ffc0418535092e5e448ee403f8156153423981170076161400189950522086c746856b0aee15f40f381ff0332554c01f857b18020474c378bfe823b5654440928310ae476c4898c06822f00ec0018c0b03ba045c08e81590156153401d81ab0b4e000c6048bcd1232300c26d821918fa06ec5ff42198076000c48c8c03015615340d585851102220c8ed919523825c9437f8faf283a0eac10c882b244d077608e803b0006302c01d80ab0b0a000c60482910eaa086c076832d13ee1bf497083ab092a1cdc5ff8535297d06ee0dd8086822f11cc001803b023a302c0558f3f0076000c60181171f72300208bd0f50076000c604852f2a320eac4419195015606ac08b821903ba106a08bc03b00063024297951901a60eac01d800321ea22343ee8883232a30244ca80ab0a9a06ac2448bff03122eb41878116891343d444191951102215c8d5855d08350476055854d0912047401d85a9000602ac2c28c0b074630246038bcd0eaa24647ee8c0311063d8c00091c10b2607249e38770823b00ec05583a3023a0a42244c473000602ac01d8f3f0a9a06ac2d38995181630246038c030eaa3f74297888123b61cdca8c914927b20eac600869101fe086487e85770af607a42ce8493296a5bc4292802111e23062239c003015600ec3828a4e831b06343a04087898a164c1fb84f1010e1c543c244438dfe4ae2218c4d30df9105ea0b854d06ee1d34154809e85130924121836e813f1534a0b837706e200f404f80110686137c39c984e81cf00848af80e683e316ac25186312d9905be00f83e727e2066208ec21b1ec500ee01d961f015503ee1da816e80770ed401d40f59ea63d141bd8f12807702acabc81dd043a06ac01d911d05120474048847301560874abc81dd0356085ca8b858503e203ec8ca88830b6231f4bc589d713aa03d208ec0ab035616140ec81d10a5a0594ab1403b876a02ac8d28289043a00ec90b8f531ece0de47a240fb8b0a465c7ee403b815608740d5821701a645dc9e68069234a00ec0b281010b4e1614005929d01f60f5c116830b0a5e43d44548883111a1bfc31e87dd0fd213a408e89d3294a0fb424a8470850f41cc6d782871fbd0e0600280110d650da60d58368852742541499058852f352c71282971c750da6108942f08850a2605591a5279a00ec10e8289076a53e4a8b88f301e503ee26f873901f6140a144d7c5015506ee39e9366835f1fa430387d281f7153438b8739086102ae07d985b000602ac560418f894a127c5ff9357180103ee0dd80ab81f621ec0d7853723962214920948b035e02ac0c780fb14820a241c093f90bde0da21c0d1cb110a49041c04289815603ec0d7818f051217bc5208bd7045a065418b817506463ac2144c58514822f5cba38ba284273afc7599018815706bc07d80ab23962214920853729162f62055c1af239622149208537291602ac14481af239622149208883238203ec5ed8213070322445d140ab835e472c44292410a6e522c0d7818f01f6) (ReplayFast.packedGroup 6 0xc493441b819a112c7694417a0d641cc87386c721c51056ac78f9d0b2e3aca055c0ab1ce9101ec578f2487fb01a406a43f580b63c1a1edc883300a2c9a1ccccd707320afa1e3c2c920290e8eac791251f390e7e9bc8cf6873302cc9e9436985ba0b6c09643659dfe3ddc1688de0863b14dc29a8a7c863703c43f342878c8e5d82138d7c724d60cf2105c72f041509864a4807b13e9086603d8a12841749ac3f442099fee36241458f8683ff0cf4be386f90e9507ee360905a83e7191cbb541e79e321d3a0eec3e907ce10e2042c08520a506ee1bb815d06dd03f607e8527082a22ca07ed111092615ec42240f781ee03f4955418f8e7a1524baf418784e635fa0bdcfd9214e0a2c6d64087810e030a0b5c07b018504ae01d80c2823704ac08d97e50a1504ae08d8d7f04e2362208dcd932fca3e9a08bc1a70766491c93440e7893a12a450d40e58a6e06849ae952281ab14dc0d0975d2a45021e0739339010e30d408d80e50b0a586469a88090a6a127c3488c152e0a307a043c0d500f614fc08d81df01ce03942c2812b022e0c6c975863f0cfe05ec37f816b136e26cc7cd8187010e305a0c3c1a722420cac7b48c2082f74d949fc88130e5505ae0ef85850eaa5c941cc85bb118e234427f913124325d9c0fd40d5823603942c280d518625e0461a40d78342267a06ac1870236039403d80d5101e13c40b286ff26863f543fc888311a63f74b928c3281ab14fc0ef8585269226d44d88c33182e12a47ee847d0a6a069c4418885272e44848ca91c110a2035c06a8c21268607cc105816502f605ac0818faf319e1bfc1f685bb0ede10bc3ab87590cf618b20c3c11b01ce04ae9a48bda823b3bbc1a48ef0823701ec8da853f00762dec0738b5d12a6254408d964116fa1d5408e84bb0c7e021c5b885350b761bfc9fc92eb04c21caa08dc03b01ca040427540e780f6046c03d8f3f02560394080803b0b0a16a41188acd16f630c429b91cb25d2068444283ab272e214406980d9183e111c88680e7182a08245da412b80f63cfc03d917d0076039403d85850e526214278936502ca0fb4095869526922b3a095ca8f16f22dc487884a90a12221208dd1b50e5262149fc87d30cfe061c1a140e58236039208ec03b151e616c5ae411b80f645f499c40e581ca047408d818f14b9046e08e811b03be30d452e8acf066a4ba408b83ab0f4e2f6a08ec03b023a063c52d9349144d04760959349023904ae01d8a2716f62a3c19a85372396221492081dd30122d7208ed4c71599039603d91b50b260e9c072811b03be30d461989b3136e297433e812b17b6045c5678589044e0b547ae975b0619046e01d8b7c81cb039403d811b101e0594744411b83be48f4ae68c14822f4dd48e540e580f600ec2c28a2716f62de44a887b511a248648e585ab151e0ffc5b8407b823a045c116803b0b52046c0dd817d00f615340f3811700f616a401d811d02364bac11681bb02fa0e0c07241e79db222a465f81e7088501ee11681bb02fa01ea0ddc5a90076045c08e84f3023608b495383ab00765f6c5ae407b8b5200ec03d8101023a045c08d81ba83cf00340b741afa6321d24a51923e823b08b40d79495022e08b403d81af068a079c37f811d26324bac3a4873d0e7200ec395895112a618040ce411d845a01ec0d7817d068a040408e41e782fa00ec88d84a916f106be0f381af022e582c03d858517ae12a469a8bda83cf06bc01d8b5c835f086408b81ff262e079c7b287392b0a1c8cb0481df045a06bcbcc87b68433045c116807b2c1219e498b862b0a5e16142d78887116200ec5bc84a92e11079e3918f650e721b243f44117845a079c1a29495022d0826254831d00de18c40f895990859079e0f3822d0a5e16142d78881226208240ef932723da2f6c1d5937c8413079c08b822c83cf08244d781e70b0a08b429785af110618f40ff80572c3220bc61a4209845a14bc2c2807b0b5e220c8ca83c303cf079c01d8b7a83cf1614116852f0b5e220c31e81ff00ae00ec0f38953105d079e01d81e716fa08b4297832b03b9079e0f3807a83ff082403d822d0a5e43d40f781ff156107be442924111064654440913103be05d40d0939d30b207ba104c03b16ba07fe03d800b0b5200ec080903083cf040401d84ea823b00ec2d481ba81cf002cb3040838e460a2202bc2490486015a03dc07b2c8201ec1168083023a039c52e41bb832a08c4740411d823a08b403d8083011a252c03d822d010604740ef83fd01ce2f6a08ec5a9007601ec08d822d010643d408e888114ba296c89891db03cd046e0dd811a83cf077c32a83ab07e90476005811c810700ec513808d16f6020c5ae817d0e12535c43887bb30122a3c046818e810700ec0f38b7d12a625448898a8f02ea0d9404141e7807602345bd852f29362d7419a81dd9a4e1e9a0ddc39f0e4658247b2943703061ce41a181ae831f0e9c6b6411b811a08c4260411780762d7448c8b7a80f701ec08b822d00f6046c227854d2bae1bfc45481650e82063c47a882e831f002c824822719c2097c9e2411b8236002c01d85a9023a08c4500954707b5047611681df0b523d8c015814128fe47b208dc07b045a00ec547817516f243d444191c1232a582c5bd92d33061045e9be83b700f502ae1aa8e6a80f708b403d80ab01ce52545ed40e7a8f2))) (q (ReplayFast.packedGroup 6 0xe9c267877f04fe165c3be84f3049a120c26e800b002607742a681ff09cd0776006815903ba0cf45d7916702b6364226ed86105d632f2267c26f0c5e633426782eb1a99133e1d384f3049a09bc3178df0832306440ca80492a9912ee1a280c2896b55b41c5c2dd2b1d0d661c5864c815702ac1ac83531c290d667a883591de1047625a97e1023912d67398e75068e39aa055c0ab1cfd12066bd872a88e70e241c58b0484c309846628d11069e33e2130c2611982334a130c34706aa34020eed3dd03ba09841ab83551af612042398e84891733c48df8ca2880f101c79b448999c633d41608c96883b17e401b828d083a2034bf844819af60cfc74e8ea300120d54a688e8284ff1444290874a84130a646774187841253a413f818687a3538c1e888c288e70b046db444f801a5adc34785df0cce0dfa1fdc93b1fa1078e1fd8dc703c613946dc43fb85860b2470943eb87d60fec1a485c31d310fee7078dfc87d736ec16182c9069238321f4cd4b059e364a1f3ce0707620d241cd438187020f9c83d835121510f9e1c083570692422a1d8d0451c3a0b0480d439b9b763a821c0cee31d760d2c76343699bce41141658e1c8637379c749834907f50a8e2a88b2684c33bf4327420d864636f20f2c0a72411078e8078e0483bb1204a768fa48373016c7b641b19e4a3bfc1628de0833f160c06f831509fe608a0cdc1e32e5905660ac816f800624b20acc11f132104b6123824329c5047e08f812d09e6091c12182490e561dfc0ac830b079e20040b78fb3203e0b1c846416f848a0de4aad4159825a047c279824304921cac3bf824728d2559c7c583471a725592096c3a7023f25f41218249240103562b495208027004c03f80d503a103d611384f306520f8206ac00d001e0e0204dc2b32eca0ab203ec00d00161c8c98b9609051217c42fd806b0d0a41a2035c7e90fa6610412f401f801a1e1c2f485910a8a186200dc00d125a2f4200ac6bd07aa0d92006c015033612dc2f1800d003e0c6c44b4015802a133c00d81b0802b01ac03e801b01aa005447c809b02b223b200ac06b02b201ac553801b023e26ec252807d00da16a407a800d002a02740cd8237096a35aa08fc0d5003616a407a800d002a01ac553809d00fa026c0ac82372cda256206ac01b01aa240c0358aa713b601f42d480f5001a005404e819f2cd9035606a85830b5203d4006801500d62a9c04e807d003617842f185cf2b2211fc24a812d2ffa034c1d5820d11ea4dbc44091312e66047c001816e81ab0354035819b07ce0fa4774947b13f10356035819b07ce03540018ee9128d067e0ac823681ab0354035801b023f05644ab40d580fa01ac00d809b2bde273a04dc53707625d1469888df0f2e1a4475b812d092a034c28285b280fb006c07a807c80d7006c07a806b00fb2444001890480d7006c07a800d002a026c03580d500fa15142a48239033d01f603e801b01ea066c006801f0bc60fa4b4e912901e608ba03ec01b013601ac06a8943002a00340f280f503360f9c0d8823900fa12a444688870fba22c408f86910d9e18ac91a819f813a05beb368936823f066c096970501a6140449b40d582ca0f9c001817502e6271427b8982813723a400188f880d7006c07a819b07ce003400f85d70b9e005408f809b01aa24d44a18929073601ac0dc9241110a01f4ba7968d032624dc32f85c680fb06c403e8537095216b206ac015001a03d408f809b0036000c4e5897500d6035208fc01b01ea066c0068015023e01a404e85490cba077424a84b9036201f4930411f8036047c00189cb30d203560b781b100fa00ec06a895682df006c07a819b07ce003400f974f2d1a064c0b789ba823f006c07a819b07ce003400f8943023e08e4ba7968d032624dc036816f894e12cc6ac411f8336047c2a2969c823f006c49a8943036201f429b8633299d006e006801b003e005464f84730bba173c07a816f023e1a3cc14800d002a066ca5a809d089e05bc23985dd0b9e047c347800d033652d407f83b5003603442eb82170a2e14a413083231831047e006801b01a2173c08f416f801a006c06885cf033e0a8c08fc11f064605ba151c19f08e6003400d80d101ea0f9c2ee801f0b9e1a3c9f884bb0b2e08b40c9823104c20c8c12f819b0b460f9c1f584dd003e006c0f5881b21be1de4c5c885c84c300342e7927b04c6230a0cfc00d0036007c00a8c9e82df097c1b483d51d0d047e00685cf1c5e20c4005826281eb067c08f8261033e00342f0801f067e05bca1d81d12b4e0a8c07a4261833e0e9c7b1419f833e087c10e8488833f066c274819f2d8609820cfc4e90456122c1c184eb11f6067c49f44eb87ce4fc403d893084c313a4115848b001a17742e7826104c611cc34784ea84c301f41f38f43045a098427d807b0a5e552449244fb92c224fc9a489f089d70da41ea86bc89d3133c11a4369aada0da4ac744cf891612ea260c54d269512ee0cd83e707d66202245c00d00360342244c1b1007624c223ec34306e111ce0cd84b50d4e3ada0f2c93511d20c7c4a141bd88c649520bbc4d32e7905a60d2948c82ab0554971403f84ae00fa02ac7550a6613641c8870b00ee06f491e93a300aa18540b4817703ca1eccadd444f870600aa063c38d018d110e1d383e0886308e410b442d9392000c4a0442792e6) (q (ReplayFast.packedGroup 6 0x20427a86ec810303b4266824304f60044040806728422e9219dc4cd053a1bb200ec0ed099a053401e91410d4a0074374829b2af90bee04b913e857f000c01d8c50852f190cb39427fa6f211b213dc5a71df6083e12180210ad2012c23741df9c3e37241a88e4081e73e44393836e818f2c8c10781f90b0a01ec0638bd704f603cc0ef8af72a46220c8ca98892685077e1d9974326923e8497c8af481e709ec0638bd7041e07e403d85a924ea03ca063c20f03f200ec5bc827f041e07e403d80c7052e077c63d8af7002629c41e191951106203ca098c6283bf031c0ef858527924d243f78af52d3e004c5374297841e07e413f925300f509fe10781f902ca09ec7d083b3186509ee10781f900762de211dc4db0e4214fc8da827f232219fc2ce819c841f11dc0718b2f04f603e423b8b2f04f63154107803b047509ee23b80e317c62cbc107823f00762e140ef90f307661ff48ca8fbb25da312a11fc47701c608fa12dd8610611038e23b8b2f041e09ec5c2829704b6077cba183b323da038c56b429788ee2cbc13d8b85041e0a5ca9888de852f083c23b8c550eaa09ec8e68b8484f711dc597803b04b707e46034183a336029c390985d27e101560d087550a660e449e4870b078a01543f28182847f030c597420f98ae000c5a841f9964630ac25d81f917ae5ea41078a6f11fa13f2107cbd71e2a0324bd480a71c6a44242648da7041e2bd40368c60841f029cbd480c91c6a360427e41f998563c54bd48a592f5207e479c9349014e032454d91091c6a1fec5c541f995ee07e479c8b9e83f35ea40fc83c30fde44c49ce8f3d18cd06fe191811c830709ec0df40f39e7e08b4079807b0a5e1604aa48b5081e72d2463b934918e902160d588f103aa02140c180f3041b611401041f58aa21d320f2c13703810636764839e823b0474391956e82fb37e44248e3a82f35994757411d82f2181c08e817d0ec201aa0bec01502f2181c6a181e5005505e6b04811d8fc600560058383002a05e41c184f3001605f400981f5023a06340ca417d802a05f41c1800b047e083c6578cad1dde083466b9193118508361c18cad195e13cc383820d0eea39ac3a8877f0ef6599c15f423fa7ce0cecaa588c2841f00541c184f3041e3c9c1a7834d1e6a39c43bf8398841f13cc00a817d07060b2cbf1838307321df43c1820d1186323c6469860841b0e0c1cc877d0e0e1db48b88cb122cd078e33b9555228e08fa0bcd555228e36f47014015841a05e40f184f3002a1caa106c179070613cc0fac00b03ea1bdc90b80aa83eb002c19e417983c6002c12e825b2dde05e20f1c3290016451c1c184f32a96078c02080ab068204720f1c17d0e0e05fcaa587750016451c0ac838309e6370c01080b50676078c242418d89e6002c0c685ee83c7002c3be877f08d258746c8954d2aa50646067844282fb05f41c1800b02b203ec02083b5228e13cca8d811c82fb0e0c00581e302fa0b6c0c8820e82fb078c1c1800b079e546c0bc84f302fa1dfc395417d83c60e0c00583cf2a363a1c0bcc38309e6002c33b8e6d041a555492b93ef2db207d427c8e09070208b41648b0b02fa05e414b8a7483c713cc00585e30cee555412e825b2db255bc6de84f90b9a0024116833f03c60bec1d8839b1c7a0d441608dc68bc70e0c2f18cd7076a19422f1c383118506461c18159079e545c10a83d7042e15ac2bd80490a2e06ac0c8877f08e917860b187e10675139649c8637059e3b5485e84e521a517768628fc7059a41622ebcf5d1de60b34795454f8ce6047a006c00d0a9d173e006964681ef003407b40fd801a03f207dc00d01f506be00681ae831300340c44301801a0c022e3c00d0c45170e00689d88b77003499445b3801a21121bfc00d06fd16c600688d88673003419c45af801a1e122cdc00d11dd162600687028b0f00343514569801a2eba2afc00d154115760068f9a8aaf00346e84551801a48fa296c00d20d1149e0068df28a4b003439f40e9801a03a2288c00d0c750676006819c8a170034a944509801a22e2282c00d1dd5140e006889c8a03003439644ff801a4e3a214c00d085113f6006982c89f70034aa744f7801a59e227ac00d2c5113ae006948689d30034a0d44dd801a4f6a221c00d26750f5e006928a87a30034a0142f7801a4cc216ac00d23f10a3e0069198851b00348974227801a48b20eec00d1165055e00690fa823f00342f24021801a008207ad8bf2e520b1c0ab409b9b3e1aec6d0401381ea089c197809b09fa0f5c00680f50126089c88181a90a9a021419795b500262ebc82496b28137026c1d380f5044e0cbc1eb83450a9a004a04dc345023d004e00680f5044e004c049832f19c2026cada8d6503520bdc5d795f0823f03d4049832f19c2026c11394150a9a440cc66874f263206a4a2887212aa60bac1e840f583ba0a34ab880f5161a089c194960b0f9a0f8207ac0f500f6077458140f5844e3d8c006828d044e03d408f879d05aa0a3c00ac77f00290a3e93a8e9b09e9063693a879e823f063408f428d8652089c22141dd865207720ecc50f0a3a0762140c281051a3a9a140cf8105023ed20bdc17b09ba0a341478d9889bb4b747e044cf801a04dc067891e890711d409f846c849b04dc8aa423f94ce3aa20ffcfc9047e416a0eec22707c2089c137862f319a) (ReplayFast.packedGroup 6 0x34941638cc887b7368c6c782cd1af10f5e0618b00879f00ec58243c3874e0e6e3c0877f0736002c9bc948f0322537489d83e7017a11d21cdc3c30cf20e6c005948f03225374305913b07d50f0ec53800728a60e6c005948f29ba06441e782cf07850f3eab381908787387c1a48dc88763382c1618e3e873f37847bb82cf1e6d0e6e005948f070a10821cccc9119ce343a1cbc50f0c210e163bf83a68703185c2a7436f865e00521a7c34f06aa0d1c681434f99aa0d2c661434d9a260d3c6634339872e1f5c898885727c90c762d28671284d0c4635c90e285ff1bec3b44261aea60982177c45f26a10afe37b97b2852f0a5c62184a114c50a5e254849d14c10a0e00593e684f70614010426587a24bba12cc3bf0741085631886d083db0cb42a4865709a607b432086870d0216ea0f1c3270a4d0646005881e831b1a9428140eb80062c4a074c4a90b3d038e4648b12817f30140018b2081030f041418a7a803b01841dd80ed0486020433b80bf003a078c09d8190803b018400e9387057d02fe04080610d560eec076801d0486169c05f8607057e102c113825f0b2e137c00298611bb902fe07180810cee018435483bb01da03a412180bf019a033c2d9856b0af6063205fc67700c20eec07690fd29fe00ec71782bd000e4cbc12f81930c16139458f408180c2020403083bb017e09549be40bf80c21cec12180ed07761aa487e8325003a03ac15f8215057a02fc28b8f910671085671782650ad103ae030875f0b2e090c075878d0c1613dc131948f0a3e02f471740eb80c2090c07540e980c24e1c07440eb8c0e0ce2074c0eb01c6007403083bb01da536461582bf0776090c07486010709063603083bb01da090c28f846d08ea04f41eb40eb80c20eec076801d04860b74192831d0cee0634075840b19de078c9c3870e83c711c40a382150ad615ec24140eb80c20eec076824304b2181c1eb80eb0b65063603083bb01da5364071801d1f620002071c06101034e1c1d240638002361c831406180c2000c03198b1010102fe076800f019a07a405f82f303b901860c6801d018e62c403182ef0d2203bc29e80610b06038c26382970b5622048ed81e30d262c9a0f1d1d31685038e00e80c731620bbc34880ef00c2018c07182ff04f6078a17fc18d003a031cc5882ef0d2203bc03080630a7a038c20c929505fe12740f142ff85fe2d0a177c18d003a031c03180e305dd0bfe18898212e610bbe1d2867d21ae435415fc60722b5078e1d290c8831b62c40718063057e2c92071d8b100c60e842cb818d03c6038c7768043064a38da0c6c01d018e063418a800b20c6038c177800b003a274c00042fb864a097a177c00b0b2e090c3c587871aea62b417f8fcb019a033c27f418d80c60634596812b031a018c59687cd0b2e007412187230f121e1c3b087630c0e00042968d42831b018c01d8b1882f3215464191ae81c7018c1d0859705de0bec2be87631d1a45bc0bc80170c260bfc071958106e1038e17d876322de15e40718d0b0996165c076857d003a063428b82112b160002071c2fb0b2e03b4177876322de0bfc3c38179000e181c12f8325003a018c071845b029a450483190c9060b1b1c86742ff8af2165c3bc872f08ea22ec89f42fb8b2e169c3c58d2d30c10bbe776800702f1018e1218221076a03ec194819100c50a5e59d8693166909ee251849d166901865a68693167901662e9844909b9007607684cd003a1a2c02c8061029a5a9c3c793790cee1ddc17d4061803a016412184cd0d1603b41c0826900c2183413d876105ee190c74b87b884f700740309379099a1a2c0768059070209a422b8243083613fc2cb827b0eee418489f4061899a007434580ed00b20e041348243083613fc03081350b2e023423680d508920a5c1d0878c852f0164121948f0a02190c14b87b884d3165c33b825f0e660354b1a40598b2e1a2c26683330cee11c406a965b0e661e3200ec32d01da1334121801d044222640a7815100b2018200ec01d0076000cc588c0480c3133407683810486018410886772afa10aa00ec243003a09a42668b310dfa0e6c78d8b4a84d30bfc18284cd01da0e0412182ef063a13fc17c85b303ba15ac2bd82690cee55f4236431d819a07a405f42ff81da0e94182801d05fe03340f480bf05e6257a17fc4cd04861bf4182869d01da0e0400e84ff057a0bfc1d5831d029e01841088c830cee10aa18ec3a504462c6418e839f15050c7659385830c6a5d5c33c98ac80b301642b44305899a03b41c0824306de0184110830480c313340a780cd00c10c16266824301da0e041b7801d069a0e6406680610446086c1d883b30cf245c423494eb060a0eac18e43b38cb21ba21ccc4cd01da0e041b7834d003a05340a791410536025c04982230dd219e4341839908964464b2483ab063a0ec65968a8316960e7e5a69657301d0c7618e839f16665464598439f8736160c1ed8ae6873712f45a94399853659941814381808600f40a6434d8076000c26680ed069a03340a7822318090dbeabe825f0c021ba21a6c4cd048603b403082230677000c040c03b1809018644c8ba4803b1334076801d01021a9437480611a7d020606780cd01da133412185a70c0e11acabe845901021a7c23f8525044e137c13d857f0022081c5d24081848655f427f84cd0676))))) (q (q (q (ReplayFast.packedGroup 6 0x57c0f541a9835255bcb0b41a9ac2e182c00c81270a8a16dc89580dd00ee486c05387290e2e0dac18e811f2346063c2bc913f03522a6423a41a9ac2e00643058717014e151490d807701ba44ac2db812706d60c7408f85090c2e0eec2d2861b0c3a38bc021822f035a06a47df8020863b14242e98767063a0dfc10386d9070238bc021822f0852075a093c0dd2c2e029c26f97e7024e17f41c084ba832f07f411781a903861f8206fd0571b1e416c4248fe681bb151439d95972c2e0064a4983d1089d01de00c819680af19cc3338f9c8033442412382430a8a029c00c812d037a3e7200cc01927f605bc4c8401982b244e4a49873b0a8a029c00c842d00ee037c49989b90b16486c47b84a72aee037402b8f3f1385015e4dc853111ee255439d89bf2e1a21a402b40df8006248c0ac9139014e1514a49801900ee10b41d681a701bd01de4a28003139900660ac85df048e090c00c85d90ba21cec977844f183201dcab6832f27a5037647b89bf12aa243c06e89b88107020c27e43018ce61b9a0cbc5450019016e26d835d045a065c1b083f306c2010c02d813b0602029c005977f04710c061b095e306020e5ca6e970686030d84af196d506ba136c0cb913f1a3a31fc5178d2308462b7202dc30109b6065c89f85730aca11b40ec836109b6138409f96bd06c2010c180835d03b2136c2ac912500b50d860cb84db227e0c042b9856508e90c0626d8197227e15cc2b283010dc211bc18086df0a3614642b986e10dae181c26d8197227e090c26f8565041218a42d7430186020d84683430186020d7426d8197227e10dc2838569036e329c2118391187115a64e9839706ba136c2ac450786c2274c63f443793a60d8463f830106c2348c4e9839706ba136c0cb913f0ae6159415395e3066e156423781b7028e3282180c51b0a1e0c04a6e977c86bb34b41ae83618016146c28794490a0e1d321aec4db09c20d742b4835d09b6065c89f85b30b760d8421b45bb89c2137c19f835c8b670d7426f84e100160cfa2b4c04706be06621aec5730aca136c0cb913f08ea578c28d850f06ba53743a6435d86ba136c0cb913f1a0e10dc67e860b0412337a2a7c22d1805122e00396648877122c6964197832e10ec245c00b26f110ee24585e7032e136c21a860d09be537433b865b0c920a9c21d971b070216ca21dcce3097611a421d448b832e146c8b48676822f180408b443f9926321c6754439853a34fa016c00b00590e661cc843f0872322c1ab8c94887f0e6465483571a7510e633c82cf0732328c1ab8cf2832f090c26d84e10a32143c21c84c7098615a42dd80432a4e523c8a3946d0c0210fcb2e8fb1013200840cb80b319c6122c11682390a9d122e64282c3091516ee2b485730a321594287847529a2555401e97848b670e5c6928ceb145e34a435c8aca8ad3002c696443b99260b0467544398a32143c21d9141087115661168ad500062a022a7c3a1196914fe74f82c51d1514f601589d32ae9149e0b1815b06e10dd61ba8eb5010d09fea68827e8a0b174c2e485048a4b1c1c8b3450186ee3b5c04344a18d821aec86842c9a1320b2471040e78a02039c2508b3c80b7016c7a745058a7e07d2281c5030932128c5f8450397da12745f4450181ce287227fc11d292d13e615e85cb0bb601aa27bd7b70afd112e28e851909c2112a033c5130a2e019a26ac9dd1cc9105655b8db28603181c023825e843b03ac58a4087a926021a0f6c54d0c7d05c627b8ebe810f05c404381ed0656064475f41718322021c0f681712aaa0cc427b4171810e07b40c8832b1f3a021c0c884f6810f07b41958086807300e402081d0810f07b410e817102b2021c282811c810f07b47db80868563001ca68421d83da06441ec819103da0ac4ac7821d076e021a158c1910cda45bc80c408783da021c589421d86560ac20b8c1ed043a05c408081910462594215fc60308d20afa158c0b32cca105210ec21d03da0644b1e421d843a07b41988191208d08760f6821d03220ac455c982f174d0ac60f682b1043a05c40c8803b14ee2c0429b8891248222145738b170d160cac20a42b183da06449f7802a843303ac0618b1483db03ac58a949317c200ec0b88101046a06447b1417186020864075819102b22c5427c84d517c200ec5af82b1105207b45f381712c31135627c84d5043113e60758301162a13e42d482b1018513e615880eb06022c545f0803b10b62d7a180c2190602266c19a819109f2259401544f98322371401544f7b15a549c71b4301843206449484219a92608645128a470076284a10cc2192926291a10cc301149603ac521819102b220a410c44f59d7e51b471b44f3a91e6032180c0eb14863edc50980c3142603ac521807b26920c0452644d38e6e1ec21f2c5831f9d0c763b3831c80b3172c02c41f5851207d204fc499013d09f613e89e4803700ec00d41698a6605a202bc05702b10e06123838085130a240ac424184de1b4a08bc2890c7101de00585c280ab14cc03b8391022e0f941208054897b181c30086e480ef48f42ac80768977338c67582c31a490c8608083eb00060c8223fce2f294a3e7207cc34501f1117e59c8003187d112e0338020888743b4a52442b814e3b5ca69819502ba54ea210d16f017a172c68d43eb9236253a1f3ccc91a4a0b3467542c799c6) (ReplayFast.packedGroup 6 0x24b403e87490dfe29e414f9437045a2c4c16791cf164105ee0f183a681ff03fc00ac015074d03fe581807d01fe05ec49681ed031e132409a9290831f2c0c07f817b031e57744e841eda0320f8c19a86830b8e028a07fd3d70e9239b433b860b1a8625b44ad8b1a81f72c0c589825d20a101f603e964101f501f606080ff00ee01f49fc83310cc60f0c831407d818203fc03b8b0300fa07b43a4823700160f8c8318a952cd6130211bcb03162655bc92d41ed8e72192c3a1806b25d62c4c12e872a80fb004c07f9493164201f40608a1523be569c58d862b0a6a129403785ad110a214421792fd07da39ec58e40ff83da153449685e90aba1a0c39c82072866569c3a5956f16061b7c13c40fb83da24b407d868b0aba0e9c39c943301fe38d207dc0130a9a07b449680fb01fe4fe432c833128661624373851b0a4208dc23090ed0cde157cb2f40ff83da2c0c1c38039048103ee03b80391c3101f649685830b022c9411d822c80370b3c5908b2700fa2854254801b15f601b669a85550865006e03e8a1500da2c6c59382cf1642006c53c90f1110222141da91db248252d44488b1d16064524191830707be0f6203ec06d16360b3c590892d00260a8c11080fb065256aa036c2cf164201b40099689054501b650a8317059e2c842518535164e24b4aaf8881110a215c8ed93c92482244c57d8b1d003603fc1da90fd14f201b40d28891276a3c5c5818b1302ca01f43f09885164a0954116859f0d2203f2167d7a9142a524c591831724ba442479e822504562c6c58e8afb14f20684036833884b324b4414808d811a096458c427b834629e2101d1d111be486400183af282629e41018b1a84cf099c58c41d5831609ea0b0c16103a909860c8800b04c10b261648eb885970d3c1a68cfa8583002c7d4815927a604ec26741df810e2f5a03bc30b1e9a01dc1d88e35001606441e18e4103be098c2e697b11c3e0d2c712407786160b3c16090d5207e06441e190eb0596011c1ad807685970b3c86a800b06160f0c8758191058240fc13185cd2f6242341a590aa83bf0644023835b03bd0a5e0738003052d0b2618d82cb059a388c1a38368850b552c1a042818786523c71742778af6056c45e847484d300e419b42498a9a07ca11ec243048e3e7211bc5290a2a07049e981d6835b08f424c845e820f173cb258020810b087c2a38084814b0bdc0ab878a80cb00f46f640398502041a00cc0a500ca0b6c16c8019065a0cac01c82c90b960af405d86ef1f1101960d686a500c906b60838019065a0cac11b8249294a06b4a4980b104d212ba11bc327020e0064196832b046e37fc67784c5097908de0518da706420fac5008285000601c44bb41ad820e0064196832b008652947a09493016212bc11c82770ddd041e08386890071041e0d681070072172c8b740a580320caca49832d014a08dc7b140a5a9260cac032930f077602942be899684ef0eec03241278afa6182083c1270dc21b7c00c832d06560c9caba82db05ae433c71a8fd1219239a4801810704ee2acc50842c9801a0192124c0191bfd0196a498019050200e42e5868900ca057e8b7980c80cb00e4140824902be0064195868906160c9c032956d05ae192c4e842818072077630593e081bb0b640ee406580ca0372134c1ab04220b949b64249a9260064196832b1f11091686790c1200621246d3402f9c6a55d47e882db05ae00bc2f68e69309a400a0e5c2c9204106b600c980c80bf19b4aba40398072006484f4039864e0cac02f808702b20d640c6825d035a0064196949303960f8c1ac912508e600e4095823483970c9c195805f010e0064a49815906b2063412e81ad065a11cc0958a44824f00641f1405f835a0cb4193805f0e52049c67781cb2a965af43f041cb824e524c1938cef00320cac196980d05b20b6c059912527a600e41b685e111ad049e00c812707c5046611a8118838708e408c4127a9260064196832b064e19dc6a194dd08e21b8c2608d7c815b552c3f0405f864e1f4c02f86fb00d5017e19381ad015a017c05984f8815b02b40d68019064e11c433b83e280bf4c6c19387d329261afc0af8019065a0cac6778501058e017c02095690b26385a02fc2c70d7e0c2c2a6817f2dda07240e181270c4a000c504805e824f0b1c0e581c3024e189450441ad86560c9c0d6824705ae19b436b86df290a17a49eb8551048a18a416a8086835b1b7c9eb85e9290a06b436b8019065a0cac19394930d0609142a880872b4e1d3c16a82390a2e18a417082df147610c406d8f54848b0d642a895a6840f15342d841ad80320cb46c082432ae9057e00c832d06560c9c0af8249048a090c12381ad1b02109c70d956d05020dec36f8ffe835b1a2c516415f8032057c84f41a9808609a20cbc67708e1057e00c832b064e057c3de808682bf0d642ab87630d024ada093c23501bb0f3c5de4077a11a0d44772401986560e82006c5450032003403b921b0032524c2a28a6d066e1cec3b2876709d21d3a03bc58f01ba585c00c80a702be3e7403b81270e2e1c9c205412785e64df203bc15f024e44ac2a280772436585c00c873b0f4a509c1dd87670b4a07f416a81970b39057e2a2873b0e9e585c3058127225615142db80dd00321cec05385a50a1206a4323865d06fe089c4c38e2f21da55dc229857f040e)) (q (ReplayFast.packedGroup 6 0x29c06e848b1dd903762c881590cda029c2d082bd30c2003c00380b90a3a037441940a3814e028a052c463274d02069d38081014e118c2798786810301342d4800d0186057c8d493a7028e09a40ac895d033a4afc04091a90b22151405385a1003e02940e590911a0e0f220cec0a70be20cf402685a9001a030c4ae821d02b20ef42719081003e4244a6e83491d99057e053817080bf0c04717404da4ba524c02f81830099017e026837302be029c0ce805f009a0dcc0cd819d809a08acbd48318809b08ac0af80a7032a013412e819d064613d20cec15f04c6001c0ce81d72cca07420ebc15f04c6001c7eb82bc83a3029c2c88eae833b057c12e8263000e51b49bc822d014e0c8c0ce413d8b1e04f20ced66509c902960f9828e809b0034bd4822b014e057c0ca819d009a140421585a903a2075c88484c9014a0c8c16b818707ad029611580a702be0654026850103a2075c2c780a53019075e1f1805f80be1a3a0e8c0a7009a028e0ac801e809b01342c780a3014b118c9d040a3833a0134051858f014e21b2051d1092926028a026d1090099028e2a2815f0e62079c191815a809b0674191819d014e0f4c02697c704a2138c1bc8e1a809b08ac0ca97a90146163c9d080a702be524c0ce8545014a056c39881c908b601343bc845124de05642d082db03a2112caae41d182be1cc43bc80a70b4202ec69682ee839355b43c597b71006299a052c15903ce1d3c2f8873d014906f62a281bc833b06742c793a12f52029cac7858f074600240038f9d07ce08942d08453039219d40f5857e8393029cac7916f1f39067605387012212163c0538ebf22e21e6cb32415f83ba17a42e580a702be066e05383e2833301dc831417b854e1d220b0c0130016241c1d3415b8b9a175432f40138742004c00a413d8892147a048c0db06762572023c56b2f99004e2a68191008e004c3a4919103ae0aa477340138742011c00983d530a61ea2009c013008e15340c8800b07860e9c3bf877b070605848f581d12c4a0b2429180913086034202cc383074d011e0238323027a01641d2413d808e064400593190e921ce4153848080b3011c2a6800b0e421e043bf877b058209dc02387810e4215343bd82c10efe09240058159051e112423a95b3009260ecbe49604808f09240058159027a146c29083a702b605ec3a18721051e0ad4023805882f70e9c09e8739001609240ac817a82b70e9c09e8739001609240ac809102b605ee3a486530339056e290851b00160564390828f00b306640ad8058827b0e9cc1d854d0e9656cca198249001605649f88781051e1dfc3bd817b2aa61db4020842902b6066c8818383039204f49e741c9ab5e01620cdc09303924a942248de908d905ee2a6874b0efe1e04c1d95b32866029c0bd80932e5505eec1d854d0e9656cc9f8817b07060e820bdc00b1f521dfc3c0854d22060764a088523073620c46c2817a831f45bc1c541898d0a17c4391852c82f702f427b416d82da1b140fd416da1861b0c82c4169996611b20b3d34f227d03fe28181de81f715acc3040ef807a5342074d67f1811028601c86e8811b016c221407d80161fcc1369162803b03b400e800b07764e1ca6486a9064a161c3f485cd0d1e3e74ab5958e803b090c12a84fb003900fe00d8b270e6e257403e8b1f0a5e00fc50a807121ea54644408b2523b61e543a983a123a900fe03e8b1f0a5e006c593873712ba00fc87a951911022c948ed808d0f2a1d4c8ea403f80fa00fc58f407d80362c64593827b164e006c03e8a1501422c8c58c892d07fe2c6c074855323a2237c90c955e81d314d40508b23094601f450a801b164e1cdc4ae91dd2a921a443498afb01de2c72050c07d142a006c593873712ba24b412c8b25306629e41ff94c3163501f600d8b1900e22c9c39b895d00fa2c94bb89833010e3cfc53c407d80362c64038892d0e42059c101403f9646006c58c90f5111a20fc01f929b160500fe591801b163243d444091db226201c450a803f164e257439b928909a61e6457d8b1d0d2203ba01fca1500fa2bec00d8b1921ea221c4588885248214bc496873b21b629e40d28391242605a49b08165043a01a419283bb270e541401f8287164a2c74113927080fb006c58c83ad062a006c58c96a521e901c6591801b163212a40388afb02da0eb4036838907222c9c10e8a792b9e0f945924071803601c45918a790a6e2c641c8819a80e32c8c00d8b19063e01c458f84d90a5e160487a888100fa608c58d85991646006c4ae938b163a1024456801b03362c6203ec01b1632121c00d8b190a5e0eac0cd801b163224b41c4838f043a06245814071964612a400d8b19063e01c4446883f00fa0eac4ae9187164a3cfc2c18f4b162501f600d8b1907960e2479f821c80e3504cbc78b1b2f0e2c9200dc07d074e006c0388a15076e0ca41ec407180361cec0508afb059e2c8403e8b2500e22c8c254978f11025b0cb868b1c803701c400d8b22814301c4591801b00fa2c941d3807116460b3c590892d0e760ee4b7194fd07b21e94110851106161a4450a80e9045901f60388b232c16006a038c07d14f20b3c49680ff0cae192c32c8b1b01f62c0c038800b072636646a181ed0142079413c40ff831e2c9407f8331125a01f40bd83d9075629e459085372a325904593418f81fe) (q (ReplayFast.packedGroup 6 0x6c000802f00d60c8c1c3402f8016006c00082dd005e00e419182d90cee077c01590d72282433c53386b50f46031a017c3291531006e0058001301a0f8c05981e500550006005801b068a00ac00091712cca003c003801729a2406419183291ec655fc34d40018016006c6968d2f00560d140b8853d026e07044e9846b000202c4876866b03fa597c17f94d28037006c031802f001600ac6978d2d0a7a04dc0e089d308d2118c23580b11fa243040ca866b213e107486786df243d00be0058063003619b48b882dd0072455c90f90cf005e435a031c00b003601ec03182470cda45c4b329019001e001c303949729a2097c3db82f305d61bb415984c5099a081c04e410d8016418c9fb8e3480c7002c03d8e371d7e320c021846307c2048c01590631cd2433c864829b00c501ee005801b073a01ec71b8ebf1906010c1f0829d035d01ee005917120324504015406380160efc086401b8016165c00d821300c63bb4245817080c7002c34685970036084c08e868b2c16031c03d846300c506be091830280c7002c015806321920aa4182407b80161a2cb0580c70d1a165c00d82130486064408e826b07b20f8471b966505e6588403d81af1d56105a0d7c00b0036165c109811d055200aa03dc00b0b2e084c1ec8e37017a0ed408e825507c208c493a816b0132630a00dc01b0b2e06fc0b1832306520b5c8b881af00f607dc5d88e251bea09cc6fc407b8016082c03d41af80164e445d141918016165c17b81910e361e220c8c00b05ee055c95b416b801600aa0b1c00b01ce1c8c0ad8685049211a49f881bb05120ddc0d796bc82b3000c01d8c428257002c20a40ff8a9219148b240eb888e5352073c00b00026034aba8ebf0d1604ec9d282588003002c0738597256e0004005957504c234b4ab491670c12058c34d40e7801600043b0980d2aea1de4a69954b067d021e0058f5880030004043800104ba16a410c40878016021c0758f8904b23afa000c00b02b603fc3bc80e704ba1a2c02685972aea3afc130812b09b643b40f2800081ff002caba800b2082039c0ad825d08c606440ca846908c601342cb812b2ff613c4aa6804101fe144c7a0848c825705ac58940e7801609740ad868b018e1a3402681592aea3afc2318459032a04ac0158d2f1a5a09640f2812101ce02c4b8f848d0c421372095c00b1d7e55d40ad868b009a09742cb812b1a5e34b412c82710f8e1492130c00b1a5d0976173819084b3002c00081372ae90926005957484832eb40018b028477002c86b421d801632d2075c21d01d600ec5f041058016041211bc24709ee0bc4225410da006043413e408381060132116c00b1b4d088600590628407002c02182f51f3901ce0db8053ab8a20543e1866500a201e4039849b094e014a0fdc045289507ce23d887883db107cad097c083cf000c59f41e38e0e448a0efc00b21a90776a49949683b3002c12182470619075e0058d7c83a3002c80c41cb8016259a0e4c00b1a59019e092813700cd06c60058d1e832b002c864419180163afa0c1c00b153e39620b4c00b1eb5058600598ac82bb002c7b140b780160f8c01c80b682b7002cc0641538016175a05bc00b1f3a02cc9e9954b06ea029e1a185db057901f600583e280d7002c6ff40598016000200cc07d0032002c03e805924ae0dc4300806b02b61112035c05924ae18042a4874b0e7201aa03ec00b00b2495c300825f000e13e47174059854e00f60058198802b1124241400b80160e82009c1470909002e009803d002a002c1d3838306de01640b08489193205240a985610efa0bbca6880b7001207aca4f806080b30e9c009859706de01640b4877f08d201f202cc3a70706005400581ca8027004c02c81c900270054009819100160e9c24281b10efe59a47a98f7b06ae3a02009c0130016552c8b0815d0016029caa5916107aa0e0c0ca948f030506560c8800b02d23b9c304846b057d057600a819100161214a93959c814f005400580a7047205740ca81cbaa4e12120cad59d0321057600583a8807b0e840ca8015001606440e58e25007a37d41aa8353068e39046e48fd302ba0d0201ec03d0397002c6e281cb002a05a41ea8484839711ac234838500fb0644773807d0e5505a600a8df102d237ea0cac0c1032a005407a819100160e9c3bf8e9b1dcd0656060803d8eb600f40ca41c9814e004c11c4195801653440b04169802a37c469c8f9882c3005403bc07720e20f1c70c40dd818e011e06e90e721ca1ae483640158742011c1918014808f0e84023800b02c20e9c0b482b12cc905a602381910f061dfc130986105060b2a0b0c77d074d011e02381690786064400581612f8e0b22023c1690026002c0ac8191017a0e9c00a85ef0ac6011c3a481950ca6191c1cc84dc82d3002c0e4916f0b9651b417580bd01665edc00983a7002a17bc9608781055a0abc21a816883930f7c1d3419d817a4de428f84750166589a0c1c00b1c921d220afc23300c208e206ed0e920e21ad43619072814b15443a540a3857a597c05e916c810301340ac80a70b22060c8d485f1274e0204051878b03a21e1c3b1800701661c7c1478eed0aa2563c0c7814704d20b5c2748629081e0722051c545014a481c040866d2352524c0ac804d014e028c38f828f01ba092412e833720310376026822f0ef2) (ReplayFast.packedGroup 6 0xf205bc26100fa07248a7408980720222050c54929c9022633b81d100430084234845d08ce0224121860d0cee02dc05082f7044e00e42b78575076619c4b2f865903e9028635080890cee190c22e8469014102de5468089804211a401c831d01665eda010c00108d2115c22e804508ce58740bf851909c2136c21d83e7058e064412380b3016e09a40109435011254d20c8c17f087611a41f3813b043905fe234845708ce15fc35f937900720e820b6c095017905ae37a86fb06e104f60e5843d017904c60008b1d0006300208ec5670af20d5a087c0010dde292200ec001003a003405f401d800200ec58c94c908ee0034a008c0d023a043c00180bd062a2c841dd85350b06550c44191c1003a1e8c3a99718803b14d4aa1888d107e160ca7f869103e2029400e83c10799047600082910002003405f8003299201c2087c003270e2c9200fc289003d02f609880bc81031c8c04040dd8e46007a05ec00117fd02b60008238814b000412040a38342127c8f49464813b1b7402e4083855e09c420f836c80c7401c211900480bf0884087812280bb0dd4116841f0329013600081d6808f00041f9401982760572004c36f00a60d82000c0012f520022008c37d06f20a0a007c105005d0026004801902b6003c00c800900fa02cc008400f803200240ad800f0166013400493d30159003e00c800e8037172c38640198012006c00080470492524c3368018808f020c000402d9e1a453a00dc1bd000100662f4868e802307040b5400f80fa0026000800f00220e1c00d8009023a077400c804703ba0af42e5813d04bd005e3a4874f0e7a0b52008c00f0022180412f8009000e599469f803c80230024007802d00220174245957c802313fc3a480110c16097c00380170ce6037202ec05f0e92005c023c60b2fe500b654c80098012524c0004009800200b4007811d0c0e097c00480072d6e455c0ae85a1044a15142c791091832146c0f5866a805b003c1c3806a803701340004017857a01da008c00d0001003e02380630002013412a825706460f2c11585a1076e0ed42c79109292605b40bf85b5017a017404e82eb0566005c007801103d608da00bc001076e44242c7804d0b420ed4121802d003611d489f985f0146005c2cd40a380420aec05180a4805b01342d082432cca077400b985f0322064c0d9802d0c35027619180470751017644a809d002207ac0f1848900ee33a402e866b0c3e1ac20f1d665003613da05ec451017a01da0bfc0012212163c02682550646466ca1880bd0751011e0318001009a095412b8323079608ac2d085a9076e0ed4383944b294a05fcaa580b50366163c8849493099207e41fd96bd080a011c92a846d0a1e58744b487790ec211f2023d4930b1e2a642d085b508c612cc1f08047053a186c0f18302808f0acc17c804687f73b2cc5440638646018a0b6c58f2aee12cc223853b2861002e005816c831f002c0c741898016062202fc00b00bd0fce0058d3287db002c3ec42458016091211ec00b04790fae005853e87cf002c1f34251801609421f2c00b152d037e00580de80af002c02b41c38016070a08cc00b02310f8e005855a86c7002c1b142c780160b1a1f0c00b09750f7e00589f287b7002c4f143d9801612820e6c00b03990f5e005889e87ab002c1ed43d38016277a1e8c00b13510f3e005847e8797002c1f043c980163aca1e3c00b12b50f0e00585dc877f002c25a41ff801607fa00fc00b003d026e005809a8773002c1fd412d801604b2149c00b0525044e00581128763002c54941c78016071a1d7c00b0f5d0ea60058e36874f002c7be4033801600ca1d2c00b21ed0e8e00584d48743002c64e439d801656221cdc00b1bed0e660058f80872f002c716438b80163ffa1c2c00b1ff10e0e0058e288703002c72f437f8016424a1bbc00b215d0dd600590c086e7002c6ce436f801640aa1b6c00b20ad0dae0058f5686d3002c85d436180163fea1aec00b21710d6e005878c86b3002c3c3435780161e2a1aac00b1cc10d4600590be869f002c863434d8016417a1a5c00b1b490d2600590cc868f002c71843418016399a19fc00b21690cf6005909a8677002c7af43398016400219bc00b1d150cd60058fd08663002c7e6432f80163e3a196c00b1bd50cae0058fc48653002c7e14327801635e2190c00b1f690c760058f9c8637002c6e0431980163a7a186c00b1d9d0c160058e768603002c67642ff80163482179c00b21610bc60058e4485df002c6ab42e180163b4216fc00b18fd0b3e0058cb68597002c64042c98016410a160c00b1b350afe005905a856b002c7b042b180163f9a157c00b20b10ab60058ffc8553002c71542a38016351a14dc00b1f8d0a1e0058e528507002c7f7427d80163c2213dc00b1fe109e60058d8284ef002c6b4427380164252138c00b1b1d09b60058e6284d7002c727425d8016397212cc00b1b6508c6005902c8433002c7f14213801640ba105c00b1c01081e005903483ef002c81041bf8016362a0ddc00b1a9d06be0058e5a8333002c726417b8016365a0b8c00b2121048e0058e34822f002c801407b801639a2031c00b07b100ae00590210586412a00cc17b0e92045c2a580188037002c21f400180360004015802f801627a2015c00b0002006cc56819915320f8409a802a8037)))) (q (q (ReplayFast.packedGroup 6 0x740228122803b015c1138103003a002c16d807a803b0074022806a8107198413795ed08f2135c32e82568103042c0888258808b020402b845d008a0074892822707be0f44085944b07450206005803900b244241fd913e80af002c01c801d0016008402b8045027e04ec02c8167010217fc22b84408103077c1d282dd07a21b041e9405f85ba0122025c67700961834153859706b61d8c05081f480bb01648848ff3227d015e0058023004200740ef800b077e012435b8e3900a7051c1b24049868e0b441984023864a19da00ec053003a012401186050016100c17d816280a700740248023001e11a4302800b22b61a3c22d83f70806015c192805280af002c1eb834b04be0a9c04d802080a702f433b801b073a10941f1401d8046003c02983f7017a11a4113845b0762181434786690806012426d822b229e00740638057094e08141ce81e31e7e098a00ec469044e116c1d8802307ee007400681f880a7089c024802308d201740e3805f26f2014c1eb405fa4ea007c056405788b60fdc02b80bc80bb003c024802308d2017400f872f24ea089c056925303b20ec407b985680bb4de407340538256040c1dc820a80931814007845b00bd008e00784690c0a017489f84050046012422d846508aa014c02fc05f2eb5015e25380571b55017e9d3805880af015c253835480a702f4005839d02c60f5c21296bb22b60f8c00d83ed12f60944137805f0102014c0db83eb0635020610c82c50735014e029820b06320444113844d0bee081c3a28073a40e016202fc337065e01cc1cc405d88b6003c232802a80af042c08182a880870c94005402b8a860162007c0390017017c0058469005601642a29207001d00ae007800b013a05dc05e400f8016017c113800f039a02bca528104801f002c231805e8017002c02e805f005e010c02b802b087208dc05e800f098a130c02c405d801e117402f400b80be00bc0218057005610e4007800b044e11740ff4057805e002c02f8a9907c1010e017800b044e017c35f83011c924de40ff402b80be00bc021800f0016529454c944b08c243b40ef805f001e11740df800b044e060c084802f00ae392401582b10c0208f402e816b09d60c0a02ec35f04a9015e02f81ff01bd003e005822703be017c0e680af001e5294a2583cf07aa0114101811506da0d3425f82ed1086046c6a982b0802f15b435f827e801f003c20c805f0016089c0e680af03be0abc6d5830f05864f4c11882e105ea0d3c17682ad00a25b1c40a87c30b8a09ca007c05f0016089c0e680af017a003ca5283c2801f002c007822700be07340578115294a0f52007c227039a017c0fd80828017077c02f8081001e005c01082410016033c066805d0bfe5754233817f1c920c7402b818e82ff077c00582410c2e19f411e859b0e5213bc0bf81ad055e0b0c9bd823080bb020400b805d017905fe17b92c0802f003c8848058801f020402f801700ba003c0bf80bc837f09c416181be82ff04f4a758d3e81031334064405f80be00f200fc081003d05362c8805880bf0ea402f8289029a032402f414d82fe017c130814d05ea1bb2144c7df02990a0ebf6805882ff017c3ef814d0dba0326265805880bf089c02f80c88227165cbdb835a8193044c13882a307d20c4c18b80c903be05fc130c45b0dba0a0a0ffc101027a07fc23181df07aa0b0c13041ff820204f41448059051a02bc231910903be02f416694a503fd0a36144805902120e041368423221202f2144c13d050713141e380bc84d3117412242679ed609da11bc271046e0afa130ca99037d095e43a839682bb09b42118380825f04bc0ae425586f60b220a4c149072a089a120c2410d8a1adc1a6424186220aba11fc1ab041907fe1ea81ff08460caa11cc1bb050e09d4135423788460db204ec09d078d018e0318278841b22641064167a26e059a0f3c40d017907260e4800315fd07760f381dc804311dc0104159843e5a6a000c00102b10246000809081d3000407442358002099a0d6c001035908ce0008296838700040e141198002046205fc001017d08be000823e81c70004071422b800256ba06dc00101b5089e0008290844b00044e04221800226f20fcc001046907c6000826883d7000411941e3800208ba0eec0011889075e0008c00839300045c041c180022c620dec001132506ce000898e832700045604191800226420bfc001165d057e0008b6e816f00041de40898002302a026c001181100860008c06802f00e4010846903a20084341808926f219dc32c8a8d002d008601c804d0042524c05b8a530cc613149bc860d0096101400086631e7e057c1cf40b7804200e405b819102fe0c720c8c03908ba1baa0bfc0b126f502de33b845d00720ecc34e916f00720582044c243048e0224121824702b502262348248809b00e4010857d009a1a64a13404d804221841d4846902c100860bf804d00424de421d86bf229d00860268021016d01360bf804d00720412026c17f08ca116c044804d0666064432c9788832315bc0c8913f04862a349fc863f0519064604b8366809b05fc026913f04861a0c2e3404da6f205fc232860508b60224a4983f7017a01341538d87290a0004a6e84ed20220642026c243009a1c74aa2855c809b524c957804c832308e47ba8d73084a3dba0bfc0210072) (q (ReplayFast.packedGroup 6 0x1042cb815700320fe2020c243048e058a01bc49500725d2417393a70466031a019c141000100c60f882a5054e10f2015c135000100a60008145054a07c2012c1390001007609d81b880370264000401183e20a94000400f85fa030a005cb2500060132004c4b90179001611482268003002c000801d000a578c09e813f03e20a6412240058016001417180090016001416e86db02b617ec01840098002007400740058012002c16b80048013000400e8009001f09a409e400980020014059801d0016010c0f8826f054200241b98327069605ec13c80370bf20b6c0dd908306a64f4c17740098016010c0f882a1000a000400e82d900120cf419c837d067d00260f882a105b20024190839906fa0ca2004c1f104de0a8416d800908c6077c2f9802901664f4c007801b210607c416c82a104f60e140f882a10022552c05980a6803702cc9e983451dce0a14304400f80520e0414381af05e217e4ae283531975002611380b327a60024019835d05360ab41a7835505c217e485290828013042c13583410702073c143400580020074005833502b600141a583510012003c09d833a801f17e401481f104de0a84231833d06720d3c028841f004a0fc2004c01d02b6003c000400582b60cd4000801d0012003c00e8373006e17e416582df000a0004005801b03e209bc150846b02c605ec13c921f0cd255a417783532106011200dc001001604ec13b4009866a0074005801b027a00ac021802903e209bc150805f00120d4c1ae82ad0bf20144adc88072fdd0026014805f06a606dc00480290bf2107c1ee402b82b6007400d813d000a0004005804100860124027841f017a11ac015404f86aa0b8405793d28093089c08582ff03620b849e980b108d6058ca48404380020064005404186ba0c34020813b06d5010602082270216512c1c0401b82b6118c000400f88c604f2000c01d045a00046a4800f0036048c0248043065609ac02b8053027a0e742fd803107da107c054804f020611ec0f987d10f9e1f5442387c10f92219c1f883ef00ea032c25585f51d21014e021800100ae048c116804904d6040c11380530015015e0078123045a0124000804304d6040c113800b0036015c010867906160adc169881d115e0c9402c80a480af006c3368123045a0124000804304d6040c113801d0656003c09e829b243e107c0a682830179010e02b80430149017e139837f067a073c13d40438086017c0248123045a002c113810305ae0b6414381af06fa097202bc05f0092048c007822d003a00046a4800b04de09d412781f105ae0b7411c8361067202a406480570559017e09182c5045a017c14581f680bf048c1168049000204ac0818227058a00741b785f91a92002c0f6839d00a7051cc5d40498002002c16d82488063058c8ad40259096213440587c504a60e3403c401b845a00740008d490016077c07a801b009238e420f803105b60204012403183be03d40188111097e211c431841f095a017a024c001045a002c091805301ea089c081803185b60f6a012c3db009e0cb407a81df05ae0b741cd804904ea189cae2401b87060b44195400f800201f4002c01d000a002a000c01d0016003c00080058dc21b7c09e40018246002c00e822d000a003c000802500360a9c0f8854900e5006ea2482a703e2006c8ab8723075e04cc0a38198804b0074005813d004a018c018813302b900c600e800b044e01bc062803100f609b410982e901064372018c01d0016108c1c0837f05ca0df41bb4025804a07c4137803106c20a1c1c585eb05d2060419c884b0c1e2282018c1f104de089c062803100f609b410982e90692020e33287ab2b8900c611380c51116212440880df070220641b782e906a2199415c4025820204cc1c0826d1db60a1a000c22d000a00740058103044e000409e8147004a09f40818ee102d100960058227003a027409e4001845a040c11380c9001e08b4081822701a6052c0418005004a0654005867904960c2c000823a804b002ca2486bf001e181c153825f00b6090c00e915b146a185c0a688550a920994c3791228003040c11380a9009e034c012869103e611ec18497230fa21f3c1d587c90196000c11282210f5a078400081c926e21ff440e803105a5000611180008107003c303800b064a170202cc495098e085405e400f800a08b400e800b03be01ac02c813d001e026c05080e7013a020a073c22d000a007402c800b03be01ac09e800f013602841c1809d01bd0286050838306c20da406f81011dc102860418101028e05f40b48edb04f9020e0f882dd05b602841a38259072e0e6c35a804f0105028616d822700f6040c050409b803a016409e806b000a08b4005809b017a134411382db024601ec081838101432124143409b80b201ac005822d003a026c1c180a101bf089c08182db0701028600e813d001602760a382668137007402c806b045a002c2118397080201ee113810305b609b202cc06b03be001400582a703e20b7402c86e30246045c11d8195038a04bc03d405980160a9c0f8801d08020162002c00b05320b5c0f880050026002c14c801d027a1804a304057883e54740f9400580160a64303825f000a007402b800b053200e40f88147014a008426380bd0c6225ec0b44057ab9204f2022c1bb05ca0df4160401d845a) (ReplayFast.packedGroup 6 0x125c010813100a24e6a01fc05b0b7d00ae0238043003a001c002802b0356013c106402b800e004c01280a5071e0eb400680b702e1001e05f8007003a00ac0c68003007d00ae0038073017e01c4035804500de008400e85410356169c26d8077014a4bd441a883d23b6486403a800b0b06474c2d5802300be1cec0e9852b031600ac11f804903a901d602281ab003a16545f992532c62008c03a81850e6e541c3cc857b03d204c43488106800f00a400380be80e7009405f974d005201c4039802302aa0e2479f80e280e702fcba68029075a0074038818d17e601ca038c003017e007458f852f0b0201c4012974d075a5334aa4802901c6008c0c695cf00e700840cf800a80e3000c05f807100d6532401f4071817e01c4003802903560114039407180062c7c03880bf0046068c01481ab008a01dc36580a480ef004c88140758356013c10840738776013c10b407181225324037c3ab017e001c01481ab00d6013c02282168033034c0a44007800e0064005406b800601c200cc00100d20062033c1e70919019608081f880c7053c113406182a2089a017c02f044d00b6016822680bf05b4113405d899a089a02dc4cb044d016625b822680af050411340538286089a028c0f1044d013e0768226809b088c113404b864a089a024c0e1044d011e03f8226808b086c11340438116089a020c129044d00f63b580f8806f14cc0f740358f2203a2019c4b1017900c61fb80bc805f131c05e402d812e02f2015c411017900a60c9800314f1009614a815e80471434044401f8366000c495401d82de064200dc1bd000624ba00cd7310a6e06941c8935c802f0e448e981a52785005620986ac8027024c113400f8b5200340074011898602f2003c0070022165c00983c902c1004e0088007007900460088227000e004c00a866d057a02e40864015800e0ea4009c00100225fd4000804102c603bc0c48c8280230044015800703a20004009801102864e9a009c013002207ac9c380608027004c30380170001004e003801300ee198c0088597002a0d6c2bc875f14ce1e3c0ce88bb00c2132c89f927503d5005608e80070cc6165c23a88bb0085004e01580118002004c0038015005e004406780cd027206a404b84850b2e5edc3bb8420802b004400380cf0026033400c8015022500660088013000e165c18e828126f20d6c01280d4802b536c0a9401380220334b3280110d1a033400081210082058c64180170a1622649d280468023001c1cf8011000e005410e8013080d005e0498d42802b1afc0778000802719b40088607000e04b42cb98610b821d843bc852c80230d8c003c039000e058c00c801500520bfc00081370022005c014805b048600640098597294a023405a80b101aa183489f80430a0a137200cc011000e008a00bc011000e008caf181628027001c00981f1002e0a9c0b140178022001c0358017002607c4008800708ba058c26182a506b25374a8f80ad0909005e00981f10022001c00a859707ca0f4401880651b02034402d82a50c1a005c22b80b101fe1372009c011000e0054009801d07c9004e00880070025004600889d30001004600380150492118c0ca4007803600440f880070cda0b6c16c82d705ba091c00c8015003e00b426b868d0aa2590c123866d0d1a15441479168805b165c01a85a7021e049c28e8a04803700cc008c001002a00440a080868023051400040078036004400d82dd00420c9401b83a50b2e180412f8007005900de014801b85ae005401b8e3900360c940a281870149006e00a80371c7200640f8819b09ae006c0e1403781660794000403583f2021a019c1f105560002011c01507ca00a407a40198b46165c02084472e92006425984b700460b7416b82d905b6124c28c84130066449407e8035006e0124b95403780821a3417b825a806b010408c868d05ee03ec26e40338b46165c00397b722b203ec1ab4023803200a40b14019888e165c011816300320c9433b81788033111c011801102c5005624a8035017a005411384a5094e126c00c949303ba08bc35794a1225a3c8a011c2dd05b6123a00cc035017a005411384a7094a00e461540158072008c019803705ba005400c83a707b2008200ac4950046106c01b8113006a165c0218471002a45ba01bc033092a008c01a80bd02c600dc152804502760fd401a80498086012a022c163017a165c0e5878f00860d6a01bc1630cee093409e4033892a008c20d803302c60a9caf181968067165c016d7b706ad008e3468041007200d424a859700460bdc016813b024a16f40758c0c805b008c01984951f7a00e42bc8035181a00dc4e9805c8047008c016857b0066006401c8035092a342c02180371819010e89f872f26f100de0b182dd273d00ce01993a48047008c016c001007200d424a8137028200b48d48c0c805b168c0168854804715ec01c8035092a008c0b182dd273e4e9c6064023806e15ec3468039006a12542cb80230276549c1048527041e13bc03392491819008e2bd84950046342a01bc57b0ae215dc2cb849521da02ec685802302c500d601b8325006a010c20787cb0c8a1cf433b816305ba333201ad787006e10642cb84df0de21d84273871306b600040478141012a385c4e9859706b6058cb5a80ab060a0b3c15a8035229e0daa021c495006e))) (q (ReplayFast.packedGroup 5 0x6d40f592310382008401c80050006000405f803b004a21f406991cb1106465411a81b503d6161490e806280070704001800b001201740104009800202fc00291cb110a214402c81311e660294025800d02ea0024023400d800202fc01d80250b0a001429b81b507fa0062004c00502ca05cc004400b8006001400080bf038200ec01281a1239622149208f17006e035c0b28047001362140714003800202fc0e080050076009443e802f01b200cc0984001807e003401180050002002c001831f00124e9c0094009800200fc005800d004600140078009268a04c2007c001007e002c18f800d0046428c002400b8382003c00a800a801f0034011875524c6003401f8023000a00442598042800315140068023000200a4005801d008e163402d85b9009a009401a80050a8a003401180010052002c00e804700b616342dc804d004a003c00d801f004e038c3949603006214e400b401d800200a402d9381009a009400e800d0016008c00281b5008200d69a481c0803b00340118005003a038a014d1a900a64e9a00ec8cd0015005600685a9003a03740614013860e0f12007c0690001001600980bf008a00a400980bf000a1e4439b800f2926163c008802102b2009406d8d510262079c37991290d22034c3cc81db0401003e0148013017e003cc1e800f0052004c05f8791000a02dc06d94930042129c179400f8052004c05f8005002a04c40078035004a3cb401f4035801e00a400980bf002a04c400e8005292600847f4838f0712029404280e2801f004c05f80150262125401f8029002602fc0e08791003a00143ae815f0356087c00791a9008e002c298803d280e038c4278085013e029200ac013096602fa009c029000a00540098025004600742d480db000e069c03694890e6e08d488084a9008e00d414f8020802716a400940158b52004c01285a9000e07040d380150b0a001400e818d03fa1cec010940b1fba04c444086af226263543d140158b52001c0e0803b02be069c0028065003a153479f9863008e14bca4497db272e02241d580d301b21cec09886af0f4615e43b28767002a0d0c079811e808f2c7c001854e808b0034011403fa926008200cc029017e00ec01f802503d6030400c887c808723540984041801a008c014801d00aa0374005403f80765bfc012402b83ce1242009c03b000e0702002c0010026029402f80690056070401f800500ae010402980bf0a6a5e5c44288510a6a010c0988447273612349aa80208087125c1499332807f00ac0e08013014a017c034803f017e14d4bcb888510a2010c02e8059004222240eb4043807e02fc02f80870946) (q (ReplayFast.packedGroup 2 0x940f5823510fa034c00180090016008401c802b0262028c0308069005a03941c980a48017002c0048003000202fc0e080050076009443e80d3093a04c422380668017000c00080bf0382001401d81b503d6021a004c0030002001405f81c1007606d40f580090946021a004c1c1000a000c00080bf0076) (ReplayFast.packedGroup 0 0x2001c00080bf000a06d40e085850076)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37184 : (runProg 6 (evenMask 217) (s37184,get4 s37184 0) p37184).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2071 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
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
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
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
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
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
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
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
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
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
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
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
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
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
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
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
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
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
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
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
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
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
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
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
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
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
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h27 h29 h30 h64 h78 h87 h91 h92 h93 h102 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u86 := (R u22 Z1095 22)
  have u23 := (R u87 Z1148 87)
  have u38 := (R u102 Z1943 102)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37184 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3464,(R Z7536 u30 30),(R u1 Z3 1)⟩,⟨(R Z749 u16 16),(R (R Z4740 u29 29) u93 93),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u102 Z1774 102),(R (R Z5710 u29 29) u93 93),(R u102 Z1774 102),(R u102 Z1774 102)⟩,⟨(R u113 Z2552 113),(R Z6962 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z173,Z3758,(R Z7697 u30 30),Z173⟩,⟨Z998,(R Z4915 u78 78),Z998,Z998⟩,⟨Z2018,(R Z5996 u30 30),Z2018,Z2018⟩,⟨Z2762,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2762,Z2762⟩⟩,⟨⟨Z353,Z4044,Z353,Z353⟩,⟨(R u87 Z1196 87),(R Z5075 u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨(R u43 Z2216 43),Z6526,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2952,(R Z7307 u16 16),Z2952,Z2952⟩⟩,⟨⟨Z483,Z4430,Z483,Z483⟩,⟨(R u27 Z1367 27),Z5270,(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R u45 Z2330 45),Z6794,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3203,(R Z7402 u30 30),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3545,(R (R Z7588 u30 30) u92 92),(R u65 Z34 65)⟩,⟨Z811,(R Z4766 u78 78),Z811,Z811⟩,⟨Z1852,(R (R Z5737 u29 29) u93 93),Z1852,Z1852⟩,⟨(R u113 Z2613 113),(R (R Z6992 u30 30) u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z191,Z3800,(R Z7746 u92 92),Z191⟩,⟨Z1022,Z4939,Z1022,Z1022⟩,⟨Z2059,(R Z6170 u16 16),Z2059,Z2059⟩,⟨(R u87 Z2820 87),Z7223,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z380,Z4120,Z380,Z380⟩,⟨(R Z1226 u23 23),(R (R (R Z5143 u29 29) u78 78) u93 93),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 Z2236 107),(R Z6580 u30 30),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u124 Z2984 124),(R Z7328 u16 16),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4534 u29 29) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),Z5312,(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6851 u30 30),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3260 u128 128),Z7429,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3620,(R Z7633 u92 92),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4827 u29 29) u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1888,Z5760,Z1888,Z1888⟩,⟨Z2660,(R (R Z7036 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨Z247,Z3861,(R (R (R Z7781 u30 30) u64 64) u128 128),Z247⟩,⟨(R u22 Z1098 22),(R (R Z5002 u29 29) u93 93),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2085,Z6306,Z2085,Z2085⟩,⟨Z2852,(R (R Z7248 u30 30) u92 92),Z2852,Z2852⟩⟩,⟨⟨Z396,(R Z4174 u78 78),Z396,Z396⟩,⟨(R Z1305 u93 93),(R Z5176 u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u107 Z2272 107),(R (R Z6710 u64 64) u128 128),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u107 Z3042 107),(R Z7349 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z591 u16 16),Z4563,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1630,Z5380,Z1630,Z1630⟩,⟨(R u49 Z2490 49),(R Z6908 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3353,(R (R (R Z7452 u64 64) u92 92) u128 128),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3690,(R Z7658 u30 30),(R u65 Z127 65)⟩,⟨Z933,Z4861,Z933,Z933⟩,⟨(R u102 Z1984 102),Z5812,(R u102 Z1984 102),(R u102 Z1984 102)⟩,⟨(R u49 Z2682 49),(R Z7139 u30 30),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,Z3886,(R (R Z7839 u64 64) u128 128),Z328⟩,⟨(R u87 Z1180 87),Z5025,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6398 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2882,(R (R Z7282 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R u65 Z446 65),Z4236,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1342,Z5238,Z1342,Z1342⟩,⟨(R u45 Z2312 45),(R Z6766 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3137 109),(R (R Z7368 u16 16) u30 30),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z625 45),Z4674,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5612,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2518 113),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3417,(R (R Z7488 u64 64) u128 128),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3489,Z7567,(R u65 Z21 65)⟩,⟨Z755,Z4746,Z755,Z755⟩,⟨(R u43 Z1789 43),(R (R Z5715 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),Z6969,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z177,Z3762,(R (R Z7711 u64 64) u128 128),Z177⟩,⟨Z1002,(R Z4920 u78 78),Z1002,Z1002⟩,⟨Z2032,(R (R Z6028 u64 64) u128 128),Z2032,Z2032⟩,⟨(R u102 Z2772 102),(R Z7192 u92 92),(R u102 Z2772 102),(R u102 Z2772 102)⟩⟩,⟨⟨Z359,Z4070,Z359,Z359⟩,⟨(R u87 Z1200 87),(R Z5081 u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u43 Z2223 43),(R Z6540 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2965,(R (R Z7311 u16 16) u30 30),Z2965,Z2965⟩⟩,⟨⟨Z499,Z4454,Z499,Z499⟩,⟨(R u27 Z1414 27),Z5278,(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u45 Z2336 45),(R (R Z6805 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R Z3207 u128 128),Z7411,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,(R Z7597 u30 30),(R u1 Z38 1)⟩,⟨Z821,Z4774,Z821,Z821⟩,⟨Z1859,(R (R Z5742 u29 29) u93 93),Z1859,Z1859⟩,⟨Z2626,(R Z7002 u30 30),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z195 1),Z3823,(R Z7764 u92 92),(R u1 Z195 1)⟩,⟨Z1031,Z4947,Z1031,Z1031⟩,⟨Z2069,Z6218,Z2069,Z2069⟩,⟨(R u87 Z2828 87),(R Z7229 u30 30),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z384,(R Z4128 u78 78),Z384,Z384⟩,⟨(R u87 Z1235 87),(R Z5148 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u107 Z2240 107),(R Z6590 u30 30),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z2988 124),(R (R Z7333 u16 16) u92 92),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4545 u29 29) u93 93),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5348,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨Z2435,(R (R Z6862 u64 64) u128 128),Z2435,Z2435⟩,⟨Z3317,(R Z7434 u92 92),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3637,(R (R Z7642 u64 64) u128 128),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4834,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 (R u102 Z1924 102) 109),Z5773,(R u109 (R u102 Z1924 102) 109),(R u109 (R u102 Z1924 102) 109)⟩,⟨Z2664,(R Z7055 u16 16),Z2664,Z2664⟩⟩,⟨⟨(R u22 Z261 22),Z3874,(R (R (R Z7786 u30 30) u64 64) u128 128),(R u22 Z261 22)⟩,⟨(R u22 Z1105 22),(R (R Z5007 u29 29) u93 93),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u102 Z2089 102),(R Z6314 u30 30),(R u102 Z2089 102),(R u102 Z2089 102)⟩,⟨(R Z2861 u64 64),(R Z7255 u92 92),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z400,(R Z4188 u78 78),Z400,Z400⟩,⟨Z1310,(R Z5183 u78 78),Z1310,Z1310⟩,⟨(R u124 (R u107 Z2276 107) 124),Z6724,(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R Z7354 u16 16) u92 92),(R (R u124 (R Z3100 u92 92) 124) u128 128),(R (R u124 (R Z3100 u92 92) 124) u128 128)⟩⟩,⟨⟨Z602,Z4574,Z602,Z602⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5407,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2506 113),(R (R Z6916 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3373,(R Z7456 u30 30),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3707,(R (R Z7672 u64 64) u128 128),Z141⟩,⟨(R u87 Z968 87),Z4867,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R u102 Z1988 102),Z5853,(R u102 Z1988 102),(R u102 Z1988 102)⟩,⟨(R u113 Z2712 113),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z332 87),(R Z3980 u78 78),(R (R Z7850 u64 64) u128 128),(R u87 Z332 87)⟩,⟨(R u87 Z1184 87),Z5040,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2177,(R Z6456 u92 92),Z2177,Z2177⟩,⟨Z2889,(R Z7293 u16 16),Z2889,Z2889⟩⟩,⟨⟨Z463,Z4248,Z463,Z463⟩,⟨Z1352,Z5243,Z1352,Z1352⟩,⟨(R u109 Z2316 109),(R (R Z6770 u16 16) u30 30),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3153 u93 93),(R Z7379 u16 16),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u109 Z659 109),Z4692,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5618,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2523 49),(R Z6936 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3434,Z7506,Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3500,Z7574,(R u65 Z25 65)⟩,⟨Z772,(R Z4752 u78 78),Z772,Z772⟩,⟨(R u107 Z1819 107),(R (R Z5720 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2579 49),(R Z6973 u30 30),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z181,Z3767,(R (R Z7733 u30 30) u92 92),Z181⟩,⟨Z1006,Z4927,Z1006,Z1006⟩,⟨Z2047,(R Z6062 u92 92),Z2047,Z2047⟩,⟨Z2787,Z7200,Z2787,Z2787⟩⟩,⟨⟨Z366,Z4084,Z366,Z366⟩,⟨(R u22 Z1214 22),(R Z5087 u78 78),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨(R u107 Z2227 107),(R Z6562 u92 92),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2972 u60 60),(R Z7318 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4514 u29 29) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1419 27),Z5294,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u109 Z2358 109),Z6824,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3211,Z7415,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3585,(R Z7601 u30 30),(R u1 Z42 1)⟩,⟨(R Z825 u78 78),Z4782,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1873,(R (R Z5748 u29 29) u93 93),Z1873,Z1873⟩,⟨Z2647,(R Z7006 u30 30),Z2647,Z2647⟩⟩,⟨⟨(R u65 Z225 65),Z3829,(R Z7770 u30 30),(R u65 Z225 65)⟩,⟨(R Z1039 u92 92),(R (R Z4980 u29 29) u93 93),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨(R u102 Z2076 102),(R Z6244 u16 16),(R u102 Z2076 102),(R u102 Z2076 102)⟩,⟨Z2834,(R (R Z7237 u64 64) u128 128),Z2834,Z2834⟩⟩,⟨⟨Z388,(R (R (R Z4148 u29 29) u78 78) u93 93),Z388,Z388⟩,⟨Z1245,(R Z5155 u78 78),Z1245,Z1245⟩,⟨(R u43 Z2244 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2997,(R Z7338 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4549 u29 29) u93 93),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1582,(R (R Z5368 u29 29) u93 93),Z1582,Z1582⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6885 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3324,Z7442,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3654,(R Z7648 u92 92),(R u1 Z91 1)⟩,⟨(R u22 Z901 22),(R (R Z4850 u29 29) u93 93),(R u22 Z901 22),(R u22 Z901 22)⟩,⟨(R u102 Z1972 102),Z5781,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R u124 Z2668 124),Z7083,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3878,(R Z7791 u30 30),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1114 22),Z5012,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2093,Z6334,Z2093,Z2093⟩,⟨(R Z2866 u64 64),(R Z7259 u30 30),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z404,(R (R Z4210 u29 29) u93 93),Z404,Z404⟩,⟨Z1317,(R Z5189 u78 78),Z1317,Z1317⟩,⟨(R u45 Z2299 45),(R Z6748 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R Z7360 u16 16) u92 92),(R (R u124 (R Z3104 u92 92) 124) u128 128),(R (R u124 (R Z3104 u92 92) 124) u128 128)⟩⟩,⟨⟨(R Z612 u92 92),Z4586,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z1654,(R (R Z5601 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u113 Z2510 113),(R Z6920 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3385,(R (R (R Z7460 u30 30) u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z161,Z3715,(R (R Z7684 u64 64) u128 128),Z161⟩,⟨Z990,Z4900,Z990,Z990⟩,⟨(R u102 Z1992 102),Z5859,(R u102 Z1992 102),(R u102 Z1992 102)⟩,⟨(R u113 Z2719 113),(R Z7176 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u87 Z336 87),Z3998,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1188 87),Z5049,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2202,Z6466,Z2202,Z2202⟩,⟨Z2893,(R (R Z7297 u16 16) u92 92),Z2893,Z2893⟩⟩,⟨⟨Z470,(R (R Z4272 u29 29) u93 93),Z470,Z470⟩,⟨(R Z1356 u92 92),(R (R Z5259 u29 29) u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u109 Z2321 109),(R Z6777 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7388 u16 16),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4704,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1754 u38 38),Z5633,(R Z1754 u38 38),(R Z1754 u38 38)⟩,⟨(R u49 Z2528 49),Z6942,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3452,(R (R Z7522 u30 30) u92 92),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3519,(R Z7579 u30 30),(R u65 Z29 65)⟩,⟨Z776,(R Z4759 u78 78),Z776,Z776⟩,⟨Z1837,(R (R Z5732 u29 29) u93 93),Z1837,Z1837⟩,⟨(R u113 Z2603 113),(R (R Z6981 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z187,Z3794,(R (R Z7737 u30 30) u92 92),Z187⟩,⟨Z1016,Z4932,Z1016,Z1016⟩,⟨Z2055,(R (R Z6100 u64 64) u128 128),Z2055,Z2055⟩,⟨Z2815,Z7215,Z2815,Z2815⟩⟩,⟨⟨(R Z375 u16 16),Z4106,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1218,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1218,Z1218⟩,⟨(R u107 Z2232 107),(R Z6570 u30 30),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2978,(R (R Z7322 u16 16) u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4526 u29 29) u93 93),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1427,Z5305,Z1427,Z1427⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R (R Z6847 u64 64) u92 92) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3236 u64 64),Z7423,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,Z7608,(R u65 Z62 65)⟩,⟨(R Z829 u78 78),Z4789,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1884,Z5755,Z1884,Z1884⟩,⟨(R Z2652 u60 60),(R (R Z7026 u64 64) u128 128),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z232 65),Z3843,(R Z7776 u30 30),(R u65 Z232 65)⟩,⟨(R (R Z1068 u23 23) u29 29),Z4986,(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨Z2080,(R Z6264 u16 16),Z2080,Z2080⟩,⟨Z2844,Z7242,Z2844,Z2844⟩⟩,⟨⟨Z392,(R Z4166 u78 78),Z392,Z392⟩,⟨(R Z1279 u29 29),(R Z5163 u78 78),(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u43 Z2251 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7343 u16 16) u92 92),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z586 u16 16),Z4554,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1608,Z5373,Z1608,Z1608⟩,⟨Z2483,Z6904,Z2483,Z2483⟩,⟨Z3337,(R Z7447 u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3683,(R Z7654 u30 30),(R u65 Z116 65)⟩,⟨Z929,(R (R Z4855 u29 29) u93 93),Z929,Z929⟩,⟨(R u102 Z1979 102),Z5788,(R u102 Z1979 102),(R u102 Z1979 102)⟩,⟨(R u124 Z2672 124),(R Z7109 u30 30),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z309,Z3882,(R (R (R Z7796 u30 30) u64 64) u128 128),Z309⟩,⟨(R u87 Z1176 87),Z5020,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6348 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R (R (R Z7264 u30 30) u64 64) u128 128),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1327,Z5204,Z1327,Z1327⟩,⟨(R u45 Z2308 45),Z6758,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u45 Z3113 45),(R (R Z7364 u16 16) u30 30),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R Z616 u92 92),Z4618,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5606 u29 29) u93 93),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u113 Z2514 113),(R Z6925 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3393,(R (R Z7482 u64 64) u128 128),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z165,Z3721,(R Z7691 u92 92),Z165⟩,⟨Z994,(R (R (R Z4910 u29 29) u78 78) u93 93),Z994,Z994⟩,⟨Z1996,Z5868,Z1996,Z1996⟩,⟨Z2734,(R Z7182 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u87 Z343 87),Z4012,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1192 87),Z5056,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2206,(R Z6494 u92 92),Z2206,Z2206⟩,⟨(R u113 Z2934 113),(R Z7303 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z475,Z4296,Z475,Z475⟩,⟨(R u27 Z1361 27),(R (R Z5264 u29 29) u93 93),(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u109 Z2325 109),(R Z6784 u30 30),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3189,(R (R (R Z7396 u16 16) u64 64) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨(R u102 Z1769 102),Z5646,(R u102 Z1769 102),(R u102 Z1769 102)⟩,⟨(R u49 Z2532 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3458,(R Z7531 u30 30),Z3458,Z3458⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3465,(R (R (R Z7538 u30 30) u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z750,Z4741,Z750,Z750⟩,⟨(R u102 Z1775 102),(R (R Z5711 u29 29) u93 93),(R u102 Z1775 102),(R u102 Z1775 102)⟩,⟨(R u113 Z2553 113),Z6963,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z174,Z3759,(R Z7703 u30 30),Z174⟩,⟨Z999,(R Z4916 u78 78),Z999,Z999⟩,⟨Z2020,Z6000,Z2020,Z2020⟩,⟨(R u102 Z2763 102),Z7189,(R u102 Z2763 102),(R u102 Z2763 102)⟩⟩,⟨⟨Z354,Z4048,Z354,Z354⟩,⟨(R u87 Z1197 87),(R (R (R Z5077 u29 29) u78 78) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨(R u43 Z2219 43),Z6528,(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2953,(R Z7308 u16 16),Z2953,Z2953⟩⟩,⟨⟨Z488,Z4432,Z488,Z488⟩,⟨(R u27 Z1371 27),Z5271,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u45 Z2332 45),(R Z6797 u30 30),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3204,Z7405,Z3204,Z3204⟩⟩⟩,⟨⟨⟨Z35,Z3547,(R Z7593 u92 92),Z35⟩,⟨Z812,(R Z4767 u78 78),Z812,Z812⟩,⟨Z1853,(R (R Z5738 u29 29) u93 93),Z1853,Z1853⟩,⟨(R u113 Z2614 113),(R Z6997 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z192,Z3811,(R (R (R Z7747 u64 64) u92 92) u128 128),Z192⟩,⟨Z1025,(R (R Z4941 u29 29) u93 93),Z1025,Z1025⟩,⟨Z2066,Z6186,Z2066,Z2066⟩,⟨Z2821,Z7225,Z2821,Z2821⟩⟩,⟨⟨Z381,(R Z4122 u78 78),Z381,Z381⟩,⟨(R u87 Z1232 87),(R (R (R Z5144 u29 29) u78 78) u93 93),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u107 Z2237 107),(R Z6582 u30 30),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z2985 124),(R Z7330 u16 16),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u43 Z521 43),(R (R Z4536 u29 29) u93 93),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5341 u29 29) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6852 u30 30),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3261 u128 128),Z7430,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3632,(R Z7634 u30 30),(R u65 Z67 65)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4828,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1889,Z5769,Z1889,Z1889⟩,⟨Z2661,Z7040,Z2661,Z2661⟩⟩,⟨⟨Z249,Z3866,(R Z7782 u30 30),Z249⟩,⟨(R u22 Z1099 22),(R (R Z5003 u29 29) u93 93),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u102 Z2086 102),Z6308,(R u102 Z2086 102),(R u102 Z2086 102)⟩,⟨Z2853,(R Z7249 u92 92),Z2853,Z2853⟩⟩,⟨⟨Z397,(R Z4176 u78 78),Z397,Z397⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z5177 u78 78),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨(R u107 Z2273 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u124 Z3080 124),(R Z7351 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z592,Z4566,Z592,Z592⟩,⟨(R (R Z1646 u16 16) u30 30),Z5381,(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u49 Z2491 49),Z6909,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3357,(R Z7453 u30 30),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3691,(R (R (R Z7659 u30 30) u64 64) u128 128),(R u65 Z128 65)⟩,⟨(R Z934 u86 86),Z4863,(R Z934 u86 86),(R Z934 u86 86)⟩,⟨(R u102 Z1985 102),Z5813,(R u102 Z1985 102),(R u102 Z1985 102)⟩,⟨(R u49 Z2688 49),(R Z7140 u30 30),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3974,(R (R Z7841 u64 64) u128 128),(R u87 Z329 87)⟩,⟨(R u87 Z1181 87),Z5027,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2155,(R (R Z6446 u64 64) u128 128),Z2155,Z2155⟩,⟨Z2885,Z7288,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z449 65),Z4238,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1343,Z5240,Z1343,Z1343⟩,⟨(R u109 Z2313 109),(R Z6767 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u109 Z3139 109),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4676,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5613,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2520 113),Z6933,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3420,(R Z7492 u30 30),Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3495,(R Z7568 u92 92),(R u65 Z22 65)⟩,⟨Z756,Z4747,Z756,Z756⟩,⟨(R u43 Z1802 43),(R (R Z5716 u29 29) u93 93),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2557 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z178,Z3763,Z7728,Z178⟩,⟨Z1003,Z4921,Z1003,Z1003⟩,⟨Z2043,Z6034,Z2043,Z2043⟩,⟨(R u102 Z2774 102),(R Z7193 u30 30),(R u102 Z2774 102),(R u102 Z2774 102)⟩⟩,⟨⟨Z360,(R (R Z4078 u29 29) u93 93),Z360,Z360⟩,⟨Z1201,(R Z5082 u78 78),Z1201,Z1201⟩,⟨(R u43 Z2224 43),(R Z6542 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2968 u60 60),(R Z7314 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z500,Z4456,Z500,Z500⟩,⟨(R u27 Z1415 27),Z5281,(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u45 Z2339 45),(R Z6809 u30 30),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R Z3208 u128 128),Z7412,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3572,(R Z7598 u30 30),(R u1 Z39 1)⟩,⟨Z822,Z4777,Z822,Z822⟩,⟨Z1860,(R (R Z5743 u29 29) u93 93),Z1860,Z1860⟩,⟨Z2628,(R Z7003 u30 30),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3825,(R (R (R Z7765 u64 64) u92 92) u128 128),(R u1 Z200 1)⟩,⟨Z1034,Z4948,Z1034,Z1034⟩,⟨(R Z2071 u38 38),(R (R Z6230 u64 64) u128 128),(R Z2071 u38 38),(R Z2071 u38 38)⟩,⟨(R u87 Z2831 87),Z7230,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z385,(R (R (R Z4145 u29 29) u78 78) u93 93),Z385,Z385⟩,⟨(R u87 Z1236 87),(R Z5150 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u107 Z2241 107),(R Z6594 u30 30),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2989,(R (R Z7334 u16 16) u30 30),Z2989,Z2989⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4546 u29 29) u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1572,Z5351,Z1572,Z1572⟩,⟨(R Z2456 u64 64),(R (R Z6873 u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3319,(R Z7435 u30 30),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3639,(R (R Z7643 u30 30) u92 92),(R u65 Z71 65)⟩,⟨Z883,Z4836,Z883,Z883⟩,⟨(R u109 (R u102 Z1925 102) 109),Z5775,(R u109 (R u102 Z1925 102) 109),(R u109 (R u102 Z1925 102) 109)⟩,⟨(R u124 Z2665 124),(R Z7056 u16 16),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R Z269 u38 38),Z3875,(R Z7787 u30 30),(R Z269 u38 38)⟩,⟨(R u22 Z1107 22),(R (R Z5008 u29 29) u93 93),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u102 Z2090 102),(R Z6316 u30 30),(R u102 Z2090 102),(R u102 Z2090 102)⟩,⟨(R Z2862 u64 64),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z2862 u64 64),(R Z2862 u64 64)⟩⟩,⟨⟨Z401,Z4201,Z401,Z401⟩,⟨Z1311,(R Z5185 u78 78),Z1311,Z1311⟩,⟨(R u107 Z2277 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R Z7356 u16 16) u92 92),(R (R u124 (R Z3101 u92 92) 124) u128 128),(R (R u124 (R Z3101 u92 92) 124) u128 128)⟩⟩,⟨⟨Z604,Z4576,Z604,Z604⟩,⟨(R (R Z1650 u16 16) u64 64),Z5408,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2507 113),(R Z6917 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3375,(R Z7457 u30 30),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z158,Z3708,(R (R Z7677 u64 64) u128 128),Z158⟩,⟨(R u87 Z969 87),Z4887,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u102 Z1989 102),Z5855,(R u102 Z1989 102),(R u102 Z1989 102)⟩,⟨(R u113 Z2713 113),(R Z7173 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z333,Z3982,(R (R Z7851 u64 64) u128 128),Z333⟩,⟨(R u87 Z1185 87),Z5042,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2178,(R Z6458 u30 30),Z2178,Z2178⟩,⟨(R Z2890 u128 128),(R Z7294 u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨Z465,Z4250,Z465,Z465⟩,⟨Z1353,Z5245,Z1353,Z1353⟩,⟨(R u109 Z2317 109),(R Z6773 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3158,(R (R (R Z7382 u16 16) u64 64) u128 128),Z3158,Z3158⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4694,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5619,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2525 49),(R Z6937 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3436,Z7507,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3501,Z7576,(R u65 Z26 65)⟩,⟨Z773,(R Z4755 u78 78),Z773,Z773⟩,⟨(R u107 Z1827 107),(R (R Z5721 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2588 49),Z6975,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z184,Z3773,(R (R Z7734 u30 30) u92 92),Z184⟩,⟨Z1007,Z4928,Z1007,Z1007⟩,⟨Z2048,(R Z6066 u30 30),Z2048,Z2048⟩,⟨Z2795,(R (R Z7201 u64 64) u128 128),Z2795,Z2795⟩⟩,⟨⟨Z369,Z4088,Z369,Z369⟩,⟨(R u22 Z1215 22),(R (R (R Z5116 u29 29) u78 78) u93 93),(R u22 Z1215 22),(R u22 Z1215 22)⟩,⟨(R u107 Z2228 107),(R Z6564 u92 92),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 Z2973 124),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4515 u29 29) u93 93),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1421 27),Z5296,(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u109 (R u102 Z2360 102) 109),(R (R Z6828 u64 64) u128 128),(R u109 (R u102 Z2360 102) 109),(R u109 (R u102 Z2360 102) 109)⟩,⟨(R Z3232 u64 64),Z7419,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R Z7602 u30 30),(R u1 Z43 1)⟩,⟨(R Z826 u78 78),Z4783,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1875,(R (R Z5749 u29 29) u93 93),Z1875,Z1875⟩,⟨(R Z2649 u60 60),(R Z7007 u30 30),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3830,(R Z7771 u30 30),(R u65 Z226 65)⟩,⟨(R Z1040 u92 92),Z4982,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u102 Z2077 102),(R Z6248 u16 16),(R u102 Z2077 102),(R u102 Z2077 102)⟩,⟨Z2840,(R Z7238 u92 92),Z2840,Z2840⟩⟩,⟨⟨Z389,(R Z4150 u78 78),Z389,Z389⟩,⟨Z1246,(R Z5156 u78 78),Z1246,Z1246⟩,⟨(R u43 Z2246 43),Z6638,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z2999,(R Z7339 u16 16),Z2999,Z2999⟩⟩,⟨⟨(R Z559 u91 91),(R (R Z4550 u29 29) u93 93),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u27 Z1591 27),(R (R Z5369 u29 29) u93 93),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6892 u30 30),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3325,(R (R Z7443 u64 64) u128 128),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3656,(R Z7650 u92 92),(R u1 Z100 1)⟩,⟨Z907,(R (R Z4852 u29 29) u93 93),Z907,Z907⟩,⟨(R u102 Z1973 102),Z5782,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨(R u124 Z2669 124),(R Z7086 u30 30),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z300,Z3879,(R Z7792 u30 30),Z300⟩,⟨(R (R u22 Z1117 22) u30 30),Z5014,(R (R u22 Z1117 22) u30 30),(R (R u22 Z1117 22) u30 30)⟩,⟨Z2094,Z6342,Z2094,Z2094⟩,⟨Z2867,(R Z7260 u30 30),Z2867,Z2867⟩⟩,⟨⟨Z405,(R (R Z4212 u29 29) u93 93),Z405,Z405⟩,⟨Z1321,(R Z5192 u78 78),Z1321,Z1321⟩,⟨(R u45 Z2300 45),Z6749,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3105,(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),Z3105,Z3105⟩⟩,⟨⟨Z613,Z4588,Z613,Z613⟩,⟨Z1659,(R (R Z5602 u29 29) u93 93),Z1659,Z1659⟩,⟨(R u113 Z2511 113),(R Z6921 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3388,Z7464,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z162,Z3716,(R (R Z7686 u64 64) u128 128),Z162⟩,⟨Z991,(R Z4904 u78 78),Z991,Z991⟩,⟨(R u102 Z1993 102),Z5862,(R u102 Z1993 102),(R u102 Z1993 102)⟩,⟨(R u113 Z2720 113),(R Z7177 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4006 u29 29) u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1189 87),Z5050,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2203,Z6486,Z2203,Z2203⟩,⟨(R u49 Z2902 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z471,Z4274,Z471,Z471⟩,⟨(R Z1357 u92 92),(R (R Z5261 u29 29) u93 93),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨(R u109 Z2322 109),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7390 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4706,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1755,Z5634,Z1755,Z1755⟩,⟨(R u49 Z2529 49),Z6944,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3454,(R Z7525 u92 92),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3524,Z7584,(R u65 Z30 65)⟩,⟨Z808,(R Z4761 u78 78),Z808,Z808⟩,⟨Z1841,(R (R Z5733 u29 29) u93 93),Z1841,Z1841⟩,⟨(R u113 Z2604 113),(R Z6983 u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z188,Z3795,(R (R Z7738 u30 30) u92 92),Z188⟩,⟨Z1018,Z4933,Z1018,Z1018⟩,⟨Z2056,(R Z6134 u30 30),Z2056,Z2056⟩,⟨Z2816,Z7216,Z2816,Z2816⟩⟩,⟨⟨(R Z377 u16 16),Z4108,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1219,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1219,Z1219⟩,⟨(R u107 Z2233 107),(R Z6572 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2979,(R (R Z7323 u16 16) u30 30),Z2979,Z2979⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4528 u29 29) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1430,Z5306,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6848 u30 30),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3237,(R Z7424 u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z7614,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4794,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1885,Z5756,Z1885,Z1885⟩,⟨(R Z2653 u60 60),(R (R Z7030 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z237 65),Z3847,(R Z7777 u30 30),(R u65 Z237 65)⟩,⟨(R u87 Z1084 87),Z4987,(R u87 Z1084 87),(R u87 Z1084 87)⟩,⟨Z2081,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2081,Z2081⟩,⟨Z2846,Z7244,Z2846,Z2846⟩⟩,⟨⟨Z393,(R Z4168 u78 78),Z393,Z393⟩,⟨(R (R Z1301 u91 91) u93 93),(R Z5164 u78 78),(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u107 Z2269 107),Z6694,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7344 u16 16) u30 30),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R Z587 u16 16),Z4556,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),Z5375,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2484 u128 128),Z6905,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3339,(R Z7448 u92 92),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3684,(R Z7655 u30 30),(R u65 Z117 65)⟩,⟨(R Z930 u86 86),(R (R Z4857 u29 29) u93 93),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨(R u102 Z1981 102),Z5798,(R u102 Z1981 102),(R u102 Z1981 102)⟩,⟨Z2673,(R (R Z7128 u30 30) u92 92),Z2673,Z2673⟩⟩,⟨⟨(R Z321 u23 23),Z3883,(R (R Z7816 u64 64) u128 128),(R Z321 u23 23)⟩,⟨(R u87 Z1177 87),Z5022,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6356,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2873,Z7268,Z2873,Z2873⟩⟩,⟨⟨(R u65 Z437 65),Z4226,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1338,Z5206,Z1338,Z1338⟩,⟨(R u45 Z2309 45),Z6759,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u45 Z3117 45),(R (R Z7365 u16 16) u30 30),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R Z617 u92 92),Z4620,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5607 u29 29) u93 93),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2515 113),(R Z6927 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3395,Z7484,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z166,Z3722,(R Z7693 u92 92),Z166⟩,⟨Z995,(R Z4911 u78 78),Z995,Z995⟩,⟨Z2006,Z5871,Z2006,Z2006⟩,⟨Z2745,(R Z7183 u16 16),Z2745,Z2745⟩⟩,⟨⟨Z344,Z4032,Z344,Z344⟩,⟨(R u87 Z1193 87),(R (R (R Z5062 u29 29) u78 78) u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u43 Z2212 43),(R Z6496 u92 92),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2937 113),(R Z7304 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z476,Z4306,Z476,Z476⟩,⟨(R u27 Z1362 27),(R (R Z5266 u29 29) u93 93),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u109 Z2326 109),Z6786,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3191,(R (R (R Z7397 u16 16) u64 64) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R Z746 u16 16),(R Z4733 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u102 Z1770 102),Z5649,(R u102 Z1770 102),(R u102 Z1770 102)⟩,⟨(R u113 Z2549 113),Z6959,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3460,(R Z7532 u30 30),Z3460,Z3460⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3467,(R (R Z7551 u64 64) u128 128),(R u65 Z19 65)⟩,⟨Z752,Z4742,Z752,Z752⟩,⟨Z1781,(R (R Z5712 u29 29) u93 93),Z1781,Z1781⟩,⟨(R u113 Z2554 113),Z6964,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z175,Z3760,(R (R (R Z7704 u30 30) u64 64) u128 128),Z175⟩,⟨Z1000,(R Z4917 u78 78),Z1000,Z1000⟩,⟨Z2021,Z6002,Z2021,Z2021⟩,⟨(R u102 Z2768 102),Z7190,(R u102 Z2768 102),(R u102 Z2768 102)⟩⟩,⟨⟨Z356,(R Z4052 u78 78),Z356,Z356⟩,⟨(R u87 Z1198 87),(R Z5078 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨(R u43 Z2221 43),(R (R Z6530 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2956,(R Z7309 u16 16),Z2956,Z2956⟩⟩,⟨⟨Z489,Z4442,Z489,Z489⟩,⟨(R u27 Z1383 27),Z5273,(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2333 45),Z6798,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R Z3205 u128 128),Z7406,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R Z7595 u92 92),(R u1 Z36 1)⟩,⟨Z813,Z4771,Z813,Z813⟩,⟨Z1856,(R (R Z5739 u29 29) u93 93),Z1856,Z1856⟩,⟨(R u113 Z2616 113),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z193,Z3818,(R (R (R Z7758 u64 64) u92 92) u128 128),Z193⟩,⟨Z1027,Z4942,Z1027,Z1027⟩,⟨Z2067,(R Z6198 u30 30),Z2067,Z2067⟩,⟨(R u87 Z2822 87),Z7227,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z382,(R Z4124 u78 78),Z382,Z382⟩,⟨(R u87 Z1233 87),(R (R (R Z5146 u29 29) u78 78) u93 93),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u107 Z2238 107),(R Z6586 u30 30),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z2986 124),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R (R Z4538 u29 29) u93 93),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5342,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6853 u30 30),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3262 u128 128),Z7432,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3633,Z7639,(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4829,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1890,Z5770,Z1890,Z1890⟩,⟨(R u124 Z2662 124),(R Z7044 u30 30),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u22 Z250 22),Z3868,(R Z7783 u30 30),(R u22 Z250 22)⟩,⟨(R u22 Z1101 22),(R (R Z5005 u29 29) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨(R u102 Z2087 102),(R Z6310 u92 92),(R u102 Z2087 102),(R u102 Z2087 102)⟩,⟨Z2856,(R Z7251 u92 92),Z2856,Z2856⟩⟩,⟨⟨Z398,(R Z4182 u78 78),Z398,Z398⟩,⟨Z1307,(R Z5179 u78 78),Z1307,Z1307⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z6715 u16 16),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u124 Z3092 124),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨Z593,Z4568,Z593,Z593⟩,⟨(R (R Z1647 u30 30) u64 64),Z5399,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R u49 Z2496 49),Z6913,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3359,(R Z7454 u30 30),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3694,(R (R Z7666 u64 64) u128 128),(R u65 Z130 65)⟩,⟨Z936,Z4864,Z936,Z936⟩,⟨(R u102 Z1986 102),Z5848,(R u102 Z1986 102),(R u102 Z1986 102)⟩,⟨(R u49 Z2694 49),(R Z7141 u30 30),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z330,Z3976,(R (R Z7845 u64 64) u128 128),Z330⟩,⟨(R u87 Z1182 87),Z5028,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2175,(R (R Z6448 u64 64) u128 128),Z2175,Z2175⟩,⟨(R Z2887 u128 128),(R (R Z7289 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨Z459,Z4240,Z459,Z459⟩,⟨Z1350,Z5241,Z1350,Z1350⟩,⟨(R u109 Z2314 109),(R Z6768 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3143 109),(R Z7375 u16 16),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z633 45),Z4680,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5615,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2521 113),Z6934,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3432,(R Z7502 u92 92),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3496,(R Z7569 u30 30),(R u65 Z23 65)⟩,⟨Z758,Z4749,Z758,Z758⟩,⟨(R u107 Z1815 107),(R (R Z5718 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2558 113),Z6971,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z179,Z3764,(R (R Z7729 u64 64) u128 128),Z179⟩,⟨Z1004,Z4924,Z1004,Z1004⟩,⟨Z2044,(R Z6038 u16 16),Z2044,Z2044⟩,⟨(R u102 Z2777 102),Z7196,(R u102 Z2777 102),(R u102 Z2777 102)⟩⟩,⟨⟨Z363,(R (R Z4080 u29 29) u93 93),Z363,Z363⟩,⟨(R u22 Z1212 22),(R Z5083 u78 78),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨(R u43 Z2225 43),(R Z6550 u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R Z2970 u60 60),(R Z7315 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z501,Z4468,Z501,Z501⟩,⟨(R u27 Z1416 27),Z5283,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u109 Z2356 109),(R Z6819 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3209,(R Z7413 u92 92),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R Z7599 u30 30),(R u1 Z40 1)⟩,⟨Z823,Z4779,Z823,Z823⟩,⟨Z1862,(R (R Z5745 u29 29) u93 93),Z1862,Z1862⟩,⟨Z2634,(R Z7004 u30 30),Z2634,Z2634⟩⟩,⟨⟨(R u1 Z206 1),Z3826,(R (R (R Z7768 u64 64) u92 92) u128 128),(R u1 Z206 1)⟩,⟨(R Z1036 u92 92),Z4950,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R Z2072 u38 38),(R Z6234 u16 16),(R Z2072 u38 38),(R Z2072 u38 38)⟩,⟨(R u87 Z2832 87),Z7234,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z386,(R (R (R Z4146 u29 29) u78 78) u93 93),Z386,Z386⟩,⟨(R u87 Z1237 87),(R Z5152 u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2242,(R (R (R Z6598 u30 30) u64 64) u128 128),Z2242,Z2242⟩,⟨Z2990,(R Z7336 u16 16),Z2990,Z2990⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4547 u29 29) u93 93),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u27 Z1578 27),(R (R Z5363 u29 29) u93 93),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R Z2457 u16 16),(R (R Z6877 u64 64) u128 128),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3321,Z7438,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z87,Z3641,(R Z7646 u92 92),Z87⟩,⟨(R u22 Z894 22),Z4837,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u109 Z1930 109),Z5778,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2666,(R (R Z7059 u16 16) u30 30),Z2666,Z2666⟩⟩,⟨⟨(R u102 Z277 102),Z3876,(R Z7788 u30 30),(R u102 Z277 102)⟩,⟨(R u22 Z1108 22),(R (R Z5010 u29 29) u93 93),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u102 Z2091 102),Z6320,(R u102 Z2091 102),(R u102 Z2091 102)⟩,⟨(R Z2864 u64 64),(R Z7257 u30 30),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z402,Z4202,Z402,Z402⟩,⟨Z1315,(R Z5186 u78 78),Z1315,Z1315⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6732 u16 16),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 (R Z3102 u92 92) 124),(R (R Z7357 u16 16) u92 92),(R u124 (R Z3102 u92 92) 124),(R u124 (R Z3102 u92 92) 124)⟩⟩,⟨⟨Z606,Z4582,Z606,Z606⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5598 u29 29) u93 93),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2508 113),(R Z6918 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3382,(R Z7458 u30 30),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z159,Z3710,(R (R Z7681 u64 64) u128 128),Z159⟩,⟨(R Z986 u91 91),Z4894,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨(R u102 Z1990 102),Z5856,(R u102 Z1990 102),(R u102 Z1990 102)⟩,⟨(R u113 Z2714 113),(R Z7174 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3984,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1186 87),Z5046,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2195,(R Z6460 u30 30),Z2195,Z2195⟩,⟨(R Z2891 u128 128),(R Z7295 u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨Z466,Z4252,Z466,Z466⟩,⟨(R Z1354 u92 92),Z5246,(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u109 Z2319 109),(R Z6774 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R Z3179 u64 64),(R Z7384 u16 16),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4696,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1731,Z5620,Z1731,Z1731⟩,⟨(R u49 Z2526 49),Z6938,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3439,(R (R Z7511 u64 64) u128 128),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3505,(R (R Z7577 u64 64) u128 128),(R u65 Z27 65)⟩,⟨Z774,(R (R (R Z4757 u29 29) u78 78) u93 93),Z774,Z774⟩,⟨(R u107 Z1828 107),(R (R Z5723 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2591 49),Z6978,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z185,Z3774,(R (R Z7735 u30 30) u92 92),Z185⟩,⟨Z1008,Z4930,Z1008,Z1008⟩,⟨Z2049,Z6094,Z2049,Z2049⟩,⟨(R Z2809 u23 23),(R Z7205 u92 92),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z372,Z4102,Z372,Z372⟩,⟨(R u22 Z1216 22),(R Z5117 u78 78),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨(R u107 Z2229 107),(R (R (R Z6566 u64 64) u92 92) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 Z2975 124),(R Z7320 u16 16),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4516 u29 29) u93 93),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1424,Z5297,Z1424,Z1424⟩,⟨(R u109 Z2361 109),Z6831,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3234 u64 64),Z7421,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R Z7603 u30 30),(R u1 Z44 1)⟩,⟨(R Z827 u78 78),Z4786,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1879,(R (R Z5752 u29 29) u93 93),Z1879,Z1879⟩,⟨(R Z2650 u60 60),(R (R (R Z7008 u30 30) u64 64) u128 128),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u65 Z227 65),Z3831,(R Z7773 u30 30),(R u65 Z227 65)⟩,⟨(R Z1041 u92 92),Z4984,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u102 Z2078 102),(R (R Z6258 u16 16) u30 30),(R u102 Z2078 102),(R u102 Z2078 102)⟩,⟨Z2841,(R Z7239 u30 30),Z2841,Z2841⟩⟩,⟨⟨Z390,(R Z4152 u78 78),Z390,Z390⟩,⟨Z1247,(R Z5158 u78 78),Z1247,Z1247⟩,⟨(R u43 Z2247 43),Z6648,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u43 Z3016 43),(R Z7341 u16 16),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z565,(R (R Z4551 u29 29) u93 93),Z565,Z565⟩,⟨(R u87 Z1606 87),(R (R Z5371 u29 29) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨Z2479,(R Z6901 u16 16),Z2479,Z2479⟩,⟨Z3327,(R (R Z7444 u30 30) u92 92),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3660,(R (R (R Z7651 u64 64) u92 92) u128 128),(R u1 Z104 1)⟩,⟨Z923,(R (R Z4853 u29 29) u93 93),Z923,Z923⟩,⟨(R u102 Z1975 102),Z5784,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2670,(R Z7098 u30 30),Z2670,Z2670⟩⟩,⟨⟨Z302,Z3880,(R (R (R Z7793 u30 30) u64 64) u128 128),Z302⟩,⟨(R (R u22 Z1121 22) u30 30),Z5015,(R (R u22 Z1121 22) u30 30),(R (R u22 Z1121 22) u30 30)⟩,⟨Z2095,Z6344,Z2095,Z2095⟩,⟨Z2869,(R Z7261 u30 30),Z2869,Z2869⟩⟩,⟨⟨Z406,Z4214,Z406,Z406⟩,⟨Z1322,Z5195,Z1322,Z1322⟩,⟨(R u45 Z2301 45),Z6751,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u45 Z3108 45),(R (R Z7362 u16 16) u30 30),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z614 u92 92),Z4606,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨Z1665,(R (R Z5603 u29 29) u93 93),Z1665,Z1665⟩,⟨(R u113 Z2512 113),(R (R Z6922 u16 16) u92 92),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3390,(R (R Z7467 u64 64) u128 128),Z3390,Z3390⟩⟩⟩,⟨⟨⟨Z163,Z3718,(R (R Z7687 u64 64) u128 128),Z163⟩,⟨Z992,(R Z4905 u78 78),Z992,Z992⟩,⟨(R u102 Z1994 102),Z5864,(R u102 Z1994 102),(R u102 Z1994 102)⟩,⟨(R u113 Z2725 113),(R (R Z7178 u16 16) u92 92),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z341,(R (R Z4008 u29 29) u93 93),Z341,Z341⟩,⟨(R u87 Z1190 87),Z5052,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2204,(R (R Z6490 u64 64) u128 128),Z2204,Z2204⟩,⟨(R u113 Z2924 113),(R Z7301 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z472,Z4276,Z472,Z472⟩,⟨Z1358,(R (R Z5262 u29 29) u93 93),Z1358,Z1358⟩,⟨(R u109 Z2323 109),Z6779,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3183 u30 30),(R (R (R Z7391 u16 16) u64 64) u128 128),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z696 u30 30),Z4708,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R Z1756 u38 38),Z5638,(R Z1756 u38 38),(R Z1756 u38 38)⟩,⟨(R u49 Z2530 49),(R (R Z6945 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3455,(R Z7526 u92 92),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3528,Z7586,(R u65 Z31 65)⟩,⟨Z809,(R Z4763 u78 78),Z809,Z809⟩,⟨Z1849,(R (R Z5734 u29 29) u93 93),Z1849,Z1849⟩,⟨(R u113 Z2605 113),Z6988,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z189,Z3797,(R (R Z7739 u30 30) u92 92),Z189⟩,⟨Z1019,Z4935,Z1019,Z1019⟩,⟨Z2057,Z6140,Z2057,Z2057⟩,⟨(R u87 Z2817 87),(R Z7217 u92 92),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z378 u16 16),Z4114,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1220,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1220,Z1220⟩,⟨(R u107 Z2234 107),(R Z6574 u30 30),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2982,(R Z7325 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z512,(R (R Z4530 u29 29) u93 93),Z512,Z512⟩,⟨(R Z1439 u60 60),Z5308,(R Z1439 u60 60),(R Z1439 u60 60)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6849 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3252,(R Z7425 u30 30),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3618,Z7628,(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4795,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1886,Z5757,Z1886,Z1886⟩,⟨(R Z2654 u60 60),Z7032,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z239 65),Z3849,(R Z7778 u30 30),(R u65 Z239 65)⟩,⟨(R (R Z1093 u86 86) u93 93),Z4989,(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z2082,Z6296,Z2082,Z2082⟩,⟨Z2847,Z7246,Z2847,Z2847⟩⟩,⟨⟨Z394,(R Z4170 u78 78),Z394,Z394⟩,⟨(R (R Z1302 u91 91) u93 93),(R Z5173 u78 78),(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u107 Z2270 107),Z6696,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7347 u16 16),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R Z588 u16 16),Z4561,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1621 u91 91) u93 93),Z5377,(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R Z2485 u128 128),Z6906,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3351,(R Z7449 u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3686,(R Z7656 u30 30),(R u65 Z118 65)⟩,⟨(R Z931 u86 86),(R (R Z4858 u29 29) u93 93),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨(R u102 Z1982 102),Z5800,(R u102 Z1982 102),(R u102 Z1982 102)⟩,⟨(R u124 Z2674 124),(R Z7137 u30 30),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R Z323 u23 23),Z3884,(R (R Z7831 u64 64) u128 128),(R Z323 u23 23)⟩,⟨(R u87 Z1178 87),Z5023,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6364 u92 92),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,Z7270,Z2878,Z2878⟩⟩,⟨⟨(R u65 Z440 65),Z4232,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1339,(R (R Z5236 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u45 Z2310 45),(R Z6764 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u45 Z3119 45),(R (R Z7366 u16 16) u30 30),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z618,Z4658,Z618,Z618⟩,⟨(R Z1675 u128 128),Z5610,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2516 113),(R Z6928 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3399,(R (R Z7485 u64 64) u128 128),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z167,Z3735,(R Z7695 u92 92),Z167⟩,⟨Z996,(R Z4912 u78 78),Z996,Z996⟩,⟨Z2008,(R Z5990 u92 92),Z2008,Z2008⟩,⟨(R u22 Z2749 22),(R Z7184 u16 16),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u87 Z345 87),Z4034,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1194 87),(R Z5064 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u43 Z2213 43),(R Z6498 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2942,(R Z7305 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z478,(R (R Z4426 u29 29) u93 93),Z478,Z478⟩,⟨(R u27 Z1365 27),(R (R Z5267 u29 29) u93 93),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u109 Z2327 109),Z6788,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3193,Z7399,Z3193,Z3193⟩⟩,⟨⟨(R Z747 u16 16),Z4734,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1771,Z5652,Z1771,Z1771⟩,⟨(R u113 Z2550 113),Z6960,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3462,(R Z7533 u30 30),Z3462,Z3462⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3488,(R (R Z7560 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z753,Z4744,Z753,Z753⟩,⟨Z1784,(R (R Z5713 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2555 113),Z6967,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z176,Z3761,Z7708,Z176⟩,⟨Z1001,(R Z4919 u78 78),Z1001,Z1001⟩,⟨Z2022,Z6010,Z2022,Z2022⟩,⟨Z2771,Z7191,Z2771,Z2771⟩⟩,⟨⟨Z357,Z4056,Z357,Z357⟩,⟨(R u87 Z1199 87),(R Z5079 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u43 Z2222 43),(R (R Z6534 u30 30) u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2964,(R (R Z7310 u16 16) u92 92),Z2964,Z2964⟩⟩,⟨⟨Z495,Z4452,Z495,Z495⟩,⟨(R u27 Z1385 27),Z5275,(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2335 45),Z6801,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R Z3206 u128 128),(R (R Z7410 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R (R (R Z7596 u64 64) u92 92) u128 128),(R u1 Z37 1)⟩,⟨Z820,(R (R Z4773 u29 29) u93 93),Z820,Z820⟩,⟨Z1858,(R (R Z5741 u29 29) u93 93),Z1858,Z1858⟩,⟨(R u113 Z2617 113),(R Z7001 u30 30),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z194,Z3821,(R (R (R Z7762 u64 64) u92 92) u128 128),Z194⟩,⟨Z1028,Z4943,Z1028,Z1028⟩,⟨Z2068,Z6206,Z2068,Z2068⟩,⟨(R u87 Z2823 87),(R Z7228 u92 92),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z383,(R Z4126 u78 78),Z383,Z383⟩,⟨(R u87 Z1234 87),(R (R (R Z5147 u29 29) u78 78) u93 93),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨(R u107 Z2239 107),(R Z6588 u30 30),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z2987 124),(R Z7332 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4540 u29 29) u93 93),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5347,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3263,(R (R Z7433 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3635,Z7641,(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4833,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 (R u102 Z1918 102) 109),Z5772,(R u109 (R u102 Z1918 102) 109),(R u109 (R u102 Z1918 102) 109)⟩,⟨(R u124 Z2663 124),(R Z7053 u16 16),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨Z258,Z3873,(R Z7784 u30 30),Z258⟩,⟨(R u22 Z1102 22),(R (R Z5006 u29 29) u93 93),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨(R u102 Z2088 102),(R Z6312 u92 92),(R u102 Z2088 102),(R u102 Z2088 102)⟩,⟨Z2859,(R Z7253 u92 92),Z2859,Z2859⟩⟩,⟨⟨Z399,(R Z4184 u78 78),Z399,Z399⟩,⟨Z1309,(R Z5182 u78 78),Z1309,Z1309⟩,⟨(R u107 Z2275 107),(R Z6722 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R (R u124 Z3099 124) u128 128),(R (R (R Z7353 u16 16) u30 30) u92 92),(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩⟩,⟨⟨Z596,Z4572,Z596,Z596⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5401,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2505 49),Z6915,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3372,(R Z7455 u30 30),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3696,Z7669,Z139⟩,⟨(R Z959 u23 23),Z4866,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u102 Z1987 102),Z5849,(R u102 Z1987 102),(R u102 Z1987 102)⟩,⟨(R u113 Z2708 113),(R Z7142 u30 30),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z331,(R Z3978 u78 78),(R (R Z7847 u64 64) u128 128),Z331⟩,⟨(R u87 Z1183 87),Z5038,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2176,(R Z6454 u92 92),Z2176,Z2176⟩,⟨(R Z2888 u128 128),(R (R Z7292 u64 64) u128 128),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨Z460,Z4246,Z460,Z460⟩,⟨Z1351,Z5242,Z1351,Z1351⟩,⟨(R u109 Z2315 109),(R (R Z6769 u16 16) u92 92),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u109 Z3145 109),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z657 109),Z4688,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5616,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2522,Z6935,Z2522,Z2522⟩,⟨Z3433,(R Z7503 u30 30),Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3498,Z7571,(R u65 Z24 65)⟩,⟨Z767,Z4750,Z767,Z767⟩,⟨(R u107 Z1818 107),(R (R Z5719 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),(R Z6972 u92 92),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z180,Z3765,(R (R Z7732 u64 64) u128 128),Z180⟩,⟨Z1005,(R (R Z4926 u29 29) u93 93),Z1005,Z1005⟩,⟨Z2046,(R Z6040 u16 16),Z2046,Z2046⟩,⟨(R Z2782 u86 86),Z7198,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨Z365,Z4082,Z365,Z365⟩,⟨(R u22 Z1213 22),(R Z5086 u78 78),(R u22 Z1213 22),(R u22 Z1213 22)⟩,⟨(R u107 Z2226 107),(R Z6554 u92 92),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2971,(R Z7316 u16 16),Z2971,Z2971⟩⟩,⟨⟨Z505,(R (R Z4513 u29 29) u93 93),Z505,Z505⟩,⟨(R u27 Z1418 27),Z5284,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u109 (R u102 Z2357 102) 109),(R Z6820 u30 30),(R u109 (R u102 Z2357 102) 109),(R u109 (R u102 Z2357 102) 109)⟩,⟨(R Z3210 u128 128),(R Z7414 u30 30),(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R Z7600 u30 30),(R u1 Z41 1)⟩,⟨(R Z824 u78 78),Z4780,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1863,(R (R Z5746 u29 29) u93 93),Z1863,Z1863⟩,⟨Z2640,(R Z7005 u30 30),Z2640,Z2640⟩⟩,⟨⟨(R u65 Z221 65),Z3827,(R Z7769 u30 30),(R u65 Z221 65)⟩,⟨(R Z1037 u92 92),Z4951,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨(R Z2075 u38 38),(R Z6236 u16 16),(R Z2075 u38 38),(R Z2075 u38 38)⟩,⟨(R u87 Z2833 87),Z7236,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z387,(R (R (R Z4147 u29 29) u78 78) u93 93),Z387,Z387⟩,⟨Z1244,(R Z5153 u78 78),Z1244,Z1244⟩,⟨(R u43 Z2243 43),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2991,(R Z7337 u16 16),Z2991,Z2991⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4548 u29 29) u93 93),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u27 Z1579 27),(R (R Z5367 u29 29) u93 93),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6882 u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3322,Z7440,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3652,(R Z7647 u92 92),(R u1 Z89 1)⟩,⟨(R u22 Z896 22),(R (R Z4849 u29 29) u93 93),(R u22 Z896 22),(R u22 Z896 22)⟩,⟨(R u109 Z1931 109),Z5779,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2667,(R Z7073 u30 30),Z2667,Z2667⟩⟩,⟨⟨(R u102 Z286 102),Z3877,(R (R (R Z7790 u30 30) u64 64) u128 128),(R u102 Z286 102)⟩,⟨(R u22 Z1111 22),(R (R Z5011 u29 29) u93 93),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z2092,Z6330,Z2092,Z2092⟩,⟨(R Z2865 u64 64),(R Z7258 u30 30),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z403,Z4204,Z403,Z403⟩,⟨Z1316,(R Z5188 u78 78),Z1316,Z1316⟩,⟨(R u45 Z2298 45),(R Z6739 u30 30),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R Z7358 u16 16) u92 92),(R (R u124 (R Z3103 u92 92) 124) u128 128),(R (R u124 (R Z3103 u92 92) 124) u128 128)⟩⟩,⟨⟨Z609,Z4584,Z609,Z609⟩,⟨Z1653,(R (R Z5599 u29 29) u93 93),Z1653,Z1653⟩,⟨(R u113 Z2509 113),(R Z6919 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3384,(R Z7459 u30 30),Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z160,Z3713,Z7683,Z160⟩,⟨Z989,Z4899,Z989,Z989⟩,⟨(R u102 Z1991 102),Z5858,(R u102 Z1991 102),(R u102 Z1991 102)⟩,⟨(R u113 Z2718 113),(R Z7175 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z335,Z3986,Z335,Z335⟩,⟨(R u87 Z1187 87),Z5047,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2201,Z6464,Z2201,Z2201⟩,⟨(R Z2892 u128 128),(R Z7296 u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨Z469,(R (R Z4270 u29 29) u93 93),Z469,Z469⟩,⟨(R Z1355 u92 92),(R (R Z5258 u29 29) u93 93),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u109 Z2320 109),(R Z6775 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R (R Z7387 u16 16) u64 64) u128 128),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z693 u16 16),Z4702,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1753 u38 38),Z5621,(R Z1753 u38 38),(R Z1753 u38 38)⟩,⟨(R u49 Z2527 49),Z6939,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3451,(R Z7513 u30 30),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3506,(R Z7578 u92 92),(R u65 Z28 65)⟩,⟨Z775,(R Z4758 u78 78),Z775,Z775⟩,⟨Z1833,(R (R Z5724 u29 29) u93 93),Z1833,Z1833⟩,⟨(R u113 Z2602 113),Z6980,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z186,Z3793,(R (R Z7736 u30 30) u92 92),Z186⟩,⟨Z1009,Z4931,Z1009,Z1009⟩,⟨Z2054,(R (R Z6098 u64 64) u128 128),Z2054,Z2054⟩,⟨(R Z2810 u23 23),Z7207,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R Z374 u16 16),Z4104,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R u22 Z1217 22),(R Z5125 u78 78),(R u22 Z1217 22),(R u22 Z1217 22)⟩,⟨(R u107 Z2230 107),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z2976 124),(R Z7321 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨Z509,(R (R Z4520 u29 29) u93 93),Z509,Z509⟩,⟨Z1425,Z5298,Z1425,Z1425⟩,⟨(R u109 (R u102 Z2363 102) 109),(R (R Z6839 u30 30) u92 92),(R u109 (R u102 Z2363 102) 109),(R u109 (R u102 Z2363 102) 109)⟩,⟨(R Z3235 u64 64),(R (R Z7422 u64 64) u128 128),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,(R (R (R Z7604 u30 30) u64 64) u128 128),(R u1 Z45 1)⟩,⟨Z828,(R (R Z4788 u29 29) u93 93),Z828,Z828⟩,⟨Z1882,Z5754,Z1882,Z1882⟩,⟨Z2651,Z7012,Z2651,Z2651⟩⟩,⟨⟨(R u65 Z231 65),Z3842,(R (R (R Z7775 u30 30) u64 64) u128 128),(R u65 Z231 65)⟩,⟨Z1042,Z4985,Z1042,Z1042⟩,⟨(R u102 Z2079 102),(R (R Z6260 u16 16) u30 30),(R u102 Z2079 102),(R u102 Z2079 102)⟩,⟨Z2843,Z7240,Z2843,Z2843⟩⟩,⟨⟨Z391,(R Z4156 u78 78),Z391,Z391⟩,⟨(R Z1253 u86 86),(R Z5161 u78 78),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨(R u43 Z2249 43),(R (R Z6650 u64 64) u128 128),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u43 (R u27 Z3018 27) 43),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z579,(R (R Z4552 u29 29) u93 93),Z579,Z579⟩,⟨(R u87 Z1607 87),(R (R Z5372 u29 29) u93 93),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R Z2482 u128 128),Z6902,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3328,(R Z7445 u92 92),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3680,(R Z7653 u30 30),(R u65 Z115 65)⟩,⟨Z924,(R (R Z4854 u29 29) u93 93),Z924,Z924⟩,⟨(R u102 Z1976 102),Z5785,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R u124 Z2671 124),Z7107,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨Z305,Z3881,(R (R (R Z7795 u30 30) u64 64) u128 128),Z305⟩,⟨(R u87 Z1175 87),Z5017,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2100,(R (R Z6346 u64 64) u128 128),Z2100,Z2100⟩,⟨Z2870,(R Z7263 u30 30),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z414 1),Z4216,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1323,(R (R Z5197 u29 29) u93 93),Z1323,Z1323⟩,⟨(R u45 Z2306 45),(R Z6755 u30 30),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u45 Z3111 45),(R (R Z7363 u16 16) u30 30),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R Z615 u92 92),Z4608,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1672 u92 92),(R (R Z5604 u29 29) u93 93),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u113 Z2513 113),(R (R Z6923 u16 16) u30 30),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3392,(R (R Z7478 u64 64) u128 128),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z164,Z3719,(R (R Z7688 u30 30) u92 92),Z164⟩,⟨Z993,(R Z4908 u78 78),Z993,Z993⟩,⟨(R u102 Z1995 102),Z5865,(R u102 Z1995 102),(R u102 Z1995 102)⟩,⟨(R u113 Z2726 113),(R (R Z7179 u16 16) u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4010,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1191 87),Z5053,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2205,(R (R Z6492 u64 64) u128 128),Z2205,Z2205⟩,⟨(R u113 Z2928 113),(R Z7302 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z474,Z4294,Z474,Z474⟩,⟨(R Z1359 u92 92),(R (R Z5263 u29 29) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u109 Z2324 109),Z6781,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3184 u30 30) u64 64),(R (R (R Z7394 u16 16) u64 64) u128 128),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4716,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u102 Z1768 102),Z5645,(R u102 Z1768 102),(R u102 Z1768 102)⟩,⟨(R u49 Z2531 49),(R Z6950 u30 30),(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3456,(R (R (R Z7530 u64 64) u92 92) u128 128),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3531,(R (R Z7587 u64 64) u128 128),(R u65 Z32 65)⟩,⟨Z810,(R Z4764 u78 78),Z810,Z810⟩,⟨Z1850,(R (R Z5736 u29 29) u93 93),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z190,Z3799,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z190⟩,⟨Z1021,Z4936,Z1021,Z1021⟩,⟨Z2058,(R (R Z6168 u64 64) u128 128),Z2058,Z2058⟩,⟨Z2818,(R Z7218 u30 30),Z2818,Z2818⟩⟩,⟨⟨(R Z379 u16 16),Z4118,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1221,(R (R (R Z5142 u29 29) u78 78) u93 93),Z1221,Z1221⟩,⟨(R u107 Z2235 107),(R Z6578 u30 30),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u124 Z2983 124),(R Z7327 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u43 Z516 43),(R (R Z4532 u29 29) u93 93),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1558,Z5309,Z1558,Z1558⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6850 u30 30),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3258 u128 128),Z7428,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3619,(R (R Z7629 u64 64) u128 128),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4797,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1887,Z5759,Z1887,Z1887⟩,⟨(R u124 Z2659 124),(R (R Z7033 u64 64) u128 128),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨Z244,Z3854,(R Z7779 u30 30),Z244⟩,⟨(R u22 Z1096 22),Z4990,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2084,Z6304,Z2084,Z2084⟩,⟨Z2850,(R (R Z7247 u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨Z395,(R Z4172 u78 78),Z395,Z395⟩,⟨(R Z1304 u91 91),(R Z5174 u78 78),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u124 (R u107 Z2271 107) 124),(R (R Z6700 u64 64) u128 128),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u107 Z3037 107),(R Z7348 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z590 u16 16),Z4562,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1625,Z5378,Z1625,Z1625⟩,⟨(R Z2486 u128 128),(R Z6907 u92 92),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3352,(R Z7451 u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3688,(R Z7657 u30 30),(R u65 Z126 65)⟩,⟨(R Z932 u86 86),Z4859,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u102 Z1983 102),Z5801,(R u102 Z1983 102),(R u102 Z1983 102)⟩,⟨Z2677,(R Z7138 u30 30),Z2677,Z2677⟩⟩,⟨⟨(R Z325 u23 23),Z3885,(R (R Z7836 u64 64) u128 128),(R Z325 u23 23)⟩,⟨(R u87 Z1179 87),Z5024,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6366 u30 30),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2879,(R (R Z7271 u64 64) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z443 65),Z4234,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1341,Z5237,Z1341,Z1341⟩,⟨(R u45 Z2311 45),(R Z6765 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u109 Z3134 109),(R (R Z7367 u16 16) u30 30),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4666,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R (R Z1676 u92 92) u128 128),Z5611,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2517 113),(R Z6930 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3413,(R (R Z7487 u64 64) u128 128),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z172,Z3756,(R (R (R Z7696 u64 64) u92 92) u128 128),Z172⟩,⟨Z997,(R Z4914 u78 78),Z997,Z997⟩,⟨Z2017,(R Z5994 u30 30),Z2017,Z2017⟩,⟨(R Z2755 u38 38),(R Z7186 u16 16),(R Z2755 u38 38),(R Z2755 u38 38)⟩⟩,⟨⟨(R u87 Z346 87),Z4042,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1195 87),(R Z5066 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨(R u43 Z2214 43),Z6502,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2946,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨Z480,(R (R Z4428 u29 29) u93 93),Z480,Z480⟩,⟨(R u27 Z1366 27),Z5268,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u109 Z2328 109),(R (R Z6792 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3202,(R Z7401 u92 92),Z3202,Z3202⟩⟩,⟨⟨(R Z748 u16 16),Z4738,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1772,(R (R Z5708 u29 29) u93 93),Z1772,Z1772⟩,⟨(R u113 Z2551 113),(R Z6961 u92 92),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3463,(R Z7534 u30 30),Z3463,Z3463⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37184 ok37184)
