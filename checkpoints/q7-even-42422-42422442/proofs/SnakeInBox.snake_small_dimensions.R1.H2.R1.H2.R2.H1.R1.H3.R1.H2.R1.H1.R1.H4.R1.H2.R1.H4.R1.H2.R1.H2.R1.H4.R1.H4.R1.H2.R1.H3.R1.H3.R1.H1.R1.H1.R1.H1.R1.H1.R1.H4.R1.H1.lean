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
private def s21240 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379562399781945344016) (lf 57349) (lf 57349)) (node (lf 3154468879) (lf 1071979319612260414) (lf 3154468879) (lf 3154468879)) (lf 12322920481182758551566) (lf 139104933028021)) (node (node (lf 1138699) (lf 138550545711156) (lf 1138699) (lf 1138699)) (node (lf 134702859460787) (lf 6567779558648170446862) (lf 134702859460787) (lf 134702859460787)) (lf 1777863) (lf 139105067245757)) (node (node (lf 5435957261) (lf 7084369475098456277038) (lf 5435957261) (lf 5435957261)) (node (lf 139101174472885) (lf 1153024869706203172) (lf 139101174472885) (lf 139101174472885)) (lf 193520221225040) (lf 3178789)) (node (node (lf 253979) (lf 1004396186398179364) (lf 253979) (lf 253979)) (node (lf 15503794375) (lf 1099005860212703288) (lf 15503794375) (lf 15503794375)) (lf 16846266603) (lf 3391835))) (node (node (node (lf 2483101701) (lf 100065759117336) (lf 2483101701) (lf 2483101701)) (node (lf 131404458746027) (lf 1099009165928333422) (lf 131404458746027) (lf 131404458746027)) (lf 5436465229) (lf 16712130803)) (node (node (lf 13624500363) (lf 139650862661696) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508519) (lf 9002776801278559600660) (lf 65424767508519) (lf 65424767508519)) (lf 8120901717) (lf 1720444884832141422)) (node (node (lf 10403094675) (lf 1004392885984198664) (lf 10403094675) (lf 10403094675)) (node (lf 8523341855) (lf 801734195918815274) (lf 8523341855) (lf 8523341855)) (lf 7315693637) (lf 3211569)) (node (node (lf 532511) (lf 1004396186532397094) (lf 532511) (lf 532511)) (node (lf 110514274869385) (lf 9003056047545201262654) (lf 110514274869385) (lf 110514274869385)) (lf 15906676941) (lf 3375473))) (node (node (node (lf 13221666949) (lf 109961766567966) (lf 13221666949) (lf 13221666949)) (node (lf 100617462112403) (lf 7674611221371986198536) (lf 100617462112403) (lf 100617462112403)) (lf 114912791199888) (lf 13872496542763149099064)) (node (node (lf 43433863667727) (lf 138552693194836) (lf 43433863667727) (lf 43433863667727)) (node (lf 35737953558581) (lf 9002893894868871446548) (lf 35737953558581) (lf 35737953558581)) (lf 1007691) (lf 141304358969537)) (node (node (lf 117110136316053) (lf 1004396184787566604) (lf 117110136316053) (lf 117110136316053)) (node (lf 1144019871287656622) (lf 1071954575231483954) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7047274535) (lf 3359035)) (node (node (lf 100617059360903) (lf 1099000916034355242) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302231115) (lf 1153055660595642472) (lf 5302231115) (lf 5302231115)) (lf 9372022478413690945710) (lf 3391869))) (node (node (node (lf 1122313) (lf 2064508) (lf 1122313) (lf 1122313)) (node (lf 29140480991253) (lf 1153035862943596552) (lf 29140480991253) (lf 29140480991253)) (lf 121510330671253) (lf 16980599027)) (node (node (lf 113811198828687) (lf 9297978755151535980574) (lf 113811198828687) (lf 113811198828687)) (node (lf 4093992987) (lf 7010564478907416199204) (lf 4093992987) (lf 4093992987)) (lf 2056347) (lf 3293449)) (node (node (lf 10671546503) (lf 1004406080526581774) (lf 10671546503) (lf 10671546503)) (node (lf 1613893) (lf 855787287454646328) (lf 1613893) (lf 1613893)) (lf 13282196222757368004680) (lf 3375433)) (node (node (lf 15906201765) (lf 134154579509304) (lf 15906201765) (lf 15906201765)) (lf 100344827939109294114947084) (lf 9224480056519836713138) (lf 86871082516496)))) (node (node (node (node (lf 155655) (lf 98966247473176) (lf 155655) (lf 155655)) (node (lf 7449468967) (lf 1099000917779185732) (lf 7449468967) (lf 7449468967)) (lf 131405666967695) (lf 139104664461525)) (node (node (lf 2885804043) (lf 112162400469046) (lf 2885804043) (lf 2885804043)) (node (lf 103915996881045) (lf 140747018272782) (lf 103915996881045) (lf 103915996881045)) (lf 2023635) (lf 141304224653501)) (node (node (lf 79724190736521) (lf 9150404814656219037748) (lf 79724190736521) (lf 79724190736521)) (node (lf 1564735) (lf 9002947946860493013028) (lf 1564735) (lf 1564735)) (lf 942187) (lf 3309861)) (node (node (lf 1302559) (lf 122606552809508) (lf 1302559) (lf 1302559)) (node (lf 15503777927) (lf 140753326932024) (lf 15503777927) (lf 15503777927)) (lf 16040943819) (lf 3408225))) (node (node (node (lf 4630618117) (lf 6715398552731947221016) (lf 4630618117) (lf 4630618117)) (node (lf 131403384938639) (lf 630578718380752904) (lf 131403384938639) (lf 131403384938639)) (lf 5436448841) (lf 17114783987)) (node (node (lf 9887797105876965343236) (lf 136352864600136) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855654) (lf 8707664924895688933396) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 729113) (lf 141304358985967)) (node (node (lf 7748434236364146507923) (lf 1004407179635572744) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 96114251527134608588390430) (lf 1098971775351849002) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 6778560549) (lf 3375413)) (node (node (lf 1351717) (lf 1004417077253636134) (lf 1351717) (lf 1351717)) (node (lf 114912455598217) (lf 1153049061109858372) (lf 114912455598217) (lf 114912455598217)) (lf 8523735119) (lf 3195253))) (node (node (node (lf 1006706695) (lf 136350046027806) (lf 1006706695) (lf 1006706695)) (node (lf 100067639189650) (lf 855758700152291336) (lf 100067639189650) (lf 100067639189650)) (lf 1745107) (lf 141303956185305)) (node (node (lf 81605370723245044590043146) (lf 139654889193596) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 66524816023607) (lf 9003056024455457079316) (lf 66524816023607) (lf 66524816023607)) (lf 1810643) (lf 141304291852480)) (node (node (lf 954862087250813074) (lf 1004407179904008204) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1581121) (lf 9002857882564526833714) (lf 1581121) (lf 1581121)) (lf 16040927463) (lf 3178813)) (node (node (lf 126456052433063) (lf 950363986925699122) (lf 126456052433063) (lf 126456052433063)) (lf 13758980235) (lf 909393) (lf 3539325))) (node (node (node (lf 9740205143287027277830) (lf 105564793733166) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 64325524332597) (lf 6567779557548658819084) (lf 64325524332597) (lf 64325524332597)) (lf 9003002018649834406036) (lf 1144052860663513322)) (node (node (lf 7600842271574581174410) (lf 98967723868206) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 8254906411) (lf 8707664933691781955620) (lf 8254906411) (lf 8254906411)) (lf 761933) (lf 3260685)) (node (node (lf 1677893641) (lf 1044957718626762766) (lf 1677893641) (lf 1677893641)) (node (lf 11953940565911115702276) (lf 1062953972912341048) (lf 11953940565911115702276) (lf 11953940565911115702276)) (lf 136355080093924) (lf 3359055)) (node (node (lf 12684927117) (lf 1004407183125233724) (lf 12684927117) (lf 12684927117)) (lf 130306155323589) (lf 66528305913909) (lf 100065222246416)))) (node (node (node (node (lf 1204357) (lf 112160387203096) (lf 1204357) (lf 1204357)) (node (lf 25841409253391) (lf 140752455336016) (lf 25841409253391) (lf 25841409253391)) (lf 131405532684431) (lf 9298276040563618382004)) (node (node (lf 9597722763) (lf 138550679928886) (lf 9597722763) (lf 9597722763)) (node (lf 846776247694688404) (lf 738671706507608084) (lf 846776247694688404) (lf 846776247694688404)) (lf 1826967) (lf 139104127525053)) (node (node (lf 79724123619464) (lf 7600959383852160712768) (lf 79724123619464) (lf 79724123619464)) (node (lf 8523358271) (lf 1153055656032239652) (lf 8523358271) (lf 8523358271)) (lf 1925351) (lf 3227943)) (node (node (lf 999903581552459926) (lf 1004417077119418404) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 44535120437257) (lf 1153029269363392572) (lf 44535120437257) (lf 44535120437257)) (lf 1941613) (lf 3514795))) (node (node (node (lf 9463472261) (lf 7084369463003828371480) (lf 9463472261) (lf 9463472261)) (node (lf 532527) (lf 6272559592575707807752) (lf 532527) (lf 532527)) (lf 5436416017) (lf 16577781943)) (node (node (lf 1207006482650996740) (lf 116561923440716) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 135802505322675) (lf 882786895388934164) (lf 135802505322675) (lf 135802505322675)) (lf 16711885013) (lf 140204310388927)) (node (node (lf 83418980840614172431630340) (lf 1044957718224109576) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 106115691307167) (lf 1153051258388316202) (lf 106115691307167) (lf 106115691307167)) (lf 15638241445) (lf 3359031)) (node (node (lf 1315106070263537668) (lf 1099000915765919782) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 128107132035209) (lf 8781713142954398154832) (lf 128107132035209) (lf 128107132035209)) (lf 140203773485231) (lf 3375481))) (node (node (node (lf 9597689991) (lf 1474612) (lf 9597689991) (lf 9597689991)) (node (lf 133053122240658) (lf 7674692286165279014920) (lf 133053122240658) (lf 133053122240658)) (lf 51132995510293) (lf 1121531563521933528)) (node (node (lf 87420906365063) (lf 6715398556030482104350) (lf 87420906365063) (lf 87420906365063)) (node (lf 66524279119897) (lf 1153055654958497812) (lf 66524279119897) (lf 66524279119897)) (lf 1827019) (lf 3219847)) (node (node (lf 3691192343) (lf 1062972117002059788) (lf 3691192343) (lf 3691192343)) (node (lf 4362575929) (lf 9002893911361545863218) (lf 4362575929) (lf 4362575929)) (lf 16577847527) (lf 3162431)) (node (node (lf 1400875) (lf 1062972119552196658) (lf 1400875) (lf 1400875)) (lf 1053955576194228362) (lf 860241) (lf 3441023))) (node (node (node (lf 110511187370119) (lf 139649654702126) (lf 110511187370119) (lf 110511187370119)) (node (lf 64325524299813) (lf 1044912086343680012) (lf 64325524299813) (lf 64325524299813)) (lf 729159) (lf 68727329366077)) (node (node (lf 9346855575561) (lf 105565196386356) (lf 9346855575561) (lf 9346855575561)) (node (lf 11585104751532353863706) (lf 846766893926121508) (lf 11585104751532353863706) (lf 11585104751532353863706)) (lf 8389369933) (lf 3293455)) (node (node (lf 119307280490633) (lf 140752454795278) (lf 119307280490633) (lf 119307280490633)) (node (lf 117111478853765) (lf 1062957271447273528) (lf 117111478853765) (lf 117111478853765)) (lf 136355080077512) (lf 3490127)) (node (node (lf 103365502861452) (lf 1062972120223285308) (lf 103365502861452) (lf 103365502861452)) (lf 130305886822541) (lf 112434676543674628493180980) (lf 113259361976336)))) (node (node (node (node (lf 80273610948740) (lf 138548666662936) (lf 80273610948740) (lf 80273610948740)) (node (lf 105015105904807) (lf 140753059438696) (lf 105015105904807) (lf 105015105904807)) (lf 8781650092566125265038) (lf 2023543)) (node (node (lf 10403045515) (lf 113262583201856) (lf 10403045515) (lf 10403045515)) (node (lf 1499191) (lf 1153011674492731412) (lf 1499191) (lf 1499191)) (lf 9076798002143725928598) (lf 9445872513899808129212)) (node (node (lf 114358941237384) (lf 9298276022413756923988) (lf 114358941237384) (lf 114358941237384)) (node (lf 4228309023) (lf 882796790993584166) (lf 4228309023) (lf 4228309023)) (lf 1876069) (lf 3195179)) (node (node (lf 2080579601) (lf 1098994318561935396) (lf 2080579601) (lf 2080579601)) (node (lf 99135754527527676485877768) (lf 1153052359107919932) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 16980484331) (lf 3260781))) (node (node (node (lf 10000375941) (lf 95668115193886) (lf 10000375941) (lf 10000375941)) (node (lf 1466419) (lf 6567779555349635563528) (lf 1466419) (lf 1466419)) (lf 114912858316945) (lf 13872496543863466164280)) (node (node (lf 112709673787525) (lf 116562057658446) (lf 112709673787525) (lf 112709673787525)) (node (lf 1107989974220161190) (lf 140747420925972) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 16711884953) (lf 9445881518900173848766)) (node (node (lf 117108257235091) (lf 140752454746120) (lf 117108257235091) (lf 117108257235091)) (node (lf 140200551833775) (lf 882803388063350834) (lf 140200551833775) (lf 140200551833775)) (lf 16443547845) (lf 3522871)) (node (node (lf 1324087980348203014) (lf 1004410480452206634) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 8560262138234951729288) (lf 8781713156148537688168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 1144045712696983726) (lf 3506553))) (node (node (node (lf 13355835527) (lf 1671244) (lf 13355835527) (lf 13355835527)) (node (lf 31339638579221) (lf 8560226073697495678984) (lf 31339638579221) (lf 31339638579221)) (lf 102762974726248130400632852) (lf 8523849851)) (node (node (lf 113810124972175) (lf 7600869293167915466782) (lf 113810124972175) (lf 113810124972175)) (node (lf 11511308769138242387992) (lf 9002776810074652622884) (lf 11511308769138242387992) (lf 11511308769138242387992)) (lf 2056403) (lf 3514795)) (node (node (lf 10268893319) (lf 1004392886386851854) (lf 10268893319) (lf 10268893319)) (node (lf 12953567420) (lf 9003074055346641010738) (lf 12953567420) (lf 12953567420)) (lf 15503777959) (lf 3227973)) (node (node (lf 15771984011) (lf 140752455090226) (lf 15771984011) (lf 15771984011)) (lf 44535388872717) (lf 16577896691) (lf 83572547584016))) (node (node (node (lf 110511187435657) (lf 112162266251316) (lf 110511187435657) (lf 110511187435657)) (node (lf 93091568025198314593337380) (lf 1153024868095590412) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 974871) (lf 14020088513050138345532)) (node (node (lf 5435957263) (lf 112163071557696) (lf 5435957263) (lf 5435957263)) (node (lf 8389107765) (lf 1062939679261130788) (lf 8389107765) (lf 8389107765)) (lf 138553297895628) (lf 3359007)) (node (node (lf 972861642219094152) (lf 1044957719029415956) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1026937276696404100) (lf 1062963868517138488) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 7449960491) (lf 3490133)) (node (node (lf 129754989887628) (lf 140752455172156) (lf 129754989887628) (lf 129754989887628)) (lf 8707854107422429315212) (lf 136905641320629) (lf 139647641436176))))) (node (node (node (node (node (lf 90117) (lf 86871619387416) (lf 90117) (lf 90117)) (node (lf 7449468971) (lf 140752455188542) (lf 7449468971) (lf 7449468971)) (lf 12322920481182758518798) (lf 136905641205973)) (node (node (lf 1006739467) (lf 139650057355316) (lf 1006739467) (lf 1006739467)) (node (lf 99517816152213) (lf 1153011674090078222) (lf 99517816152213) (lf 99517816152213)) (lf 2023641) (lf 139105067180221)) (node (node (lf 139273) (lf 9150404811357684154414) (lf 139273) (lf 139273)) (node (lf 16980123837) (lf 9002866882067200196644) (lf 16980123837) (lf 16980123837)) (lf 843877) (lf 3195173)) (node (node (lf 10671579283) (lf 950357388916310052) (lf 10671579283) (lf 10671579283)) (node (lf 13490512007) (lf 140753058463800) (lf 13490512007) (lf 13490512007)) (lf 15906726091) (lf 3440987))) (node (node (node (lf 4630585349) (lf 105563317338136) (lf 4630585349) (lf 4630585349)) (node (lf 131403384971407) (lf 140753462091886) (lf 131403384971407) (lf 131403384971407)) (lf 5436465225) (lf 17114800375)) (node (node (lf 7453250302387237781643) (lf 112163608428616) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 34638307680295) (lf 1153014973027663892) (lf 34638307680295) (lf 34638307680295)) (lf 5973385241) (lf 1720444884832141374)) (node (node (lf 12013707411) (lf 1004393985495842824) (lf 12013707411) (lf 12013707411)) (node (lf 34638307647519) (lf 9002812842170206535722) (lf 34638307647519) (lf 34638307647519)) (lf 7315693605) (lf 3244337)) (node (node (lf 204817) (lf 1004406082137194534) (lf 204817) (lf 204817)) (node (lf 128107132035271) (lf 9003074061943710777406) (lf 128107132035271) (lf 128107132035271)) (lf 16980484301) (lf 3457393))) (node (node (node (lf 13221798021) (lf 112160789856286) (lf 13221798021) (lf 13221798021)) (node (lf 133602945179827) (lf 801715504221143048) (lf 133602945179827) (lf 133602945179827)) (lf 114912791167120) (lf 136905775554793)) (node (node (lf 81604190059559036492267526) (lf 139652204838996) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 31339772813337) (lf 1153029266679037972) (lf 31339772813337) (lf 31339772813337)) (lf 1007643) (lf 141304224751809)) (node (node (lf 117110136283269) (lf 1004400582834143244) (lf 117110136283269) (lf 117110136283269)) (node (lf 1144019871287656606) (lf 1098976173398360114) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 7449927719) (lf 3391803)) (node (node (lf 127005875364007) (lf 140752455024682) (lf 127005875364007) (lf 127005875364007)) (node (lf 5167996939) (lf 1153052362329145452) (lf 5167996939) (lf 5167996939)) (lf 7449976937) (lf 3416479))) (node (node (node (lf 9739988966106397196292) (lf 2080894) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 64324987412517) (lf 6567707499954620760076) (lf 64324987412517) (lf 64324987412517)) (lf 134704470204565) (lf 16980599019)) (node (node (lf 6420178585566483398790) (lf 9371765731446508404766) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8254890027) (lf 7231925407792333471780) (lf 8254890027) (lf 8254890027)) (lf 9224371956932425629850) (lf 3178765)) (node (node (lf 12282224791) (lf 1004407180038225934) (lf 12282224791) (lf 12282224791)) (node (lf 46734412161093) (lf 1098981670956531768) (lf 46734412161093) (lf 46734412161093)) (lf 136904835915977) (lf 3424585)) (node (node (lf 12684976269) (lf 134155384815672) (lf 12684976269) (lf 12684976269)) (lf 114912724082885) (lf 2007157) (lf 1179664)))) (node (node (node (node (lf 1161938600137375748) (lf 100065759117336) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 4228243471) (lf 140752455237700) (lf 4228243471) (lf 4228243471)) (lf 131405532717255) (lf 139104664330421)) (node (node (lf 5033287691) (lf 113261912113206) (lf 5033287691) (lf 5033287691)) (node (lf 134702859460773) (lf 1153024868229808142) (lf 134702859460773) (lf 134702859460773)) (lf 1728663) (lf 141304224522429)) (node (node (lf 114908697059469) (lf 9150449850652492824628) (lf 114908697059469) (lf 114908697059469)) (node (lf 4362592311) (lf 1153035864822644772) (lf 4362592311) (lf 4362592311)) (lf 1892581) (lf 3326245)) (node (node (lf 10551816850382935736334) (lf 1004406082002976804) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 1035941177416278150) (lf 140753461166136) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 16040943787) (lf 3440993))) (node (node (node (lf 2483200005) (lf 6715425574329711493144) (lf 2483200005) (lf 2483200005)) (node (lf 131404458745999) (lf 7674476113383164837896) (lf 131404458745999) (lf 131404458745999)) (lf 5436448841) (lf 16577880247)) (node (node (lf 9887797105876965343236) (lf 138551887888456) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 93696104730989123407855638) (lf 9002812830075578630164) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 8120901705) (lf 141304358985919)) (node (node (lf 1220629) (lf 936823494854443016) (lf 1220629) (lf 1220629)) (node (lf 106115691372719) (lf 140748897321002) (lf 106115691372719) (lf 106115691372719)) (lf 15906709733) (lf 3391797)) (node (node (lf 160532187619332) (lf 1044957720237375526) (lf 160532187619332) (lf 160532187619332)) (node (lf 128107668906181) (lf 1153051260133146692) (lf 128107668906181) (lf 128107668906181)) (lf 8523735087) (lf 3228021))) (node (node (node (lf 2617319431) (lf 138549069316126) (lf 2617319431) (lf 2617319431)) (node (lf 133053122248883) (lf 936823494652919816) (lf 133053122248883) (lf 133053122248883)) (lf 1990867) (lf 9445854497302812360920)) (node (node (lf 87420906365067) (lf 138549069316126) (lf 87420906365067) (lf 87420906365067)) (node (lf 66524279136281) (lf 9003074038853966594068) (lf 66524279136281) (lf 66524279136281)) (lf 1810635) (lf 141304157634752)) (node (node (lf 954862087049461892) (lf 1004410478438940684) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362592317) (lf 1153024870645727282) (lf 4362592317) (lf 4362592317)) (lf 16577798375) (lf 3195197)) (node (node (lf 126455515504774) (lf 1004407182454145074) (lf 126455515504774) (lf 126455515504774)) (lf 15772278987) (lf 7315726417) (lf 3359103))) (node (node (node (lf 9740205143287027277828) (lf 109962840309806) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 31339638464533) (lf 9002749775282748817420) (lf 31339638464533) (lf 31339638464533)) (lf 9002984002601856041108) (lf 2072701)) (node (node (lf 7600842271574581174406) (lf 105564793733166) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 11584834534455200006170) (lf 8781451909986754379812) (lf 11584834534455200006170) (lf 11584834534455200006170)) (lf 1024093) (lf 3293453)) (node (node (lf 3825410069) (lf 1062972117136277518) (lf 3825410069) (lf 3825410069)) (node (lf 117111747322053) (lf 1098982770468175928) (lf 117111747322053) (lf 117111747322053)) (lf 128108541542600) (lf 3408207)) (node (node (lf 15906349221) (lf 1004410481660166204) (lf 15906349221) (lf 15906349221)) (lf 114912724033677) (lf 68727329169461) (lf 105562780467216)))) (node (node (node (node (lf 1138823) (lf 113259898847256) (lf 1138823) (lf 1138823)) (node (lf 61026049810471) (lf 1062977070374420584) (lf 61026049810471) (lf 61026049810471)) (lf 8781650092566125297862) (lf 9150688575524852891828)) (node (node (lf 10403029131) (lf 139650191573046) (lf 10403029131) (lf 10403029131)) (node (lf 1098981675319574692) (lf 7010501419716539875348) (lf 1098981675319574692) (lf 1098981675319574692)) (lf 2023623) (lf 9445872513900345131228)) (node (node (lf 936828446616682632) (lf 7600977402648716738632) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 69823350956087) (lf 801731996895559718) (lf 69823350956087) (lf 69823350956087)) (lf 1990887) (lf 3260711)) (node (node (lf 999903581552459918) (lf 1044957720103157796) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 57729259970569) (lf 1153035866433257532) (lf 57729259970569) (lf 57729259970569)) (lf 8389501005) (lf 3211625))) (node (node (node (lf 10000343173) (lf 9150404799263056248856) (lf 10000343173) (lf 10000343173)) (node (lf 385041) (lf 6567707497755597504520) (lf 385041) (lf 385041)) (lf 5436416017) (lf 2039929)) (node (node (lf 9731940491) (lf 136353133035596) (lf 9731940491) (lf 9731940491)) (node (lf 100617327796375) (lf 936830091722686484) (lf 100617327796375) (lf 100617327796375)) (lf 14564368537) (lf 9445881521099734106334)) (node (node (lf 10182981059645083369476) (lf 1062972116733624328) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 140200686117039) (lf 1153052357899960362) (lf 140200686117039) (lf 140200686117039)) (lf 16443613413) (lf 3408183)) (node (node (lf 12148056197) (lf 140752454991910) (lf 12148056197) (lf 12148056197)) (node (lf 8560262142083443769540) (lf 1153051260938453072) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 140203773452463) (lf 3408249))) (node (node (node (lf 11208302727) (lf 1490998) (lf 11208302727) (lf 11208302727)) (node (lf 1482805) (lf 1153024867827154952) (lf 1482805) (lf 1482805)) (lf 64327135043605) (lf 1153058410315186392)) (node (node (lf 96216999387271) (lf 7084333437505344225310) (lf 96216999387271) (lf 96216999387271)) (node (lf 66524816023577) (lf 6567788577942053109796) (lf 66524816023577) (lf 66524816023577)) (lf 2056415) (lf 3252619)) (node (node (lf 3691241495) (lf 1071979316256817164) (lf 3691241495) (lf 3691241495)) (node (lf 532541) (lf 9002947954557074407474) (lf 532541) (lf 532541)) (lf 16040911047) (lf 3350935)) (node (node (lf 1342130966160039946) (lf 1071979318806954034) (lf 1342130966160039946) (lf 1342130966160039946)) (lf 1679437) (lf 1657385143260479568) (lf 3473791))) (node (node (node (lf 84122371432581) (lf 100067638165556) (lf 84122371432581) (lf 84122371432581)) (node (lf 64325524299797) (lf 1062926485121597452) (lf 64325524299797) (lf 64325524299797)) (lf 974937) (lf 68727329235005)) (node (node (lf 1140973581) (lf 136351522422836) (lf 1140973581) (lf 1140973581)) (node (lf 1548349) (lf 855774093315080228) (lf 1548349) (lf 1548349)) (lf 14832804045) (lf 3178773)) (node (node (lf 84122707067016) (lf 1004392886789505044) (lf 84122707067016) (lf 84122707067016)) (node (lf 125908377247941) (lf 1098986069003108408) (lf 125908377247941) (lf 125908377247941)) (lf 1925227) (lf 3375445)) (node (node (lf 129754989936804) (lf 1071979319478042684) (lf 129754989936804) (lf 129754989936804)) (lf 8117504253868195217548) (lf 112434676557187076642734132) (lf 116557896908816)))) (node (node (node (node (lf 1089541) (lf 139648178307096) (lf 1089541) (lf 1089541)) (node (lf 96218744414351) (lf 1071986468652433516) (lf 96218744414351) (lf 96218744414351)) (lf 8781650092016033906830) (lf 8523817079)) (node (node (lf 11476787339) (lf 116561118134336) (lf 11476787339) (lf 11476787339)) (node (lf 31339772796967) (lf 747678905762365460) (lf 31339772796967) (lf 31339772796967)) (lf 1777753) (lf 9335178535360133824700)) (node (node (lf 114358941221000) (lf 1004379691844468744) (lf 114358941221000) (lf 114358941221000)) (node (lf 8523341879) (lf 140748628885542) (lf 8523341879) (lf 8523341879)) (lf 7047258181) (lf 3244331)) (node (node (lf 4362330137) (lf 1099000915631702052) (lf 4362330137) (lf 4362330137)) (node (lf 99135754527527676485861384) (lf 1153055657642852412) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 15906726093) (lf 3309933))) (node (node (node (lf 11074117765) (lf 98966650126366) (lf 11074117765) (lf 11074117765)) (node (lf 3691421747) (lf 7674584199774221926408) (lf 3691421747) (lf 3691421747)) (lf 114912858284177) (lf 13872496543863466033208)) (node (node (lf 13758505101) (lf 136353267253326) (lf 13758505101) (lf 13758505101)) (node (lf 1107989974220161174) (lf 1153024868632461332) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 761931) (lf 9408965512754617893054)) (node (node (lf 117110136283283) (lf 1004380791624548364) (lf 117110136283283) (lf 117110136283283)) (node (lf 140200551833759) (lf 936846584397103154) (lf 140200551833759) (lf 140200551833759)) (lf 16443547813) (lf 3211577)) (node (node (lf 1324114369164197927) (lf 1004417077522071594) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 8560262142083443769480) (lf 9003074085033454960744) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 1076488969238724782) (lf 3187075))) (node (node (node (lf 11208417415) (lf 1687630) (lf 11208417415) (lf 11208417415)) (node (lf 64325255864371) (lf 8707800026287440527368) (lf 64325255864371) (lf 64325255864371)) (lf 134704738771141) (lf 1024123)) (node (node (lf 113811198713999) (lf 7084369466302363254814) (lf 113811198713999) (lf 113811198713999)) (node (lf 4228358195) (lf 1153014974101405732) (lf 4228358195) (lf 4228358195)) (lf 1728667) (lf 3383707)) (node (node (lf 12282175639) (lf 1004393985898496014) (lf 12282175639) (lf 12282175639)) (node (lf 140750441922748) (lf 9003083062545895768114) (lf 140750441922748) (lf 140750441922748)) (lf 9076870068535266164902) (lf 3260741)) (node (node (lf 128654538793098) (lf 116011227922488) (lf 128654538793098) (lf 128654538793098)) (lf 59928820162573) (lf 16443662515) (lf 5829855753602429288464))) (node (node (node (lf 7379382255801213173892) (lf 113261777895476) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 93091568025198314593337364) (lf 1153049057351761932) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 12618104419557378146326) (lf 14020088509751603462204)) (node (node (lf 1140957193) (lf 116561118134336) (lf 1140957193) (lf 1140957193)) (node (lf 68723839311925) (lf 1098968476816965668) (lf 68723839311925) (lf 68723839311925)) (lf 1827023) (lf 3408159)) (node (node (lf 118757524684936) (lf 1062972117538930708) (lf 118757524684936) (lf 118757524684936)) (node (lf 1026937276964839556) (lf 1098992666072973368) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 8255266859) (lf 3359063)) (node (node (lf 1433647) (lf 1004410481794383934) (lf 1433647) (lf 1433647)) (lf 8707854109071898083468) (lf 139104664576213) (lf 86871082516496))))) (node (node (node (node (node (lf 155653) (lf 1245208) (lf 155653) (lf 155653)) (node (lf 4228243495) (lf 1062972120760156228) (lf 4228243495) (lf 4228243495)) (lf 131405666967751) (lf 136905641205941)) (node (node (lf 2885787659) (lf 105565330604086) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 801718802756026382) (lf 134702322573477) (lf 134702322573477)) (lf 1777815) (lf 141304224719085)) (node (node (lf 5435957257) (lf 9298276001523035996206) (lf 5435957257) (lf 5435957257)) (node (lf 16980091061) (lf 1153025969217847332) (lf 16980091061) (lf 16980091061)) (lf 876645) (lf 3227941)) (node (node (lf 10671579275) (lf 1004400584444756004) (lf 10671579275) (lf 10671579275)) (node (lf 15503843527) (lf 1071986461069115448) (lf 15503843527) (lf 15503843527)) (lf 15906726059) (lf 3318163))) (node (node (node (lf 1409392645) (lf 136349643374616) (lf 1409392645) (lf 1409392645)) (node (lf 105015105872015) (lf 140753864745076) (lf 105015105872015) (lf 105015105872015)) (lf 5436465225) (lf 16712130791)) (node (node (lf 1155085) (lf 113263120072776) (lf 1155085) (lf 1155085)) (node (lf 34638307581975) (lf 801722101290909716) (lf 34638307581975) (lf 34638307581975)) (lf 729161) (lf 1720444884832075838)) (node (node (lf 12013723795) (lf 1004396184519131144) (lf 12013723795) (lf 12013723795)) (node (lf 69823216672799) (lf 882798990016839722) (lf 69823216672799) (lf 69823216672799)) (lf 7852564549) (lf 3309873)) (node (node (lf 532505) (lf 1004407181648838694) (lf 532505) (lf 532505)) (node (lf 128106595147913) (lf 1153051259730493502) (lf 128106595147913) (lf 128106595147913)) (lf 1135037413930598604) (lf 3482023))) (node (node (node (lf 7231862348606289805445) (lf 113260301500446) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 133602810945683) (lf 7674647250169005228040) (lf 133602810945683) (lf 133602810945683)) (lf 114912656949392) (lf 141303956300009)) (node (node (lf 81605370651179753903570950) (lf 138555109113976) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 66524279136309) (lf 9002947938064399990804) (lf 66524279136309) (lf 66524279136309)) (lf 12765696388744587329562) (lf 141304291885304)) (node (node (lf 810731505810817156) (lf 122604942196748) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1144019871287591070) (lf 140749434191922) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 7986798631) (lf 3506491)) (node (node (lf 127005875298439) (lf 116010422566962) (lf 127005875298439) (lf 127005875298439)) (node (lf 13893214411) (lf 1153055660864077932) (lf 13893214411) (lf 13893214411)) (lf 909421) (lf 3441021))) (node (node (node (lf 9740205138888510980100) (lf 98967723868206) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 64324987412501) (lf 666609714423037964) (lf 64324987412501) (lf 64324987412501)) (lf 9003002018649834406084) (lf 17114816755)) (node (node (lf 7600770206283894702214) (lf 9371810767442782191646) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228276267) (lf 7674647265562168016932) (lf 4228276267) (lf 4228276267)) (lf 1810525) (lf 3195149)) (node (node (lf 12282159239) (lf 1004410478573158414) (lf 12282159239) (lf 12282159239)) (node (lf 11953940561512800755716) (lf 140750105313336) (lf 11953940561512800755716) (lf 11953940561512800755716)) (lf 136904835899593) (lf 3375437)) (node (node (lf 15906349227) (lf 17181597752) (lf 15906349227) (lf 15906349227)) (lf 114912724082829) (lf 68727597867093) (lf 95667175669776)))) (node (node (node (node (lf 1106053) (lf 105563317338136) (lf 1106053) (lf 1106053)) (node (lf 7449600047) (lf 1062972121565462608) (lf 7449600047) (lf 7449600047)) (lf 113813078204559) (lf 9298276040563618513108)) (node (node (lf 2885902347) (lf 116560447045686) (lf 2885902347) (lf 2885902347)) (node (lf 134702859460757) (lf 1153051256509267982) (lf 134702859460757) (lf 134702859460757)) (lf 1827015) (lf 139104664527037)) (node (node (lf 114908697059465) (lf 9150449851752004452406) (lf 114908697059465) (lf 114908697059465)) (node (lf 4362592303) (lf 1153049058962374692) (lf 4362592303) (lf 4362592303)) (lf 1925349) (lf 3162407)) (node (node (lf 105014031999119) (lf 950363985986175012) (lf 105014031999119) (lf 105014031999119)) (node (lf 1646665) (lf 140753863868472) (lf 1646665) (lf 1646665)) (lf 15772246187) (lf 3473761))) (node (node (node (lf 4630683653) (lf 7084360455804573614104) (lf 4630683653) (lf 4630683653)) (node (lf 1071961176664260774) (lf 1152998479547695112) (lf 1071961176664260774) (lf 1071961176664260774)) (lf 663629) (lf 17114783975)) (node (node (lf 1207006482650996746) (lf 139651399532616) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 105015642841255) (lf 1153019371074240532) (lf 105015642841255) (lf 105015642841255)) (lf 8120901657) (lf 141304358887615)) (node (node (lf 46732801155093) (lf 950373879711924232) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691372703) (lf 1153024870108856362) (lf 106115691372703) (lf 106115691372703)) (lf 16443580645) (lf 3424565)) (node (node (lf 160535408967717) (lf 1062972118746890278) (lf 160535408967717) (lf 160535408967717)) (node (lf 128106595131529) (lf 8707908152260916215888) (lf 128106595131529) (lf 128106595131529)) (lf 7449731119) (lf 3277173))) (node (node (node (lf 2617368583) (lf 139648580960286) (lf 2617368583) (lf 2617368583)) (node (lf 1089971177462849682) (lf 1098953083654176776) (lf 1089971177462849682) (lf 1089971177462849682)) (lf 1728659) (lf 1153058410315284712)) (node (node (lf 96216999387275) (lf 139648580960286) (lf 96216999387275) (lf 96216999387275)) (node (lf 35737953542169) (lf 1153051256911921172) (lf 35737953542169) (lf 35737953542169)) (lf 2056413) (lf 3187075)) (node (node (lf 954862087250813060) (lf 1004417075508805644) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362592313) (lf 8560145031993947045938) (lf 4362592313) (lf 4362592313)) (lf 15638257863) (lf 3244349)) (node (node (lf 126456052375686) (lf 1004410480989077554) (lf 126456052375686) (lf 126456052375686)) (lf 13893197963) (lf 893033) (lf 3383707))) (node (node (node (lf 84122371432583) (lf 116559910174766) (lf 84122371432583) (lf 84122371432583)) (node (lf 64325255864357) (lf 801717703244398604) (lf 64325255864357) (lf 64325255864357)) (lf 9003002017000365523092) (lf 68727732084845)) (node (node (lf 7600842271574514024582) (lf 113261375242286) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 11585104751533025017898) (lf 9002812838871671652388) (lf 11585104751533025017898) (lf 11585104751533025017898)) (lf 6241820749) (lf 3326221)) (node (node (lf 3825410057) (lf 1071979316391034894) (lf 3825410057) (lf 3825410057)) (node (lf 112713432342661) (lf 140750239547448) (lf 112713432342661) (lf 112713432342661)) (lf 1117020816129425608) (lf 3440975)) (node (node (lf 15906152589) (lf 1004417078730031164) (lf 15906152589) (lf 15906152589)) (lf 121510062301325) (lf 112434676557187077582389300) (lf 109960827043856)))) (node (node (node (node (lf 1204359) (lf 116558433779736) (lf 1204359) (lf 1204359)) (node (lf 34637770743823) (lf 1071984269629177960) (lf 34637770743823) (lf 34637770743823)) (lf 8191291231262545068174) (lf 9298262528114529304756)) (node (node (lf 11476770955) (lf 109964048269376) (lf 11476770955) (lf 11476770955)) (node (lf 1098981675319574676) (lf 7674584206371291693076) (lf 1098981675319574676) (lf 1098981675319574676)) (lf 1630359) (lf 9445872513900345131196)) (node (node (lf 936828446616682632) (lf 9150539935839179931724) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 69823350956079) (lf 1153019372282200102) (lf 69823350956079) (lf 69823350956079)) (lf 1990891) (lf 3309863)) (node (node (lf 999903581552427150) (lf 1062972118612672548) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 57729796874249) (lf 1153049060572987452) (lf 57729796874249) (lf 57729796874249)) (lf 13429788191944845590604) (lf 3178861))) (node (node (node (lf 11074084997) (lf 9150449835259330035736) (lf 11074084997) (lf 11074084997)) (node (lf 532497) (lf 7674512142180183867400) (lf 532497) (lf 532497)) (lf 663569) (lf 66528306077753)) (node (node (lf 112709673787531) (lf 138552156323916) (lf 112709673787531) (lf 112709673787531)) (node (lf 135801968418983) (lf 1062930883168108564) (lf 135801968418983) (lf 135801968418983)) (lf 16711885001) (lf 9445881521099733975230)) (node (node (lf 10182981059645284720644) (lf 1071979315988381704) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 140200686117023) (lf 846774590507515954) (lf 140200686117023) (lf 140200686117023)) (lf 15906676933) (lf 3424567)) (node (node (lf 15369412773) (lf 1004406082405629994) (lf 15369412773) (lf 15369412773)) (node (lf 7969930299079227113608) (lf 1153052360450097232) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140203773255855) (lf 3424633))) (node (node (node (lf 13355786375) (lf 1572928) (lf 13355786375) (lf 13355786375)) (node (lf 33538930286643) (lf 7674701293364533772296) (lf 33538930286643) (lf 33538930286643)) (lf 102762974726248130400632900) (lf 1153058410180968664)) (node (node (lf 113809185431687) (lf 6715425577628246376478) (lf 113809185431687) (lf 113809185431687)) (node (lf 11511056563710617616408) (lf 6567806592340562624548) (lf 11511056563710617616408) (lf 11511056563710617616408)) (lf 1826971) (lf 3285391)) (node (node (lf 10268893331) (lf 1099000914021089292) (lf 10268893331) (lf 10268893331)) (node (lf 532537) (lf 9003056040948131495986) (lf 532537) (lf 532537)) (lf 16040911015) (lf 3547567)) (node (node (lf 11745452171) (lf 1098994319501459506) (lf 11745452171) (lf 11745452171)) (lf 42336231399437) (lf 1990771) (lf 3506559))) (node (node (node (lf 110510650499205) (lf 105565196386356) (lf 110510650499205) (lf 110510650499205)) (node (lf 64324987297813) (lf 1098955282677432332) (lf 64324987297813) (lf 64324987297813)) (lf 729111) (lf 14020088513050675347516)) (node (node (lf 1140973577) (lf 105565330604086) (lf 1140973577) (lf 1140973577)) (node (lf 4362575925) (lf 936838887815708708) (lf 4362575925) (lf 4362575925)) (lf 16980353237) (lf 3227925)) (node (node (lf 972861642219094152) (lf 1004396185324437524) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 117111747289221) (lf 140750642249784) (lf 117111747289221) (lf 117111747289221)) (lf 8255283307) (lf 3391829)) (node (node (lf 129753781928076) (lf 140750105501756) (lf 129753781928076) (lf 129753781928076)) (lf 8707800064226900869260) (lf 139104933028083) (lf 136349106503696)))) (node (node (node (node (lf 872488965) (lf 7084261376612771282968) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 1099008066416705644) (lf 131403384971431) (lf 131403384971431)) (lf 1712209) (lf 8121147447)) (node (node (lf 13624270987) (lf 136352327729216) (lf 13624270987) (lf 13624270987)) (node (lf 34638441930791) (lf 6567806583544469602324) (lf 34638441930791) (lf 34638441930791)) (lf 729173) (lf 9445872510601273245884)) (node (node (lf 3422724115) (lf 1004380791356112904) (lf 3422724115) (lf 3422724115)) (node (lf 4228243487) (lf 1153024869840420902) (lf 4228243487) (lf 4228243487)) (lf 7047258149) (lf 3309867)) (node (node (lf 253977) (lf 140751649669156) (lf 253977) (lf 253977)) (node (lf 114912455614661) (lf 8707746012778725933118) (lf 114912455614661) (lf 114912455614661)) (lf 139104127590605) (lf 3342701))) (node (node (node (lf 13221601413) (lf 100066161770526) (lf 13221601413) (lf 13221601413)) (node (lf 3557187603) (lf 7674593206973476683784) (lf 3557187603) (lf 3557187603)) (lf 114912724066449) (lf 113643491687329514818043960)) (node (node (lf 918813498284261508) (lf 139651802185806) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1107986125593821334) (lf 8560145015501272629268) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 1007709) (lf 141304359002361)) (node (node (lf 99516071190661) (lf 1004392886252634124) (lf 99516071190661) (lf 99516071190661)) (node (lf 140200551768223) (lf 1044932977064607794) (lf 140200551768223) (lf 140200551768223)) (lf 15369543845) (lf 3227961)) (node (node (lf 1324114368627269638) (lf 1044957720505810986) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 8560262142083443753096) (lf 1153051262549065832) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 1144045712696787118) (lf 3219847))) (node (node (node (lf 13356032135) (lf 1736788) (lf 13356032135) (lf 13356032135)) (node (lf 33538661834789) (lf 8781587002582412951560) (lf 33538661834789) (lf 33538661834789)) (lf 119311307415701) (lf 1040507)) (node (node (lf 96217938911371) (lf 7527091324072197799966) (lf 96217938911371) (lf 96217938911371)) (node (lf 4228358187) (lf 801730897383931940) (lf 4228358187) (lf 4228358187)) (lf 2056395) (lf 3211529)) (node (node (lf 10671546515) (lf 1004396184921784334) (lf 10671546515) (lf 10671546515)) (node (lf 17181450430) (lf 1153052358436831282) (lf 17181450430) (lf 17181450430)) (lf 1908841) (lf 3293509)) (node (node (lf 12684976293) (lf 122608297689144) (lf 12684976293) (lf 12684976293)) (lf 59929625468997) (lf 16577880243) (lf 83572547584016))) (node (node (node (lf 900799099506311300) (lf 116560312827956) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 103915996995749) (lf 1153051256375050252) (lf 103915996995749) (lf 103915996995749)) (lf 1777875) (lf 141304224768189)) (node (node (lf 44531361882121) (lf 136352327729216) (lf 44531361882121) (lf 44531361882121)) (node (lf 1423205656265465908) (lf 140748494667812) (lf 1423205656265465908) (lf 1423205656265465908)) (lf 2089183) (lf 3473695)) (node (node (lf 118757524668552) (lf 140751649538068) (lf 118757524668552) (lf 118757524668552)) (node (lf 5302198343) (lf 140751447654456) (lf 5302198343) (lf 5302198343)) (lf 7181262891) (lf 3424599)) (node (node (lf 3154468903) (lf 1004417078864248894) (lf 3154468903) (lf 3154468903)) (lf 1695823) (lf 139104933028069) (lf 113259361976336))))) (node (node (node (node (node (lf 90119) (lf 95667712540696) (lf 90119) (lf 90119)) (node (lf 3154436111) (lf 1071979320014913604) (lf 3154436111) (lf 3154436111)) (lf 114912858267791) (lf 136905641074869)) (node (node (lf 1812062219) (lf 109963377180726) (lf 1812062219) (lf 1812062219)) (node (lf 134702322573461) (lf 9002812826777043746830) (lf 134702322573461) (lf 134702322573461)) (lf 1728711) (lf 141304224719037)) (node (node (lf 663569) (lf 7084369478396991160372) (lf 663569) (lf 663569)) (node (lf 138551351550132) (lf 1153029267752779812) (lf 138551351550132) (lf 138551351550132)) (lf 876647) (lf 3260709)) (node (node (lf 86871821664394) (lf 116009483042852) (lf 86871821664394) (lf 86871821664394)) (node (lf 13893165191) (lf 1099008059235991608) (lf 13893165191) (lf 13893165191)) (lf 16846282987) (lf 3375457))) (node (node (node (lf 2483134469) (lf 138548666662936) (lf 2483134469) (lf 2483134469)) (node (lf 131404458746023) (lf 5460866824533992112136) (lf 131404458746023) (lf 131404458746023)) (lf 663631) (lf 16712130743)) (node (node (lf 1206973497100812292) (lf 116561655005256) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 93694038668630720082395158) (lf 7010564470111323176980) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 991321) (lf 1720444884563640382)) (node (node (lf 12013756563) (lf 1004406080123928584) (lf 12013756563) (lf 12013756563)) (node (lf 69823216607263) (lf 1062942977796014122) (lf 69823216607263) (lf 69823216607263)) (lf 7852564517) (lf 3227955)) (node (node (lf 532497) (lf 1004410480183771174) (lf 532497) (lf 532497)) (node (lf 128107132035269) (lf 1153055657777070142) (lf 128107132035269) (lf 128107132035269)) (lf 1957999) (lf 3178869))) (node (node (node (lf 1105927) (lf 116558836432926) (lf 1105927) (lf 1105927)) (node (lf 133602945163411) (lf 9002812823478508863496) (lf 133602945163411) (lf 133602945163411)) (lf 696403) (lf 141303956283625)) (node (node (lf 81605370723237347941498886) (lf 139654620758136) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 35737953558553) (lf 1153035863748902932) (lf 35737953558553) (lf 35737953558553)) (lf 1827037) (lf 141304291885248)) (node (node (lf 954846693886673028) (lf 1004406080392364044) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1144019320927797406) (lf 7010609522600271380530) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 6912794663) (lf 3522875)) (node (node (lf 100067236438150) (lf 122607492333618) (lf 100067236438150) (lf 100067236438150)) (lf 15772262603) (lf 909417) (lf 3506557))) (node (node (node (lf 9740205143286557491204) (lf 100067235512366) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 33538930286629) (lf 9002677717688710758412) (lf 33538930286629) (lf 33538930286629)) (lf 8117540287063797563540) (lf 17114816747)) (node (node (lf 7600842263877932630150) (lf 7600959365160463040542) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4228210715) (lf 8560090981101837107236) (lf 4228210715) (lf 4228210715)) (lf 761941) (lf 3244301)) (node (node (lf 1253401) (lf 1004417075643023374) (lf 1253401) (lf 1253401)) (node (lf 11953940565910847266820) (lf 1044939574134423608) (lf 11953940565910847266820) (lf 11953940565910847266820)) (lf 1117020816129425608) (lf 3391821)) (node (node (lf 15906201741) (lf 17181696056) (lf 15906201741) (lf 15906201741)) (lf 112713566560397) (lf 68727597867061) (lf 98965710602256)))) (node (node (node (node (lf 1138821) (lf 109961363914776) (lf 1138821) (lf 1138821)) (node (lf 7449468943) (lf 1071979320820219984) (lf 7449468943) (lf 7449468943)) (lf 131405532717199) (lf 9298276040563618513076)) (node (node (lf 5033517067) (lf 136351656640566) (lf 5033517067) (lf 5033517067)) (node (lf 134702322458773) (lf 6567779561946705330196) (lf 134702322458773) (lf 134702322458773)) (lf 2023647) (lf 139104664395965)) (node (node (lf 114908697043081) (lf 9371810780636921724982) (lf 114908697043081) (lf 114908697043081)) (node (lf 4362592287) (lf 1153051257985663012) (lf 4362592287) (lf 4362592287)) (lf 1990885) (lf 3211559)) (node (node (lf 999886538786652302) (lf 1004407181514620964) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 57729796874309) (lf 1153025970828460092) (lf 57729796874309) (lf 57729796874309)) (lf 9224444023324234301610) (lf 3490145))) (node (node (node (lf 4630814725) (lf 9150395792063801491480) (lf 4630814725) (lf 4630814725)) (node (lf 1071961176664260750) (lf 7674485120582419595272) (lf 1071961176664260750) (lf 1071961176664260750)) (lf 663625) (lf 17114783927)) (node (node (lf 1207006482449645572) (lf 113263388508236) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 105015642841239) (lf 855765297222058004) (lf 105015642841239) (lf 105015642841239)) (lf 14564368585) (lf 140204578824383)) (node (node (lf 10182836929063844724740) (lf 1004417075240370184) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 140200686117047) (lf 1153049059365027882) (lf 140200686117047) (lf 140200686117047)) (lf 15638241477) (lf 3506485)) (node (node (lf 160535408844804) (lf 1071979318001647654) (lf 160535408844804) (lf 160535408844804)) (node (lf 128107668971721) (lf 8781695128555888640080) (lf 128107668971721) (lf 128107668971721)) (lf 69826438094895) (lf 3252619))) (node (node (node (lf 4765048839) (lf 1425454) (lf 4765048839) (lf 4765048839)) (node (lf 133052988022930) (lf 140746615619592) (lf 133052988022930) (lf 133052988022930)) (lf 1744981) (lf 1153058410315284696)) (node (node (lf 113809185431691) (lf 6641611579735509680158) (lf 113809185431691) (lf 113809185431691)) (node (lf 66524816023605) (lf 1153052356423565332) (lf 66524816023605) (lf 66524816023605)) (lf 1810587) (lf 3195139)) (node (node (lf 1237015) (lf 1044957718492545036) (lf 1237015) (lf 1237015)) (node (lf 532543) (lf 1153025970157371442) (lf 532543) (lf 532543)) (lf 15638257831) (lf 3277117)) (node (node (lf 1035927981531652230) (lf 1044957721042681906) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 15772246155) (lf 893009) (lf 3408255))) (node (node (node (lf 110510650499207) (lf 136351119769646) (lf 110510650499207) (lf 110510650499207)) (node (lf 64325255864341) (lf 9002812825677532119052) (lf 64325255864341) (lf 64325255864341)) (lf 729171) (lf 68727732084797)) (node (node (lf 1187857) (lf 139649654702126) (lf 1187857) (lf 1187857)) (node (lf 11585104751533025017882) (lf 1153019372147982372) (lf 11585104751533025017882) (lf 11585104751533025017882)) (lf 8389369941) (lf 3162383)) (node (node (lf 84122774184073) (lf 1099000914155307022) (lf 84122774184073) (lf 84122774184073)) (node (lf 125908377215173) (lf 1044942872669356088) (lf 125908377215173) (lf 125908377215173)) (lf 136355080093896) (lf 3457359)) (node (node (lf 15906349197) (lf 1044957721713770556) (lf 15906349197) (lf 15906349197)) (lf 130306155323533) (lf 112434528969722038816768052) (lf 112159850332176)))) (node (node (node (node (lf 1204363) (lf 136349643374616) (lf 1204363) (lf 1204363)) (node (lf 61026049810447) (lf 1099005867393450088) (lf 61026049810447) (lf 61026049810447)) (lf 8781650092566125297806) (lf 9298276040562678857908)) (node (node (lf 13624254603) (lf 112163071557696) (lf 13624254603) (lf 13624254603)) (node (lf 1098981675319459988) (lf 9002749779680795328532) (lf 1098981675319459988) (lf 1098981675319459988)) (lf 2023575) (lf 9445872513900345000124)) (node (node (lf 114358941237388) (lf 9150539936938691559502) (lf 114358941237388) (lf 114358941237388)) (node (lf 4228309039) (lf 855775192826708006) (lf 4228309039) (lf 4228309039)) (lf 133056612319460) (lf 3162411)) (node (node (lf 8191210140077751713934) (lf 1071979317867429924) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527527676485877828) (lf 1153051259596275772) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 139104127639757) (lf 3244397))) (node (node (node (lf 13221568645) (lf 1294366) (lf 13221568645) (lf 13221568645)) (node (lf 167130062766096) (lf 9002677715489687502856) (lf 167130062766096) (lf 167130062766096)) (lf 114912858317001) (lf 13872496543863466164312)) (node (node (lf 9731940485) (lf 139651667968076) (lf 9731940485) (lf 9731940485)) (node (lf 855784546461073558) (lf 1098959680723943444) (lf 855784546461073558) (lf 855784546461073558)) (lf 14564270233) (lf 9445881521099197104318)) (node (node (lf 99516071190675) (lf 1099000913752653832) (lf 99516071190675) (lf 99516071190675)) (node (lf 105015642808479) (lf 855781789896474674) (lf 105015642808479) (lf 105015642808479)) (lf 15906676901) (lf 3506487)) (node (node (lf 125356406513796) (lf 1004407181917274154) (lf 125356406513796) (lf 125356406513796)) (node (lf 8560226109437932765320) (lf 1153055658985029712) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 1144045712696983758) (lf 3449251))) (node (node (node (lf 11208351879) (lf 1638472) (lf 11208351879) (lf 11208351879)) (node (lf 31339638579237) (lf 7674728314962298044424) (lf 31339638579237) (lf 31339638579237)) (lf 102762089264516544363790356) (lf 2056315)) (node (node (lf 96217938927759) (lf 7527082316872943042590) (lf 96217938927759) (lf 96217938927759)) (node (lf 11511308769138242404404) (lf 765702100364902436) (lf 11511308769138242404404) (lf 11511308769138242404404)) (lf 1728715) (lf 3350935)) (node (node (lf 10671562903) (lf 140752454778892) (lf 10671562903) (lf 10671562903)) (node (lf 141300197744829) (lf 1153049059901898802) (lf 141300197744829) (lf 141300197744829)) (lf 16577781927) (lf 3178821)) (node (node (lf 15772016811) (lf 1099000916571226162) (lf 15772016811) (lf 15772016811)) (lf 59928820162629) (lf 7852679219) (lf 3539327))) (node (node (node (lf 110511187370117) (lf 109963242962996) (lf 110511187370117) (lf 110511187370117)) (node (lf 93089501971846011145191444) (lf 140746884055052) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 974919) (lf 14020088513050675216444)) (node (node (lf 139279) (lf 109964048269376) (lf 139279) (lf 139279)) (node (lf 8389140541) (lf 1044925280483213348) (lf 8389140541) (lf 8389140541)) (lf 16980353229) (lf 3277077)) (node (node (lf 118757524684948) (lf 1004410478975811604) (lf 118757524684948) (lf 118757524684948)) (node (lf 1026932878649892996) (lf 1044949469739221048) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 7315742763) (lf 3424597)) (node (node (lf 129754989936780) (lf 140751649865788) (lf 129754989936780) (lf 129754989936780)) (lf 8707854109071898132620) (lf 136905641320661) (lf 138548129792016)))) (node (node (node (node (lf 1409359877) (lf 98966247473176) (lf 1409359877) (lf 1409359877)) (node (lf 105015105904783) (lf 140753327874156) (lf 105015105904783) (lf 105015105904783)) (lf 5436465229) (lf 8523800631)) (node (node (lf 11476885643) (lf 138551351017536) (lf 11476885643) (lf 11476885643)) (node (lf 31339772698647) (lf 765693304271880212) (lf 31339772698647) (lf 31339772698647)) (lf 5973385289) (lf 2089087)) (node (node (lf 10134659219) (lf 1004384089891045384) (lf 10134659219) (lf 10134659219)) (node (lf 8523341871) (lf 1153051258119880742) (lf 8523341871) (lf 8523341871)) (lf 7852630117) (lf 3178801)) (node (node (lf 253969) (lf 140752454975524) (lf 253969) (lf 253969)) (node (lf 128106595147973) (lf 1153035866567475262) (lf 128106595147973) (lf 128106595147973)) (lf 16980484325) (lf 3285391))) (node (node (node (lf 11074183301) (lf 105563719991326) (lf 11074183301) (lf 11074183301)) (node (lf 11289920813158069854226) (lf 765686707202113544) (lf 11289920813158069854226) (lf 11289920813158069854226)) (lf 114912791199944) (lf 13872496543862660726840)) (node (node (lf 1171471) (lf 136353669906516) (lf 1171471) (lf 1171471)) (node (lf 1107989974220062870) (lf 1153025968144105492) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 761883) (lf 141304359002305)) (node (node (lf 117108257235077) (lf 1004393985764278284) (lf 117108257235077) (lf 117108257235077)) (node (lf 864796144030826654) (lf 1062947375842525234) (lf 864796144030826654) (lf 864796144030826654)) (lf 1892455) (lf 3277113)) (node (node (lf 1324114369164140550) (lf 1071979318270083114) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 1663051) (lf 1153052362060709992) (lf 1663051) (lf 1663051)) (lf 1144045712428351662) (lf 3375485))) (node (node (node (lf 7305658333200028598407) (lf 2031736) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538661834773) (lf 9002947931467330224136) (lf 33538661834773) (lf 33538661834773)) (lf 134704738771093) (lf 17114833147)) (node (node (lf 96217938911367) (lf 7600878300367170224158) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094058539) (lf 6936777502612443775012) (lf 4094058539) (lf 4094058539)) (lf 1663131) (lf 3227913)) (node (node (lf 12282159251) (lf 122605076414478) (lf 12282159251) (lf 12282159251)) (node (lf 17181450428) (lf 1153055656971763762) (lf 17181450428) (lf 17181450428)) (lf 8121032777) (lf 3342661)) (node (node (lf 11476967565) (lf 130856849883192) (lf 11476967565) (lf 11476967565)) (lf 59928551661581) (lf 16846315699) (lf 7084234350616960499728))) (node (node (node (lf 900803497552822404) (lf 136351522422836) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 103915996995733) (lf 1153052355886694412) (lf 103915996995733) (lf 103915996995733)) (lf 1827033) (lf 139105067245805)) (node (node (lf 139277) (lf 139651802185806) (lf 139277) (lf 139277)) (node (lf 12953559221) (lf 9002857874867945439268) (lf 12953559221) (lf 12953559221)) (lf 1826975) (lf 3490079)) (node (node (lf 1269787) (lf 1004393987374891044) (lf 1269787) (lf 1269787)) (node (lf 13893181639) (lf 1062977062656868408) (lf 13893181639) (lf 13893181639)) (lf 16040960235) (lf 3359067)) (node (node (lf 4228243499) (lf 1062972120357503038) (lf 4228243499) (lf 4228243499)) (lf 12322920481182758551622) (lf 139104933028053) (lf 138548129792016))))))
set_option maxRecDepth 524288 in
private def p21240 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6c017802b14ae28d423181230295142629981311476006c017802b004e295c51a8a2b08c61422138c52704e206b23ccc54117c91e4e041875981e6029a3abc1db14811d3e25784988e9b14b42b5474984ae292a37ac0410b1119562ed824a8c9b193424186548de71c3438b81bd0dd3001c0e946e5846e308405346db8ce6298236aca5d045628ba369c71b0e222f92368c5150b711b362c280968d3b03cc11b46958b7e025a339c5490f5117be0fd8561009a29542f781bc8cdf1c343dd85f38e3e08da2f8c1fb037606f4151804d14aa087c51745ef8a86088452e456183f60a740dd81b90a86013452e8223145d149607b8a2e8a130fc41bd42e18dea1ebc37341318262292a14dc4dd07ed04d634a84cd0d3904c60988a511816297c14d8a2b0eae04d4282852514ae305c0f08a41180e02140e987170d9a1b8c3798a2b010a09ce0128508826b09cc09a81b310a104d60988a510eae14dc0db81e1148217bc14d8a2b0eae07845208085180e04c45288a35004a0b8409a81d30e2e1b34371850981fe029a09ac29b145628d4012813114a202146058a5f0a1219cc337866b0eae14dc2c882731256141c2b985790afa13143bf85a50db60f4c3d080af0dca1b9c36886d30f261bd409a8bf50bca0e342b085d28a131d5c29b829b145604c452883511816297c13987990be606dc0f082831482301c51a8085004a0bf43a4874d0e9e1b3436986d50e2e1eac37481d3015e14241e985f1089e114c1bd8a568be704c452883511816297c139801b008600fc52b8a3508a60bf43a686d30eb21eac1b385f3071a18cc31a856f14b11e665228757026229440f082df14811d6e02e84988eaf1d5c60b8043026229441a88c0b14be296c3388c030a3e09cc3ad83d306f62fe422784af0f320a0c52285d70be21eac369874d05f91ea635685b88f33297c338892d08d213d4430475b826229441a88c0b14be296c3388c030a3e09cc17e874d0e9e1b4c36a87ab0f32165428487a88eaf04c452883511816297c52d8c030a3e0a6c515827314ae00a41ef8757146a00fc0db8283148a175c3ad8365071a173404b8a590f5b15242b5475b9816297c0988a5114b619c428f82730eb61b543d687a98bda173404b863314b21e9e2a485688f3b1e7c3d6475787be00a4338851f08a60bf41b48bed0e990a6e0988a510076077c0f68a41180606dc14d86f3946a17be14182df14890a6e0988a5106a200ec0f68c0b14be296c3388c030a3e077c520857704e60a6c227845314ae0dec1e985950f321b543a782fc853704c4528835103da300c0ef8a41180e302c52f813114a2296c338851f0aee00ec13985cd012e29642a485690c6617cc3d387a90f561b3436886d30e2e1c843cb81d3046e165404080ef07a602f2098c1e914561d5c1448a35004a09f4522811d1816297c2eb8a4b04e607740f581b3036a0bfc5208c0714b615dc042851f03a61c5c38d86cd0da61b8c37987a70e4e08fc5fe829b14aa28f43ce83d307be295c1bd844f0bde0b2c098479d8156025c11a822711d51d5e3ce8c0b14be305c52b8525036e07740f481eb003600fc5208c071456296c51a80850aee0f7c22981d306d21c5c3dd87569817302c29d81e11821308e02b81ca98431b9460fc7bd0e41307652e8a2f1827026c2df4c0b8a763044520853b03d6294416f8a45050a2fa400881b6980f29042b88201180e015c5174c07948207ec2b882030396155452e427384a61e740db801104e6297c6098be903c207ac5228a4105be2942139c2530f3a06dc01f8a35007628ac00d8011182e295c1328273148a294412481dd03d6302c5208a5b180e02141ef8c1b83a60fec5f3479d8a6e300a36bc6d70f3930663dd870c9807296c2988c02982f010c29e81b6982b147c01483df06d217ac2ca4c079826297c52d8577148207746034c138a76304652d85cd012e29645308c0f8a92191c2b447118da61c4202cc059082230362a9838a980f301c52845838b02160c2714c0b948215c40ff82ad14a9302638687bb0e3d301e1348a4a980b176c3074c038b9a2962600c6870c8e183a5ffc7bd0e312ff616e82e5148a09f45284bfb87f61b8a5fcc0430a7a0dda09acbc902692fde35686c897eb113c2298a5717e7010c29e837897e312c423543fb8f761c5a1fac3fb09960fd23cdc595015e1e6c375c7850dd52fbe3738bed8f5e1d625f5c7af0e092fa62ed824e97cf1b8c0574be5809a08440de46f98f9a1be25f1c52f0acd03ae29a869281d303a400980ea97c3012c2a081bc97bf02842714bdd813616140ed4bdb8aaa15fc2e04571947a07f4520456f8ae2142c2b743ab843a2f621cfc3ab073e12625ecc58b0b752f5e2e885cf16fd2f562c385b697a724340cb83bd830a00621dbc3bd09020eda2c4c4630a720dea2c3c5890b0e138a5e8c4b702f52f3e3c48bcd8f861dd23b8c7c30f11106e1e6841a8db31b643b84bcb89f60dfc1e28437082916fe2c581da8b7b16fc28885bc82fb12e40bd417382fa12140b9490d82ba060c0cb459d8a5a159a2cbc5970b3a145a485c5990b3e145a484c2c1061620d611d82aa906708ec17a827a905f20bc484890d0586242a417c83510660b044174909859a0b1c4844bc9946a05ac525409794ba171452d40938126025c271424d824609325e3c0390179) (ReplayFast.packedGroup 6 0x20d252ac30106bd29460a08468949712ac2af863e864f0c9c39c4a45894a10bc2804a4181260062386c6270c9d08f627f832d047a01440ca423d89fe0cb4386823d0306006251ec4f508d128ee19b82ba946b01e42b547358f6e1cd2517c6250c42145a515c4fd066a1ad42708190925b199c33285169257112c33285e091d711245f848e981b210523d5c44909e611a23d4c44908d11e861b584648f1f10e41e283f28eef112423247758f221e3a3b8c12304911d762a487578a5615aa302c5b10b66145a2fcc5f90c0a145a3a8c65b05ee19da3a4c23b168d1cee25c81768e7316ac352471785860aaa386c4ff065a058c0c847058972155a37fc1850196063a37bc7550e7116262c487748de71e1c374c7cd0f951b6e30f83130d451b5630f83250d451b3e18b8b4e8d9b1f0c3e046958eee19dc3db87c48be308ec13d45ef84760bba2b8c4b90ae116e632c82d50d461f042c4c7c30f9d15c60ab81768ac3152435945598ee21f022abc15b02ed149622486030b0e145a284c5f50bfa145a1eec7910dfd0ca63c787910f710b960ad862f05750b5632c86768567181c151c4b10c9d08f60c28190843700bc0d7420d89e60dac23341b18ab2155c24c41998c5e1ad2098c515024e093a04bc0530395002e2968568801306c452a8009148a0b94520800b043a0b6c52881e5012d002e0d88a55001229141728a4103f628f4151800b145e088c52e8543041a06ea005c131147628f40048a450362295415182db14a20b9452081fb009a06e4386870f0f761ef438086cf033208f40f18a2b004e020c00541b1801229140988a3b043628f410c8227044a290452e8a2f042e1c6c3d787050361086e0048a45026228ec3a4821b148204c451d819904221c0451787bb04561bcc52e421b801229141108a5d0a8617c4106c70d0f761c040048a45026228ec0d8c749033304c451d81ab035a006c017802b004e148c2938a57146a28ac52d8a5f07e21622004ca4b185e06c438087bb0e1a066451e8009041a295410d8a41043e17bc517421b841a29540048199147a30bc0d887010f7604c451d86f304221b52106c00903f6066451e8c2f03621c043dd87170e1a292c14e8561037606e452085070dd100260cc8c2f1496086c5208571001229541a682dd05a900260cc8a3d185e06c438087bb149604c410d8a410de629742b8870d06aa23a40f9857f001206f429f85410b72296435686b10a56145c2b4856b0bb604be25a864e801308345178a4b0262066410d8571185e06c41aa88e903e2024452887070f3e1bdc0238009025e048c01c80188437083434a8a2e841b066451e8c2f03621c043dd870d026228ec1038211009a29040de820d0a86150452a8a5d14b2162c36d4199985e06c438087bb0e2e066452a82ad04362fd43d582b503b628bc520821714ba15540e4421b8332295461781b10e021eec38b8219044e08946168a40833330bc0d887030f7a1c8438087bb0e2e292c1a6819905321d5c11b82b3145603cc51782b50452086c52e8a410af202140e942b580ae071a159ca4b03320a643ab834d185e0acc15a82d591d2294215ac20d1482066414c87a88567066414c875714960d3461781b10e021c0c3dd87bd0e2e1c8411b82b50566290215ac21d06510666525834d033207ec15a8a410436087451782d514560ca60f3809685ab30bc3d042b5833207ec525834d185e06c438087030f761ef438b8721046e0ace15982290a490666617820d148207fc0d887010f761c5c0cc82b394ba025c2bc82dd03a6294404281ef145506663668a4b026228ec1068a4103fe0d3461781b10e061ef4390823701de1cec16b86330e121e143ae87010f761d4438b892d125624bc2d385550332296c29185cd0aee29640e982e705d2000c0478089145e015c28480e305660ad40c483290d3e186c2dc86a10a1a1f3c2b387c3071a0e7c3c08a57098a0f741b241998aaa083452081ff14960d3461781b10e061ef4390873b046e0b5438087bb0ea215fc0cc48e991d20bfc47546cd841a29040ff8a4b069a30bc0d887030f7a1c8411b873b05aa1c043dd87510e2e02040e985730af229742aa81998b721a7c0cc8328841b292c1a68c2f041a1a5451786cd012a28ac3d0c0f303621e8411b46cd8b7e1b340ed469581362f7434a47a1983e1c0a106c20d04163072284c54f186106c62848a5103621e82284ca4b026228ec13385088f4304c451d81ad0356149c3d08a5e836304c451d828104fe297c51a8527005606c2618c057039d30be5258131147609ac1368a35184e297a530c5390c1d1bce2bc86f28f5329840e480150f5130b652e8a2f042f15e410b8c2b8112074a530c1c7055a2982284c1310a1228ea108c04d042230ac0de85030a0e06b46108bc898571c3438787bb0f7a1c0438c81ad0a0a2f22284c1ad04e206ac2918a5f0a12296a614c5490b71309e091828717d12f26044821103a51bce10985430de504be0988a3b146a00ac5258267179204ba612c3df06d130861fd870098231e143ae4c0b98321c02603c12300720512601c5770b292ff61c1801897eb144428a81cf002a0942530c2dd14a91d5e0fd87570f57004c00b81cf0f53144c128475783f61ea40e7801500ae0944517851504021d5a3d4c1fb0a2215540ed8a5d040629023d0c1311476)) (q (ReplayFast.packedGroup 6 0x62106c4af0419345601c803d08cd31766838c5d077b341c0ca819302c20ef2689ca5b0d71344606680d30031343e32d867694bf24b435bc6b514be1ada686c65d0299342e2428495077103561c380d5082934260ce883a9a0f060c0ae81908557187c1554c7f8ea60d923e0c18318fd1cce0c082f90cb61cca39bc31902a61f040c0873707ba062a682c4f70b461a62681c18309c53406204844099ff0f042004c8982c2322267ec0d703251cce11d83190e661f0267dc61d0c36224a67cc33119ef035c0ca4cf583f22f740f84cf3866a1ad23bec3c10ef933c632d85930cf11f060a987c0968f0f44271483584760c6417c8b468f830c6441a472f89d61f0213dc4590e5e09ea677cbeb0dcd1f062f387c086f701041bd43af8d4e1bcc28043a3875e0e8c24c4ced8a9a152c24c4ceb89ce1162674c61f029b05342804ce781b2063a672c4e71875338e0a8883499c30d8c22b4cdf8c761f5e19485008def1bdc3eb477998a21ba4394472f8ef21cba2f8c2f90be11f063e08c3299bb2ffc390414d8f961e1a0a4c14d0022052266dc5e50c7533662d586a699af10242214cd58bd6307a39cc31f0e71334e30d863a99a315fc28b4a518d82294260fc65b183d333e11485ba999b2fbc1b247538ea61c2a665c7a90eee1a4c09f8cc98a6a0dda3e4c38b09311d1e17787470f91331e1e483f8998b0b1431d4cc386fe104a660c15b02f532fe37f879e997b088c5ec4cbb80f205ca645c4e7093a10a41b18c8a9973035400c40df86f214d41fb40dd81ba037c00c4cb799361a6a65ac6230ca532ce35e865f1963188c3594caf825601840b94cad8a7a0dea655c49702f532a63b7878c994f055c0bd45b38c42092a2d8c5b30b621422652c3610bc61dda651c33b032130ee61d8458994300f41bb4a5987fe29643504c9f89de04b42f58458993b058c317833b0575326e26e83f8993318bc19d86ba80f7014403d4c9780f6325600a81448dfb1dbc37e4c9398ae138a121c62b04861782648c4c10d41323e00b81448c1b14b42ce85130c191b6636c87c6979f1974351c61b0d45103e2c3840f07a11ebe0b287ae88ab2f3c22a4c8d8d06138a640c4e70bd23202645c457179a1e242804c8982ba0062643c61b190b19643514c838a720dda30bc5ad0805184630b850f0c2132062808bcf08b131fe0ae812898fb2fac0d74c7b8c5e1ad263cc52f06ed0e6e2af839a98ef1dfc63b8c7906c2178c2364c798abe190263bc7630efe157c1cb84770c7d31d632f86b298e70f041ff4c678eee1ea40a1837698b71ddc612c04106ed2f4e1e2841490671c2437580b08f9b189c32843b386fe0eca3e1c07f006600dc23547bd806600dc23347bb82ca1ede02a84988f6b0dcc3bb47af82be0062292c5f70a491e7e2598c668f0b13ac62d423d82c608f23c1c4ff17a51e061608832843714a410d47558a42309222cc44708b1115622384548e8f1d543a346df8f5e1b7a39ec7af0e791d2e3de874a8e071ef4381447b8f6e11ea3bfc7b70f691cb63db872c8efb1f0c3be47678f861d9a395c7c30e551d7e3e6877e8e831f343a047538ea61d7a378c7850de11b863c286e08e7f1e7c39f46ef8f761bba262c78309891dfe3bf84c48efb1e04262447b8efa11ea600c52d18011e8625784f30f4131560ab819086df13d41b7456189fa1582627c4b9189d310625b8c54875715541d5441b89f6106a2f0c44b0bc104a6226812888db112423644678892119a235c44908d5105627d8414882f13ec20b441389f6104a20cc4fb08311aee27e86ba8d6713f435946b789fa1ada0bec15b02f9065627f8194831f13fc0c7419189fe064235ac4fd0d691ae627e86b894af197c620492b865e295a314c6291255243627f890c98e305540ba419789fe065a1c0c381093131be37f8018832713fc0c9462d8a2615a21b7c4490c120dba2b0c62d0ac131b624b817698d713ec1bf849898d30184328855d0735319e0bb817b02722fc237fc4ff0dfd31961d2849898c701e4630c15717a1317e298856a98bb032c068801898b7129c3e0867698b305046184c498846312262bc6630cc2145a3b1c7b70ec531560ab807902e9314e31f87b10f971f343e586a28e4f1ebc3934c518cba0c6c30f86a2989f189c3294c4d8c021932474c4ff06fe10ec474479189661e420ccc4ff06760662625c0b90031115e223845698930df41cc47a589621e92623c6530a9a1262622c6bd14a3188c32747918c162942234c44909ea11a23bcc7910ef11da63e687689887161c51ec5490b6d1e962248a3c8f4311243d0420d889208323d1c7a50f45119627b869286df0dbc2324c4189fa1af431186b4947b17fc51e4a51889213d45284c3f82ae13fc0c7817b02ee032c09b8bf0987b112452847c18c760ae615c87c098772fd431d4c3989ea1a6a61bc3c509c530d609c801885731f0c3d942b7856e125c15c4c338cb6179c60fc2f90ced295e3178a568e331c6460f82369863056c617c4b302ed295e27e86bf14ad30b622385e508b1307603c8bd097eb2f343d94bf180e601b400c45b98c3616e25a7c4b702ed1cce17787330e871f0c3a146d58cb21b52398c7cd0e61297e2d88a5a94bb1ba43d8477b8f9a1dec23d4a5b8c5218b428b4469896611a252cc7d30edf1e943b74a578cbe1ad241ac61d058a) (q (ReplayFast.packedGroup 6 0x1d943af82e905c627a44b089a3124e0894084805101cd250649289bd0762250248fc91f0af226e249bc287007a0fc429a8377126e171c4a2428784a606ac14381ac928b083c29a803d07e20ddc4a285790e020fec0e98081017a03bc11b85c9129a0d4c4f7494d96f20e9c497493784a6171c4a28579004224dc61081aa926f083c129802103561c2437085c7126d083e27d84ff03f6080c104820f129726844ae894780ae02440764937926e25164de83a7128317244dd4937871a00f40e98081000e019407780bc923f13ec27f89b913d6080c10b81d305ba2594040800713f628f44d3837b80ae089407642878a4e1474294851900360084015837b123e27ac4bb8a09050e0b7c4e6491f87e20ddc48f86f5142e2de449b491f923e0eb44bc493d8e461c7c5f583fb043606ac0d68003004200ac28c85050a3a149c291847903ce0dec10181d286f726e44ba89c107e2118c1bd4479927a284a1a8c22f01ee07e40f88479128e094c4a081ad0e121c0c608872112960d444a2494b89f608dc2e480ef129a110c22083e9071a0f4c4a5802f06c911e60fd8209041e24fc23c893a928313f428e8527129e25544ab86470d0a1b1249ec93312f6287450284631a95248636389c28e3701340de4713811208440e989ad0e36148c31acbeb035908be07b893d128218d411789970a8607cc17f8d6a8a87152427d84fd0afe16da117ccdd03f6260427d8579045e0d2417f898b03e60b744c7854312b2022433780ef1acd150e1a4857903f613ec27f8091044a25fc2a189210cde08dc0038d54845f337438985a709f613fc117822d0122015c072810b0b922642389c98109fa13fc3898d6313160b7c1a182ad13091c4e66e81fb04a625fc6b08712924303bc072805102062482389c54309fa13fc4c58d6906860a640dd89890e261cfc16b86330d92267a6b4c3511311337627e84ff1ad235ac4c58cdd069625426b5c4fd060a1b1c4cf4d6986920bfc66ec98109f613fc0f98995132e15e41018cdd01d22564044866f1acf03e469d899099bb080c2bc84fb09fe03bc059866f046e001c044872312b21c44076805712fe28f62a181bc932b13ec27e85bc92a30d144c7463581ee25044c0893d12a226540f786349327166c28b46358fba26244c58993091e124423f817705be2614143899b0ca218d442f49d18686263a4e7c3551311250607b893d03ce26544a081d7139e13ec27e85c5147a265a4a0c1e7132a25044e7c1e712a226522e0c4fb09fa17024a8c5cd132517062c585550b8125064a084fb09fa162c2a485c0928317144cb47fd89f6109c3fe45f380a2039207bc7dd01ee134c24884c708fe27441798177051e273c4a0895503c2254434d85f293a3124423f89d102ed03de248847f01ee2744607c1770fbb1f7427f883693a30a244a389cf892213fc23f8837033a067c40287e302f604dc4a1c0b317e103de16f80f713620a0c2e289429363124427f847f02ee209e41b87dd833a20123ccc19f106d17ce338886081ef0d4c07b895303da286c2bb85cd0b9e285450785f301de042c4b6871981120804337ccdd046d17ce4ef84fb092211fc22183b1126a05ec081816d0fb903de1a9885505e613ec27e85bd03f6209c38c85f303da15fc2db853f0aaa24fc07b893b04560d6207bc0f70cde2f922f9c4fb09fa16f40fd835904561e644b58c1901ee17ca3ccc227045626b43cc896a8e3313ec27e85bd03f621544d88a130a9216dc2b98359044e08ac4d6871912d526c627d84fd03da15fc51e894e9287250c0f689d0904f0d4c2e6885505e606d41af84fb09fa16f41798359044e08ac4138285181e0b7c4e748278aee164427d84fd0b7a07ec1a982f309a6123c263847f0d361b1432885490ad6209c338896f13621c6607b87191791209e24884ff119606740cf8827183a1ffa6b2c5551845358e1298d61860a35726afc0270355357627e85c50d8e287c0f781e503d6255c4e1899f004e080c2bc8085035630840e9447989f613fc04d805701d90aa625c8652854f0aa423c82a6815300a41b28bef0151356e01081ae999f15fc2aa8409199d356601381ae9aaf0ea45fc4cdd99ba074a6aacc090379354e04281fd03a533f61988cfc9a4f00c40848d26922710b4213842f122535462bf85a49a9f04342224ac7958e2c2c1358b7c9a9b12c427a85ff0eed324e27b8c929a970eb4297803706f1192e29585330c95352609080990031351e27585008e73197439c4d4582c60cb40ca4d43884e16a423886a108e611dc2808ca907fd11c63e987d50ede1dd41ff84710a013506252842f029934fe0ed809503f12de601b852f075a0dda5bbcb790b9a2dda69acd351091346630d8d189a7b0e341b24147801e005c0a34d3b87de110269cc319062e233a69bc26515352c962298b2481d713d430480eb0eed1f5e3eb863e9a6b067440b4d33911e08ec43f4d31802e052a555c6bf06b92a963bb814a951f2a945558aed04de2a3a555c26d04d62aaa552cb43154a09d456e4b57968a2d7c31a8b569a5f00e40a54cef99de06ba696c4e90a0134ae274842d0a0134a601e8d27812202f2692c5e30f41348e01f804308cd348628685ba9a371ddc68d87a8968f03845a34d1f8496177c2ee86b49a3b1ea43bb81231a3701040a24d198c7629743504d17879a) (ReplayFast.packedGroup 6 0x6a418282ff014a011c07281f50e0230646ae8a1b06a213f427f81fb068a17044ff8205135903960f2820e808f094c0048d5f0e121bac38083fb004e06a418282ff014a074404281f501d2011c0ff80e4808f02940d481d103ea357c38486eb004e03fc6ae8085140215fc02340e9801202940d481d103ea02141298d5f0e121bac38083fb004e0c1417f84fd09fe0d140fd80e59ac6074c2b980ff008f13ec27e80ab07a61b1c2d2850b0b6e288a004c253045e002417f8305008e03940f781e3035a07bc0f184fd09fe03a415641ad835a083e27e8920835b094c0d6870107f613f410782e90d8e24e2107c20f09fa1b1c4b841ad843606ac0d6802b0a3a149c223420f84a6084427d84fd041e085c2b9857714360a1c4d6420f842a30aa023c253045e00840d587011832002418282ff09fa13fc02380e503de03a410782ad84e20d146ae86c71446270c50f822b044e15dc389897084e313f43638a02841f094c01081ab0e061c8427e8103046e0d3436389e681ef357436385bd144503a627d84fd09fe07ec1a280e903fe082c102894a81d307ec27d84ff136e08040fe8963128e2692072c4fd0d8e255a023c1e303ca011c6ae8952808f0d4427e84ff03f617041a2893f040a2522004c22f01ee094c27d84fd041e002401081ab0e021c243818c190dc21c8402380e503f2254c2a1894f0e3607ec2de40e581ee08bc107800904a600840d5870118321c2437087030e42011c27d84ff03ce025407281fb04e203bc07a80e90b7e25b2138c20f0012094c117802103561c0460c87030e4203dc38486e1008e079c072847904e106fe02581be84e3083c0048253045e00840d5870118321c0c39080f70e121b8402381e701ca07ec383879d0e7e134c27e84c713e6286c29183530b9a285451182710d362884362867113be0a5c149863302460b5c2f682990baa0942138c6471a7e14442ce838d13be05b403540e589a613f42638103046e0d241a88a230d8e1b24300869a808f00840f981f104e218d415682dd0a86011c07280f512d22f844ad40e58afe150c27d84fd046e16dc29f82e317c20dea023c54300c213ec246847f01ca08dc02380bb02160eec489835313d9011e3fe804681cb03bc082804789fe13ec04880e5008e15fc27e85b70a7e06f44d483ef1a010b7627d84fd09fe27cc4d7804b03720a6416e8a0106860d2411b80ef020a2472156c4fb09fe0ab4048805701ca03b40778229044a08dc4f9834b14010ab627e84ff0eca27cc4b680f5046e0b7c16e834913a6280415683428c6b13ec27e89b5137e150c4de8be113422f6c1138229136e25741a580f5046d09c627d84ff03f618d404880ed01d2011c077806302ce1f72004c20f045e03dc12984fb09fe09c40f981f1001207ec31a809105d203b4492805703fa248a31ac1fb09f613f431a8bdb123625740fe895a9237080410389a08c6b26fc100896c801300244df89f3126a0ba44b68089123603bc1a982370cde1c8c282863492370ba44b68211135e00c427d891b142a174448ecd3b141d246e029807d0762283c07c87fc85d313ec27f82e8801313ec27f8543001226f4498891b05d225a248dc54304221d944d5400989f613f448d8925124e002448e821112460b745ed82271251002627d84fd0ba216f400483ef0216340248dc4fb09fe1d9448f891b05d30244174491f89f60fbc0878440923717444dd8967042226a23b2c57f09f613f4143c5550b6d09c6107822f04a609c40f389531236150c4a7851d035a1c0460c82870e371c6c49f821d0b811c6e27d84ff0a8206f4023804d1276026c11180ec850f13ec27e84ff03f62f6c49f82071276026c1da4271841e08bc07b825309f607e413887030e420a1c23c8935143617342e78a15141e0ec4087844288f302540fd85be876b01440764271835a09c429189f0850f0ed4077823706a60a1a1dac25309f60a1c138870118320d4449a8a1b0b9a173c50a8a0f0762110a1a8c4fb09fa162c2de83ab0b6e088c29f854905c617344b5871b13590b8e4d5871b12d10a1e27d84fd13e227cc2e6858b0b6e15244f7420f845e0d4410781e7050e0b8c2e283b512650b8e17185c5126509c610d81ab035a09c4015851d088f148c23c42e3821e0b8a1dac4fb0b8a171c17184430762284a1bdc35313450a1e0f3828705c717242e28a0c850f094c01081ab0e121b8404a81e7050e0e34171837b01de042c03285c5009225aa1bdc4fb08810b8e01084fb09fe02ec08180650b8a011c02480e512d50a1e27d84470176110a107c253045e0d4449e80f703e6083c14387010e1230641fd8c110dc224dc48f8529005e0b8c1da876507220dec1f7844686f713ec27f89bb13da15e410b82dd03a6259c4fe8081000e28f41bd89a88ecb083c27d84ff06ca0f4c223876501de03d40828967012203940238057147a26a23b2c0650b92001c4dd85f38af2074a223c4fb087d0ed603084fb091a11fc1c683b507de1104077810b046e0194024835312c10b8e48f802f0a52164422385c705c5111e10785c9088e0fbc05d84fb09fe26ec4978579042e074c4b380810be5111e10784fb09fe172421f89bb125e15e410b81d312ce0204174c1090be50b8e48f838d06ce0d9422384ed041e13ec4a08579042e074c0408007011e023451e85c907c2)))) (q (q (ReplayFast.packedGroup 6 0x15c0e649af834221524d6c43917a525063e8877f0c6d162664385891281185e1be861692cf13bc4b349ab887a0dac1f949a985e60d624d3c4a119b5269603981729347157c40740df81be0fca4d0c13d02e5264603687dd022d262e2f28750930318bc19c896086e30f1421c83f6808b0dc43de8d151a4601124bfc60512d52506277894092f702ec08d497989d625de2538cde92eb17a4148497388ce29843d443978abe12ac3bf839708ee292a415c2c9059e0b4c415496f8abe1a8a1c1c1590705254e31883808d47186c0c083210cba254c35187cf0fa21d0c3bf863704d2096c177490797f2241c1bb496d8b1a0f42483c53503e5190616882cb120d0e5e3bf87630c8232941cb496b8c5e0ce435d4969926207e24b3c12d0ce1259630e82c90c75159e295856692c7179433b49618d961ad24afc6090f511bf621080c103161bf4466495d807624923a3c747183d169628585a492b72dfc53883df16dd25662508c3a92ab024402880e2856f0afc15b862b049d13160218cac88f711ec26249538c3619741908c5292a314342888568929f00fc0db41c9843e2f720e3c123049d016e0e381c900b606c24a6cb870b9a2e024a5c0a103b50e0e1c1840e929309f451149478cba297435142f18302196c1784945874e31e24a0c4a1185924fe29b81b691cb138c2c388e48b4b14442d2493d8e820bba49dc32f18f524de15b82bf02be093a49acb7f0b8e2e12158c2b1055e1262499cb8b0b8e2e0a498c50f0a2a1692497c32f06b124a655c8169149d249e1e0841f0b5e1a9e23886a6819f033c65c49258a7606da491c0bf0221248627d837f081d23b625384e90bd211523dfc8ed0f7d247618f814c92370c845e7441586fe105247fc61d198923be029807c88ab10a41b184550a0123b63748c8691cb16d41e844598bd21162471c333155505d63de81748fff08d43ff48cd8b5a33fa1bdc5e70b260dea3fec4e914891f7e27e844909ea197c04947dd816602dc00c47db896604e4638420f8342083a069cb4d157a09945d0405f81a6070402f479d96ea2e241ef8a7682530554094474b890631b21a9c355069e0d4c5b0405f8706017a31cc30f0e9501ae3e7874305dd01a62af8856800301a4000806a852318e4239864084a30a5c14885db04a11d9630d865d0b5229623acc65f0d6a1adc24180ea8eab0c4418588928e9f058c19b819489db13b4670474b86160c44471473f8342069c3ed473d97ae2dda393c4f119e118f62538c80895b12b431e471b82ba063a1ddc4e707750bb629c82ec8db7196436d471382c6328a383c4a3193d1b9601487548bbb177428a85130b76177c35d436f895e0dba34ec65d06221a8a20cc419082e0e1c68b440f88921d3a1ffc42306fa0ffa1d0c4e3013a103a02ac05507420e2a31ec61d059618f234ac15702f61bfc5f8467b8cba350a33ac2f719e119c62f5869508b118d617f835e8c03188c36082a88bdb1b04199835c8baf12e452845d582de12622e0c1db03e116765d685c5175d16065478ab704ae2a5a2b9c4e10d311356181835e89a334fc0f944c78c5e056c24c44c382c60afa23fc32f05c911e60ab8498882b033c1e68414888f35442d285810d650eee24e850085db118c1bc42eb85da130c175437b8cea12f433d43518de61a921a5c19f0fbd03b6006800f01d90bf62fc865085c7153c0e442df8e121b8403142dd8dc21c2216cc6ef018d0b5e1d8807c855b124423f8176850f0cac1ac422f8a9e0732108c31911c908162a78053039903a62bb81d2819b067442540098a9e072a002c009000a03a4066822f0422081427d84ff106e213c060885a8423002400280cd045e03fc3f184fb09fa124423f85bd0fba26c4108813702f6026c5f8427d89f613f4138827d11dd08464d882830422213c2d689bf13e60b7c4e9420581fe0d2410287230e421cf43a589610692094c4af87dd1362059c0a082fd051e0b6442e85e512dd08be0668005001202940fc81f117ba08ba13ec4fb09fa09c411fc5ad11fd08be00480cd01d2094c27d84fd047e09f42de8083045e265a13ec23f04fa13ec138427d89f613f427f88cd11fe030447742718b5616a4476423f869225646af87030e4203fc102c4fb09fa08dc2de896d0b5a0812117cd5f0e121bac013875881e303c4112c04900c503360048225014a1354268849108fe1f744d880ff02f604dc3f18217019a028a112c1d50012124423f87dd136205ec09b80ff042f2fc43f1421598121a72108c4fb10b5083e0d387e0840b16ac47f41ef8dd6029a074c85509fe011e0d08836800b13f427f82ff060a0014023827d10aa03a41878311119903a627e84ff01d20d141aa89dc81d309c424784fd092213fc1a182250579011e002804705fe13f427f80e9131e0d141158d63132d03a61a780e585fe2152002c009008e07bc4ac808305fe094c27e84ff01d203fc0728001000a00944b989cf051a09fc11b899b130a1c8c38f85d70e4e1bbc11f80c305320c644e841ef892211fc1448c0e81d3011c17f800912b2020c07f80e5139e1b92072c4fd09fe07ec1058950808f03a400481a9060a0bfc05281f5008e039207bc04b147903a612980091abe0c1417f84fb09fa03a40f781fb01ed07be3808c190b2213f46ae83510d8e288a0d6c555039503a612980091abe) (ReplayFast.packedGroup 6 0x315c5c54bd78a2618c412782ba97a700cc64b4bc981222f1a466c02311992ebe31184b50f6a194a5d6c43d07ed2e861f48cc88adb144c2b6474986161d225c5c5830d252dfe1f5894496ef14bc6504b6389661dda5a6c4fd0d912d2601b8cc895ff1af465a4af18a520d9c3a9c753043517762ee824e95bf1c4c2708c9895a3035c3a74ac39912126255ec6270972313c3a6864e955b18bc15f4aab8cba1a92200c40107751306253861b098212ec0a64a9781ae317468a87bd02212a46303864094e313d42714a6189721cba3e5c6190f95296625c869493d700d40b9492799da15aa338c1570dfe19c45f845b18b6232ca18ac315124d277e25a8c6a86db137c267843d06da02e41f949cf89ee168c65b497987d634a24acc4090b79099e29d8266874b12641d2817a919b146c466494198320fec5f285071791084e5cc8b2d04262c722dcc4ef0bca16e209bc155026e1cea48bc5e905a2256248ac23b0586092c59a430186022416361835e9207095c5ac48d182ae063a187c30f06160c34468490197de02ba263c4fd098d1ede0ac87b691a7234c18c89008aa712642c3855291cb056c0ab833e91c305544f5454b89fa1aa447243798a9633b41cf8379096215ba46fc0d91a89237630d89411235236646c825b04da2b7a46ccaf104c62cd246bc2a90a5a175a0dfc021037e302c0d748d58ed21ba463984770d41233e31382ba9177056c15d48b38e0a05f4019814a8c2b142c2a786150ca122c619883588ab31564696487b865a0d62416ca590329207632e831b00d708ec0358c50854f0bac0fe82a68fb71384389405d80ba072a11ec61d04791d1e32d823b05f21d1a200c4010f0d1f5e12b8b6480e305640388bd08efb058c0c8476b863e273a369c6d317911cfe31186b8879f153c61140a3879e163c27080a287af0f5c1c883648e6f0eb45f1420f841e06840cf87ea841f083c41f402b805e00ac56142dd80460b7403246fd866a2aaa37dc6e90e711b660ab817b0d2a19c60868183031d03460ac80d1031d18de31b826b04c22d1231bcab904ae2ab21a5c73f069620721c9ca5307262e42237c5c70b9a2f0a192c00f0c6d061e0908186808b011403c89b7183a053c0ab815502b2056c3ee81110236107421d867108de212445988bb064a231c55583330612233c437467180f226dc0228c1d02b205543ee86a702b6055c33846a789ce13a44584671894e046c20e8501106e044405f88530f0e1be40a9446f918a20b405f815b02ae223c424865b0302054c37d86f90f0e14041dd846f122a1df448b463781362462192c88f116622ec42483250c3e13a41e0842d0b521a9a210c2f90ce10b7616e821a808b01e43ed804513be1f721bdc4a70fad0c8e04d81da808b011403c811b0876107408880bf0fb626dc5e8817318c2053c0ad8141027e344453082f306f60c8c21081810e6e34e443288790dfa21ea210c42110cd0c8e191890308430c7446c43238646241418c842086470c8c46284218cb606040a986fb0e8634cc177437b90920dec42584210c6e235c3b586cd0e4d1086162861d0bce25e21bdc8dd11be235446888e108421b641bd4a6183920d6246cc88b10ce2224467c1810df918de46b88cf08422362022c07902221f6c18184f5008a34445e88c6106b20d7c0ad86bf068d0ca6253855f148a0ca431b4a5d8f8e1dd41dd4a2b82ae1b043118a2a94a3120c5284a59897229460bd817700a200cc6a4494f806a24fe29881b6882f1134224814a83171a446464175896604fc0ba41538302054c18c818a84cf0a3c4a741c984ce07e40e481f084cf00fc49f81b703ee143404d821f03b509762598c3c84ab09545768b4904ce2d0a12ac25515fe095c5b1425584aa097457d44018ed21ba420040e38826105c1c380e2948312e43274a3d809a081c0de482b9522099457d47c983621f2221bc349105620ba1d9c4370765288627a865f0d25287e5688b8d04d62c4250ec1210289100e31786ba8803100c2008477192128560ab8194925b0f7c50a48cd87260d920e7c2490496005428981ce900303bc400472f987e060c34a423d894e1cba03bc15b17a201dc11e47b58aca158c49646038c0612c43da44218842233250dc49d19d513b624f84ec8e37060c38d494b8b1a252a50bc4f5199528560148be694271284672467589e219d2507c3c70b1d27fe2d389fe923307dc49f81f08ce313ac24e86709223196433c4831885e2442416c4eb09ce2462320c4b10f5511662538458882b190441682c510610e6e21d841486c70d8c1cd4a0d88760452504c4eb186528161e480a2900310bc21a88008aa7154c2dd4a0187f20fd41e2844293ff036c4fec43913f70f1420b48ff8bd223fa22cc4e708b127ce2ac867893e313ec61b49ef878a10dc66149ed9a220442488c427122127ae2458159148127a61c2849893bf056460e492789d2249a4e9c1a1112d27460d0889a939f197440f49cd8b5222624e0c7a908da12bc5fc48f190460b4447849bf883a045a176c04105d912ae21784ab09ea31da4dec483195526ee0ad83429373119c64187a8903f186c629459789ee02ec2d183708487090c2cb869a85a70b3c169881e808b12dc09f804480bf01bc0b2805e92ff17ec4bf49b7887a25ea4dac60b187126c60ad8c1c839b06740d0880c80af)) (q (ReplayFast.packedGroup 6 0x22121d9c2130522203443a89ab0cbe0c1c27086ab07661994691824a87670b94442883506f3315441f429190a226ac109829105f2197c18381670cca13846398713122a22121b5c2c316690b6e0ce883c85230a4442886c105b626ac32b82f90952259c0ce8533096213ac1bc85e30cee1f1c3ba8a450a0234ac21385251082211442187b506d60eca292c6c10c4613f419a85250e7d14ce33284e110da211c38983350496223411d86ce86f31b0431182a285f70de42b542db8bda0a42165c12d11350a460b389ab04261384148889d10ea08f4442871318e50a461488d090fb60a440ce883b052221fc43982cb0c3a059c4d582db0cae0cd42f585e313521e12148c2db0952059c4d586650cbe138426e84cd0be20b440d1819d05220bec19a85eb0322341c30785390a5a14cc2428973028a34543de83f91a1608f45048889110e1f14216839685f708f441e42919356179c27084dd0e261f8450487c70f8a1dd43bf82910abe34ac42082fb108517c60b384e10be20b0c44787131a6917c62f884e10e26059c69a45f193560be416d84eb0cca197c2708657099a223c0ce8849066a33742f18191090a25cc09585f10e5a1f1433b4cdd82ce17ae27084cd0322341c2428d1a85b7059c4d586650cbe05243088cdd04960b6c675888f1a6617ac1618b4299d7179c1688b61168621f611d888c85b71994125865f0c2226ac32b887f10fa21cc30e82cb0bca1e145c68b430d560b6c5b54cdd89c233740ce8713107533764d584a909c2195c17c8967033a1c4c4234b6185a204b42f48ab69357197c43047498a5e14b43bb452589c2133425882a30ca61524292435384d62b82191c6a906b90bee05d89aa8427197c109888104260bec432874916c2138419e8c5485f7197c1a4830704260bdc1868cff03f62d8433384e105f6055c1a986ab1732063c191820316592d8610981a510111d2610982fb834220ea109cd2d19d60bec32f8349060e084c1678d4316c1084e32f8349060e33ac10987490cca1384389824b19ba223a6a1c6ab16c91d261098ceb05f6197c1a483070e921aac0d08849059e2d923a4c2131a5a33ac32f8349060e0bec0d08849059e2d82109cceb05f6197c1a483070cca084c6398d431a46092c3a481a11079350e1a48c7319d60bec32f83070cca1aac670824b03422d2c11d883c9a7f08ec5a542138cca1384389824b1a5a33ac17d865f06920c1c0d281a719fe084c3a48c551015084e27087130cce136427e86ab067a2d2c11d886710161fa425c815700b61bfc0ed8212926f145c0e189369a7712cc4b94d39982e1dda696c30906a7197c1a4830706a534a601f893e9a47199425c8d1782b60b94681c1c702ed33fe35786a9171d33c6676838a99d7197c17a8349060e1994675824b11220b0459a4ceb8fb6197c672c1a11095338626c84fd02b612e46278baf19da2af266fc16301ae065a66ec2c105ee2cd611d8b3499b703ec0584cd58dd603fc0584ccb843a025a662c23101d117ce10185f29837080c2bc8c1a997f112c226824e88fb122c23e817a8a83150451e4209821e07d207bc20901ed32e602480f500c932de01c8416920709b44814cb589f6121c20684e28bd723142f588be9967056c15e4a0194021112656c1a5034e1f62469c38f18fd10ae18788d2864b0244192436388560d8a63fc02f18fd03c600e80f092b308ac4ac4075887a01d2578c02f15e12ab60ad8aac87af14841eb48d78c46235a11ec2c5047932ae2918c0288ab13a422a4a178a5232aa4bcc10b12f12556084895492db08842df40a1814225b2301c4f30c05090e27b824286c712841b148ff8966285a478c4a111fd0b4e16988f0935713cc4d54289851200fc0a24cab805e0da2654c6250a9e0aa263fc52918fe086a652c2291ac9328e29181ae993f080404480e892b31ab44ac4c978502049c5f44c918262161a646cb53158a09645bd4c8382d22ada51bca4d146e09645234c818636299e30f8d4094c72994533825b14c531ee2918d5a98f3068c4024503835e140c51e4c138446304a63bc163056d31ce0e6883f18e306944014c6d8a1e18b2630c12b1881314e25c8ca691ab052c00c81590f3d1a861aa834f16d111c620f84e908e611dc2808ca918e50ee603c83b8878313a41e0847111aa1a843c384730a01312627483c10cb2350a61fc7751a55247630d891c987b055c67c491d894e197448e4a8f866a31524c5c98b0572269a46cc4b7098d20ae18885b88b03035c4684455893a1152211c581151e096c131882a88030cf40ed42698846100212ac25504d2236261dc6c10e7d30e62b58650986f0c4432e85a90d492bee11d830b166d1606547858104b2098457d4c2f894a312203ac0b900ea046a2b9c4cf0ae530b627a87769857189c31786c8984315dc6a94a5d89d6297466a428b85162492607c141185d302e2f58a1a98130cc44274be782ae32fa0e7cb1b039e2d125f2c42f07752f8e32e84e9085a12a40a64be1884e16a420041518636187c0a88c508e2f063c26f88e88def052455c41518dee054411d8716942717a430e82c51425285619e80d714291f260ab8191031e035c1a0475b8eb61f225eec44d1a052f6e1d884449717309c15e49098e62242250ec4f5089235342ff87a50c9a0a8c2978041091e18943108a1d0a2e) (q (ReplayFast.packedGroup 6 0x13ec31889e88d6f0cf43ac46678cbe13d4333897f0f51149629286b681bb03743a749ed96d62bcc1318b368b1f163c50784cb18b61ea23e1c4490f761f0a2d7cbf113d9037609c813f01b911c63038c670e921f3218ac5af08e20c522b1c5630ca1297e09c812893fb12c42ff8c448567189c15945c18b361702134c5af04d119960ab84ff09721a54332818319cd22ee31388ba939f017415e49938176273a4aec15900da05ea3c7c4f70f1d017602e84988ccb055c25c862714c21c144598c63089a048c332477d866e1df23a6c64f0e9a194a396c6f101850a9e3988741054d130e0ad833b0e5a130a2d0c5a1132510965c7834d16c9030621280c0898718bc19d84c292470cf4484cd0712451fee34486ca8f0318bc19d836c8d73152469087a686db1ae41b686ba8e5331d42cc8a5a87db16fc60987fa87cb0f941f684e28a2b07cc4ae81f689b7144c28a4475867a297a175c1fd05d511ce26d818e84f708ec3c0827b0e5211d423989089197054c46545158a2a16ea232c5a308c926b606c89fc8b5b03644d643ff8b5a0ffa1b6c65f0d95017e0b18cdf01ae017c1b68782953b08cc6044a938796163a4d0c6c309a901ce03989a08c9700d40f844478c46192c223493b842624ea547cc090631233e19588ce876713ac32d82f9076529c6118886c94bf341c06e8194947f003c0ed4037830600dc00c46178342211a060c0c10c2d25ee21e807912f528c605a8c4a943f0fac0fc4327864e1bce3798a4480d70c840c0865d05f201aa3a9c753142d0b2e165880c91e7287c47948f59a6e2c4a411c823059a20861608820904723d4161882284c32abc5798261166d287e1698825859a20924f5cb8116aa096456448f385a623ca4d5c61d06f50ee61dc8b4515de09b45af456d8a1e15b24d4c7710eed0ee61dc8afd04c62e3202bc54f00ad260e11d8b4492ef13d433085fb0d2d259e58d81fd165517862248a70848f18ac00c82470bc117564b3884c82e305c420b85d492e70054006814a92cf067440d495f885e0dea491c0dd0779245601c803b0845226e3cc8186906b28bc327482d905a05a40b58a3e905b28c40b68a9e8ff7027c0c747db8fb62a7c594826516411f6e3ed8aa104b22c8a3edc26f04b62a723e2c50f038d18de2bf8c2886f318dc1bc8a988f7b352427147b58c4e0afa3ccc00f1a611e1612d89828e8b32fc3a24777943e1ddc136826f15311dde55c827515f90d4e3bb8353154d1dde12b825915251c3625c870c8e8f2cfc1318b868e8b325c27147338a9e025c399473f865e2ab2399c15b02fa2f442b7472d95be32940ca4727807e27aa368c5130da11be663c87e28dab106c3cc87fa8d6b00fc0e3850f036d18d60a988608baf341c0b1819518ee2f5c61144958c46084c35a441b833e1f8a1eec4f309621dda194c43d0b460fd218cc157105a31520a9c83710a619ac0c483dd09d6067442f86cf0c3a20140a9885d0342179442a879906521f8c022885682a706744028319031205042eb87870f161be4374876302a6321c0d08799017e218c42a87e305fe32ec31a8c0f02e60d6442b80690d5a12540aa8061185e085c20d885a8baf13ac0c48a450f32215c65d87e287bb214c0c489af09d60c6432d819d100a175c431861f1a821b543cc88570faa1f8c03c8c1d00e20f740aa81530fba248a2ebc4eb033a201418c81810bae1b042f187470c6a2142367c85110a608f443046af89e6331a01bc4df099e02e421c80d907e600dc08946ab81b2045a354c61b094e25dc25e8d188cef0c4c6744363995e0d8a332c75b0579124e1608afa88572da42e68b668773095c12d8b1086970d2c0d18664863b083c639849309060ee2187c30f08560c5c18e88da8ccf13d44af4665869606943f540e784460144204810d01cd1846290802906c9039e04d80e68c1f14740d745f1912e069440845ed8bea17822f5c4f707ed179e2dd8a5f0b6d15666938a528a73346c0a445258cca199c3028d128947128c4b3449b801a3252209c0bb07ed0de657e825915dd0c8e21685590e4d0a460078c8e81a3055c0688c6e842713841098291151e0c8c42889ab0cae0de420985d70d8230ec2f1830905f213ac68787c70eea291424d8747175e221a24dc181175e2102209c2f909d6214c11d823d1092060418c819f05de1fd43a28775148a011445443798d521abc1ae821285230a44402432385220de4109832f10a226ac26e8323082512062178a5c882713ac61d8817094e28243e387750a02291420e8427101e330c409437984260cbc42889ab09ba0d741bc8d230d52120424d84b7096613ac2098a5d0a0222fc3c486cd1411104e20e842f084e104c45243b393e614021bcc665065e345a109c2911356084c2708875101a0ecc44e85250d5614e4442873306f114e610985250a721aac14882e5101914e6109866509c2092c3898533935e20fa292c21310ea26ac1d9889d0bce0be4148880d0cbe0c1c33284cd0a4a071c69d85328a4b197c10989ab060e0a44406887505f20ecc2928875113a179c25985338c222e6a292c2130522203443a865f1356149411d888509b2131c0ad862f09fa0b9415e833900bb06c402e452590ea0be41838b4a8767084c148880d076614943328ce1049514961d982130522203443a89ab05f2197c1838ce11a7e) (ReplayFast.packedGroup 6 0x29e401381df0762317c5ca41df80ca00f41d48b49175e2e42032c1df17260194078c5d117290196529806501e229e40ef8b9303de03ec00e803d0a6e07840d583b7165a1b8c5c8808507f613142f98b990a9235444bb890a83df2fe45c883d90722228a0efca5301e229e407d801d00ca00f40f7838d05b2077c5ca42d9871a107453c803d0b2215741d381e117222cb404280a70dce1b8c5f683fb0c2217cc282836707761e343d185d283df294c0788a7901f6007401e806517f203f45ca839303bf30ec37381ab83c2029c0428b2c81fb29e401e81e1165a021405386e307f617cc3ae8b9881f317245cc40f180ca07b401e406594a603c403280f917260e34580802107c22e440ef8d5b0356149c5cd86f501f9077e07787090dc22cd400040f9871a03bc5808021007a03e453c81ef17220e9c5ca8aaf18761c2437383d481f32c04010810b151632e436e870301f2183c5ca40f996022ab410d8b9080cb0194079cb93085e10b4451406581e203bc5298b01004200f40798a7901f22e5455787090dd61b84053800700c601941c981690a6a309455d40f9807a03c40798a7914a62c04010852b01f2086c0d58b91184a03f655d826b16c903e607787090dd61b84053800707ad03ce0778a5302162a2c0248b7717222c0421f81e707fa086c59687010112080416c40f194a62c040788a7901f61fbc07c838d03de2e44079842d172503ce1c683a701e503e63f787ed085211145c940f194a600f4078838d01fa2e4c07c842d0fdd03f658083c301e72e54294860e81e3294c2228b9301f20e543f64091874e2fe2040c1a70fc500f65cb857b007a29e45cb808114a602446ab8b9107be2162048c03d03f1020620e809101de00f453c8b9703f203c41c682dd010103c601e8a79172e03c42a340c78b8a2e62048c03d14f22e5c0488b9301f20f6c3f740918122294c01e8a79172e07e46ab8b9101e61112048c03d14f22e5c07d80fd0fde2e4c1ef8b6b01032e441d38c66807b316c5cb8a53007a077c01d8b2d010215ec077857702162a2c0248c9f0112080438e86f10186068438c4081817a02040488a8b01ea012464f82010fde1c7437880c707fa107c2208b92807b294c5cb8b01004231ec38486e1007a3114077810b151601241ebcb3500c500f65298b97160231ec38486e1182200840f98095017a00f45c883d7172617145cc8d01088a2a2c1c68cb88afb0e345bc8b9107c310b463f43a99602043c20e8591014a079c5968c6f173234042228a8b071a0ea410080891722086c5788c7f0e02139c1dd83fb0f12074c3b3857d07c131be5ed85c7172914a601087090dc232e42e38a8b1a022e621e1cb01155a2e442948445071a10740108591014a356c5788c7f0e021c2427383bb07f61b843c48cb90ece2a2c1f08d0107862e642f981e71659316e5cb857b172e316c1d88c678b9a2e5262dc10f08890b5e018810f05ad31165cb857b8b9e2e4a1eac6e1014e001c03242e7965a316c28d808512020f54274802913ea1e4c10086e70dc61c445f683fb0a820d9c0e985f3163a0eec2bd8b990aaa025c3c382270ebe0b9c5c74c2994f22e4c5a5c3d9020200a462580b10a0a146c3718b9507f630a2079c38d1696148416e8c4b120203cc5c98085151631145964c5f955e1c24375879318b7171c5458b99021a3402625c02902020f6466680b0920300a44808364988b0ec40738b950b862e6261dc6df0b8e019465c8b9900962a2c6678b1c876f0e3452980fb05ba2e5c014836117260edc1ec80b10dce1b8c5f683fb185f0d942828c298c22308e0f08b2c8c2302146a981d3163a07ec100854f18462a2a16ec02907be18445f780b083df29e407d80291602086c16e8709000e07ba5fdc10d00f92f4659680850be52e0610d8b00815302140148101170202a43718b9507f62e742f98b98975f29e40148b0104361c24375879315162e046a78b92970304045c080b0973b152462f4b8d94f2007407d8b010a5233bc05840f19726007407d83df01621b9c37186df0dde17145cc843f07fa10245458049010603140ce80f081530e3c1ec851b01512dde29a8ca0872b0e541c88b9516ee2e425c0c3db07b22e5c5a48b9096ff2fec0534b6b814a2e5c0fc83df0a8d2d2e1ed83df17260ea45c840fd87b603f43f7454797f22e42027c547009e06f259bc40919792cd60b68b64939b273445047558eaa228418d888496372c6c186830b10cd2c6e43483171109156658d830d062221c2138c84f046608c43f5423f84e208fa07cc10101f204142ac49a39346205a11fc23f10e104c609884e2963721a418f88a089e313c448845599516156453c4b13900e16ac40d4b1183c214dc5968d51010a2e640538bfb0be52af62298b9c8faf1f5c5a544ed99522af21b1c36309d90ade15b8bd703952bee32a8d1c95bf0cb418c497f8c1225fa4c8c61d059218fa3a4ccc903f10976279825c88671d242b442a7854e1ec21cbc433072d0afe65282be8233264408c43c1883e0f024c5c4ef131523ce1a488f2865302ec19446b585061ad2307c0210c1d18461ef86108bdb18842f64ac9866e337a1ebc02307ad235e36088d6955f14746ac4aad807a2dfa1d2c4b707491856289861491c312444704917825a245a553c20d051a1e82550c157181d27a619e85248eb3))))) (q (q (q (ReplayFast.packedGroup 6 0xe440ab83490e7604f4530847504e10e562168810872712fc25e893c872303941b4c1a510090d6e0d387f48327064c42f434b834a205a173c4b90672077a170c4cf090a2a5a16fc60705bb12c43e642d9819a206216bc19d0a0210bc420419390c20bfc0c982c9935e20da0c9c0e503260b5c16484c310a50b26164861d13162a8453842d7832603940d282c78462201a0c9c193058d08ae4d7884a83270b5c31982ff0456069c0c980d70fed08ae16b833d0c660bfc17981a70326035c656815718aa1384607898112c20a843f9861904550b5e31982ff067a0b5c0ab819318aa1384528896085af18cc17f819301ae013a0c9c33d03260654270849712c10b1e41b81a105fe14ca15cc2ff18e507860f08842854b17a442e42a190a60b2442f429b85362084404429f82561e94165429b858e0b34439424186721492115c5e509de269c15c8d0e83df18e40f74211912616e444641df8c4e155c0ad81de840f105441741f390760b1441e41ef83de084448741ef86420c6c46d41ed867a035c0d780b707790786553884083bf09fc15d41bd8b2613c20d7c0d7022106ae12089ce833720ac40a419789de258a099c865025a201a083c341077904160928248820300d40db40fd8b3e1ca207cc8d918e503de32f8d0481e715242048bd88043008416f8c7a81e303d438c40e7806a2492064c4b1096a2fca063c4cd053503162668c9a818705cc63940b19a7a110a057c4ff069502b644f81a5103102a64928a3f0a2902562c58bd90736076a03fc013001e01fa047c5490aa2194a045c4ff1585021e644819681071ebc15e40638076010c1fc4053815a000c058404f901a068c3f5403d80a62e4c078803d010e014c5c9804f00c607b43ae8a79071a0eb45a58b90807b2c040458b9500a62e4c027803d07a6020a045cb01007a018c0278087011e2c740298b9307a6022c596809514f2009c08080b10dce1b8c5f583fb035e14146a94095811e2c740fe854917260f4c4fb89f907e200c45c8821b18fe1c04381838d12821c842b38a8b0212016403d809504560d6c2128801046d025625c863712aa188c23c408f8a9214ac2bf875d012e32945e580a88117021c0298b93009e018c01e83d303ce29e4013810101621b9c5f5871118262a2c04585031639022e2a48cca810f014c07c8b928107020c53c83f111a62e42029c04f010e14dc031803d07de29e41f48b9100520f4c0478b990afe022c5ca851b012a2cb404280af12021b9c1c6871100a62c742a08a8b021a335a029c03500a6155404b807d044e10e42f34095810e0784027408f809e021c01e83ef14f20fa45c8802907a6308c046c0851835021e027803d07de29e41f48b9100520f4c5c08cd50e11013e5cb8c67009e018c01e8531011a07dc04385490116162c1fa8d4b0e6e145c2fb84b1106901460288bfa811b018c027808701162e4c01e80bb020e1f8a045c3b11739021e0638b96810704040138833155d013e5cb857b03f22e5c031803d07a60fac5c88c67160200bc5cb89f50aba020c58e8ca318fe1d4c380849f18320fec2e28b99010e2cb40fe80e9009e001c0458b64810f107403089f5012a039c5458207009a28f402781b90a8a0e643b0877b054a25b45c7408380a60b5a031c083010e294c0318b9301e200f4043808314a6018c0f68a79003a0f4c5c9810501621b9c38886e307f602340478b2d0c22141c0618b1d009607f40de40c38a9215fc29b8ca50eba2f2c2dd80a9844e179a047c08303c2021a046ca79173207845e84063807a0f4c1f483ef172229e401180fb01621b9c37186eb0e222fb436f83fb0e4a23345ca808d163a012c07b8b9900c62cb430881fd0a0e06f2046c3ef14f20fa45c883d30a9e1d5c1c68c2e8107021c529803d07a62e5c0468a79003a03ec05886e70dc61bac36f83fb0e4a023c59680830af5023e2bb861118cd020e2e28b9918ce018e37780fb003a152459b8a8b0092020c0478b1d040e018c11b819b0185023e2a4853107562f2c2b5408d807a02ec3f1810314a5022e2bb85210e021c243858c1907f6304436b81b901d20da42ca82a1053e023404784ef0cb611ea043ca53007a0f4c5808021010e022c53c8b8d01f62e4405886e717d62abc6ad8d5f172a149c5cd83e917262c042e48b990a9216842ed87d681172c041e983ef07e22e4c5c8839118fd021e5298b01004200f41e98b9719461c24375808719b629e2043cb970af6294c01e83d3172e2c042918021194617145cc870918220fac5c888cd172a15241b2838d142e1b840f980bb0b162cdc54580f50092018c01e83d30e161b5c2e28b990a92113c20e89f509ce0eec22187870f120ff45e680a90116021c3af86570aea34142ca87070cda1f9c5cd85f90c1902a638086ef033a0312032c2e1026500f601e80a903dd00f6064838d00ca03cc6ab8b91007a07b453c80a9172a10740f082e6819301940798d57172200f40f68a79005202a45ca803503c22cb4042843f088a0ff4077810d03562c4454586e304021bbc06481a1123201a452a8c4d113902a60798065007a07845bc8b2d03da2e4453c80fd172630a41c680a881fb00f4079806503da29e45bc8b9100522f6c1d880ef01f903ce0ef8b9301e603c20f7c0f1172503ce58081df172601942be80f303bf2c04032803d0752) (ReplayFast.packedGroup 6 0x201416bc2d7033a1e1c37d883882bf189c25a843d00ea045c05f815f019e2f840d5c813033a21120afc44d02be06aa192c1f30e0a18d204dc85d03e601c41af86c106b20dec16c8325013601ac195807e864b128c68440ed90121204407409b90120e5452e407f8176026c03f8111023633d4192843901da2464080c1b70a1a076a03fc07f084a076c2c2850d020207e21cbc81b0946220a04dc0bb136e10f421281170136304c4f783b486f707cc038835f0d820d6425c8705134a05cc0bb834702aa250c17ec91903aa2fc2178c19d0c3e0e540a64077945e12d403b823d05f90a4e67a8110846708cc14987dd047207c40e882f083e70d7c362892f0c69068e26c84d319da315a0c9c73910c904f625984f080e301c418189050279054e30d84a706f612f440f413d8fc6106c0388303027a238c143835906620d6418481931092186c253843502a634343e884e509d2139c3bf884310ba068c4018791096607cc1cb863b1a4a210209ec7e3027a01c41818a9d06b104f609e87e288630f0439c43d58d7e13521e0cc3f0fa90e0632e83c086331b04464865d19010c5e3df8a0885d7224c243888284670a5c0918292827b08cc09e40a98152134211ec4b5070101c637c8071047a2b7c36a423d80e208f402dc0ad0c6a15c462980330ee228ac0ab82f309722184429886310a20c641ea861f062e2a3c642823b06ae016c3e78b150e860baa11ec3590c6a302411987e2842f12e41f8864d0c9e253c4de407787c2249a038c85f00e201dc19686d480ef085c43087e310a2129c2758a090daa1f1c03b877510ae10c4280407d88f221fa038c5031196217c0ab88610fc6214c11e84eb10a22a8410b885d0612302419a8863123a1624218812b10ae01c403e4503831218d2278c3f11a7113be4b981728947196c25140e581ca04be447881702a2231a072c4a719f60394277888911260b84274842d025e3432277c4a702a222dc1708d2b063e1e1c3988ce281cb33ec25383951022206c27482e101ca3432266c8a9047a221a261c8ad110e054443b44a385f2128a24fc61d033d125e0ce883d109a054441d4487847a231a035c81b10062024035880a825f0c5c097431f862e219c18f889288f72324448888102a2206218bc317063621c223cca5d118911d640b881b072a2c4c3544473833a11c62168842875701041d5443787d2287a214c8b70b262322212c64b1231107e21384350fe10176197821308061cfc31784fd02b626c43ad85b500b91056258862702b622ec6188123184e2f5c61c43fd86c2189c6348cc0876f056c467433386660eda1f8c26701ce05ca159c4b912ba056c45986270e0a005c0088123119e020c15981ca87df10b4686407d80fa05ca1f5c4490bfe35341cf865087c3191463243d98c4612e463186530ac21d321ebc0d90e2d0b6e0ab86ff05b619921eac33112110ad6006801505cd01f60bb84b700fa004401a825080b713fc15a847300b50f0e1338c17007e2a921dec1c902210e063128380876f1b0424a43ad89ee16b424389f087572fe43a442e1866233e41708cfc875302b46484251815a0942103c437040d03ce11180f2872302b44da4349815a300214ac0ad05290a5e0568296852702b41494307815a0c1a182c6610bd90bfe0568cb685cf23540a242e38a1a163a13dc2f504f5090e056824285b7056c3cf405f866e017a0b8c03302e10a06140874485ab1ccc17142b98c4a311a159c6250c290a3665f8c9084ff12c4238425d93e62912115c5ab1555085e0568358806f0f1421c80d513e2061401b41df893a12a440a40ad860a02b20e6c4e7033f157c4af419b839a20fa0c9c84d033e1fe20a9cc51179e223a09ec839033e1f92097c31f10cd039618d831f105102b605682ff01ca08aa056c13d01ca232417f80e5015a04bc44f88c50d3a1f543ba87ff1542318c4608be5115504be25c889f0e5e1ffa056c0e505fe02b2072c15301ca04bc25c813d0e0a077c146870d06ae1b1a097c15301ca189c10b8659027a0bcc0c9834906221b1c0d381a505661f6440a849d064620440978739186e1a9440389ff102504be27587cf0faa1b343ba82d5148a178c097880e83270ae417f815301ca189c10b84eb027a0bcc363880d03461fac56888690e721f3c3ea86cd0eea0b5452285e3025e2252072c21702a613ac17980e503420c440d3819302b6316412e819b1091097627581a70cb2186c2dc8d410fe63074453419b83361fd45228ad10f0e1bec437419385e6196418881a509d6205c30d84a71a820c8c0c9421782a604f410b83490d8e09740d2881b0e1a0a34382425d89d60bcc46384a7064622dc0d2881b02b609743a881a70f8e1fe43ba8a45183a22b212ec5e30bca09744614217827a0bfc4504211834a202a0f0c1a51035054e072813d10c604f40f08153034e069440284b9026e329c3f181570dfe085a0f0c211062213ac0d0865b05e620f4424861f094e16e46a0832303c2185a108c31105e609fc4478211034a2a84405427f86220bcc27581a70cb6069430f8c511a821f3c36686751222064c0cd84a70b9e05320cdc8a918c61fd20c9c34905e6205c40785f1154e066a0bec2db101504f60728391027a064c67284b90c460d240a9815b05ce083c382817d051a09fc036865100120af209ec19301ca)) (q (ReplayFast.packedGroup 6 0xacc03b835711761f1420a40778c4e056c2768b8b0e1901ae038805d00b601ac32d89b109d61b141ae830906560c5c4378849064e22a2035c05b00e226c40ad84eb00ba22b4252842f148a01ac52e83b30f121e2c05d885d0b221b343b184b30f3e307c61986af0bc60ff4463405b8c6a017400280ad05e601c402d88c91122220423d865d0636207430f8c63097e3504455405b800a01740388635015a0bcc275805b110621cc32c831b18a2020c3e787d510ee1b343ba8c630cf220242e7806080b713ac002805d00e218d4179805b00ee224c40584a30952217419182e111120c7c433822b0f9e1f543668775183e29142f187a1110d01de02d807702a2201203bc05d10c5016e002805d00e218d40568c3d18c60c7c02d865b09d60bac266831714ce223a02ec861000a02b40388077065e017464e8d0715a2237c2ee405d80ba209a03ec19d106d01de00280ad00ee084c360862319e618d202ec005015a084c038805d0d820ccc65884b911ae18044ae808f146a05ec0aa87ad042e26dc04a84470fba07d202ec005015a084c0388077065e24ec23f873f080632fc02e84b300fa02dc05d80b309f201fc0e0854b024e006203fc0ad0aaa06b404b84ee80fb0014056807100ee11fc65f805d09662174109832f08061cfc179807f0452045c20e83bb0f121b3403e865b032d01fe0388555194a025c0884077800a02b4367885e80df13cc5b140618952351a002c00506be0d64184832d066a1b14030806f015201dc002807106be0d6419a86c500c201bc1848c09065a13ac03f865901b612a406784a90cb213ac04d40db837a1aac0be843b037901de002835f06b20cd4362806100de0c2419680770153224440c88c9116a187c5f1407780e200141ac8335065a0c241af86c500c201bc05b80b319123024275807f0cb201dc25480a9019f22241e0822a815312a432c84eb06b20c2404dc61f029a10b442c407f800a0d6419a886280ef05f41eb81bc80df01c4629806f14b2349c38d406180c22182037c07106b215c452c8a6103921c6a030c071000a0d7c1ac83350d8a0c2419684eb00c201bc03b86070f42218c0678659095205f203bc071000a0d64198833506be1b14030806f09e612c4275830918120cb403a8afb00ee19640be84c30de608aa03bc81b1126220c17c836a80df15c409c8a5880c313ac038800506b20cd405d835f0d8a0cc4184832d09fe217424e807f013601840da81b310c6196406784b5136e10f403780a9022e0364065818d0032113411e80770b360fd41b0805508ae12643e58772819f214c275861f1a1a03362178856815304ac0d98071017613fc25a89b7087a01bc08b80cb031a006422687c1048a08f41f085a1100a05ac39e409b89d60e5c32c807501da130c041812d0419020e533887280eb02ec21e8075022e2464065810119e901fe038800506b20c241af832d0ae22984631812b019901ae21488b7085a0eca030c0cf002e051c1284005852e07cc038835f0d820d641a3806b00c2026c03f837b028604ec00280a901060e6c0de82d90baa06740d58c49108502a613f84e501b6218a041c62717fa1ebc207407f83e601c41af86c106b20d1c035800500c2026c05d807f0c4e112425881430c0e13cc30182df07ba1e842b587c30a22144c676811b022219a40b283e30f7901fe03880bb000a21740ef815e80d701840f9835f0d8201fc143847b092e01aa03fc1f300c2026c0a484b109360a44038835906be1b041a3862700fe020c0a280b7007e00cc14940838022048c041407f80fe02a206dc0db09520b5a06dc80f094a036a054c1cb001214442d280a90ca1033e2e081f880c3026c0f98061028204e409f80cf00e212e44ae8d110fba01c417e8110819f026c03081390282112422781f3097201c44ae835f0d820d641a3862702b626c43ee81c9022e033c1e984f308720f0c2de843707ba309c4e7827d140e1d4c4cb40cf887e13ec4e781c70d6a25a2030c29503e6026c157865d052e21840388073026e001442e84b912ba0d64184835f0d820d1c313815b198226c403087dd003208cc20e811919ea033c35a89cf013a244c26480de8467056c31384b9093a139c4ae812b077605343c387890f1611dc3a08bcd0ec6286c2f186510aba0b541cc82bd10820a0c11942af83e60d7c3608862852f0a1c31a429590ba026c095807106b20c240f9835f05660a54066c6c100e2139c066865d041a224418c88aa852b12e44ae8079183a05543ee83bc841b139c210887314ce21da066c8c9093a139c4418c0b179a1e246958a45116e25ec456409b83e6026c2588359019a0014548860708d60a5414b8bf90c6a112431382df055e0e7a0dec81b103220446248812819b0c940f9809b09620d641af86c1037a125c19580cd095213ac2ea8d0905f2067416b820d0646210a0dec81b1032202417c84eb00d60cac40387390f9e1b3460f81bd0bc61eac408417d9016299c407409b86b20c240f9835f0d820c9404d837b050e21740ef84e705b2175432c817d05e2187c401847302990dee0f9835f0d82077c2ea80db033a210c218883881b720442188806813701c405d83250136001442e835903e60d7c36081df09ce175432e815f00e20d64184828702fa187c0a6841d084e045c06d81aa82bf1754273834702be) (q (ReplayFast.packedGroup 6 0x131c27e85e1129601ac5fe87df013a01fc5b18055198101ce213842d115d01ae00084f502b612cc09c846700aa05e2033c65f080618bc27e80590706056c490836f09660004495805b09ea112426380670cce25fc30280dd16c61e841238055073a1f7c03583a100e501ae02d862f09fa01641c1865f0002056c490806712fe0dbc2018605048e1f7c22484b3098e13d45b1839d00aa199c06e892b1a9201ca033c65f080600043c884f509fa16ec14682e480b301a435e84b30cbe24ac02d879109ea112426384fd02b601ac1c3805900fa1ab4202840b09c60b94033812700e9019e27e84490cbe13d427187910272061c3ef8be9038e2d8c2878c2509ea0fdc1b9806680fb01a4035815b089212cc263805b1256000435e838700b201f432f84f509fa30c409c801908321f7c1e684e3013e01fc5b18ba109ea0004034806b02b6112425984c700b624ac35e838700b201f4618813900321f7c27e865f079a138c04f807f16c61064041850f184a10e410740839256016c22484b3098e01ac1c3800100d2056c35e805900fa30c409c80190fbe13f432f84f5079a138c04f807f05c62d8c28b853d03e901fe30485fb0d0a028c28b407d80b6112425984c7070e197c27a8411080e103465a8d49013225ac0718597137101663c0833b00b21e0a03acbe908d101ce089820e80d7112425984c700020e2c27e862f0f763302034c65f09ea18bc63a84490966131c00080eb048201a427e806b0752056c4e7407180aa05ca034c5bb06fe01a2035c4f50d3225dc6684069896603ac28b85fb08ca23fa033c4f50d0a168c1bb8b62800702d41e485ea800300040ad84b30f22112400181b10aaa070c0e284ff09fa019c2348139000a0d1415b40678d0e2522001c15b0c62144c3c882bd038e30c2000c6310a26056c259879109ea1124000800308d21a6c0e384d303620af2001c06709fa13fc002863102b6000c15d82bd03860d12033c4b302b611240d88631057a309c2ab405d8b3a17242e78bb8800f171c2e88bb080031e4427a813d0001000e6138c308003168c002863100b6056c25984f5089200040f3800316c601ac48340038002168c318805b02b612cc0b384f508921a1433f80030126254c24c89b9071204e43ee8bc68007079c29f8299133e270c02e8a23040615e4034854f136606ec369870f0e2a25c43818bff0dc20ba410d81d31272282c0018007120e0e34033406994461234318855b038609f202ec99f0a7e150c2aa8a19136614740df8939123e174450840018b4618c428985110a16016c3c884f503e201c433f805d000226541108936800313d402d85a303e201c433f805d0d0a12cc224815b0eb2059c2278069088210fc0778079071a267c4ab893900022bc436e8a0b0e0625145578a1880e3168c002863102b612cc27a844908d22d8c1d5806b92a6134c34b8563169901a602d84f50d0a19fc02e8a230b92284202ec4b30892056c3ac80a10c62254c24c84e313720e2404f8c3480b713d40ad8174808b12a4252880e800b023c002830110be0114002830300b621ec413404580e20014181805b10f624ac319804506b20a1c184805d0f222174035861b09ce129c0348075108101a63c884a7013602ec2d1806903f223745f985e3132501ae273884d115a21c452287870f121e2c3b48bcd0ec603041b188bd0b2e22da02ec005060601c41ac830900b60a1c319804512560174441807d09d2139c43c806b10b9016e02d8071000a0c0c04780730106209c1ac8309181233ec2538cd90fa61f543b787751a5601fc21383bb098221741ff88590c161e8442b407f90b2165c42d4073811e18cc002830300e21354022879106b21afc42e830909ce01cc458807f10c501ce002808f0f222174273807109aa1afc67d830306b20c240398633008a129c1a3805b012a026c1f788428137139c253809b0f0e1ba448d409b948a34ac45140958f2202ec27b85a303f207dc5f981d513260fe42d78285051e137c094408f80ba2142041c3d5000901fe253861b109e16ac06683ae80fb129c30d886510ee16ac21783ae80eb10bc686406b80e20c0c27a80bb0b4604f40fc405d800a268402e806b100a0014181887b00f9017603f869f00d604bc03f869f00d6094c002830300e2023c1ac88b118120c2404185a30b2e01d42de84a70c3616ac66c87d10efe0174168863f0b9a2e12041c005060601c404788b100fe186c34f806b01ca020a047c06b104d017640589a3101e0b1402e408390ba1a9c2f4891710160b1423a407f800a01fc37e886280ff00141ea85d500d701fc038806b02ae1bfc00284d506060d64604832d0d860114184808300e2011444788a90c3e19743cf8d4109ce2172041c4a700d21dac162885280ff01c403581570dfe001426a86bf06060d6419686c3008a224c46388ad0f3e0b1430e81cd10b901ae038800500b61354361804510be129c03486a3106d0176217815280b7001426a86bf10c50016041806b05b20014056806b1102020c425805d1192016c03889b1115612944b7807f118901ae002805d0106016c05682f300e213ac0358d09110620ec404865b03020c844d88877148a35043c3861b0e821ba443f82ef032608e41db408380b600140568071065a2b442eb406b904e016c00280ad00e226c4035807f8e0a) (ReplayFast.packedGroup 6 0x2360468a95161209bc57a408d811a2b141368ab2811b09ac13a8b7a80c702645be4017819a005c0f5803d0d1a1a241dc401780c607ac0568005197e0314124824b002e049c49885df0d221a2405c83430119031603181eb007a0014183868d0d061a243bb812b041e31cc4d7815b183a210c42088ff1916211a05cc4fd01fa16d4080408d815a1dc432a803d1a3e07bc5d38b0504ea2afa031c0cd015a1a242cc86910d061a340f5803d00c60ee4032c4ff197e092400b8183168e1c6a031c59f0d1227a4002874f15a203840408897114222644e6838080c31f840d087ea80bf168c066405d90620684217842711cd010e0eb8516807b02b442840198536203443a82c31109004e05d800300be13dc32f80190b46004c35886ad01ee119402e828b04ce039c60b800d00c60ca460684d702220cec27f818d093200f425c80ce807b05cc10389291009004e02f80430032168c00184f70176295c35c8013015a305c1fc84df0322055c0b18207163610aa009c5a30006197c27b80bb03ee00f4009405f8176010c183805f03ee162c0ed800f002e061406880ce80bf1644067897b10aa218442b84eb0cb60bdc12e40438006248c01a81ec802713fc2df894b0026003c0c284e309161e0a01ecc13017207da00cc3c50872035400184f70cbe0eb40c2801880771c6c5f84003811a001400185a7135a08fc4e684eb007a10f401d8a450f0e1ba402185a910c5010e06b88bd0db61d3c445403d8006169c4d6823f017600f2001c00510aa000c05d80d7137e0014046800310c6010c275865901ae02ec08b81af0ce2011456885010eaa0d42021c4eb0cb2035c21e805f0176045403c880510a612a433b403d81ae045a001c005000621c411888a080070234001800500c200f403285bd1132109c0218bb5094a10f444a4065887203644fd80bb00c9010e2758659084e0324280403d811a000c0028043060e0bdc01e406189e613942658659018a032c40680c909ca132c5228061112a109c47488988197077c06581a5148a351c407842711d2204a065c65901931e1c37485590d49031627984e5099e19640ab8c55031e0c2405f80d90d4a16f43ea8775148a031445388b9087a109c5da40c597c2318c452408d80862182032c5bd0da216b41b883850b41010e02184f70cd6000c03285a30b2e017460b80bb09fe0f4c1fc84d709be03140468b310b9a17145978c431665023607780530dc60fec042808d198a2eaa062c4df09ae29f42e685c514f6310c53f408d89be135c07784ff00a600a437186ed0dae021c0468bc30b7a2f542aa80d7016b2c7c4a08a8c810f1484601406580ca001445084f70b4602ec2cb8899084e305c19483f9112a0efc1be80cb0eca353444e40658006017605685a30176341409a84dd09ee19fc30583f9175a2fca021c05d01ae13dc00280030b4602ec0ee81d5026a34142b9853b09ba03142c08ac9175a010c1768bf31912021c3d2860b08b6068c11082071265017627b800301de0f4c2d180bb0b2e077409a85bd1a0a252c33080c50cc62eb417681db17e6005c227860b049e08fc53f8b9916ba2b3c029811d004a097c0324003800a000a01dc8ad0b522292001c6c70006010c05a804300761e3c42d84f70b460fe442e8863077e0322001c6c700ba1b2421e84f709fe168c19485970826000c29e84d7078e3224517823d073e16dc003405d80ba13dc05a85a30176165c1fc84df0792031c05f886310b62f8442e40cb90ba228444c80c989ce19ea063cc89031d02d66a686c880bb13fc5f986c70d9217fc064864100ba005c05a80cb030a281406881d501be04a4083405d97e61b243638c8900ba168c05d80c70722305a02ec5ff019213cc29e83e9182e02b41c8813703461942003c0070b9a01720a0c511078e324a09ec885114220340a888748277217444a8869113209a4450401989fe2f7400c8a3100860fca09cc9d3108504de310862518ae242c34d41318c4e0c1415e81c30a2d04be25c808f0f9a16ca094c6030c0e12c4224816305be068c67682428233058c4a9407782b61c1460e807682270c4c155410189c6160c1e840ed99320cec0ab8ad11a0e065406c84db049e0b92075c8bf0abe229a072c23b0fd102e605c8c5c80eb01d456a8ad904b62b5a071c58b0a2d037e0a28149008230b206ec9a90771036e47b88fb11da23e2027ccad009d033e1b48854819b001418340c185a623cc47e409b8136279a054c8550582214a051c0a1130e278413189c4814302843c289988143095c13689d4813b279c4cf825713b1026e4cf826d14490266585826d176d02560ad8c72811f12e43284083810629d41318a6c8107095c1368a6e80ff32fc098407d854629040a4407580ea2ca412b8b2280eb09b41318b2080e305a4532406d82d605b4513406b80d601b459f8265170d01b6035826f04b22d62035cacb1552096c55a406995ca2c2412d8af480cf01b40b9805b80260ad202cc2c104760bd415388f080ab2e242e68b82800f001c02e4001800213d422484b3098e18bc0ad80591242019c19d805b00aa061c038846680ab019c19d892b041e112425984c700b213d4000806900b6027c03386ad01321f7c03f8b63073a18bc0ad892100aa044a02dc06900ce1ab419c862f02b6016449084b30002197c02d84f50892)))) (q (q (ReplayFast.packedGroup 6 0x3ec542805700ee23d2055c0050d920014056809103d2253c3228173027a013c0b18ad102220f3c15e4091815a253c00280c2803b00f400b806b03ba1f6c0f48069010a02b44a7809104b628cc00e80b8812328dc00e80fb01560f4c1ed83df191a02445604025807a07743ed81e900d2021400b806b015a24b4012826f04b2305c5a84025807a07a40348025002e01ac0ee87db010a02b44a780d5146e2dcc07d80ab07a60f6c0488c8c81ab009404280ad129e00f41328a43017303ec053407783fa19ba034c10714c5012e03b804a802b0014034852f0a5a14c4287850b017219243228565002a143c16480ad01fa1b1c6a68149038e0b6c45d833704e1005601e80ad0846035427f816301fa1b1c345867d197e093c24c8015024e1c6c65a838a81fb1af418340d58e0a31ca05cc0690a1e02b442a81a101aa212405c80fd0d9102e603480b90d9230ac08a40b990aa035403481a1109202b436480b90d95035642a80690a5e14b4295803d0aba0b3c06a8119025200042f484a112ea2e1c5b987b90b9e11443ba8500825301a4296803d156e17a4000411982321b2208ec97517ea116208cc06910aa143c05681c7193a011a06ac0690a1e1b24615811501aa32746394115815a084c29685310a1e00f42118c7302c6326419d824f057e243207ec713193a048412740db909202e60d380b90fe9000636486cb00022172054c885113a127c44a4069800a00f42968531015a143c08a824d0a5e14ac07e8649015201a43a385cf02322cec06d814910aa020436c82c8823300f4131885502322dea025c04b138d01a601e80a915f200f42e7806910aa046604082c90db20da207ec6cb015a0454095856f06de052407e8c630591045e1a181ef13d9045629685310a1e045207ec0f710ba03f41ad4115807a02b4125842281c709b412d80e2820f041c537825914e9041e137826514d9027e04f8bde8203040410f822306d90406088820e81fb03f40d387e881fb284c01e40f7807a221444e80f594262172079c9af007a211c4248a131079028601e885310aa217427380a0818b1a4c0628c5681e3020442a404d8106013447e40719046009c0b187b480db01b40388a2881db07f442740498402327c07a80490e5a1c72071cadd130a008a070c15b0749032e28681408173197c07640b1800a1f22041c2cf01050286160827a811f2a7c5928b2881070b0444740758a92038a037c627011d0176167804d858a2212017c2cf1049009e12980c08047009c57682550846094c00b8ae90a3e00bc02e81e300ea173c2e285cd00d22bac5738aad15c6013451c802300de1c8c38f8bed07f6327c540810b1a0210241e980b080df28e42e28aeb15de15dc1aa810301e208dc54081ff12b22b82026caad000a08241d88bd3088611140378409041e1c6c697402f84aa005c05281f504aa009c00b8ae90b9e17142e68aef00d22bac573858b01e62a0401780050106088410e8ae115a60d34026829d042a06e2041c58b01e62a04017867315c20d34434402f83f6082c3398ae0804f09541368257002e240c291802f00ba009c0418b230b9e17142e68d5916a62d6c05c870901e61bac3c98a868107095400b81d103e900be12a8005060e09b412b8255002e240c0f18083122a02842e785cd16be2d4c05c867d0d162ab40498b51017a00bc10d80ef0412042c3848a47150e1b840b682248107095400b890303c601d4002825704da0f4c183866b19561e543cb83fb17d6327c10d8a8716a225e42e78b5280ef01dc136825713ad01de4cd825b1309017604180ca8097278c1318988804301dc010805d040a012a02ec021015a0fc400283070bfa1a04343868f0bfe01dc25c801705522bfc244848f0e9628bc1a181ef1136050427186f5041e16341e5831d041201745cf404b804202b41f88005060e1a04343868f0bfe01dc32a84b9002e00f4321804b067e0c3c07e810102de226c1078c1d01ee1edc07040f7931e272c12b89dc81c305bc25c81710572138c1c585091296102c549404b804202b41f88005060e17f4343868f0bfe17d403b8655097200f42d8834303de03f4080816f1136012c0eb80f6804302b41f88005060e1a04343868f0bfe01dc25c8167002e00f44de847d02f605cc154849102aa056444d822f1a5e138c07085b1068607bc10780ef01520082070c017129607d2025c5b1068607bc070822c80432bcc5b48a49162e012c010410186a6098207ec9c913b6095c4c640f78a2e280c67640e18a921424501858680ef12e4056800502b6038418385f50bfe1a1c34085fd189e0014183815b0c4e005c0568705038e25cc3cc8cb30576002410c8131044e283c0fa8077178d038613380e702f1036e6a6830681ab02b40e340d182c60412065ca6904b629aa062c4ff023102e612b826d16a901f61c7851b1895018e1098198802f005c066405f997e028a00bc01703ca07ac01e80ad000a1a3434185a30d1216643bb83b9013632fc0e387710a2618ac03e805f02b6031424c80b9185a23fc635839d00e6018a05cc03d0d1a1a243bb80ad0772071c3b8862b00fa03140ad8cbf0246026c3cc80b918d60f440c5818701931a5413840c5896e12cc05cc85f109e08c406d405f807a1a243468777015a126c060884f0396259a00bc05f002d026605681270491) (ReplayFast.packedGroup 6 0x251c669405b800a31cc095868903ea00143458687007a016c032880d059622744e0804f004a000a032c03d0d1207d402d8005005e2c9c53986a1010a09cc37183fb0be62fdc5c2405b89fe04ac00286890cfa1a2c3438011007a02b435e87a5053e01c411a82310fc6016c021800315a224d4146806480e300f409586890d0e01aa033c0050d7a007202dc03d015a0064137834d059a2e8c19b880680b300143448687002200f42f488950abe2eea021c13310d901064e8884680730bd42f740378106069c3fa87e90c3a0c2c01b87ed1496067c3d884bf097a1d0407282f505dd00de36586c9034e1fa43fa8157169e04ac50987f309ea05d44918270803b00745f382c8803b00740238533003b1b2401e81570676013400e885d01ee139c0958b4f01510076364833d003a08c4437401d8d920cec429803d04760c24364833d0676129c0268bf70ff600441798007083a00744c889ab07261ec200ec55f007a0074446888718c218f200ec55f007a0074075805910d5007601e8c41025603d200dc6cb0cfa1a1c3648b4d0ff61124008803d015a009c40681a1100600dc3d48c2d1a363474148801d0082048401c801b101500de008880d0d9200f401381a70fb206844018485095e268c021803719ee201a021c1a110060cf4163403989c618bc64c877d0116102c2a94037861a2d9a012c0cd0d1611240568213007a009c012846d0f5212bc44a84ab033a1db43c5883f009e1ff452285f109760dd401b892311320ffc4344025819a1a2c344801100722214012819d107d009601e8027089e02b464e8123180e3474144802508ba22542af8af716de256c3a94039819a1a24008803d004e02b414c823b0ee22cfc2e68b3c803708ec2498b3f167a2fdc2e18b40801f003c0568017019a00f45108149003622744068b6110b9006e00b80cd1442006c1a5830b007a08ec0568b571a3e0cf40d2881500470164403401b815a052401e888f10162d84446400f815a19540078211007a009c4c1400f815a195401e802713062212005c5e3002200f405682f30aba081c00481a900162274442880d095a00363d9872b047609e2005c0ad040e195401e81a51306202a004c03d0022001400d8067184e0024107800b18e60274296812b015a016c011861301e6112c2ec80e10ad9002e06680670d02005c008803d0036309c04e868f015a003c20b804a801302b400d800d05fe004401e80cd00ce309c04e868f0d02024c01c8c890a5a002c4b98613008617640048a3b045d002e01c8c8908be33b4005400d8036019c00b8005002200f4056800d0292009c227846315fa1e743a98b74801b02b400d80cd00ce004401e8c27013a01a400680710d021a3c00b81570086112402580228087006c0338c270a5a178c0958005015a184c2ec82bd014100362968005001a058424d8973082e2f9c2fd845f04e233b4021407180ce153c0054069802e07d2033c01b002200f41dc80ad019a005c0e385df0d2613d43b8814902b6143c04d8068804704fc61a401b802200f43bb8015800a005429680ad0bb6092c3098c3118e6005429680ad180a1a3c2ed8613197e093c09284ff0ade12bc6768432802b00441bc803c8023008c00885db06910046011801b015a004400a862d0495012e049804a804b009429c401b8036017c0088005002a1b242b487a70ade15343c080f88097027c0fa4023819a19f400d86870d16019c34481f50022001400a803d0096108c0348071004631ca038c0ad0ade01a4012801c80d302b42b4856f004a01a2033c011000a1b2401e80cd0d0e006c02580a3084619f43458011000a005405680670906296c0eb858d03b2138c0908187019214e2033c62900ea078c35d89510c5200f402580a3084602b428b854d00ce05c42b784b719da239400e810080cf00f421180ad18e60a44200405780ce1f72012c4b7095e0522011c03d122a2382008c6490c8e006c002803d015a033434586bd004a0044248811f003a14e40ad80570492045c0f780e30046095c5814011802201b600282c88023006c323805f004a00543248645019a02b427f801100d20e942b5405f807a02b402f4069807a02b42898ced038e028a008c0df029200442268d4d07d60bea012c015000a006c32386490c8a033401e80ad084632fc012806909fe33b42b589df073e0e8c046841f065201ca034c0050036191c012873b18e5009601e8423015a009202bc157137500760ae81570a71006e056894f127e00fc0b980ad127e004400e801b18da093a00dc647015a305c49f803f11d6191432486f901de006c006801d03d207744a78005007a046c0888c7309fe06bc06c800900ae208c0388163197e0ac41d18cf080af01b40348057149a320c402406981da2a6a02bc01700ae01a2036c82d011e2052034c06d1009015e04280a70dc60fec02b8b7118422c6202bc45310b9009608280d1012900760568d2903d2005c0ee803d019a19ac343806900d61f6c042805700ee08c4074871d07f61bac012801c812300a40484077807a005c03581dd0fb615dc0f48069010a02b460b893f003601dc048c52107be1e6a03bcb731562099459c405d800a1b2202bc03d002e0334343806b03ba1f6c2bb81e900d20214056894f000a02440c480ab0d7a327444e888500ba08ec5a18a430092)) (q (ReplayFast.packedGroup 6 0x327c1b28a83071a0e3c03d8b0d003a0052015c001005e00f43bb803304d62a8c4be801b8aee03343408523000200f401783790eee005c01280310cd61a3c140804b017a0f4c1f385950056006a01ac2ad015d00be0f48025804a00040568029129e005c01b4007802e00cc0008b891656001c5ba4025804a0294014c03300d1009601280ef009e021401a80ad036e142c60b8925002e253c0008045005e2ef45d585d100522ecc053810d0dce1bac54687110e4a08042a08b1f012e089c5d2834f046d00be00b8001005d00960278085006a02b40db8519182e249400b894f000200f40298bbd178a2eac07f802900fa029c5d986e70dc62fb4028838d06ce00942f487f480a323bc02880b480a7013c00080ad129e00d400b8c17124a03fc017c05307be00ba029c0170002014c37386ed17da1b5c0178001007a15dc2e68c151781013e0568017129e00cc0008b2f0b9a2cc2019c033009e01b40ab8c13032a08841f6404f800200cc00e81dd002e0152019c0cd03ba005c000804f0cbe00cc658805580120112019c055104e0004056804f00c600cc0ee803d0b7e0a441bc4055819a209c00080ad009e018c01981dd007a1adc0a48378809f02b400280210182001401081dd008f002400b800100a900ce0ee80ad0caa00ca022c46f177e17145de403f80521b945f780a6807700040568495004100ce000803d015a0372010c0ad003a008401980cc8043215400e803b015a0524000803d00420b3455c4021807602b400e81490002008400c8ab88043008400e803f009d00ee010801d007a0b2c65681a5007600fe56882c6807702b4010801d03c232b400c880b058e00f417980d704762074628817f0fa2063c39a814f022500ce0008a1c804331cc00ec021015a007401981570972176c6814033807600cc056800104260f64010403b806612e401d802101621a5409087c0807700cc16d8020806700cc25c8ca7004100ce00e80cd0d1a008401985708043008400e403382ae13fc00e86810d1e17fc05680e709720004019841702960ae4090871b0a12138c065858d179207d201bca7d0b9a29ea017cbab0b9a2ea2012c0010c99008e1648855031e08c404080d7109d0076000870d015a00f4520864d0c421d2c694824d0771006e63e8796802300fc0fa4007810a15dc0484001819a00140008533008e00060028001000e214c42a8863034a006c4024007800200143438011004a033a000c0010cfa001c35e8005007a013427f800103ba1a1c056801d067a341c12489ed069e215200ec00103ba1a2c344867d0d0e017c02586bd000a00f402680ad03b62c6c4a5807f13da09c442a80670039001e0b1833b1932304c0ca4001801a0014000804f000e00040178023000a02cc05b80bb0f5e31cc0f085f118ba2b4418481a5100e2c4c55583150faa204c3ba83d7008a34aa017c023000a1be405b8c7306763172011c005009e068400280b3016e008c35e8c71007a0bcc6448c5d0682035c0c7817f03c2069440e880a80470014364800518e602dc491801d8696001458d803d034a202c01180648003001c00e8001005e019c02380b718b900be35e8005007a08d401b806080031af40d086890d0e00440568000803b001c00286870022007401281a1109a020405680b10306015a00ec0050d0e004400e802580de1b2200ec0050592214c00dc03d05e620740d3806a800f006c00680070d1207d4002801d0d9200143438011009e06a401282dd03c2077c0d081a51006205400184e7072a14043c38ad10dd21ce44034025815a0a6c108803d05e608ec0d282770ef2206a00ec0050d121a1c008805d00de00bc0d387e3004a0072017c755034200f41a1883d058210aa012c15701ae1bfc01d8110803b0044343806f000a0d040238c5d007e15c200dc00d0342001c34481f50d0e004405686bd0036000400681a50d7a00bc032401b80361af41a58211007a284c038401b8d7a011c002803d006e00743938c5c800f1a240fa80050d161a1c01e812b00b2001c00d82cb053e27043438005113a2034012804f0006066a00dc03d0342006c0968803005e1af440d865d0622069c3ec8003072a0eec3c386e90b8a1a92017c6890d0e004401e802f00b6205a00dc12b000a1a2c0d288150f4a006a038c1a500cb1af4002868b00362052003c0590d1207d4032800680d71f8c0bf80b0800f1a1c0028689002202b43648007001a0684000c00101b600f4167805b8bd22532000c005000100360028854800f1a1c09584690352001401e82f300d60134003889d00e6221400688f0800f016c0d0803d000a1b2441e8037142a2c6c003405b8616011c003c157000a04ac364868708d21a243458011169e2fcc02d8bf700ce2804003405b807a315404c805a80d71a1c234885c80cb1a1c02c8011007a02b4095812f0b9a27ac132826f1679016e09585cd01a5016609586890d0e02b4008803d00b60164097806a80b3016c03281570d0e04ac234800500e205dc25b8355113a016442e407180b60194344807103e901ce03a803c80e31a1c0958469000a00f4038807300eb0a9444e407380e20d3c0408687025611a43448c4117e601740338abd10b901c63448687170d0196343812b00b611a40028689007a010410789af107e212424e82cf0bd20d3c5d18067109a) (q (ReplayFast.packedGroup 5 0xa64188865d034e1f8c2c08007099e138442f82a1094e25942f18be700061b240004009801a0da40068009109e068441b8a1501010026118800c800f1604530817f00722142000c0010d2d000e42e885f13162182000c015001204ac0b9800f03d200240368017000a008c07780150066000405680030076001c03182071712293c5958a7716da15dc00f808503fe2dfc0e94007800a000c01d806d0312005c01180150066000401e80271712293c5958b6d00222a2406b85588007003c0f4806d002e00140118015000200f4056801300c60cdc0108003019a009c3358a77000e2fe400583a70235004e004812b00da062400b8005004600540198001007a02b400982071712293c59580111512035c494880b100e08ec0fe81ce8027003c0f4800900da00140118001007a02b4010862304261acc00980cd0cd6287414f84c50536001c53b400f801e001401e8019004e011a00cc0090256006a007c00900da001401e80ad003a00ec010833d019a27f414f8231008500260368005000202b4004801d0042018c06680190049002e02285bd01b22832004c06d000202b40058063002e001401180ef006600f4004802717122cac4f28ab90292113c02381e9000629dc042803f16ea033429e84610dea11740628bf8801301b400080ad0016018c00b8005004600545688c6317ce05cc007871b017e036409d802b0052002408583550e7900ae011806d18c6002c0568be7002e00540b9800f0e36000403180d903d2000c21f811a8017002c002803d009a01b40c48017000a008c00a803300021d545c48a4f16562db41a080d7151200460448048801f00cc0568d2f0022052a005c0cd000a00f4026806d002e008c056800115721dc45a28d33005628845f3800b001d00ae0008ab9007a02b43b88b45002e2e2443e863d0b960472012c9fd0ded008e3f180ff0046005400081031459008e37c801502e61be4002820f02ae02b401284b31a5e04840114025800a083c37c8015194d006e0b98015800a03c40028025002a00bc0188001007a02b408480bb01660b9c09081230e360ee463981390bc601e452f89af108211540204015805e00940188005000200f43bb8379192e005408480b30036031c639401b805e000401e8025002a043c56380bb02121ddc1bc8c97000a23444d78470802b00540028034802b000401e802f0eee005c01980151656279457e801b1711005600b802f000200f400a8b0f04d62b3200ac00500560c1c0178001153200944ce803315b600f43bb8379192e005c018866b0d1e1a04140804b017a0f4c1f283e7158e2c1c0168521010e1e543cb83fb17da) (ReplayFast.packedGroup 1 0x340008231109d0006002800110a6003416481a715a21f8a000c00d06d20014006800910c631440d088370fa21dfc3e787430c3e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21240 : (runProg 6 (evenMask 217) (s21240,get4 s21240 0) p21240).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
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
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4125 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4127 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 57] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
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
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h20 h22 h24 h56 h64 h78 h81 h84 h88 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u17 := (R (R (R (R Z4125 u14 14) u20 20) u78 78) u84 84)
  have u33 := (R (R (R (R Z4127 u14 14) u20 20) u78 78) u84 84)
  have u97 := (R (R (R (R Z4128 u14 14) u20 20) u78 78) u84 84)
  have u86 := (R (R (R (R (R Z5073 u14 14) u20 20) u22 22) u78 78) u84 84)
  have u29 := (R (R (R (R (R Z5077 u14 14) u20 20) u78 78) u84 84) u93 93)
  have u48 := (R (R (R (R (R Z5083 u14 14) u20 20) u78 78) u84 84) u112 112)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have good : Claims4 f s21240 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4859,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u24 Z1151 24),Z6620,(R u24 Z1151 24),(R u24 Z1151 24)⟩,(R Z2020 u47 47),Z2985⟩,⟨⟨Z194,(R (R Z5125 u14 14) u78 78),Z194,Z194⟩,⟨Z1340,Z7071,Z1340,Z1340⟩,(R u107 Z2228 107),Z3191⟩,⟨⟨(R u24 Z369 24),Z5522,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1558,(R Z7460 u64 64),Z1558,Z1558⟩,(R (R u48 (R Z2456 u47 47) 48) u64 64),Z3488⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z6300,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R u107 Z1818 107),(R Z7761 u92 92),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u113 Z2712 113),Z3735⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4940 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1189,Z6704,Z1189,Z1189⟩,(R u56 Z2052 56),(R u107 Z3028 107)⟩,⟨⟨(R u65 Z239 65),(R (R Z5156 u14 14) u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1369,Z7225,Z1369,Z1369⟩,(R u43 Z2245 43),(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R u65 Z437 65),Z5972,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u29 Z1588 29),(R Z7578 u92 92),(R u29 Z1588 29),(R u29 Z1588 29)⟩,(R u49 Z2528 49),Z3546⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z6352,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1867,Z7810,Z1867,Z1867⟩,(R u86 Z2779 86),Z3826⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5064 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1283,Z6812,Z1283,Z1283⟩,(R (R Z2099 u112 112) u120 120),(R Z3078 u64 64)⟩,⟨⟨Z320,(R (R Z5181 u14 14) u78 78),Z320,Z320⟩,⟨Z1414,Z7276,Z1414,Z1414⟩,(R u45 Z2309 45),Z3297⟩,⟨⟨Z501,Z6052,Z501,Z501⟩,⟨(R Z1620 u93 93),(R Z7694 u92 92),(R Z1620 u93 93),(R Z1620 u93 93)⟩,(R u49 Z2579 49),Z3589⟩,⟨⟨Z979,Z6444,Z979,Z979⟩,⟨(R u45 Z1892 45),(R Z7848 u64 64),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2839,Z3874⟩⟩,⟨⟨⟨Z141,(R (R (R (R Z5086 u14 14) u20 20) u78 78) u84 84),Z141,Z141⟩,⟨Z1315,(R Z6873 u64 64),Z1315,Z1315⟩,Z2199,(R u109 Z3137 109)⟩,⟨⟨Z346,Z5256,Z346,Z346⟩,⟨(R u29 Z1474 29),Z7436,(R u29 Z1474 29),(R u29 Z1474 29)⟩,(R u109 Z2327 109),Z3357⟩,⟨⟨(R u107 Z556 107),Z6136,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1731,(R Z7733 u92 92),Z1731,Z1731⟩,(R Z2652 u20 20),Z3652⟩,⟨⟨(R u86 Z1128 86),(R Z6562 u92 92),(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z1967,Z2942,(R (R Z4751 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4908 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u24 Z1155 24),Z6648,(R u24 Z1155 24),(R u24 Z1155 24)⟩,Z2032,Z2989⟩,⟨⟨(R u1 Z206 1),(R (R Z5130 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1350,(R (R Z7136 u64 64) u92 92),Z1350,Z1350⟩,(R u107 Z2233 107),Z3199⟩,⟨⟨Z380,Z5595,Z380,Z380⟩,⟨Z1572,Z7477,Z1572,Z1572⟩,(R u49 Z2499 49),Z3495⟩,⟨⟨Z724,(R Z6312 u92 92),Z724,Z724⟩,⟨(R u107 Z1830 107),(R (R Z7765 u64 64) u92 92),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u113 Z2719 113),Z3759⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4967,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1193,(R Z6721 u92 92),Z1193,Z1193⟩,(R u48 Z2060 48),(R u107 Z3037 107)⟩,⟨⟨(R Z269 u14 14),(R (R Z5162 u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1382,Z7244,Z1382,Z1382⟩,(R u48 (R u43 Z2249 43) 48),Z3239⟩,⟨⟨Z455,Z6000,Z455,Z455⟩,⟨Z1597,(R Z7595 u92 92),Z1597,Z1597⟩,(R u49 Z2532 49),Z3563⟩,⟨⟨Z883,Z6380,Z883,Z883⟩,⟨Z1876,(R Z7826 u64 64),Z1876,Z1876⟩,(R u56 Z2795 56),Z3843⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5070 u14 14) u78 78),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1301 u81 81) u93 93),(R Z6840 u92 92),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,(R u109 (R u107 Z2129 107) 109),Z3095⟩,⟨⟨Z324,(R (R Z5192 u14 14) u78 78),Z324,Z324⟩,⟨Z1420,Z7285,Z1420,Z1420⟩,(R u109 Z2314 109),(R (R Z3315 u112 112) u120 120)⟩,⟨⟨(R Z508 u78 78),Z6072,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1625,Z7703,Z1625,Z1625⟩,(R u113 Z2602 113),Z3598⟩,⟨⟨(R (R Z984 u81 81) u84 84),Z6502,(R (R Z984 u81 81) u84 84),(R (R Z984 u81 81) u84 84)⟩,(R u109 Z1925 109),(R u56 (R u24 Z2850 24) 56),Z3879⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5105 u14 14) u78 78),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1320,Z6935,Z1320,Z1320⟩,Z2204,(R Z3153 u93 93)⟩,⟨⟨Z350,(R (R Z5327 u20 20) u84 84),Z350,Z350⟩,⟨(R u29 Z1481 29),Z7440,(R u29 Z1481 29),(R u29 Z1481 29)⟩,(R u48 (R u45 Z2331 45) 48),Z3376⟩,⟨⟨(R u16 Z576 16),Z6152,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R Z1756 u33 33),(R Z7744 u92 92),(R Z1756 u33 33),(R Z1756 u33 33)⟩,(R (R Z2676 u84 84) u120 120),Z3680⟩,⟨⟨(R u86 Z1138 86),Z6572,(R u86 Z1138 86),(R u86 Z1138 86)⟩,Z1981,Z2962,(R (R Z4756 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4913 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1160,(R Z6672 u64 64),Z1160,Z1160⟩,Z2041,Z2995⟩,⟨⟨(R u65 Z221 65),(R (R Z5136 u14 14) u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1354 u92 92),(R Z7192 u92 92),(R Z1354 u92 92),(R Z1354 u92 92)⟩,(R u107 Z2237 107),Z3204⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z5754,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨(R u29 Z1576 29),(R Z7488 u64 64),(R u29 Z1576 29),(R u29 Z1576 29)⟩,(R u113 Z2511 113),Z3501⟩,⟨⟨(R Z773 u80 80),Z6328,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1850,(R Z7781 u64 64),Z1850,Z1850⟩,Z2734,Z3763⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4992,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u56 (R u24 Z1210 24) 56),Z6751,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,(R u48 Z2067 48),(R u107 Z3045 107)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R (R Z5166 u14 14) u78 78),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨Z1399,(R Z7250 u92 92),Z1399,Z1399⟩,(R u107 Z2271 107),Z3255⟩,⟨⟨Z483,Z6012,Z483,Z483⟩,⟨Z1606,(R Z7629 u64 64),Z1606,Z1606⟩,(R u113 Z2552 113),Z3572⟩,⟨⟨(R (R Z907 u17 17) u20 20),Z6396,(R (R Z907 u17 17) u20 20),(R (R Z907 u17 17) u20 20)⟩,⟨Z1882,Z7837,Z1882,Z1882⟩,Z2828,Z3858⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R (R Z5075 u14 14) u20 20) u78 78) u84 84),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1306 u81 81) u93 93),Z6850,(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,Z2173,(R Z3102 u92 92)⟩,⟨⟨Z331,Z5223,Z331,Z331⟩,⟨Z1429,(R Z7292 u64 64),Z1429,Z1429⟩,(R u109 Z2319 109),Z3320⟩,⟨⟨(R u43 Z522 43),Z6088,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u24 Z1636 24),Z7716,(R u24 Z1636 24),(R u24 Z1636 24)⟩,(R u113 Z2612 113),Z3606⟩,⟨⟨Z1042,Z6520,Z1042,Z1042⟩,(R Z1939 u97 97),(R u56 (R u24 Z2859 24) 56),Z3883⟩⟩,⟨⟨⟨Z176,(R (R Z5114 u14 14) u78 78),Z176,Z176⟩,⟨Z1325,(R Z6996 u92 92),Z1325,Z1325⟩,(R u43 Z2212 43),Z3176⟩,⟨⟨Z354,(R (R Z5342 u20 20) u84 84),Z354,Z354⟩,⟨(R u29 Z1492 29),(R Z7444 u92 92),(R u29 Z1492 29),(R u29 Z1492 29)⟩,(R u45 Z2337 45),Z3388⟩,⟨⟨Z606,(R Z6168 u64 64),Z606,Z606⟩,⟨Z1772,(R Z7750 u92 92),Z1772,Z1772⟩,(R (R Z2680 u84 84) u120 120),Z3686⟩,⟨⟨(R (R u86 Z1142 86) u88 88),Z6588,(R (R u86 Z1142 86) u88 88),(R (R u86 Z1142 86) u88 88)⟩,Z1988,Z2971,(R (R Z4761 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4919 u14 14) u78 78),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1185,(R Z6688 u64 64),Z1185,Z1185⟩,Z2047,Z2999⟩,⟨⟨(R u65 Z231 65),(R (R Z5150 u14 14) u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1360,(R Z7201 u64 64),Z1360,Z1360⟩,(R u107 Z2241 107),Z3208⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5860,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u29 Z1584 29),(R Z7524 u92 92),(R u29 Z1584 29),(R u29 Z1584 29)⟩,Z2522,Z3519⟩,⟨⟨(R u16 Z782 16),Z6342,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1862,(R Z7795 u64 64),Z1862,Z1862⟩,(R u86 Z2769 86),Z3814⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5059 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1254,Z6782,Z1254,Z1254⟩,Z2079,(R Z3074 u64 64)⟩,⟨⟨Z286,(R (R Z5172 u14 14) u78 78),Z286,Z286⟩,⟨(R Z1408 u92 92),(R (R Z7256 u64 64) u92 92),(R Z1408 u92 92),(R Z1408 u92 92)⟩,(R u107 Z2278 107),Z3262⟩,⟨⟨Z489,(R Z6028 u64 64),Z489,Z489⟩,⟨Z1616,(R Z7690 u92 92),Z1616,Z1616⟩,(R u113 Z2556 113),Z3579⟩,⟨⟨(R (R Z957 u17 17) u20 20),Z6424,(R (R Z957 u17 17) u20 20),(R (R Z957 u17 17) u20 20)⟩,⟨Z1887,Z7843,Z1887,Z1887⟩,(R Z2835 u120 120),Z3863⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5080 u14 14) u20 20) u78 78) u84 84),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1310,Z6869,Z1310,Z1310⟩,Z2178,(R u45 Z3108 45)⟩,⟨⟨Z335,Z5240,Z335,Z335⟩,⟨(R Z1439 u20 20),Z7421,(R Z1439 u20 20),(R Z1439 u20 20)⟩,(R u109 Z2323 109),Z3337⟩,⟨⟨(R u107 Z547 107),Z6112,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z7728,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,(R u113 Z2617 113),Z3635⟩,⟨⟨(R u86 Z1078 86),(R Z6532 u64 64),(R u86 Z1078 86),(R u86 Z1078 86)⟩,Z1956,(R u113 Z2921 113),(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨Z185,(R (R Z5119 u14 14) u78 78),Z185,Z185⟩,⟨Z1329,(R Z7008 u64 64),Z1329,Z1329⟩,(R u43 Z2224 43),(R Z3182 u64 64)⟩,⟨⟨(R u24 Z363 24),(R (R Z5374 u20 20) u84 84),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u29 Z1526 29),(R Z7449 u92 92),(R u29 Z1526 29),(R u29 Z1526 29)⟩,(R (R Z2381 u78 78) u112 112),Z3460⟩,⟨⟨(R Z615 u92 92),Z6216,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R Z1781 u97 97),(R Z7755 u92 92),(R Z1781 u97 97),(R Z1781 u97 97)⟩,(R u49 Z2694 49),Z3713⟩,⟨⟨(R (R u86 Z1147 86) u88 88),(R Z6600 u64 64),(R (R u86 Z1147 86) u88 88),(R (R u86 Z1147 86) u88 88)⟩,Z1994,Z2976,(R (R Z4767 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4904 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u24 Z1152 24),(R Z6628 u64 64),(R u24 Z1152 24),(R u24 Z1152 24)⟩,(R Z2021 u47 47),Z2986⟩,⟨⟨(R u1 Z195 1),(R (R Z5126 u14 14) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1341,(R Z7081 u64 64),Z1341,Z1341⟩,(R u107 Z2229 107),Z3193⟩,⟨⟨(R u24 (R u16 Z370 16) 24),Z5529,(R u24 (R u16 Z370 16) 24),(R u24 (R u16 Z370 16) 24)⟩,⟨(R u86 Z1560 86),Z7466,(R u86 Z1560 86),(R u86 Z1560 86)⟩,(R u49 Z2490 49),Z3489⟩,⟨⟨(R u109 Z657 109),Z6306,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u107 Z1819 107),(R (R Z7762 u64 64) u92 92),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u113 Z2713 113),Z3737⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4942 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1190,(R Z6708 u64 64),Z1190,Z1190⟩,(R u48 Z2054 48),(R u107 Z3031 107)⟩,⟨⟨Z244,(R (R Z5157 u14 14) u78 78),Z244,Z244⟩,⟨Z1371,(R Z7226 u64 64),Z1371,Z1371⟩,(R u43 Z2246 43),(R (R Z3234 u47 47) u64 64)⟩,⟨⟨(R u65 Z440 65),Z5976,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1589,Z7586,Z1589,Z1589⟩,(R u49 Z2529 49),Z3547⟩,⟨⟨(R u48 (R u16 Z795 16) 48),Z6368,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1869,Z7813,Z1869,Z1869⟩,(R u86 Z2780 86),Z3829⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5065 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1284,(R Z6829 u92 92),Z1284,Z1284⟩,(R (R Z2100 u112 112) u120 120),Z3080⟩,⟨⟨Z321,(R (R Z5182 u14 14) u78 78),Z321,Z321⟩,⟨Z1416,(R Z7277 u64 64),Z1416,Z1416⟩,(R u45 Z2311 45),Z3303⟩,⟨⟨Z505,Z6060,Z505,Z505⟩,⟨(R Z1621 u93 93),(R Z7695 u92 92),(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u49 Z2588 49),Z3591⟩,⟨⟨Z980,(R Z6448 u64 64),Z980,Z980⟩,⟨(R u45 Z1899 45),(R Z7850 u64 64),(R u45 Z1899 45),(R u45 Z1899 45)⟩,(R u56 Z2841 56),Z3875⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R (R Z5087 u14 14) u20 20) u78 78) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1316,Z6906,Z1316,Z1316⟩,Z2201,(R u109 Z3139 109)⟩,⟨⟨Z347,Z5257,Z347,Z347⟩,⟨(R u29 Z1475 29),Z7437,(R u29 Z1475 29),(R u29 Z1475 29)⟩,(R u109 Z2328 109),Z3372⟩,⟨⟨(R u107 Z557 107),Z6140,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1742,(R Z7739 u92 92),Z1742,Z1742⟩,Z2662,Z3654⟩,⟨⟨(R u86 Z1129 86),(R Z6564 u92 92),(R u86 Z1129 86),(R u86 Z1129 86)⟩,Z1970,Z2946,(R (R (R (R Z4752 u14 14) u20 20) u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z4909 u14 14) u78 78),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u24 Z1156 24),(R Z6652 u64 64),(R u24 Z1156 24),(R u24 Z1156 24)⟩,Z2034,Z2991⟩,⟨⟨(R u1 Z207 1),(R (R Z5131 u14 14) u78 78),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1351,(R Z7144 u64 64),Z1351,Z1351⟩,(R u107 Z2234 107),Z3200⟩,⟨⟨Z383,Z5614,Z383,Z383⟩,⟨(R u29 Z1573 29),(R Z7478 u64 64),(R u29 Z1573 29),(R u29 Z1573 29)⟩,(R u113 Z2506 113),Z3496⟩,⟨⟨(R Z750 u47 47),Z6316,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨(R Z1833 u97 97),(R (R Z7767 u64 64) u92 92),(R Z1833 u97 97),(R Z1833 u97 97)⟩,(R u113 Z2720 113),Z3760⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4979,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1194,Z6725,Z1194,Z1194⟩,(R u56 Z2061 56),(R u107 Z3041 107)⟩,⟨⟨(R Z270 u22 22),(R (R Z5163 u14 14) u78 78),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1383,Z7246,Z1383,Z1383⟩,(R u43 Z2250 43),Z3241⟩,⟨⟨Z459,Z6005,Z459,Z459⟩,⟨Z1603,(R (R Z7596 u64 64) u92 92),Z1603,Z1603⟩,(R u113 Z2549 113),Z3564⟩,⟨⟨(R (R (R Z904 u17 17) u20 20) u22 22),Z6384,(R (R (R Z904 u17 17) u20 20) u22 22),(R (R (R Z904 u17 17) u20 20) u22 22)⟩,⟨Z1877,(R Z7829 u64 64),Z1877,Z1877⟩,(R u56 Z2796 56),Z3845⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5071 u14 14) u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z6842 u92 92),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,(R u109 (R u107 Z2140 107) 109),Z3099⟩,⟨⟨Z328,(R (R Z5206 u20 20) u84 84),Z328,Z328⟩,⟨Z1423,Z7288,Z1423,Z1423⟩,(R u109 Z2315 109),(R (R Z3316 u112 112) u120 120)⟩,⟨⟨(R Z510 u78 78),Z6076,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u24 Z1627 24),(R Z7704 u64 64),(R u24 Z1627 24),(R u24 Z1627 24)⟩,(R u113 Z2603 113),Z3599⟩,⟨⟨(R (R Z985 u81 81) u84 84),Z6504,(R (R Z985 u81 81) u84 84),(R (R Z985 u81 81) u84 84)⟩,(R u109 Z1930 109),(R u56 Z2852 56),Z3880⟩⟩,⟨⟨⟨(R Z167 u20 20),(R (R Z5106 u14 14) u78 78),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1321,Z6944,Z1321,Z1321⟩,Z2205,Z3158⟩,⟨⟨Z351,(R (R Z5330 u20 20) u84 84),Z351,Z351⟩,⟨(R u29 Z1487 29),Z7441,(R u29 Z1487 29),(R u29 Z1487 29)⟩,(R u48 (R u45 Z2332 45) 48),Z3378⟩,⟨⟨(R u16 Z577 16),Z6156,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1768,(R Z7746 u92 92),Z1768,Z1768⟩,(R (R Z2677 u84 84) u120 120),Z3682⟩,⟨⟨(R u86 Z1139 86),Z6576,(R u86 Z1139 86),(R u86 Z1139 86)⟩,Z1982,Z2965,(R (R Z4758 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4914 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1161,Z6676,Z1161,Z1161⟩,Z2043,Z2996⟩,⟨⟨(R u65 Z225 65),(R (R Z5137 u14 14) u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1355 u92 92),Z7194,(R Z1355 u92 92),(R Z1355 u92 92)⟩,(R u107 Z2238 107),Z3205⟩,⟨⟨(R Z401 u80 80),Z5789,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1579,(R Z7512 u92 92),Z1579,Z1579⟩,(R u113 Z2512 113),Z3503⟩,⟨⟨(R Z774 u80 80),Z6332,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1853,(R Z7786 u64 64),Z1853,Z1853⟩,(R u56 Z2748 56),Z3794⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4999,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u56 (R u24 Z1211 24) 56),Z6753,(R u56 (R u24 Z1211 24) 56),(R u56 (R u24 Z1211 24) 56)⟩,(R u56 Z2068 56),Z3052⟩,⟨⟨(R u86 Z276 86),(R (R Z5169 u14 14) u78 78),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1400,(R Z7251 u92 92),Z1400,Z1400⟩,(R u107 Z2272 107),Z3258⟩,⟨⟨(R Z484 u14 14),Z6016,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1607,(R Z7631 u64 64),Z1607,Z1607⟩,(R u113 Z2553 113),Z3574⟩,⟨⟨(R u86 Z926 86),(R Z6400 u64 64),(R u86 Z926 86),(R u86 Z926 86)⟩,⟨Z1884,(R Z7839 u64 64),Z1884,Z1884⟩,Z2831,Z3859⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5076 u14 14) u20 20) u78 78) u84 84),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1307,(R Z6855 u64 64),Z1307,Z1307⟩,Z2175,(R Z3103 u92 92)⟩,⟨⟨Z332,Z5225,Z332,Z332⟩,⟨Z1432,Z7400,Z1432,Z1432⟩,(R u109 Z2320 109),Z3322⟩,⟨⟨(R u43 Z531 43),Z6092,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u24 (R u16 Z1639 16) 24),Z7721,(R u24 (R u16 Z1639 16) 24),(R u24 (R u16 Z1639 16) 24)⟩,(R u113 Z2613 113),Z3613⟩,⟨⟨(R (R Z1065 u17 17) u22 22),Z6524,(R (R Z1065 u17 17) u22 22),(R (R Z1065 u17 17) u22 22)⟩,Z1943,(R (R u56 Z2861 56) u64 64),Z3884⟩⟩,⟨⟨⟨Z178,(R (R Z5115 u14 14) u78 78),Z178,Z178⟩,⟨Z1326,(R Z6997 u92 92),Z1326,Z1326⟩,(R u43 Z2213 43),Z3177⟩,⟨⟨(R u24 Z356 24),(R (R Z5349 u20 20) u84 84),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨Z1519,(R Z7445 u92 92),Z1519,Z1519⟩,(R u109 Z2360 109),Z3412⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z6176,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1774,(R Z7752 u92 92),Z1774,Z1774⟩,Z2681,Z3707⟩,⟨⟨(R (R u86 Z1143 86) u88 88),Z6592,(R (R u86 Z1143 86) u88 88),(R (R u86 Z1143 86) u88 88)⟩,Z1991,Z2972,(R (R Z4762 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4920 u14 14) u78 78),Z35,Z35⟩,⟨Z1186,Z6692,Z1186,Z1186⟩,Z2048,(R u43 Z3005 43)⟩,⟨⟨(R u65 Z232 65),(R (R Z5151 u14 14) u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1362,(R Z7205 u92 92),Z1362,Z1362⟩,Z2242,Z3209⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z5956,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u29 Z1585 29),(R (R Z7530 u64 64) u92 92),(R u29 Z1585 29),(R u29 Z1585 29)⟩,(R u49 Z2525 49),Z3521⟩,⟨⟨(R u16 Z783 16),Z6344,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1863,(R Z7796 u64 64),Z1863,Z1863⟩,(R u86 Z2770 86),Z3816⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5060 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u29 Z1255 29),Z6787,(R u29 Z1255 29),(R u29 Z1255 29)⟩,Z2082,(R Z3075 u64 64)⟩,⟨⟨(R u86 Z289 86),(R (R Z5175 u14 14) u78 78),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z1409 u92 92),(R Z7264 u64 64),(R Z1409 u92 92),(R Z1409 u92 92)⟩,(R u45 Z2299 45),Z3263⟩,⟨⟨Z495,Z6032,Z495,Z495⟩,⟨Z1617,(R Z7691 u92 92),Z1617,Z1617⟩,(R u113 Z2557 113),Z3582⟩,⟨⟨(R (R Z958 u17 17) u20 20),Z6428,(R (R Z958 u17 17) u20 20),(R (R Z958 u17 17) u20 20)⟩,⟨Z1888,Z7844,Z1888,Z1888⟩,(R Z2836 u120 120),Z3866⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5081 u14 14) u20 20) u78 78) u84 84),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1311,Z6870,Z1311,Z1311⟩,Z2195,(R u45 (R u29 Z3115 29) 45)⟩,⟨⟨Z336,Z5248,Z336,Z336⟩,⟨(R u29 Z1467 29),(R Z7422 u64 64),(R u29 Z1467 29),(R u29 Z1467 29)⟩,(R u109 Z2324 109),Z3341⟩,⟨⟨(R u107 Z548 107),Z6116,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1673 u88 88) u92 92),Z7730,(R (R Z1673 u88 88) u92 92),(R (R Z1673 u88 88) u92 92)⟩,Z2626,Z3637⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R Z6538 u92 92),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,Z1959,(R u113 Z2928 113),Z4734⟩⟩,⟨⟨⟨Z189,(R (R Z5120 u14 14) u78 78),Z189,Z189⟩,⟨Z1330,(R Z7030 u64 64),Z1330,Z1330⟩,(R (R u43 Z2225 43) u47 47),(R Z3184 u64 64)⟩,⟨⟨(R u24 Z365 24),(R (R Z5376 u20 20) u84 84),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1532,(R Z7451 u92 92),Z1532,Z1532⟩,(R u109 (R u107 Z2419 107) 109),Z3462⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z6220,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R Z1782 u97 97),(R Z7757 u92 92),(R Z1782 u97 97),(R Z1782 u97 97)⟩,(R u49 Z2699 49),Z3716⟩,⟨⟨Z1148,Z6604,Z1148,Z1148⟩,Z1995,Z2978,(R (R Z4768 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R (R Z4905 u14 14) u20 20) u78 78) u84 84),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u24 Z1153 24),Z6640,(R u24 Z1153 24),(R u24 Z1153 24)⟩,Z2028,Z2987⟩,⟨⟨(R u1 Z200 1),(R (R Z5128 u14 14) u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1342,(R Z7118 u92 92),Z1342,Z1342⟩,(R u107 Z2230 107),Z3195⟩,⟨⟨(R u24 Z372 24),Z5584,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u86 Z1563 86),(R Z7467 u64 64),(R u86 Z1563 86),(R u86 Z1563 86)⟩,(R u49 Z2491 49),Z3491⟩,⟨⟨(R u109 Z659 109),Z6308,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u107 Z1827 107),(R Z7763 u92 92),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u113 Z2714 113),Z3756⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4949 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1191,(R Z6712 u64 64),Z1191,Z1191⟩,(R u56 Z2055 56),(R u107 Z3033 107)⟩,⟨⟨Z247,(R (R Z5158 u14 14) u78 78),Z247,Z247⟩,⟨Z1377,(R Z7238 u92 92),Z1377,Z1377⟩,(R u48 (R u43 Z2247 43) 48),(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R u65 Z446 65),Z5980,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1591,(R Z7590 u92 92),Z1591,Z1591⟩,(R u49 Z2530 49),Z3550⟩,⟨⟨(R u48 (R u16 Z796 16) 48),Z6372,(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1873,(R Z7814 u64 64),Z1873,Z1873⟩,(R Z2781 u120 120),Z3830⟩⟩,⟨⟨⟨Z87,(R (R Z5066 u14 14) u78 78),Z87,Z87⟩,⟨Z1290,Z6833,Z1290,Z1290⟩,(R (R Z2101 u112 112) u120 120),Z3083⟩,⟨⟨Z322,(R (R Z5190 u14 14) u78 78),Z322,Z322⟩,⟨Z1417,Z7281,Z1417,Z1417⟩,(R (R u45 Z2312 45) u47 47),(R (R Z3311 u112 112) u120 120)⟩,⟨⟨(R Z506 u78 78),(R Z6064 u92 92),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R Z1622 u93 93),(R (R Z7696 u64 64) u92 92),(R Z1622 u93 93),(R Z1622 u93 93)⟩,(R u49 Z2590 49),Z3595⟩,⟨⟨Z982,(R Z6494 u92 92),Z982,Z982⟩,⟨(R u109 Z1918 109),(R Z7851 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R u56 (R u24 Z2844 24) 56),Z3876⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5102 u14 14) u78 78),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1317,(R Z6907 u92 92),Z1317,Z1317⟩,Z2202,(R u109 Z3143 109)⟩,⟨⟨Z348,Z5276,Z348,Z348⟩,⟨(R u29 Z1477 29),Z7438,(R u29 Z1477 29),(R u29 Z1477 29)⟩,Z2329,Z3373⟩,⟨⟨(R u107 Z558 107),Z6144,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1754 u33 33),(R (R Z7740 u64 64) u92 92),(R Z1754 u33 33),(R Z1754 u33 33)⟩,Z2668,Z3671⟩,⟨⟨(R u86 Z1130 86),(R (R Z6566 u64 64) u92 92),(R u86 Z1130 86),(R u86 Z1130 86)⟩,Z1973,Z2958,(R (R Z4754 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4911 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u24 Z1157 24),Z6660,(R u24 Z1157 24),(R u24 Z1157 24)⟩,Z2035,Z2993⟩,⟨⟨(R u1 Z211 1),(R (R Z5132 u14 14) u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1352,(R Z7169 u64 64),Z1352,Z1352⟩,(R u107 Z2235 107),Z3202⟩,⟨⟨Z386,Z5669,Z386,Z386⟩,⟨(R u29 Z1574 29),(R Z7482 u64 64),(R u29 Z1574 29),(R u29 Z1574 29)⟩,(R u113 Z2507 113),Z3498⟩,⟨⟨Z767,Z6318,Z767,Z767⟩,⟨Z1837,(R (R Z7768 u64 64) u92 92),Z1837,Z1837⟩,(R u113 Z2726 113),Z3761⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4981,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1196 u88 88),(R Z6730 u64 64),(R Z1196 u88 88),(R Z1196 u88 88)⟩,(R u56 (R u48 Z2063 48) 56),(R u107 Z3042 107)⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R (R Z5164 u14 14) u78 78),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1397,(R Z7247 u64 64),Z1397,Z1397⟩,(R u43 Z2252 43),Z3246⟩,⟨⟨Z475,Z6006,Z475,Z475⟩,⟨Z1604,(R Z7604 u64 64),Z1604,Z1604⟩,(R u113 Z2550 113),Z3566⟩,⟨⟨(R (R (R Z905 u17 17) u20 20) u22 22),Z6388,(R (R (R Z905 u17 17) u20 20) u22 22),(R (R (R Z905 u17 17) u20 20) u22 22)⟩,⟨Z1879,Z7833,Z1879,Z1879⟩,(R u56 Z2797 56),Z3847⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z5072 u14 14) u78 78),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1304 u81 81),(R Z6846 u92 92),(R Z1304 u81 81),(R Z1304 u81 81)⟩,(R u109 (R u107 Z2141 107) 109),(R Z3100 u92 92)⟩,⟨⟨Z329,(R (R Z5207 u20 20) u84 84),Z329,Z329⟩,⟨Z1425,(R Z7289 u64 64),Z1425,Z1425⟩,(R u109 Z2316 109),Z3318⟩,⟨⟨(R Z511 u78 78),Z6080,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u24 Z1630 24),Z7707,(R u24 Z1630 24),(R u24 Z1630 24)⟩,(R u113 Z2604 113),Z3601⟩,⟨⟨(R (R Z986 u81 81) u84 84),Z6508,(R (R Z986 u81 81) u84 84),(R (R Z986 u81 81) u84 84)⟩,(R u109 Z1931 109),(R u56 (R u24 Z2853 24) 56),Z3881⟩⟩,⟨⟨⟨Z172,(R (R Z5109 u14 14) u78 78),Z172,Z172⟩,⟨Z1322,(R Z6982 u92 92),Z1322,Z1322⟩,Z2206,Z3163⟩,⟨⟨Z352,(R (R Z5333 u20 20) u84 84),Z352,Z352⟩,⟨(R u29 Z1488 29),Z7442,(R u29 Z1488 29),(R u29 Z1488 29)⟩,(R u45 Z2334 45),Z3380⟩,⟨⟨(R u16 Z582 16),Z6160,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1770,(R (R Z7747 u64 64) u92 92),Z1770,Z1770⟩,(R Z2678 u84 84),Z3683⟩,⟨⟨(R u86 Z1140 86),Z6580,(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z1984,Z2968,(R (R Z4759 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4915 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1162,Z6680,Z1162,Z1162⟩,Z2044,Z2997⟩,⟨⟨(R u65 Z226 65),(R (R Z5148 u14 14) u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1356 u92 92),Z7196,(R Z1356 u92 92),(R Z1356 u92 92)⟩,(R u107 Z2239 107),Z3206⟩,⟨⟨(R Z402 u88 88),Z5825,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1581,(R Z7521 u64 64),Z1581,Z1581⟩,(R u113 Z2515 113),Z3505⟩,⟨⟨(R Z775 u80 80),Z6336,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1856,(R Z7790 u64 64),Z1856,Z1856⟩,(R Z2759 u22 22),Z3810⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5018,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u56 (R u24 Z1221 24) 56),Z6758,(R u56 (R u24 Z1221 24) 56),(R u56 (R u24 Z1221 24) 56)⟩,(R u56 (R u48 Z2069 48) 56),Z3067⟩,⟨⟨Z277,(R (R Z5170 u14 14) u78 78),Z277,Z277⟩,⟨Z1401,(R Z7253 u92 92),Z1401,Z1401⟩,(R u107 Z2276 107),Z3260⟩,⟨⟨(R Z485 u14 14),Z6020,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨Z1608,(R Z7688 u92 92),Z1608,Z1608⟩,(R u113 Z2554 113),Z3575⟩,⟨⟨(R u86 Z927 86),Z6416,(R u86 Z927 86),(R u86 Z927 86)⟩,⟨Z1885,(R Z7841 u64 64),Z1885,Z1885⟩,Z2833,Z3860⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R (R Z5078 u14 14) u20 20) u78 78) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1308,Z6857,Z1308,Z1308⟩,Z2176,(R Z3104 u92 92)⟩,⟨⟨Z333,Z5235,Z333,Z333⟩,⟨(R Z1434 u20 20),Z7412,(R Z1434 u20 20),(R Z1434 u20 20)⟩,(R u109 Z2321 109),Z3324⟩,⟨⟨(R u107 Z542 107),Z6096,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u24 (R u16 Z1642 16) 24),Z7725,(R u24 (R u16 Z1642 16) 24),(R u24 (R u16 Z1642 16) 24)⟩,(R u113 Z2614 113),Z3620⟩,⟨⟨(R u86 Z1071 86),Z6526,(R u86 Z1071 86),(R u86 Z1071 86)⟩,Z1950,Z2893,Z3885⟩⟩,⟨⟨⟨Z180,(R (R Z5117 u14 14) u78 78),Z180,Z180⟩,⟨Z1327,(R Z6999 u92 92),Z1327,Z1327⟩,(R u43 Z2214 43),(R Z3180 u64 64)⟩,⟨⟨(R u24 Z359 24),(R (R Z5353 u20 20) u84 84),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u29 Z1520 29),(R Z7447 u92 92),(R u29 Z1520 29),(R u29 Z1520 29)⟩,(R u109 Z2361 109),Z3415⟩,⟨⟨(R Z613 u80 80),Z6184,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1775,(R (R Z7753 u64 64) u92 92),Z1775,Z1775⟩,(R u49 Z2686 49),Z3708⟩,⟨⟨(R (R u86 Z1144 86) u88 88),(R Z6597 u64 64),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,Z1992,Z2973,(R (R Z4765 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4927,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1187,Z6696,Z1187,Z1187⟩,Z2049,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z233 65),(R (R Z5154 u14 14) u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1365,Z7216,Z1365,Z1365⟩,(R u48 (R u43 Z2243 43) 48),Z3210⟩,⟨⟨(R u1 Z414 1),Z5960,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u29 Z1586 29),(R Z7538 u64 64),(R u29 Z1586 29),(R u29 Z1586 29)⟩,(R u49 Z2526 49),Z3524⟩,⟨⟨(R u48 (R u16 Z784 16) 48),(R Z6346 u64 64),(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1864,Z7799,Z1864,Z1864⟩,Z2777,Z3817⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5061 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u29 Z1260 29),Z6800,(R u29 Z1260 29),(R u29 Z1260 29)⟩,Z2088,Z3076⟩,⟨⟨(R Z295 u78 78),(R (R Z5177 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1410 u92 92),Z7267,(R Z1410 u92 92),(R Z1410 u92 92)⟩,(R u45 Z2300 45),Z3291⟩,⟨⟨Z499,Z6044,Z499,Z499⟩,⟨Z1618,(R Z7692 u92 92),Z1618,Z1618⟩,(R u113 Z2558 113),Z3583⟩,⟨⟨(R (R Z959 u17 17) u20 20),Z6432,(R (R Z959 u17 17) u20 20),(R (R Z959 u17 17) u20 20)⟩,⟨Z1889,(R Z7845 u64 64),Z1889,Z1889⟩,(R Z2837 u120 120),Z3868⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5082 u14 14) u20 20) u78 78) u84 84),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1312,Z6871,Z1312,Z1312⟩,Z2196,(R u45 (R u29 Z3121 29) 45)⟩,⟨⟨Z340,Z5250,Z340,Z340⟩,⟨(R u29 Z1468 29),(R Z7434 u92 92),(R u29 Z1468 29),(R u29 Z1468 29)⟩,(R u109 Z2325 109),Z3352⟩,⟨⟨(R u107 Z551 107),Z6120,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R Z7731 u64 64),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,Z2628,Z3639⟩,⟨⟨(R u86 Z1126 86),(R Z6540 u92 92),(R u86 Z1126 86),(R u86 Z1126 86)⟩,Z1960,(R u113 Z2934 113),(R (R Z4735 u20 20) u84 84)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5121 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1338,(R Z7033 u64 64),Z1338,Z1338⟩,(R u107 Z2226 107),Z3188⟩,⟨⟨Z366,(R (R Z5379 u20 20) u84 84),Z366,Z366⟩,⟨(R (R Z1545 u14 14) u22 22),(R (R Z7452 u64 64) u92 92),(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,(R u109 (R u107 Z2420 107) 109),Z3464⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z6230 u64 64),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u43 Z1789 43),(R (R Z7758 u64 64) u92 92),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u49 Z2700 49),Z3719⟩,⟨⟨(R u24 Z1149 24),Z6608,(R u24 Z1149 24),(R u24 Z1149 24)⟩,Z1996,Z2983,(R (R Z4792 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4907 u14 14) u78 78),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u24 Z1154 24),Z6644,(R u24 Z1154 24),(R u24 Z1154 24)⟩,Z2029,Z2988⟩,⟨⟨(R u1 Z205 1),(R (R Z5129 u14 14) u78 78),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1343,Z7126,Z1343,Z1343⟩,(R u107 Z2232 107),Z3197⟩,⟨⟨(R u24 (R u16 Z373 16) 24),Z5588,(R u24 (R u16 Z373 16) 24),(R u24 (R u16 Z373 16) 24)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z7473 u64 64),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,(R u49 Z2495 49),Z3493⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z6310 u92 92),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u107 Z1828 107),(R Z7764 u92 92),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u113 Z2718 113),Z3758⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4950 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1192,Z6714,Z1192,Z1192⟩,(R u56 (R u48 Z2057 48) 56),(R u107 Z3035 107)⟩,⟨⟨(R (R Z268 u14 14) u22 22),(R (R Z5159 u14 14) u78 78),(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1381,Z7240,Z1381,Z1381⟩,(R u48 (R u43 Z2248 43) 48),(R (R Z3236 u47 47) u64 64)⟩,⟨⟨(R u65 Z449 65),Z5996,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1592,(R Z7593 u92 92),Z1592,Z1592⟩,(R u49 Z2531 49),Z3557⟩,⟨⟨(R u48 (R u16 Z797 16) 48),Z6376,(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1875,(R Z7817 u64 64),Z1875,Z1875⟩,Z2787,Z3842⟩⟩,⟨⟨⟨Z88,(R (R Z5067 u14 14) u78 78),Z88,Z88⟩,⟨Z1296,Z6837,Z1296,Z1296⟩,(R u45 (R u43 Z2103 43) 45),Z3089⟩,⟨⟨Z323,(R (R Z5191 u14 14) u78 78),Z323,Z323⟩,⟨Z1419,(R Z7282 u64 64),Z1419,Z1419⟩,(R u109 Z2313 109),(R (R Z3314 u112 112) u120 120)⟩,⟨⟨(R Z507 u78 78),Z6068,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1624 u93 93),Z7697,(R Z1624 u93 93),(R Z1624 u93 93)⟩,(R u49 Z2591 49),Z3596⟩,⟨⟨(R (R Z983 u81 81) u84 84),(R Z6496 u92 92),(R (R Z983 u81 81) u84 84),(R (R Z983 u81 81) u84 84)⟩,(R u109 Z1924 109),(R u56 (R u24 Z2847 24) 56),Z3878⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5103 u14 14) u78 78),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1318,Z6915,Z1318,Z1318⟩,Z2203,(R u109 Z3145 109)⟩,⟨⟨Z349,Z5278,Z349,Z349⟩,⟨(R u29 Z1480 29),Z7439,(R u29 Z1480 29),(R u29 Z1480 29)⟩,(R u48 (R u45 Z2330 45) 48),Z3375⟩,⟨⟨Z565,Z6148,Z565,Z565⟩,⟨(R Z1755 u33 33),(R Z7743 u92 92),(R Z1755 u33 33),(R Z1755 u33 33)⟩,(R Z2675 u120 120),Z3672⟩,⟨⟨(R u86 Z1131 86),(R (R Z6568 u64 64) u92 92),(R u86 Z1131 86),(R u86 Z1131 86)⟩,Z1976,Z2959,(R (R Z4755 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4912 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u24 Z1158 24),Z6664,(R u24 Z1158 24),(R u24 Z1158 24)⟩,Z2038,Z2994⟩,⟨⟨(R u1 Z213 1),(R (R Z5135 u14 14) u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1353,Z7191,Z1353,Z1353⟩,(R u107 Z2236 107),Z3203⟩,⟨⟨Z392,Z5671,Z392,Z392⟩,⟨(R u29 Z1575 29),(R Z7485 u64 64),(R u29 Z1575 29),(R u29 Z1575 29)⟩,(R u113 Z2508 113),Z3500⟩,⟨⟨(R Z772 u80 80),Z6320,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1849,(R Z7775 u64 64),Z1849,Z1849⟩,Z2731,Z3762⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4988,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1198 u88 88),Z6742,(R Z1198 u88 88),(R Z1198 u88 88)⟩,(R u56 (R u48 Z2066 48) 56),(R u107 Z3044 107)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5165 u14 14) u78 78),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1398,(R Z7249 u92 92),Z1398,Z1398⟩,(R u107 Z2270 107),Z3252⟩,⟨⟨(R Z480 u14 14),Z6008,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1605,(R Z7626 u64 64),Z1605,Z1605⟩,(R u113 Z2551 113),Z3569⟩,⟨⟨(R (R (R Z906 u17 17) u20 20) u22 22),Z6392,(R (R (R Z906 u17 17) u20 20) u22 22),(R (R (R Z906 u17 17) u20 20) u22 22)⟩,⟨Z1880,Z7834,Z1880,Z1880⟩,Z2807,Z3854⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R (R Z5074 u14 14) u20 20) u78 78) u84 84),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z6847 u64 64) u92 92),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,Z2155,(R Z3101 u92 92)⟩,⟨⟨Z330,Z5222,Z330,Z330⟩,⟨Z1426,(R Z7291 u64 64),Z1426,Z1426⟩,(R u109 Z2317 109),Z3319⟩,⟨⟨Z512,Z6084,Z512,Z512⟩,⟨(R u24 (R u16 Z1633 16) 24),(R Z7711 u64 64),(R u24 (R u16 Z1633 16) 24),(R u24 (R u16 Z1633 16) 24)⟩,(R u113 Z2605 113),Z3602⟩,⟨⟨(R Z988 u81 81),Z6516,(R Z988 u81 81),(R Z988 u81 81)⟩,(R u109 Z1936 109),(R u56 (R u24 Z2856 24) 56),Z3882⟩⟩,⟨⟨⟨Z174,(R (R Z5112 u14 14) u78 78),Z174,Z174⟩,⟨Z1323,Z6990,Z1323,Z1323⟩,(R u43 Z2210 43),Z3165⟩,⟨⟨Z353,(R (R Z5339 u20 20) u84 84),Z353,Z353⟩,⟨(R u29 Z1489 29),(R Z7443 u64 64),(R u29 Z1489 29),(R u29 Z1489 29)⟩,(R u45 Z2335 45),Z3382⟩,⟨⟨Z593,Z6164,Z593,Z593⟩,⟨Z1771,(R Z7749 u92 92),Z1771,Z1771⟩,(R (R Z2679 u84 84) u120 120),Z3684⟩,⟨⟨(R u86 Z1141 86),Z6584,(R u86 Z1141 86),(R u86 Z1141 86)⟩,Z1985,Z2970,(R (R Z4760 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4918 u14 14) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1164,Z6684,Z1164,Z1164⟩,Z2046,Z2998⟩,⟨⟨(R u65 Z227 65),(R (R Z5149 u14 14) u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1359 u92 92),Z7200,(R Z1359 u92 92),(R Z1359 u92 92)⟩,(R u107 Z2240 107),Z3207⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z5840,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u29 Z1583 29),(R Z7523 u92 92),(R u29 Z1583 29),(R u29 Z1583 29)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3517⟩,⟨⟨Z776,Z6340,Z776,Z776⟩,⟨Z1858,(R Z7793 u64 64),Z1858,Z1858⟩,Z2768,Z3813⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R (R Z5057 u14 14) u20 20) u78 78) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u24 (R (R Z1222 u20 20) u22 22) 24),Z6762,(R u24 (R (R Z1222 u20 20) u22 22) 24),(R u24 (R (R Z1222 u20 20) u22 22) 24)⟩,Z2076,(R Z3073 u64 64)⟩,⟨⟨(R u86 Z285 86),(R (R Z5171 u14 14) u78 78),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨(R Z1407 u92 92),(R Z7255 u92 92),(R Z1407 u92 92),(R Z1407 u92 92)⟩,(R u107 Z2277 107),Z3261⟩,⟨⟨Z488,Z6024,Z488,Z488⟩,⟨Z1615,(R Z7689 u92 92),Z1615,Z1615⟩,(R u113 Z2555 113),Z3578⟩,⟨⟨(R (R Z933 u81 81) u84 84),Z6420,(R (R Z933 u81 81) u84 84),(R (R Z933 u81 81) u84 84)⟩,⟨Z1886,(R Z7842 u64 64),Z1886,Z1886⟩,(R Z2834 u120 120),Z3861⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R (R Z5079 u14 14) u20 20) u78 78) u84 84),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1309,Z6863,Z1309,Z1309⟩,Z2177,Z3105⟩,⟨⟨Z334,Z5239,Z334,Z334⟩,⟨(R Z1435 u20 20),(R Z7413 u92 92),(R Z1435 u20 20),(R Z1435 u20 20)⟩,(R u109 Z2322 109),Z3328⟩,⟨⟨(R u107 Z545 107),(R Z6100 u64 64),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1655,(R Z7726 u64 64),Z1655,Z1655⟩,(R u113 Z2616 113),Z3632⟩,⟨⟨(R u86 Z1072 86),Z6528,(R u86 Z1072 86),(R u86 Z1072 86)⟩,Z1955,(R u49 Z2902 49),Z3886⟩⟩,⟨⟨⟨Z182,(R (R Z5118 u14 14) u78 78),Z182,Z182⟩,⟨Z1328,(R (R Z7000 u64 64) u92 92),Z1328,Z1328⟩,(R u43 Z2222 43),(R Z3181 u64 64)⟩,⟨⟨(R u24 (R u16 Z361 16) 24),(R (R Z5373 u20 20) u84 84),(R u24 (R u16 Z361 16) 24),(R u24 (R u16 Z361 16) 24)⟩,⟨(R u29 Z1523 29),(R Z7448 u92 92),(R u29 Z1523 29),(R u29 Z1523 29)⟩,(R u109 Z2363 109),Z3417⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z6208,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R Z1780 u97 97),(R Z7754 u92 92),(R Z1780 u97 97),(R Z1780 u97 97)⟩,(R u49 Z2688 49),Z3710⟩,⟨⟨(R (R u86 Z1145 86) u88 88),(R Z6598 u64 64),(R (R u86 Z1145 86) u88 88),(R (R u86 Z1145 86) u88 88)⟩,Z1993,Z2975,(R (R Z4766 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4939 u20 20) u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1188,(R Z6700 u64 64),Z1188,Z1188⟩,(R u48 Z2051 48),(R u43 Z3018 43)⟩,⟨⟨(R u65 Z237 65),(R (R Z5155 u14 14) u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1368,(R Z7217 u92 92),Z1368,Z1368⟩,(R u43 Z2244 43),Z3211⟩,⟨⟨(R u65 Z434 65),Z5964,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u29 Z1587 29),(R Z7563 u64 64),(R u29 Z1587 29),(R u29 Z1587 29)⟩,(R u49 Z2527 49),Z3545⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z6348 u64 64),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1866,(R Z7807 u64 64),Z1866,Z1866⟩,(R u86 Z2778 86),Z3823⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5063 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1278 u17 17),(R Z6808 u92 92),(R Z1278 u17 17),(R Z1278 u17 17)⟩,(R (R Z2096 u112 112) u120 120),(R Z3077 u64 64)⟩,⟨⟨Z300,(R (R Z5180 u14 14) u78 78),Z300,Z300⟩,⟨(R Z1411 u92 92),(R Z7271 u64 64),(R Z1411 u92 92),(R Z1411 u92 92)⟩,(R u45 Z2301 45),Z3294⟩,⟨⟨Z500,Z6048,Z500,Z500⟩,⟨(R Z1619 u93 93),(R Z7693 u92 92),(R Z1619 u93 93),(R Z1619 u93 93)⟩,Z2575,Z3585⟩,⟨⟨(R (R Z960 u17 17) u20 20),Z6440,(R (R Z960 u17 17) u20 20),(R (R Z960 u17 17) u20 20)⟩,⟨Z1890,(R Z7847 u64 64),Z1890,Z1890⟩,(R Z2838 u120 120),Z3873⟩⟩,⟨⟨⟨Z139,(R (R (R (R Z5085 u14 14) u20 20) u78 78) u84 84),Z139,Z139⟩,⟨Z1313,Z6872,Z1313,Z1313⟩,Z2197,(R u109 Z3134 109)⟩,⟨⟨Z343,Z5251,Z343,Z343⟩,⟨(R u29 Z1471 29),Z7435,(R u29 Z1471 29),(R u29 Z1471 29)⟩,(R u109 Z2326 109),Z3353⟩,⟨⟨(R u107 Z554 107),(R Z6132 u92 92),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),(R Z7732 u64 64),(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,(R u56 Z2645 56),Z3641⟩,⟨⟨(R u86 Z1127 86),(R Z6560 u92 92),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z1962,(R u113 Z2937 113),Z4741⟩⟩,⟨⟨⟨(R Z191 u84 84),(R (R Z5124 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1339,(R Z7035 u64 64),Z1339,Z1339⟩,(R u107 Z2227 107),Z3189⟩,⟨⟨(R u24 (R u16 Z367 16) 24),(R (R Z5402 u20 20) u84 84),(R u24 (R u16 Z367 16) 24),(R u24 (R u16 Z367 16) 24)⟩,⟨(R u86 Z1556 86),Z7459,(R u86 Z1556 86),(R u86 Z1556 86)⟩,(R u109 (R u107 Z2421 107) 109),Z3465⟩,⟨⟨Z618,Z6296,Z618,Z618⟩,⟨(R u107 Z1815 107),(R Z7759 u92 92),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u113 Z2708 113),Z3733⟩,⟨⟨(R u24 Z1150 24),Z6616,(R u24 Z1150 24),(R u24 Z1150 24)⟩,(R Z2017 u47 47),Z2984,(R (R Z4797 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21240 ok21240)
