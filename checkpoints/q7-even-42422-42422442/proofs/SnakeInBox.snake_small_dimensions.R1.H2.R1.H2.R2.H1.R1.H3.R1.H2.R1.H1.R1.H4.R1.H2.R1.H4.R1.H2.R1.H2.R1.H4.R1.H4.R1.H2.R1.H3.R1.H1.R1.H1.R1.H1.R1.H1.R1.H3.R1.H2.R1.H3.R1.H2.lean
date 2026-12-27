import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s32269 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293511) (lf 57349) (lf 57349)) (node (lf 22542605918217) (lf 105563317338136) (lf 22542605918217) (lf 22542605918217)) (node (lf 7315529741) (lf 9372081006510169096264) (lf 7315529741) (lf 7315529741)) (node (lf 9150666052578913616040) (lf 1062977068025610344) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 79791760605869319544422404) (lf 3424633) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 130303739076749) (lf 13825064988) (lf 130303739076749) (lf 130303739076749)) (node (lf 134704470204565) (lf 846773496096096264) (lf 134704470204565) (lf 134704470204565)) (lf 62129856946225)) (node (node (lf 1225005487863463944) (lf 864780749256523806) (lf 1225005487863463944) (lf 1225005487863463944)) (node (lf 66524279021593) (lf 9150449838557864919070) (lf 66524279021593) (lf 66524279021593)) (node (lf 1827019) (lf 7674728317161321299980) (lf 1827019) (lf 1827019)) (lf 17114800375)) (node (node (lf 10671579275) (lf 1116998271643877440) (lf 10671579275) (lf 10671579275)) (node (lf 97926681115941660810297348) (lf 9298239971626505338924) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 7674638258362913259556) (lf 7047258149) (lf 7047258149)) (lf 3326211))) (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (node (lf 57727649128457) (lf 8265042148516679974936) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405666967695) (lf 9372081028500401651824) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 134156257230956) (lf 1941613) (lf 1941613))) (node (node (lf 2885787659) (lf 3441023) (lf 2885787659) (lf 2885787659)) (node (lf 11216124835161333661736) (lf 1080973869248479260) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1777863) (lf 129751499767816) (lf 1777863) (lf 1777863)) (lf 132507057856721)) (node (node (lf 83418980732527781374738436) (lf 900827139132686376) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12953559213) (lf 9150666011339979096094) (lf 12953559213) (lf 12953559213)) (node (lf 6241820701) (lf 7674638246268285353998) (lf 6241820701) (lf 6241820701)) (lf 136905708339416)) (node (node (lf 105014166282395) (lf 1144030866671910996) (lf 105014166282395) (lf 105014166282395)) (node (lf 13893181639) (lf 116562057658446) (lf 13893181639) (lf 13893181639)) (node (lf 1892455) (lf 7674638259462424887334) (lf 1892455) (lf 1892455)) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3473761) (lf 11074117765) (lf 11074117765)) (node (lf 1044931881915957384) (lf 9372026936926361485336) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 6510223439) (lf 1826872) (lf 6510223439) (lf 6510223439)) (lf 139104396091565)) (node (node (lf 3020136461) (lf 954870333587488792) (lf 3020136461) (lf 3020136461)) (node (lf 16443220147) (lf 1135039055815114780) (lf 16443220147) (lf 16443220147)) (node (lf 6510288969) (lf 10738565132) (lf 6510288969) (lf 6510288969)) (lf 2007157)) (node (node (lf 188423) (lf 1008913530458210348) (lf 188423) (lf 188423)) (node (lf 140200686117023) (lf 8265006128515753967656) (lf 140200686117023) (lf 140200686117023)) (node (lf 1843297) (lf 96766955749396) (lf 1843297) (lf 1843297)) (lf 68727732084845)) (node (node (lf 123158188531870) (lf 954846689523630104) (lf 123158188531870) (lf 123158188531870)) (node (lf 99135754527527676485877768) (lf 139654083887216) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 103365904629808) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227941))) (node (node (node (lf 11208302727) (lf 3342701) (lf 11208302727) (lf 11208302727)) (node (lf 59926403964965) (lf 900812289282998300) (lf 59926403964965) (lf 59926403964965)) (node (lf 123159329751240) (lf 846754804398145544) (lf 123159329751240) (lf 123159329751240)) (lf 140203907735787)) (node (node (lf 113810124955783) (lf 109964249595932) (lf 113810124955783) (lf 113810124955783)) (node (lf 4228325399) (lf 9150359766565317345310) (lf 4228325399) (lf 4228325399)) (node (lf 9150593986187708924056) (lf 8707655913298387664908) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 139104933028053)) (node (node (lf 88520954929289) (lf 16643981347) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115624304800) (lf 139649520484396) (lf 106115624304800) (lf 106115624304800)) (node (lf 1892581) (lf 13154648132) (lf 1892581) (lf 1892581)) (lf 14093884496544902398014)) (node (node (lf 125905692598437) (lf 7084306412609045069848) (lf 125905692598437) (lf 125905692598437)) (node (lf 8560262138234951729288) (lf 8855392024062220468288) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835915945) (lf 12617924658) (lf 136904835915945) (lf 136904835915945)) (lf 3162419)))) (node (node (node (node (lf 1106053) (lf 3424585) (lf 1106053) (lf 1106053)) (node (lf 57727649128487) (lf 131951596797976) (lf 57727649128487) (lf 57727649128487)) (node (lf 12249124497688330010636) (lf 9371954909019137376334) (lf 12249124497688330010636) (lf 12249124497688330010636)) (node (lf 7449960491) (lf 16376103028) (lf 7449960491) (lf 7449960491))) (node (node (lf 92919001325701) (lf 3187075) (lf 92919001325701) (lf 92919001325701)) (node (lf 8707709974640019669132) (lf 16643981340) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 9002984002601856041108) (lf 1044909887320424456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 62129722499121)) (node (node (lf 1225023082331209736) (lf 954852741804097566) (lf 1225023082331209736) (lf 1225023082331209736)) (node (lf 16845873323) (lf 9150485867354883948574) (lf 16845873323) (lf 16845873323)) (node (lf 1728667) (lf 8781587004781436207116) (lf 1728667) (lf 1728667)) (lf 1144050661371822310)) (node (node (lf 1279038238836817932) (lf 1144019869408149568) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377182341) (lf 9372080991117006307372) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 936838887815708708) (lf 6778560549) (lf 6778560549)) (lf 3326217))) (node (node (node (lf 1409359877) (lf 3490133) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402149) (lf 9298086838244058185752) (lf 128104447402149) (lf 128104447402149)) (node (lf 8191291231262545068174) (lf 14161084424) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 8389501035)) (node (node (lf 11476770955) (lf 1597475) (lf 11476770955) (lf 11476770955)) (node (lf 132504104607913) (lf 954876376337989660) (lf 132504104607913) (lf 132504104607913)) (node (lf 2023635) (lf 846754804666581004) (lf 2023635) (lf 2023635)) (lf 1085498367919587536)) (node (node (lf 10268876947) (lf 1080971124227833896) (lf 10268876947) (lf 10268876947)) (node (lf 16980091053) (lf 105564391079976) (lf 16980091053) (lf 16980091053)) (node (lf 15101305045) (lf 882808890587643918) (lf 15101305045) (lf 15101305045)) (lf 8523833459)) (node (node (lf 105014031999119) (lf 1117024662070427760) (lf 105014031999119) (lf 105014031999119)) (node (lf 13893165191) (lf 139651802185806) (lf 13893165191) (lf 13893165191)) (node (lf 7449927751) (lf 936839987327336486) (lf 7449927751) (lf 7449927751)) (lf 3440925))) (node (node (node (lf 13221798021) (lf 3162467) (lf 13221798021) (lf 13221798021)) (node (lf 10994736873683535806474) (lf 756691601501437980) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 663625) (lf 1540191) (lf 663625) (lf 663625)) (lf 1080994218402152620)) (node (node (lf 94567463469188) (lf 1135014318682636312) (lf 94567463469188) (lf 94567463469188)) (node (lf 12684927125) (lf 1144052852273938460) (lf 12684927125) (lf 12684927125)) (node (lf 5973286937) (lf 7674584201973245181964) (lf 5973286937) (lf 5973286937)) (lf 68727597867109)) (node (node (lf 10671546515) (lf 1144021519279570988) (lf 10671546515) (lf 10671546515)) (node (lf 35738356228145) (lf 7822320299542938452008) (lf 35738356228145) (lf 35738356228145)) (node (lf 1585320401457348688) (lf 792724804620124198) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1711436586065690716)) (node (node (lf 352291) (lf 1143997876691763224) (lf 352291) (lf 352291)) (node (lf 128107132035271) (lf 7600959383852160712768) (lf 128107132035271) (lf 128107132035271)) (node (lf 66528037642313) (lf 855787295105073200) (lf 66528037642313) (lf 66528037642313)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3375473) (lf 13355835527) (lf 13355835527)) (node (lf 59926672416781) (lf 1134999473395925020) (lf 59926672416781) (lf 59926672416781)) (node (lf 696403) (lf 103364831543304) (lf 696403) (lf 696403)) (lf 140203907735759)) (node (node (lf 113260302033034) (lf 123156241842204) (lf 113260302033034) (lf 113260302033034)) (node (lf 11437512781245633052694) (lf 109961766567966) (lf 11437512781245633052694) (lf 11437512781245633052694)) (node (lf 778315) (lf 1044912086343680012) (lf 778315) (lf 778315)) (lf 16712114389)) (node (node (lf 7969714099905612644488) (lf 16912769148) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1597507) (lf 9371846803936382615596) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 15839002732) (lf 1876131) (lf 1876131)) (lf 140204578889919)) (node (node (lf 15369347237) (lf 8855193843688383250456) (lf 15369347237) (lf 15369347237)) (node (lf 647243) (lf 8855446067257749012544) (lf 647243) (lf 647243)) (node (lf 132506789388457) (lf 13959299128) (lf 132506789388457) (lf 132506789388457)) (lf 3506487)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 31339370061861) (lf 7379562404179991855128) (lf 31339370061861) (lf 31339370061861)) (node (lf 1695823) (lf 9371954912317672259668) (lf 1695823) (lf 1695823)) (node (lf 15906726091) (lf 127556100358206) (lf 15906726091) (lf 15906726091))) (node (node (lf 756688309476966532) (lf 3416479) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288703017) (lf 927847081589604380) (lf 3288703017) (lf 3288703017)) (node (lf 729111) (lf 1044938476770623496) (lf 729111) (lf 729111)) (lf 13577312605488242360368)) (node (node (lf 12013707411) (lf 1080971123556745246) (lf 12013707411) (lf 12013707411)) (node (lf 12013887643) (lf 8265096195010743402526) (lf 12013887643) (lf 12013887643)) (node (lf 9224371956932425629850) (lf 129751768203276) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 13872496543863466033208)) (node (node (lf 1279072873654419468) (lf 954873085252239432) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 8412670170696942895236) (lf 123158187999296) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 1062952877159186468) (lf 15638241445) (lf 15638241445)) (lf 3522833))) (node (node (node (lf 4630618117) (lf 3424599) (lf 4630618117) (lf 4630618117)) (node (lf 97318121808009) (lf 9298113859841822457880) (lf 97318121808009) (lf 97318121808009)) (node (lf 1712209) (lf 1728672) (lf 1712209) (lf 1712209)) (lf 7584194605)) (node (node (lf 13624270987) (lf 878294296514854936) (lf 13624270987) (lf 13624270987)) (node (lf 131954281685160) (lf 1080980466318344220) (lf 131954281685160) (lf 131954281685160)) (node (lf 1630359) (lf 78074720927756) (lf 1630359) (lf 1630359)) (lf 1085498367650955440)) (node (node (lf 14295441557) (lf 1144021519011135528) (lf 14295441557) (lf 14295441557)) (node (lf 16980091053) (lf 123156577386536) (lf 16980091053) (lf 16980091053)) (node (lf 794719) (lf 104463134605326) (lf 794719) (lf 794719)) (lf 16980599019)) (node (node (lf 8191210140077751713934) (lf 1144046259834699888) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 40136939708425) (lf 138552693194836) (lf 40136939708425) (lf 40136939708425)) (node (lf 16577798375) (lf 12617826342) (lf 16577798375) (lf 16577798375)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3342691) (lf 2617319431) (lf 2617319431)) (node (lf 15772000427) (lf 900806791724777500) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192777) (lf 720652915320127496) (lf 62128917192777) (lf 62128917192777)) (lf 1957999)) (node (node (lf 94567463469188) (lf 94568939094044) (lf 94567463469188) (lf 94567463469188)) (node (lf 103366039732372) (lf 8264898036627138740254) (lf 103366039732372) (lf 103366039732372)) (node (lf 16711885013) (lf 6494019602851450667020) (lf 16711885013) (lf 16711885013)) (lf 13724936103172250681444)) (node (node (lf 31337759301641) (lf 13087801408) (lf 31337759301641) (lf 31337759301641)) (node (lf 1441187619047669808) (lf 105564659515436) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1013431976714764496) (lf 11812470832) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 1139548161054703836)) (node (node (lf 1400995) (lf 7084261376612771282968) (lf 1400995) (lf 1400995)) (node (lf 128107132035269) (lf 9150485886046581620800) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751488355205487820872) (lf 12617908272) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3162411))) (node (node (node (lf 1122313) (lf 3482023) (lf 1122313) (lf 1122313)) (node (lf 130304007577771) (lf 927836086473162780) (lf 130304007577771) (lf 130304007577771)) (node (lf 1728707) (lf 6493992579054663139336) (lf 1728707) (lf 1728707)) (lf 1144046262788374758)) (node (node (lf 5435940877) (lf 138551552344092) (lf 5435940877) (lf 5435940877)) (node (lf 4362543129) (lf 131951999451166) (lf 4362543129) (lf 4362543129)) (node (lf 614427) (lf 882808890453426188) (lf 614427) (lf 614427)) (lf 16443547861)) (node (node (lf 972865490711117960) (lf 17047249022) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1614019) (lf 8265096202707324796972) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 7674593222366639472676) (lf 1990891) (lf 1990891)) (lf 1148555359906676926)) (node (node (lf 127004935774343) (lf 94568200896536) (lf 127004935774343) (lf 127004935774343)) (node (lf 5302214667) (lf 9298276011418640646208) (lf 5302214667) (lf 5302214667)) (node (lf 136905372803241) (lf 16375513144) (lf 136905372803241) (lf 136905372803241)) (lf 3440961)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 57728185999397) (lf 9150449835259330035736) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 9298276029010826690656) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040943787) (lf 127557308317776) (lf 16040943787) (lf 16040943787))) (node (node (lf 900812294652502150) (lf 3539325) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 4362477609) (lf 1135012667535654940) (lf 4362477609) (lf 4362477609)) (node (lf 581655) (lf 8560172030501967134728) (lf 581655) (lf 581655)) (lf 132507192107185)) (node (node (lf 46731190509587) (lf 11275624488) (lf 46731190509587) (lf 46731190509587)) (node (lf 1126004373065121946) (lf 9371900839435329765406) (lf 1126004373065121946) (lf 1126004373065121946)) (node (lf 8389402717) (lf 1071944681774759950) (lf 8389402717) (lf 8389402717)) (lf 1121531563521933528)) (node (node (lf 10551960982613777399822) (lf 1008922875703066708) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 6912811079) (lf 139650862661696) (lf 6912811079) (lf 6912811079)) (node (lf 16443547845) (lf 114360215797796) (lf 16443547845) (lf 16443547845)) (lf 3375385))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 792726454291169416) (lf 9298167903037351002136) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 663631) (lf 116011094638640) (lf 663631) (lf 663631)) (lf 132507057873069)) (node (node (lf 1946263563) (lf 878307490654584856) (lf 1946263563) (lf 1946263563)) (node (lf 1990835) (lf 1080987063388209180) (lf 1990835) (lf 1990835)) (node (lf 6510288981) (lf 103364831576076) (lf 6510288981) (lf 6510288981)) (lf 16577896691)) (node (node (lf 2080579607) (lf 13087637548) (lf 2080579607) (lf 2080579607)) (node (lf 69823350956063) (lf 139649252048936) (lf 69823350956063) (lf 69823350956063)) (node (lf 1843423) (lf 114358739402766) (lf 1843423) (lf 1843423)) (lf 2089211)) (node (node (lf 123708011454617) (lf 10200776728) (lf 123708011454617) (lf 123708011454617)) (node (lf 57729259970569) (lf 138553498501216) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911047) (lf 8707655929791062081578) (lf 16040911047) (lf 16040911047)) (lf 3490079))) (node (node (node (lf 2617434119) (lf 3309929) (lf 2617434119) (lf 2617434119)) (node (lf 26941055131685) (lf 1134993975837704220) (lf 26941055131685) (lf 26941055131685)) (node (lf 123709085573321) (lf 7231754255613330292744) (lf 123709085573321) (lf 123709085573321)) (lf 69826438324303)) (node (node (lf 5301723147) (lf 1597468) (lf 5301723147) (lf 5301723147)) (node (lf 1098981675118133396) (lf 7379472335485979164702) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 15101272217) (lf 846773496364531724) (lf 15101272217) (lf 15101272217)) (lf 139104664576213)) (node (node (lf 10330573028832560988180) (lf 14228676692) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 106115691323553) (lf 123156845821996) (lf 106115691323553) (lf 106115691323553)) (node (lf 1013431976446263456) (lf 104466222415934) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 9335178535360133824700)) (node (node (lf 88255274378863047984037892) (lf 9150296712871999160344) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 128107132035209) (lf 8855365002464456196160) (lf 128107132035209) (lf 128107132035209)) (node (lf 136905372803303) (lf 127555160834096) (lf 136905372803303) (lf 136905372803303)) (lf 3326251))) (node (node (node (lf 2751668233) (lf 3178869) (lf 2751668233) (lf 2751668233)) (node (lf 97318390243469) (lf 1116987273641295900) (lf 97318390243469) (lf 97318390243469)) (node (lf 64327135043605) (lf 6494001586253917896712) (lf 64327135043605) (lf 64327135043605)) (lf 1144045712696983758)) (node (node (lf 3288440841) (lf 774708756708950046) (lf 3288440841) (lf 3288440841)) (node (lf 8120639513) (lf 7379562407478526738462) (lf 8120639513) (lf 8120639513)) (node (lf 1810643) (lf 12617613324) (lf 1810643) (lf 1810643)) (lf 991351)) (node (node (lf 1946378251) (lf 954870336271843392) (lf 1946378251) (lf 1946378251)) (node (lf 5704851525) (lf 9150593961442522431532) (lf 5704851525) (lf 5704851525)) (node (lf 8929278100447367282850) (lf 846770199440212004) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 126455045701766) (lf 8855211858086892765208) (lf 126455045701766) (lf 126455045701766)) (node (lf 5033730061) (lf 8855365006862502707272) (lf 5033730061) (lf 5033730061)) (node (lf 9150666052579048063144) (lf 13154877508) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3547567))))) (node (node (node (node (node (lf 90117) (lf 3342663) (lf 90117) (lf 90117)) (node (lf 57727112241189) (lf 113259898847256) (lf 57727112241189) (lf 57727112241189)) (node (lf 7315431437) (lf 8855392031758801862734) (lf 7315431437) (lf 7315431437)) (node (lf 7449976939) (lf 15570796648) (lf 7449976939) (lf 7449976939))) (node (node (lf 92919001325703) (lf 3449251) (lf 92919001325703) (lf 92919001325703)) (node (lf 6936768500368374268044) (lf 14227767324) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9003002018649834406084) (lf 7010555456314998652936) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 62129856913457)) (node (node (lf 1225023080049508360) (lf 878307491057238046) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 12819341491) (lf 9298023791147809767454) (lf 12819341491) (lf 12819341491)) (node (lf 2056415) (lf 8707745985290935238668) (lf 2056415) (lf 2056415)) (lf 16712130791)) (node (node (lf 1302683) (lf 1116999922857476160) (lf 1302683) (lf 1302683)) (node (lf 125908377215173) (lf 9372026947921477763116) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 8560081973902582349860) (lf 7315693637) (lf 7315693637)) (lf 3350935))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 57728185999369) (lf 8855337958876459368472) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717199) (lf 630578720192692232) (lf 131405532717199) (lf 131405532717199)) (lf 68727060930667)) (node (node (lf 2885804043) (lf 3473791) (lf 2885804043) (lf 2885804043)) (node (lf 106114751766697) (lf 1117002666804314140) (lf 106114751766697) (lf 106114751766697)) (node (lf 2023641) (lf 130851011411976) (lf 2023641) (lf 2023641)) (lf 132507057856689)) (node (node (lf 10182981044251920580612) (lf 954870334661230632) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16980123837) (lf 9298275992726942973982) (lf 16980123837) (lf 16980123837)) (node (lf 1024093) (lf 8781442890692871716878) (lf 1024093) (lf 1024093)) (lf 136905574121688)) (node (node (lf 88521357582479) (lf 1080987068958376032) (lf 88521357582479) (lf 88521357582479)) (node (lf 15503794375) (lf 123159127523406) (lf 15503794375) (lf 15503794375)) (node (lf 7449944167) (lf 8560081975002093977638) (lf 7449944167) (lf 7449944167)) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3490145) (lf 13221601413) (lf 13221601413)) (node (lf 1044931881915941000) (lf 9298275989428408090648) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 7583965263) (lf 127557510332520) (lf 7583965263) (lf 7583965263)) (lf 139104127590573)) (node (node (lf 237581) (lf 1008913529116033048) (lf 237581) (lf 237581)) (node (lf 12013838485) (lf 1144046255204073500) (lf 12013838485) (lf 12013838485)) (node (lf 8120967257) (lf 6272631652368769122316) (lf 8120967257) (lf 8120967257)) (lf 68727597867123)) (node (node (lf 10268893331) (lf 1080971124496269356) (lf 10268893331) (lf 10268893331)) (node (lf 17114325151) (lf 8855301938875533361192) (lf 17114325151) (lf 17114325151)) (node (lf 12986944728738600517712) (lf 12617678868) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 14020088513050675347548)) (node (node (lf 123158188531864) (lf 1080947480969052184) (lf 123158188531864) (lf 123158188531864)) (node (lf 99135754527527676485861384) (lf 138555109113976) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 936845484885475376) (lf 1908841) (lf 1908841)) (lf 3260709))) (node (node (node (lf 13355786375) (lf 3162479) (lf 13355786375) (lf 13355786375)) (node (lf 59926403964941) (lf 954855485616750620) (lf 59926403964941) (lf 59926403964941)) (node (lf 131955422773448) (lf 78074452492296) (lf 131955422773448) (lf 131955422773448)) (lf 132507192090831)) (node (node (lf 86871016292486) (lf 113260637044764) (lf 86871016292486) (lf 86871016292486)) (node (lf 7986421799) (lf 9297933719155262193694) (lf 7986421799) (lf 7986421799)) (node (lf 761931) (lf 96766418878476) (lf 761931) (lf 761931)) (lf 16980582645)) (node (node (lf 88520954912905) (lf 16643981379) (lf 88520954912905) (lf 88520954912905)) (node (lf 869299194305052832) (lf 8265042159511796252716) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 1925349) (lf 1062963872007028816) (lf 1925349) (lf 1925349)) (lf 14093884496544365527102)) (node (node (lf 11342749829) (lf 7379454317788934766616) (lf 11342749829) (lf 11342749829)) (node (lf 8560262142083443769480) (lf 9150539929242110165056) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 128108608430249) (lf 1540152) (lf 128108608430249) (lf 128108608430249)) (lf 3195187)))) (node (node (node (node (lf 1138821) (lf 3457353) (lf 1138821) (lf 1138821)) (node (lf 31338833174537) (lf 136349643374616) (lf 31338833174537) (lf 31338833174537)) (node (lf 12249124504285802479628) (lf 8855446078252865290324) (lf 12249124504285802479628) (lf 12249124504285802479628)) (node (lf 7181262891) (lf 7674728344649111994430) (lf 7181262891) (lf 7181262891))) (node (node (lf 110511187370117) (lf 3219847) (lf 110511187370117) (lf 110511187370117)) (node (lf 8707709976289488437388) (lf 16912449564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 9003002017000365523092) (lf 9127264264) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 13577312605488510992464)) (node (node (lf 1543675923) (lf 954870333990141982) (lf 1543675923) (lf 1543675923)) (node (lf 12819259563) (lf 9298059819944828796958) (lf 12819259563) (lf 12819259563)) (node (lf 2056395) (lf 114358605185036) (lf 2056395) (lf 2056395)) (lf 2039929)) (node (node (lf 10478164980977407000588) (lf 1144019866924638272) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1026937276696404162) (lf 109964048269376) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 15906709733) (lf 1044925280483213348) (lf 15906709733) (lf 15906709733)) (lf 3375377))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 97318121824393) (lf 8265096191712208519192) (lf 97318121824393) (lf 97318121824393)) (node (lf 8781650092566125297806) (lf 116011094343692) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 7584194661)) (node (node (lf 13624254603) (lf 139651063988259) (lf 13624254603) (lf 13624254603)) (node (lf 105564995944616) (lf 1117005965339246620) (lf 105564995944616) (lf 105564995944616)) (node (lf 1728663) (lf 7674485122781442850828) (lf 1728663) (lf 1728663)) (lf 1085498367919587504)) (node (node (lf 14295408787) (lf 1116999921246863400) (lf 14295408787) (lf 14295408787)) (node (lf 12953559213) (lf 109962437656616) (lf 12953559213) (lf 12953559213)) (node (lf 16980386013) (lf 936852086116188174) (lf 16980386013) (lf 16980386013)) (lf 8523833451)) (node (node (lf 8191075032088930599054) (lf 1135039055815114787) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 123159530176596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449927719) (lf 1044926379994841126) (lf 7449927719) (lf 7449927719)) (lf 3473693))) (node (node (node (lf 7231862348606289805445) (lf 3195235) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 10994736873683535806474) (lf 774706000279355420) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7584096337) (lf 1827004) (lf 7584096337) (lf 7584096337)) (lf 1135039063399415980)) (node (node (lf 9463480452) (lf 1144021517937393688) (lf 9463480452) (lf 9463480452)) (node (lf 16443220133) (lf 92369580261406) (lf 16443220133) (lf 16443220133)) (node (lf 8120901657) (lf 8707601870102859120652) (lf 8120901657) (lf 8120901657)) (lf 68727597867093)) (node (node (lf 10671546503) (lf 12885426211) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047669808) (lf 8265096200508301541416) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1585320401457315920) (lf 91270202982438) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 1711436585663037532)) (node (node (lf 417827) (lf 6198817661073102192664) (lf 417827) (lf 417827)) (node (lf 114912455614601) (lf 7822320312737077985344) (lf 114912455614601) (lf 114912455614601)) (node (lf 66528037642281) (lf 882808892869345328) (lf 66528037642281) (lf 66528037642281)) (lf 3211559))) (node (node (node (lf 11208417415) (lf 3408241) (lf 11208417415) (lf 11208417415)) (node (lf 59926403915789) (lf 1144006672784883740) (lf 59926403915789) (lf 59926403915789)) (node (lf 942163) (lf 1044923083607834632) (lf 942163) (lf 942163)) (lf 140203773485263)) (node (node (lf 113260302033030) (lf 123158389325852) (lf 113260302033030) (lf 113260302033030)) (node (lf 11437512784544570589206) (lf 113260301500446) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 680011) (lf 1062926485121597452) (lf 680011) (lf 680011)) (lf 139104664461525)) (node (node (lf 972865490711134356) (lf 16912449603) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 565315) (lf 8265069181109560524844) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 16375873652) (lf 1925351) (lf 1925351)) (lf 140204310388927)) (node (node (lf 8412490009117514285188) (lf 9150341748868272947224) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 876619) (lf 9150666030031676768320) (lf 876619) (lf 876619)) (node (lf 136904835899561) (lf 15570108472) (lf 136904835899561) (lf 136904835899561)) (lf 3350935)))) (node (node (node (node (lf 1138823) (lf 3440973) (lf 1138823) (lf 1138823)) (node (lf 26940786647049) (lf 7600923333064909127704) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465414) (lf 9372026969911710318676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906726059) (lf 114362363281476) (lf 15906726059) (lf 15906726059))) (node (node (lf 900803497552822404) (lf 3441021) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 4362477613) (lf 954868679756480540) (lf 4362477613) (lf 4362477613)) (node (lf 680007) (lf 12617580552) (lf 680007) (lf 680007)) (lf 13577312604388730732592)) (node (node (lf 7748434236364146507923) (lf 1134996726899245086) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295240175770) (lf 8855392005370522796062) (lf 855787295240175770) (lf 855787295240175770)) (node (lf 1810525) (lf 130851279847436) (lf 1810525) (lf 1810525)) (lf 13872496543862660726840)) (node (node (lf 1302559) (lf 1008916280780783688) (lf 1302559) (lf 1302559)) (node (lf 1026937276495052932) (lf 131954281152576) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443613413) (lf 12617809956) (lf 16443613413) (lf 16443613413)) (lf 3178773))) (node (node (node (lf 4630683653) (lf 3359067) (lf 4630683653) (lf 4630683653)) (node (lf 128104984289445) (lf 9371900836136794882072) (lf 128104984289445) (lf 128104984289445)) (node (lf 5436465225) (lf 116011094540324) (lf 5436465225) (lf 5436465225)) (lf 8389500973)) (node (node (lf 13624500363) (lf 10939990040) (lf 13624500363) (lf 13624500363)) (node (lf 1466419) (lf 1117009263874179100) (lf 1466419) (lf 1466419)) (node (lf 2023575) (lf 7231790286609372577804) (lf 2023575) (lf 2023575)) (lf 1085497268139327664)) (node (node (lf 14295408773) (lf 11543085091) (lf 14295408773) (lf 14295408773)) (node (lf 1564735) (lf 131952670539816) (lf 1564735) (lf 1564735)) (node (lf 778319) (lf 7674728318260832927758) (lf 778319) (lf 778319)) (lf 2072827)) (node (node (lf 106113677910169) (lf 1144052856904466556) (lf 106113677910169) (lf 106113677910169)) (node (lf 57729259986953) (lf 139652204838996) (lf 57729259986953) (lf 57729259986953)) (node (lf 15638257863) (lf 8560226090190170095654) (lf 15638257863) (lf 15638257863)) (lf 3408159))) (node (node (node (lf 4764803079) (lf 3178857) (lf 4764803079) (lf 4764803079)) (node (lf 15771984011) (lf 927828389891653660) (lf 15771984011) (lf 15771984011)) (node (lf 6510223433) (lf 6493884492663606050824) (lf 6510223433) (lf 6510223433)) (lf 69826572574827)) (node (node (lf 11543879812) (lf 107213926793244) (lf 11543879812) (lf 11543879812)) (node (lf 134153036513444) (lf 9297915704756752678942) (lf 134153036513444) (lf 134153036513444)) (node (lf 14564368537) (lf 846770197829599244) (lf 14564368537) (lf 14564368537)) (lf 139104933028083)) (node (node (lf 31337759285257) (lf 13423370312) (lf 31337759285257) (lf 31337759285257)) (node (lf 175926222979120) (lf 109962706092076) (lf 175926222979120) (lf 175926222979120)) (node (lf 8302034753247350751392) (lf 12617777208) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 1139548161054703804)) (node (node (lf 1466531) (lf 7822131139562495524888) (lf 1466531) (lf 1466531)) (node (lf 114912455598217) (lf 9298059838636526469184) (lf 114912455598217) (lf 114912455598217)) (node (lf 108807751488355205487820840) (lf 7674701315354766327856) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3195179))) (node (node (node (lf 1677795335) (lf 3506545) (lf 1677795335) (lf 1677795335)) (node (lf 95119232770189) (lf 954857684640038940) (lf 95119232770189) (lf 95119232770189)) (node (lf 1990867) (lf 738665109437841416) (lf 1990867) (lf 1990867)) (lf 1080995317913796814)) (node (node (lf 3288457225) (lf 139651063988252) (lf 3288457225) (lf 3288457225)) (node (lf 8120705081) (lf 136350046027806) (lf 8120705081) (lf 8120705081)) (node (lf 1007643) (lf 936852085981970444) (lf 1007643) (lf 1007643)) (lf 9298276040563618513108)) (node (node (lf 1269787) (lf 900825489529700416) (lf 1269787) (lf 1269787)) (node (lf 1630403) (lf 8855392013067104190508) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 8560036937906308562980) (lf 1925315) (lf 1925315)) (lf 1148553160883421374)) (node (node (lf 92370185240710) (lf 7379472332187444281368) (lf 92370185240710) (lf 92370185240710)) (node (lf 15772278987) (lf 9372062987713613070400) (lf 15772278987) (lf 15772278987)) (node (lf 132506789159081) (lf 12752224318) (lf 132506789159081) (lf 132506789159081)) (lf 3473729)))) (node (node (node (node (lf 1204363) (lf 3440975) (lf 1204363) (lf 1204363)) (node (lf 57727112224777) (lf 9298023787849274884120) (lf 57727112224777) (lf 57727112224777)) (node (lf 131405666967755) (lf 9372063005305799114848) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846250155) (lf 129756331606096) (lf 16846250155) (lf 16846250155))) (node (node (lf 900812294652502148) (lf 3359103) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 62126769446953) (lf 1144019866924613660) (lf 62126769446953) (lf 62126769446953)) (node (lf 974871) (lf 8560226073697495678984) (lf 974871) (lf 974871)) (lf 132507192074449)) (node (node (lf 46731190542357) (lf 13087604776) (lf 46731190542357) (lf 46731190542357)) (node (lf 1126003272882405530) (lf 9150593953745941037086) (lf 1126003272882405530) (lf 1126003272882405530)) (node (lf 6510321693) (lf 10738581518) (lf 6510321693) (lf 6510321693)) (lf 136905708437736)) (node (node (lf 10551960982613777367054) (lf 1008922877850550356) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 4899528711) (lf 116561655005256) (lf 4899528711) (lf 4899528711)) (node (lf 16443547813) (lf 127554355527716) (lf 16443547813) (lf 16443547813)) (lf 3408153))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 1044931881915957412) (lf 9371954879332323426328) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 53331750412361) (lf 1071972721602969648) (lf 53331750412361) (lf 53331750412361)) (lf 139104127639725)) (node (node (lf 106507) (lf 900809545872900120) (lf 106507) (lf 106507)) (node (lf 16308920467) (lf 1117015860944044060) (lf 16308920467) (lf 16308920467)) (node (lf 5973385289) (lf 882793497290637324) (lf 5973385289) (lf 5973385289)) (lf 16443662515)) (node (node (lf 204823) (lf 900814488306286627) (lf 204823) (lf 204823)) (node (lf 8523341855) (lf 7379562412976084877352) (lf 8523341855) (lf 8523341855)) (node (lf 1827023) (lf 130851414065166) (lf 1827023) (lf 1827023)) (lf 2056435)) (node (node (lf 105563922088088) (lf 864774695634042904) (lf 105563922088088) (lf 105563922088088)) (node (lf 57729796874249) (lf 139653010145376) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 11408965674) (lf 16040911015) (lf 16040911015)) (lf 3522847))) (node (node (node (lf 4765048839) (lf 3342697) (lf 4765048839) (lf 4765048839)) (node (lf 26941055131661) (lf 1144001175226662940) (lf 26941055131661) (lf 26941055131661)) (node (lf 132505178595529) (lf 7674476113383164837896) (lf 132505178595529) (lf 132505178595529)) (lf 69826438291535)) (node (node (lf 2080497671) (lf 105564055535644) (lf 2080497671) (lf 2080497671)) (node (lf 134153036398740) (lf 7600833264370896437278) (lf 134153036398740) (lf 134153036398740)) (node (lf 16711885001) (lf 7010555458514021908492) (lf 16711885001) (lf 16711885001)) (lf 16980549875)) (node (node (lf 10330573028832560988168) (lf 15033983072) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 106115557105825) (lf 131952938975276) (lf 106115557105825) (lf 106115557105825)) (node (lf 942181) (lf 1540256) (lf 942181) (lf 942181)) (lf 1139544861982818492)) (node (node (lf 10773348921001831055364) (lf 9297870665461944008728) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8560262142083443769540) (lf 9150512907644345892928) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132506789404873) (lf 129754184122416) (lf 132506789404873) (lf 132506789404873)) (lf 3178801))) (node (node (node (lf 4899151881) (lf 3252619) (lf 4899151881) (lf 4899151881)) (node (lf 130304007577765) (lf 1144008871808172060) (lf 130304007577765) (lf 130304007577765)) (node (lf 102762974726248130400632900) (lf 747672308692598792) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 1974385)) (node (node (lf 5435924489) (lf 878296495940796446) (lf 5435924489) (lf 5435924489)) (node (lf 35737953443865) (lf 7600923336363444011038) (lf 35737953443865) (lf 35737953443865)) (node (lf 1810635) (lf 7231979437793722482700) (lf 1810635) (lf 1810635)) (lf 8523800691)) (node (node (lf 2080595987) (lf 1008911880586788928) (lf 2080595987) (lf 2080595987)) (node (lf 55531042054213) (lf 9298167914032467279916) (lf 55531042054213) (lf 55531042054213)) (node (lf 1876069) (lf 8707628904894762926116) (lf 1876069) (lf 1876069)) (lf 3260675)) (node (node (lf 1384489) (lf 9150359763266782461976) (lf 1384489) (lf 1384489)) (node (lf 7315480589) (lf 8855392028460266979400) (lf 7315480589) (lf 7315480589)) (node (lf 8855486620552901755048) (lf 1044949475376562256) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3195205))))) (node (node (node (node (node (lf 90119) (lf 3375433) (lf 90119) (lf 90119)) (node (lf 31339370061863) (lf 116558433779736) (lf 31339370061863) (lf 31339370061863)) (node (lf 12249124504285802479684) (lf 9371900865823608832078) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7315742763) (lf 15839232108) (lf 7315742763) (lf 7315742763))) (node (node (lf 110511187370119) (lf 3506553) (lf 110511187370119) (lf 110511187370119)) (node (lf 8707709976289488486564) (lf 15033171996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8117540287063797563540) (lf 8560081958509419560968) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 62129722695761)) (node (node (lf 1225023082331226124) (lf 900809546275553310) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 12819341483) (lf 9371810767442782191646) (lf 12819341483) (lf 12819341483)) (node (lf 1728715) (lf 107761535320076) (lf 1728715) (lf 1728715)) (lf 17114783987)) (node (node (lf 1269907) (lf 1135014321366990912) (lf 1269907) (lf 1269907)) (node (lf 117111478853765) (lf 9298276000423524368428) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 8707655926492527198244) (lf 7315693605) (lf 7315693605)) (lf 3547567))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 97318121824421) (lf 9298059816646293913624) (lf 97318121824421) (lf 97318121824421)) (node (lf 131405532684431) (lf 116011094310920) (lf 131405532684431) (lf 131405532684431)) (lf 7584194667)) (node (node (lf 9597722763) (lf 3506559) (lf 9597722763) (lf 9597722763)) (node (lf 132503030833321) (lf 1135017065582231580) (lf 132503030833321) (lf 132503030833321)) (node (lf 1777815) (lf 720654015100207116) (lf 1777815) (lf 1777815)) (lf 132507057660081)) (node (node (lf 10182981046450943836164) (lf 1008913530189774888) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1548461) (lf 9372062969021915398174) (lf 1548461) (lf 1548461)) (node (lf 761885) (lf 96766553096206) (lf 761885) (lf 761885)) (lf 2056315)) (node (node (lf 105014166282391) (lf 1135030264486920288) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512007) (lf 136353267253326) (lf 13490512007) (lf 13490512007)) (node (lf 7047274567) (lf 96768163708966) (lf 7047274567) (lf 7047274567)) (lf 3375389))) (node (node (node (lf 11074183301) (lf 3514795) (lf 11074183301) (lf 11074183301)) (node (lf 1342096881098178570) (lf 9372062965723380514840) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 6510223433) (lf 1540179) (lf 6510223433) (lf 6510223433)) (lf 1135039063399416036)) (node (node (lf 368653) (lf 1080971123154092056) (lf 368653) (lf 368653)) (node (lf 16443138213) (lf 1135043453861691420) (lf 16443138213) (lf 16443138213)) (node (lf 6510288921) (lf 6493992581253686394892) (lf 6510288921) (lf 6510288921)) (lf 66528306159701)) (node (node (lf 10671562903) (lf 1135014320024813612) (lf 10671562903) (lf 10671562903)) (node (lf 139650863194270) (lf 9150449844055423057960) (lf 139650863194270) (lf 139650863194270)) (node (lf 12986944728738600517712) (lf 747687708834709540) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 1711436586065756268)) (node (node (lf 303139) (lf 1116976278524887064) (lf 303139) (lf 303139)) (node (lf 114912455614661) (lf 139654620758136) (lf 114912455614661) (lf 114912455614661)) (node (lf 66528037642343) (lf 1044931877552980016) (lf 66528037642343) (lf 66528037642343)) (lf 3309861))) (node (node (node (lf 10134610055) (lf 3285391) (lf 10134610055) (lf 10134610055)) (node (lf 26941055082509) (lf 1008898681950502940) (lf 26941055082509) (lf 26941055082509)) (node (lf 131956429430990) (lf 720657313366704136) (lf 131956429430990) (lf 131956429430990)) (lf 140203907735783)) (node (node (lf 927828394254614662) (lf 116559171977244) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 4228177943) (lf 9371720695450234617886) (lf 4228177943) (lf 4228177943)) (node (lf 1007709) (lf 97865930522636) (lf 1007709) (lf 1007709)) (lf 136905641205973)) (node (node (lf 119307817394313) (lf 16644595832) (lf 119307817394313) (lf 119307817394313)) (node (lf 106115624206496) (lf 8855337969871575646252) (lf 106115624206496) (lf 106115624206496)) (node (lf 1990885) (lf 1071971071261786192) (lf 1990885) (lf 1990885)) (lf 14093884494345342271550)) (node (node (lf 15369314469) (lf 7822176175558769311768) (lf 15369314469) (lf 15369314469)) (node (lf 8560262142083443753096) (lf 9298113881832055013440) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136905372803301) (lf 12751192120) (lf 136905372803301) (lf 136905372803301)) (lf 3359031)))) (node (node (node (node (lf 1204357) (lf 3539273) (lf 1204357) (lf 1204357)) (node (lf 57728185999399) (lf 138548666662936) (lf 57728185999399) (lf 57728185999399)) (node (lf 12249124504285399777292) (lf 9150593983432754987092) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16040960235) (lf 107764890763326) (lf 16040960235) (lf 16040960235))) (node (node (lf 110512261111941) (lf 3375485) (lf 110512261111941) (lf 110512261111941)) (node (lf 1450033) (lf 17046683676) (lf 1450033) (lf 1450033)) (node (lf 729159) (lf 882808890184990728) (lf 729159) (lf 729159)) (lf 13577312605488510992432)) (node (node (lf 3422724115) (lf 1008895937332641822) (lf 3422724115) (lf 3422724115)) (node (lf 12819194011) (lf 9371846796239801221150) (lf 12819194011) (lf 12819194011)) (node (lf 1663131) (lf 8707908114877520871436) (lf 1663131) (lf 1663131)) (lf 66528306077753)) (node (node (lf 1279072873654468628) (lf 1144021520621748288) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 954873085387358340) (lf 113262583201856) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 16443580645) (lf 11006312484) (lf 16443580645) (lf 16443580645)) (lf 3440913))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 128104984289447) (lf 8855392002071987912728) (lf 128104984289447) (lf 128104984289447)) (node (lf 8781650092566125265038) (lf 14161117196) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389533805)) (node (node (lf 10403045515) (lf 107212584484888) (lf 10403045515) (lf 10403045515)) (node (lf 131953275011240) (lf 1135020364117164060) (lf 131953275011240) (lf 131953275011240)) (node (lf 1826967) (lf 8707502790911056789516) (lf 1826967) (lf 1826967)) (lf 8892402629997261095088)) (node (node (lf 10268876933) (lf 1134999473395925027) (lf 10268876933) (lf 10268876933)) (node (lf 16980123837) (lf 113260972589096) (lf 16980123837) (lf 16980123837)) (node (lf 16980353237) (lf 12617629710) (lf 16980353237) (lf 16980353237)) (lf 17114833147)) (node (node (lf 8191210140627843104918) (lf 1135039055815114819) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 131955623329876) (lf 1646665) (lf 1646665)) (node (lf 6912794663) (lf 1098969576328593446) (lf 6912794663) (lf 6912794663)) (lf 3490077))) (node (node (node (lf 1105927) (lf 3228003) (lf 1105927) (lf 1105927)) (node (lf 1342130965958639626) (lf 10603446300) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 794705) (lf 15973638254) (lf 794705) (lf 794705)) (lf 1135037413930598572)) (node (node (lf 94567463469188) (lf 107212987154460) (lf 94567463469188) (lf 94567463469188)) (node (lf 16443220117) (lf 7379454321087469649950) (lf 16443220117) (lf 16443220117)) (node (lf 15101272277) (lf 90169349013516) (lf 15101272277) (lf 15101272277)) (lf 66528306045013)) (node (node (lf 711652314142883974) (lf 12886237248) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 175926223028280) (lf 9150666016837537234984) (lf 175926223028280) (lf 175926223028280)) (node (lf 123709890896033) (lf 103365234393126) (lf 123709890896033) (lf 123709890896033)) (lf 139105067245805)) (node (node (lf 1351843) (lf 6346391613663047041048) (lf 1351843) (lf 1351843)) (node (lf 128106595147913) (lf 8265042170506912530496) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129453998121) (lf 936852088397889584) (lf 62129453998121) (lf 62129453998121)) (lf 3227943))) (node (node (node (lf 13356032135) (lf 3441009) (lf 13356032135) (lf 13356032135)) (node (lf 97318390292645) (lf 11543085084) (lf 97318390292645) (lf 97318390292645)) (node (lf 679955) (lf 10738532360) (lf 679955) (lf 679955)) (lf 140203773452495)) (node (node (lf 1006739465) (lf 131954482479132) (lf 1006739465) (lf 1006739465)) (node (lf 11437512784544167936022) (lf 116558836432926) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 679963) (lf 1098955282677432332) (lf 679963) (lf 679963)) (lf 16980549861)) (node (node (lf 972861642219094152) (lf 16913031292) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 581699) (lf 9150512896649229615148) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 6494001601647080685604) (lf 1990887) (lf 1990887)) (lf 1148555360443678942)) (node (node (lf 1368103) (lf 9297915701458217795608) (lf 1368103) (lf 1368103)) (node (lf 614411) (lf 9298239982621621616704) (lf 614411) (lf 614411)) (node (lf 128108474212521) (lf 15838576696) (lf 128108474212521) (lf 128108474212521)) (lf 3375425)))) (node (node (node (node (lf 1204359) (lf 3457357) (lf 1204359) (lf 1204359)) (node (lf 57727649128485) (lf 7822284261949826400280) (lf 57727649128485) (lf 57727649128485)) (node (lf 100948774286038799349235726) (lf 9298240000213807661152) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16846282987) (lf 127556503011396) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812293645844612) (lf 3473789) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446957) (lf 1080969471201902620) (lf 62126769446957) (lf 62126769446957)) (node (lf 974931) (lf 104462731952136) (lf 974931) (lf 974931)) (lf 132507192107241)) (node (node (lf 1220629) (lf 1135014319085289502) (lf 1220629) (lf 1220629)) (node (lf 1126004373065187498) (lf 9150539910550412492830) (lf 1126004373065187498) (lf 1126004373065187498)) (node (lf 6510321749) (lf 134149814779916) (lf 6510321749) (lf 6510321749)) (lf 136905775554793)) (node (node (lf 10551960965571011592206) (lf 1135017070347386952) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630279) (lf 136352327729216) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 104464611000356) (lf 15906676933) (lf 15906676933)) (lf 3277077))) (node (node (node (lf 4630814725) (lf 3391835) (lf 4630814725) (lf 4630814725)) (node (lf 128104447385737) (lf 8855446045267516456984) (lf 128104447385737) (lf 128104447385737)) (node (lf 6510223439) (lf 116011094556710) (lf 6510223439) (lf 6510223439)) (lf 110016824881924623630630956)) (node (node (lf 7453250302387237781643) (lf 13087473688) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1378164161560985618) (lf 1135023662652096540) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 9076798002143725928598) (lf 81373255860236) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 7852679219)) (node (node (lf 954846693886673028) (lf 11544059948) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592287) (lf 136350717116456) (lf 4362592287) (lf 4362592287)) (node (lf 1040479) (lf 107761669537806) (lf 1040479) (lf 1040479)) (lf 17114816755)) (node (node (lf 123705863954585) (lf 756688302966538264) (lf 123705863954585) (lf 123705863954585)) (node (lf 57729796874309) (lf 131956428636256) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257831) (lf 114360350015526) (lf 15638257831) (lf 15638257831)) (lf 3440927))) (node (node (node (lf 2617368583) (lf 3211625) (lf 2617368583) (lf 2617368583)) (node (lf 1053936882281627786) (lf 954849988058529820) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 7583965257) (lf 630578718380752904) (lf 7583965257) (lf 7583965257)) (lf 69826572574823)) (node (node (lf 1171471) (lf 1335324) (lf 1171471) (lf 1171471)) (node (lf 134153036513428) (lf 9371702681051725103134) (lf 134153036513428) (lf 134153036513428)) (node (lf 15101272265) (lf 8707628891700623392780) (lf 15101272265) (lf 15101272265)) (lf 136905641320661)) (node (node (lf 10330428896601853558792) (lf 13826023502) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115691421873) (lf 113261241024556) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976714764448) (lf 129753110380600) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 1139548161054572732)) (node (node (lf 1351717) (lf 8264852997332330070040) (lf 1351717) (lf 1351717)) (node (lf 128106595131529) (lf 9371846814931498893376) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 107763951239216) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3244331))) (node (node (node (lf 40133852209159) (lf 3539313) (lf 40133852209159) (lf 40133852209159)) (node (lf 130303739125925) (lf 1008900880973791260) (lf 130303739125925) (lf 130303739125925)) (node (lf 1728659) (lf 8560027915313891016712) (lf 1728659) (lf 1728659)) (lf 1144046262788374734)) (node (node (lf 5435940873) (lf 756694358199435294) (lf 5435940873) (lf 5435940873)) (node (lf 3825541145) (lf 138549069316126) (lf 3825541145) (lf 3825541145)) (node (lf 104576584825608356753915930) (lf 1044938477039058956) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 2023543)) (node (node (lf 2080612379) (lf 900827140743299136) (lf 2080612379) (lf 2080612379)) (node (lf 1663171) (lf 9150539918246993887276) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 91270471270436) (lf 1925283) (lf 1925283)) (lf 9408965512754617893054)) (node (node (lf 126455112851618) (lf 7822194189957278826520) (lf 126455112851618) (lf 126455112851618)) (node (lf 13893197963) (lf 9372081002112122585152) (lf 13893197963) (lf 13893197963)) (node (lf 136904835670185) (lf 936856487249707076) (lf 136904835670185) (lf 136904835670185)) (lf 3506497)))) (node (node (node (node (lf 1335435) (lf 3457359) (lf 1335435) (lf 1335435)) (node (lf 31339370061833) (lf 9371810764144247308312) (lf 31339370061833) (lf 31339370061833)) (node (lf 114912858300559) (lf 9372081019704308629600) (lf 114912858300559) (lf 114912858300559)) (node (lf 15772246187) (lf 130855843250256) (lf 15772246187) (lf 15772246187))) (node (node (lf 1138699) (lf 3383707) (lf 1138699) (lf 1138699)) (node (lf 7583703081) (lf 927851479636181020) (lf 7583703081) (lf 7583703081)) (node (lf 103367511432038938879508502) (lf 114358336749576) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 132507192074417)) (node (node (lf 46731190509573) (lf 864783491727163427) (lf 46731190509573) (lf 46731190509573)) (node (lf 1126004372394033306) (lf 9298167906335885885470) (lf 1126004372394033306) (lf 1126004372394033306)) (node (lf 761941) (lf 7674611224670521081870) (lf 761941) (lf 761941)) (lf 136905708437720)) (node (node (lf 86441664369572064459407374) (lf 1080980471888609364) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 5302181895) (lf 131954818023496) (lf 5302181895) (lf 5302181895)) (node (lf 15369543845) (lf 792724797640802342) (lf 15369543845) (lf 15369543845)) (lf 3424537))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 8560081976655523119240) (lf 9150666008041444212760) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436465225) (lf 14161412144) (lf 5436465225) (lf 5436465225)) (lf 139104396091621)) (node (node (lf 1946263563) (lf 900827138058944536) (lf 1946263563) (lf 1946263563)) (node (lf 12685041829) (lf 1135030259721961500) (lf 12685041829) (lf 12685041829)) (node (lf 8120901717) (lf 936836692819181580) (lf 8120901717) (lf 8120901717)) (lf 16577880243)) (node (node (lf 188435) (lf 954870334929666092) (lf 188435) (lf 188435)) (node (lf 12953575583) (lf 7600923341861002149928) (lf 12953575583) (lf 12953575583)) (node (lf 2089183) (lf 1071944682177413140) (lf 2089183) (lf 2089183)) (lf 2056427)) (node (node (lf 123156108132504) (lf 900803493189877784) (lf 123156108132504) (lf 123156108132504)) (node (lf 99135754527527676485877828) (lf 136355548954736) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 1062952877561839658) (lf 16577781927) (lf 16577781927)) (lf 3178789))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 59926672416811) (lf 11274616860) (lf 59926672416811) (lf 59926672416811)) (node (lf 132506252353743) (lf 76974940848136) (lf 132506252353743) (lf 132506252353743)) (lf 13503584177088541573222)) (node (node (lf 5301854223) (lf 107215269134364) (lf 5301854223) (lf 5301854223)) (node (lf 3825623079) (lf 8264916051025648255006) (lf 3825623079) (lf 3825623079)) (node (lf 14564270233) (lf 7674638245168773726220) (lf 14564270233) (lf 14564270233)) (lf 16443662549)) (node (node (lf 10330573028832560971784) (lf 16107462768) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 869299194305052832) (lf 136350985551916) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 876647) (lf 882809991307231294) (lf 876647) (lf 876647)) (lf 2089087)) (node (node (lf 11611218085) (lf 9371657641756916432920) (lf 11611218085) (lf 11611218085)) (node (lf 7969930299079227113608) (lf 9298086860234290741312) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 132506789404841) (lf 130853695766576) (lf 132506789404841) (lf 132506789404841)) (lf 3211569))) (node (node (node (lf 4899282953) (lf 3375481) (lf 4899282953) (lf 4899282953)) (node (lf 103915728511117) (lf 12885426204) (lf 103915728511117) (lf 103915728511117)) (node (lf 102762089264516544363790356) (lf 8560036922513145774088) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 62129856946281)) (node (node (lf 5436219405) (lf 10940039198) (lf 5436219405) (lf 5436219405)) (node (lf 66524816023593) (lf 7822284265248361283614) (lf 66524816023593) (lf 66524816023593)) (node (lf 2056413) (lf 7674701295563557027852) (lf 2056413) (lf 2056413)) (lf 1040503)) (node (node (lf 2080595979) (lf 1008913531800387648) (lf 2080595979) (lf 2080595979)) (node (lf 6778691653) (lf 9371954890327439704108) (lf 6778691653) (lf 6778691653)) (node (lf 7315726437) (lf 792723698129174564) (lf 7315726437) (lf 7315726437)) (lf 3293443)) (node (node (lf 26940786663461) (lf 9297933715856727310360) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315529797) (lf 9298113886230101524552) (lf 7315529797) (lf 7315529797)) (node (lf 9150634525732254580904) (lf 1071971073140834384) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3227973))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3408201) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786663433) (lf 123155503644696) (lf 26940786663433) (lf 26940786663433)) (node (lf 12249052440094292082700) (lf 8855446074954330406990) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7449960523) (lf 15973449838) (lf 7449960523) (lf 7449960523))) (node (node (lf 110512261111943) (lf 3539321) (lf 110512261111943) (lf 110512261111943)) (node (lf 8707709976289488486540) (lf 16107044892) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 9003002018649834406036) (lf 96766150443016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 62129722695729)) (node (node (lf 1225023082331226120) (lf 900827138461597726) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 12819341467) (lf 7822320294045380313118) (lf 12819341467) (lf 12819341467)) (node (lf 2056403) (lf 8707800028486463782924) (lf 2056403) (lf 2056403)) (lf 17114783975)) (node (node (lf 1269899) (lf 1144019866924613667) (lf 1269899) (lf 1269899)) (node (lf 125907571875973) (lf 9372062976718496792620) (lf 125907571875973) (lf 125907571875973)) (node (lf 7852564549) (lf 96768029491236) (lf 7852564549) (lf 7852564549)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 92919941079177) (lf 9371846792941266337816) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 855758701561626632) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 62129722712109)) (node (node (lf 10403029131) (lf 3539327) (lf 10403029131) (lf 10403029131)) (node (lf 132504104607917) (lf 1144024264971190300) (lf 132504104607917) (lf 132504104607917)) (node (lf 1728711) (lf 6493893502061884063756) (lf 1728711) (lf 1728711)) (lf 132506789224625)) (node (node (lf 10182981046451145187332) (lf 1080956277062393896) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 2072765) (lf 94569274638376) (lf 2072765) (lf 2072765)) (node (lf 8389369885) (lf 9529917454) (lf 8389369885) (lf 8389369885)) (lf 8523849851)) (node (node (lf 105014166282383) (lf 1144037463741677664) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503843527) (lf 138552290541646) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 103365233541158) (lf 7047274535) (lf 7047274535)) (lf 3391773))) (node (node (node (lf 13221666949) (lf 3539297) (lf 13221666949) (lf 13221666949)) (node (lf 1342130966025822242) (lf 9372080980121890029592) (lf 1342130966025822242) (lf 1342130966025822242)) (node (lf 7583965257) (lf 1728700) (lf 7583965257) (lf 7583965257)) (lf 9298240007368016167084)) (node (node (lf 3020136461) (lf 1116999920173121560) (lf 3020136461) (lf 3020136461)) (node (lf 16443138197) (lf 1144050653250650140) (lf 16443138197) (lf 16443138197)) (node (lf 8120901705) (lf 846766899294666764) (lf 8120901705) (lf 8120901705)) (lf 68727329415253)) (node (node (lf 10268893319) (lf 1144008874291871788) (lf 10268893319) (lf 10268893319)) (node (lf 1581121) (lf 9298023796645367906344) (lf 1581121) (lf 1581121)) (node (lf 1585320401457348696) (lf 792723705108496420) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1711436586065756252)) (node (node (lf 319523) (lf 1134990677302804504) (lf 319523) (lf 319523)) (node (lf 128106595147973) (lf 139654889193596) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500755017) (lf 11811618864) (lf 66527500755017) (lf 66527500755017)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3342703) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416805) (lf 1116985074618007580) (lf 59926672416805) (lf 59926672416805)) (node (lf 131956429430984) (lf 792721504474628104) (lf 131956429430984) (lf 131956429430984)) (lf 132507192058063)) (node (node (lf 113259295359110) (lf 116561319460892) (lf 113259295359110) (lf 113259295359110)) (node (lf 11437512784544570687510) (lf 105563719991326) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 761883) (lf 103363488710668) (lf 761883) (lf 761883)) (lf 16712114405)) (node (node (lf 720660063086346376) (lf 16912449571) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115489988768) (lf 9150485875051465343020) (lf 106115489988768) (lf 106115489988768)) (node (lf 1876163) (lf 13959954512) (lf 1876163) (lf 1876163)) (lf 115457101795695841518534718)) (node (node (lf 11611185285) (lf 8264898033328603856920) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 9371900858127027437632) (lf 1663051) (lf 1663051)) (node (lf 132506789388489) (lf 13153894456) (lf 132506789388489) (lf 132506789388489)) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3375437) (lf 1335429) (lf 1335429)) (node (lf 57727112241161) (lf 139648178307096) (lf 57727112241161) (lf 57727112241161)) (node (lf 12249124504285802430476) (lf 9298167936022699835476) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 16846266603) (lf 114361960628286) (lf 16846266603) (lf 16846266603))) (node (node (lf 110512261243017) (lf 3391869) (lf 110512261243017) (lf 110512261243017)) (node (lf 35737416605737) (lf 900825483422728220) (lf 35737416605737) (lf 35737416605737)) (node (lf 974937) (lf 936852085713534984) (lf 974937) (lf 974937)) (lf 13577312605488510795824)) (node (node (lf 3422773267) (lf 1008913529518686238) (lf 3422773267) (lf 3422773267)) (node (lf 16845889707) (lf 9298086841542593069086) (lf 16845889707) (lf 16845889707)) (node (lf 2056347) (lf 127552744914956) (lf 2056347) (lf 2056347)) (lf 13872496543863466164312)) (node (node (lf 1279072873654468620) (lf 927851487487967304) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1026930679425286276) (lf 116561118134336) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638241477) (lf 1044938478649671716) (lf 15638241477) (lf 15638241477)) (lf 3457297))) (node (node (node (lf 2483134469) (lf 3408215) (lf 2483134469) (lf 2483134469)) (node (lf 128104447402121) (lf 9150539907251877609496) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092016033906830) (lf 14161133582) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 68727060930605)) (node (node (lf 11476787339) (lf 734173610880778264) (lf 11476787339) (lf 11476787339)) (node (lf 131954281685164) (lf 1144027563506122780) (lf 131954281685164) (lf 131954281685164)) (node (lf 2023623) (lf 9002650696090946486284) (lf 2023623) (lf 2023623)) (lf 1085498367919390896)) (node (node (lf 117108257235077) (lf 1134999473396146216) (lf 117108257235077) (lf 117108257235077)) (node (lf 139101174472877) (lf 116559507521576) (lf 139101174472877) (lf 139101174472877)) (node (lf 138553499295956) (lf 8781505941087655018510) (lf 138553499295956) (lf 138553499295956)) (lf 16980599027)) (node (node (lf 8191210140627843104910) (lf 1135039060579942512) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259987013) (lf 136353669906516) (lf 57729259987013) (lf 57729259987013)) (node (lf 16040927463) (lf 11140530214) (lf 16040927463) (lf 16040927463)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3309923) (lf 1006706695) (lf 1006706695)) (node (lf 11611234443) (lf 864777994168942620) (lf 11611234443) (lf 11611234443)) (node (lf 925777) (lf 5239505895649074839560) (lf 925777) (lf 925777)) (lf 1135039063399366828)) (node (node (lf 11543879818) (lf 107213658325020) (lf 11543879818) (lf 11543879818)) (node (lf 16443023509) (lf 7822176178857304195102) (lf 16443023509) (lf 16443023509)) (node (lf 14564368585) (lf 91268860657676) (lf 14564368585) (lf 14564368585)) (lf 68727329300565)) (node (node (lf 1253401) (lf 12885450816) (lf 1253401) (lf 1253401)) (node (lf 175926223028272) (lf 9298239969427482083368) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709622460577) (lf 103365905481776) (lf 123709622460577) (lf 123709622460577)) (lf 139104664527037)) (node (node (lf 1368227) (lf 86871619387416) (lf 1368227) (lf 1368227)) (node (lf 119311039013061) (lf 8855337980866691924032) (lf 119311039013061) (lf 119311039013061)) (node (lf 66527500509225) (lf 1062952877964492848) (lf 66527500509225) (lf 66527500509225)) (lf 3326247))) (node (node (node (lf 7305658333200028598407) (lf 3457393) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 97318390292621) (lf 900814488306286620) (lf 97318390292621) (lf 97318390292621)) (node (lf 1745107) (lf 6125057697579801018376) (lf 1745107) (lf 1745107)) (lf 9372026984762366017742)) (node (node (lf 3288457229) (lf 136352529055772) (lf 3288457229) (lf 3288457229)) (node (lf 4362543145) (lf 123155906297886) (lf 4362543145) (lf 4362543145)) (node (lf 1007691) (lf 9395699724) (lf 1007691) (lf 1007691)) (lf 16980549845)) (node (node (lf 972865490711134344) (lf 17046986878) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 614467) (lf 9371873825534146887724) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 747687701855387684) (lf 1892547) (lf 1892547)) (lf 1148555360443547838)) (node (node (lf 10847144904496058220550) (lf 9371702677753190219800) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 7181295691) (lf 9372026958916594040896) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803273) (lf 15972810808) (lf 136905372803273) (lf 136905372803273)) (lf 3408193)))) (node (node (node (node (lf 1335431) (lf 3490125) (lf 1335431) (lf 1335431)) (node (lf 31338833158153) (lf 8855301930079440338968) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 9372026976508780085344) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943819) (lf 129755526299716) (lf 16040943819) (lf 16040943819))) (node (node (lf 7379454317793297612932) (lf 3506557) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 7583703085) (lf 1116998268757737500) (lf 7583703085) (lf 7583703085)) (node (lf 974919) (lf 7674728314962298044424) (lf 974919) (lf 974919)) (lf 132507192107217)) (node (node (lf 15944596496403) (lf 1144021518340046878) (lf 15944596496403) (lf 15944596496403)) (node (lf 1126004373065187482) (lf 9298113863140357341214) (lf 1126004373065187482) (lf 1126004373065187482)) (node (lf 794717) (lf 103364831592462) (lf 794717) (lf 794717)) (lf 136905641238745)) (node (node (lf 10551960982613777399830) (lf 1144024269602144328) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 5302198343) (lf 138551351017536) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 8560226089090658467876) (lf 15906676901) (lf 15906676901)) (lf 3293461))) (node (node (node (lf 9463472261) (lf 3440987) (lf 9463472261) (lf 9463472261)) (node (lf 128104984289417) (lf 9150593950447406153752) (lf 128104984289417) (lf 128104984289417)) (node (lf 7583965263) (lf 14161362986) (lf 7583965263) (lf 7583965263)) (lf 139104396091627)) (node (node (lf 1155085) (lf 864780748853870616) (lf 1155085) (lf 1155085)) (node (lf 1466515) (lf 1144030862041055260) (lf 1466515) (lf 1466515)) (node (lf 1777753) (lf 792721504743063564) (lf 1777753) (lf 1777753)) (lf 111830139851395719213236274)) (node (node (lf 1237015) (lf 11543273516) (lf 1237015) (lf 1237015)) (node (lf 8523358271) (lf 138549740404776) (lf 8523358271) (lf 8523358271)) (node (lf 778271) (lf 8707800029585975410702) (lf 778271) (lf 778271)) (lf 17114816747)) (node (node (lf 123708011454623) (lf 774702701744455704) (lf 123708011454623) (lf 123708011454623)) (node (lf 44535120437257) (lf 136354475212896) (lf 44535120437257) (lf 44535120437257)) (node (lf 16577847527) (lf 846773498377797674) (lf 16577847527) (lf 16577847527)) (lf 3473695))) (node (node (node (lf 4764852231) (lf 3228009) (lf 4764852231) (lf 4764852231)) (node (lf 1417261) (lf 1116979577059786780) (lf 1417261) (lf 1417261)) (node (lf 7584096337) (lf 846753704886501384) (lf 7584096337) (lf 7584096337)) (lf 69826572574799)) (node (node (lf 2080497675) (lf 548892) (lf 2080497675) (lf 2080497675)) (node (lf 134152365310100) (lf 94568603549726) (lf 134152365310100) (lf 134152365310100)) (node (lf 16711950553) (lf 792710503989641228) (lf 16711950553) (lf 16711950553)) (lf 16712114419)) (node (node (lf 10330573011789929414664) (lf 14228414548) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691421857) (lf 116559775957036) (lf 106115691421857) (lf 106115691421857)) (node (lf 1013431976714698912) (lf 1310776) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 1139548160517701820)) (node (node (lf 10773096719422698307588) (lf 8855148807692109463576) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 128107668971721) (lf 7822347334334842257472) (lf 128107668971721) (lf 128107668971721)) (node (lf 108807751456828358694338600) (lf 114361021104176) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3309867))) (node (node (node (lf 1677795333) (lf 3391859) (lf 1677795333) (lf 1677795333)) (node (lf 130303739125901) (lf 1080958476085461020) (lf 130303739125901) (lf 130303739125901)) (node (lf 1744981) (lf 90169080578056) (lf 1744981) (lf 1744981)) (lf 1144046262788341966)) (node (node (lf 5436219407) (lf 878294296917508126) (lf 5436219407) (lf 5436219407)) (node (lf 8120639529) (lf 139648580960286) (lf 8120639529) (lf 8120639529)) (node (lf 1827037) (lf 1062952875548573708) (lf 1827037) (lf 1827037)) (lf 8523817079)) (node (node (lf 1946378259) (lf 954868685058244672) (lf 1946378259) (lf 1946378259)) (node (lf 1613893) (lf 8855446056262632734764) (lf 1613893) (lf 1613893)) (node (lf 1990851) (lf 6494019616045590200356) (lf 1990851) (lf 1990851)) (lf 3162371)) (node (node (lf 1035920284480454790) (lf 8264916047727113371672) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 1053955576127045770) (lf 7822347338732888768584) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 9150666052579048063176) (lf 1044942878306795588) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522881)))) (node (node (node (node (lf 1597579) (lf 3539279) (lf 1597579) (lf 1597579)) (node (lf 57728186064937) (lf 7822320290746845429784) (lf 57728186064937) (lf 57728186064937)) (node (lf 114912858267791) (lf 9298276037806919712880) (lf 114912858267791) (lf 114912858267791)) (node (lf 9224444023324234301610) (lf 130857722298476) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1006739467) (lf 3408255) (lf 1006739467) (lf 1006739467)) (node (lf 7583834161) (lf 954873077803057180) (lf 7583834161) (lf 7583834161)) (node (lf 1777875) (lf 127552476479496) (lf 1777875) (lf 1777875)) (lf 132507191877809)) (node (node (lf 10182728842672787832836) (lf 864783491928686632) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1581245) (lf 9371954882630858309662) (lf 1581245) (lf 1581245)) (node (lf 8389369941) (lf 846773496498749454) (lf 8389369941) (lf 8389369941)) (lf 1121531563521933528)) (node (node (lf 88521357615247) (lf 1117009268907638868) (lf 88521357615247) (lf 88521357615247)) (node (lf 98531217785703672605851654) (lf 138551887888456) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074085041038983332) (lf 846773498109362214) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 1044928033423917192) (lf 9298239960631389061144) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62128917192783) (lf 14966718512) (lf 62128917192783) (lf 62128917192783)) (lf 132507057823917)) (node (node (lf 1946263557) (lf 927831143637172248) (lf 1946263557) (lf 1946263557)) (node (lf 12685041813) (lf 1117024657037197340) (lf 12685041813) (lf 12685041813)) (node (lf 5973385241) (lf 1062937482385784844) (lf 5973385241) (lf 5973385241)) (lf 9224480056519836713138)) (node (node (lf 253975) (lf 1008900885470511148) (lf 253975) (lf 253975)) (node (lf 17114341567) (lf 7822284270745919422504) (lf 17114341567) (lf 17114341567)) (node (lf 1826975) (lf 10738630676) (lf 1826975) (lf 1826975)) (lf 2072701)) (node (node (lf 1008911880453079192) (lf 927825091356753944) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 99135164195684672269221896) (lf 138554572243056) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 12617859114) (lf 15503777959) (lf 15503777959)) (lf 3195173))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 24741897609229) (lf 864783491727163420) (lf 24741897609229) (lf 24741897609229)) (node (lf 132506252353737) (lf 6493893499862860808200) (lf 132506252353737) (lf 132506252353737)) (lf 13503521126143666995278)) (node (node (lf 113810124955787) (lf 109962102112284) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228325415) (lf 8855211861385427648542) (lf 4228325415) (lf 4228325415)) (node (lf 16711884953) (lf 8560081960708442816524) (lf 16711884953) (lf 16711884953)) (lf 139104933028069)) (node (node (lf 88520954929301) (lf 16107724912) (lf 88520954929301) (lf 88520954929301)) (node (lf 106115624304816) (lf 138550008840236) (lf 106115624304816) (lf 106115624304816)) (node (lf 106994141370981130044981282) (lf 936856485370658884) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 14093884496544902529118)) (node (node (lf 95119098552453) (lf 92369177608216) (lf 95119098552453) (lf 95119098552453)) (node (lf 8560226109437932765320) (lf 9371873836529263165504) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835915977) (lf 134152230699056) (lf 136904835915977) (lf 136904835915977)) (lf 3244337))) (node (node (node (lf 40134926082057) (lf 3408249) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304007577741) (lf 13422362652) (lf 130304007577741) (lf 130304007577741)) (node (lf 102762974726248130400632852) (lf 792708304966385672) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 62129856946257)) (node (node (lf 5436219401) (lf 13087522846) (lf 5436219401) (lf 5436219401)) (node (lf 66524816023577) (lf 8855301933377975222302) (lf 66524816023577) (lf 66524816023577)) (node (lf 1810587) (lf 104463000387596) (lf 1810587) (lf 1810587)) (lf 16712130803)) (node (node (lf 10671579283) (lf 1080971125838446656) (lf 10671579283) (lf 10671579283)) (node (lf 5704818693) (lf 9150666019036560490540) (lf 5704818693) (lf 5704818693)) (node (lf 7047258181) (lf 846773497975144484) (lf 7047258181) (lf 7047258181)) (lf 3318163)) (node (node (lf 31338833174565) (lf 9371720692151699734552) (lf 31338833174565) (lf 31338833174565)) (node (lf 5436383245) (lf 9371900862525073948744) (lf 5436383245) (lf 5436383245)) (node (lf 9150666052579047833768) (lf 13960183888) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p32269 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x38a628d8e288f631fb43fa889d108a1ec44218f5d032d3b1e2378ec69f2338a409c8847032e1eee3fc87ba8fcf220c3f34f8f8a36131471481591f1b20fc7c5c8830f393e2638186ff0af13e1e0b88f3e9def3bdc0cb4f859122223c3a44f838e4e3cea7c0c52b1eff1ccc3aa4c238186132403d83971846056c7bec49d0f3222744164f7b8fda1fd444e88450f62210c0cb84e70a8d3cee19b8f3b1e813bce779889a9ef31fb41a54f778cd2109a287c53d068206b4287876e9ea73d4c3d84f758e6e1cd42bc4f4b88e61cd435f47b98f723d2c1a74f738a7a1ce41a187749ee311bc2434f6f8a3214c43f6883b111a0d3c2a486890e913db623784829ed721144214ed38c1a1a547694f69831a3d9e3d3879a9ddb05d409c8eed032d026e726815881330264004809a9ecb14ac3aa4f038bca3c0a43dc5af0b1621ea7b1c6510d213d860678f5f818633e27aec4910a8d3d6e36b86e70af13d66380853d0da61b7c3968f589e1b046c2348f0c9eb31db47abc6610cca15e27aac4df02d53c6629a8f189ea7227441d4f198a8e20ec44e87b111363c6279cc5351e713c7625f84691e393d467188f4f869a3d364218f4b908a1fd278fc4db0bde1c82411cf1f10453d260a380249e8f20ec7a2c89d11353d0e076818a9e8314d437e83370ec13cfe29a86fd06761d8279ec7611e77226c44e87ed06993ce628c8ef11e46223c2478891107a151a79bc6fd1e6b0cdc7914f0f8a723c3a799c3a107c53cc673387469e5f22444474f2d907a38c2795c0c30c5a32fa794c3c31e4f208c403c891100d3c2e26f8f0a904b220c4124f2588d212e423f8e771c613c8e29a87271de21d84790c88f1e3f224444f4f1d88fe056478dc82311221e6a78cc19709361d8278bc7b1113a20ec2a34f158e721c04789c53d067e1dba788c82311221eca787c4d71df93c3623f882511061ea40c64f0b83663c260a2816a9e0f16bc3b64f058e8e151c733ce67111d3c0e380853d0bb215e439b86610ed93c0642287b89dff39a40c647a791221e9a77ec52b0aa93bee421884511093be619a8e3f1def0d3477ac7b11de722743f64ef18e4e1d1a777c1751c7e3bb60c68eeb8f6222743d24ee9828a38ea327c5390c9d3b9e3808ee58dd2134438e41d9806a0762771c2ff0996056a770c3f51ca53b7e0548e9c8b7f16fc2de84b49dbb18643384edb807e03423d0c885108a1e8276cc0a901913b5e2c585f89dab16342fc4ed38b16192275bc5b51d6d1d3e3a785930c993b462d7823e81a7164c3aa40cf819e002c0694ea18b76186475081f89d9f18241244ecd8b6a08b44284ecb81c6019425a480b8942128c4054ec98b5e19c2124c0a304913b1e29484869d8b136c2fa871e9d8702bc12a4ec18a5a1d5275fc7d10f793af600480e29d771f243de46358cfa18d23adc67d0eb51f363df87cd054118d630186349cfb19ec322487b8d2a17ea391c0471cf91c6e38d84a30e45215e43d88569d73061c0c280249d6f019c0fc4eb58faa1de474d47778eee001a42ec185062d1f8626784868f4722243f047858f0a1e8a3adc6030b4618d42af885d111221223a9c75309fa1d6a1c9c371072521862d785f890bf18d415087cd10bd214603381f68f9b222c3ee47838f0621823e4c8890f911de63bc87cc8b73157c3c1885087570dcc03484250b720eaa759c6451d63183c30885109d5f0a843e488890fb53ab63e587d391161f4a751c225039a3ab40f585610ac63a8a756c009001607dc2b582549d57184c12a4ea996a20aa4593479786e201242ce838e8eff1dfc3cb47d191121f42753c6130c913a963e587e391161f8a751c1f71d43004c12a47fd90f61ff274fc1cd009216740f547c190f61f02426c779109a157a74ec61904a9193e29484cd0aa5192e32585630c9d3a6e0e4805503dd3a6644e87b09d2f16543a840eb893a1ed4441883081d303a400980ea97f31124227843917f13a5602885a703dd3a4e2fb82330b160a22748c0b30a213a3e35d858d0de53a362bc86670c91202e29c854f0eda142c213460190e2202a2ffc6010ac217fa745c29f14113a2629c846f099a12d2743c20903fa31d2742c53909ae155272ac53b1ca93a0e054826f01913a0630c86729cff1dac33a461b8c360952723c73d0e7615e21f2ce470362060401243a587460e940fc43df87ca12841ef4e7d86e212042cc83928c2b185c30a85109cf713740b64e7989ba05ba73bc83d1ceb224441140b5830202d2739c52108fa39c60c58e6f904a39b644187a89cd7146c0c585451cd31e9c733c891107939961f484069cc70fd42174e61839a073c11f4e5f8a7a12d43b485109cbb06e45274e5b89aa14e422c8e5309f6154272cc13102d9395e29c84591cab0e842164e53874214e422c84289ca31ce43b8467798f231fc1068c848ceb19dc2b586749c9f056c726c7b1113a1e62725c4df02dd0c563b081718f722114452416782e212940b34313862a143c1894e498b46182432f4e47829205fc0d84e458b1a17da721c29f089e390606181049c7f14dc0ba8e329c7b18ec32185789c77060c0d64e39895e128c71bc08f07c138d626582f90e2138ce19a8e2e9c6314c425c85150a8d38be09f81969c5b145c22684069c5714c4714c44d1c4f13142a140ab814e02ac2884e25838a0762711c03f0195) (ReplayFast.packedGroup 6 0x7140ed41d7838a075a3d6c8450f5920c644588308ff7222c3fd47bf91161efa40ac87110291e3e438878e893b220c24e482f9106220235bc8910d6d200e44888029023224440847eb913a20ba3c0c7eb0f0120e63f58866906f1fac42d47ff8fd61ffa1cfc839073d1e1e41c87868f2b21943ca455f9112157a3bbc8890eed20d644488628d6f21dc35b455f9092157a419c84f0abd20c6425855e89eb20dc27a482f906613d2401c83509e91276418849c900320bc24e439f90020e7a3c0c803073d001e3c080068ef71dec00345438a62150a847c13f032f14dc0cb508d898a15162988544a11705140d647658a6a1d9271ac6f91c6938ce29b8e329e0f14f47834ee98a7e3ba277ec53d1df93ade0e78eb69d9f07247674ec383a23b0a428c1cf10a13b7e0e88ede874b073c1d24e638b763a0230dc1d10c35394629e8e508d7f14ec731438b86e20e2a1c8c371072111d623986be822711d408941eb839a07aa0fcc1cf03f1155e29c85568aab14e42aa45538a72154a2a8c5390aa107de0e781f683eb073c0fa41f3839e07ca245c46f091512162378484891311bc24443f786ea0fda1c6c37107190e3e1b8838e885314ec21445598a72156212ac1d104a910ae29d842a884f14ec213442d8a7610b2217c53b085d1dd629e87748edb14f43b647718a7a1dc20d5c53f035538ee29f8e3a835b14fc0d641af8a7e06ba3b7c53d0edd1dce29e8772a1131cb47fd4f4b8e0a3d2a766c1cf1d993a8e1368ea2a09b11248264f998e3a1c6c7ff86ff1f3106c629f81b09bdb18b46f65087874612d2842c44b0c5a386a841c19509e210526b4c62d1ad1420609d8e27898a14c40ad8f8d1c4d41fe26d85ef0e313f267e48710a0fb04ec1754f078e0e3c1a83dc6371f89369e1038da6879b0f3425a507985ea04ec78e4ffd8a620bd47fe507782ea3e1a83ac897102f211440b50739052225a838c6c10e35201e1cb8e65077e201c40845fb8b2217ea837c7010e3a1c8436b8f029c5314c47144fd98996149c7ec506d828a3e9a2a3c5310a8d41ae17b86f90e21223e4478746a0d3056c3d08712a0cf14e40da8ee8a0cb14dc09c8196a0c711443485061822a3dc282fc11502d53bce779834aa0471cc439785789013220c4044ff9a0461c6a3cec79d11061fc41a647f98dc63fe23d7c7f90f5d41762958fc09137227429a889b0ec1416e29c8efca0b33bec38950578186317282ac6e30e393c6678c8491091e0c52829c6e30e35402603e9008a0a30bdc827c6f90e2541362e7807d06f20f0a243c4d3090d412e05b840a900b20644025049820a0874081447d88d211f2823c0c3031d4116061844d1a15120e24183830c91410e29c81bb0aa94106290903f82363c7281ec07d021140ee06e8b549faf14dc7eb50398f4e1fba81bc60d1f8940268048107206b2024441878ca067030c0845031872e0f027f2c5251fc940be14e8dd8a05b04547c9c4d11f250a6e177829b06a140ae26f871c9e2f146c0ba85371e2d40a6380871ca04f0de41de4f179e2e38ca3bec00710721df2812c51b02ea3e4629b8f90890f1bbc2434e9d83a23a72811c6950ea5408608a818c9c5f14dc19d8e2ea03f088c63b501d88d2045423f4f7787423dda80dc6010f3d400e2929002905321144145019819e030c67147918ff21e4240cc89d1031405e39983270dc61d5280acb51164e0bbc5938b5105320aac6e350138a563aae29c81b509b215520aec1d11d5505560ae849102a9404627984e50319403e7c587f09f2711bc7c9500d8882146c29883e920161e2c3c7889d10e220644208415091a1512805c0c308720412804c5cf098e01f41cb843d0781401e19b834ca00b0a641a9486f90e221ba801c0c30321400625284b30e393ffe38185d90e313ff609d8f8e9ff714f4380876e8fc311bc29686ef0fc13fe63a98ff90e393e4e3708f929f6312fc7d8448788de14b424346779b46088c33b4ff98c7a18dc7c44843908621143fa83529fef116c72a4ff582760ba4107815a9fe7046c0c64ef78a6e3bda7f8c46f090d3f86388888f9fc2223a7f7cf2f0fdd0c5629a83149fc7132c7f14fed82ae3fae2928f689cdb1e74736818a9fd3132c293846902361b2c23f8fe79fa21c4279ec5351e793f66234811b1fb13f96061818a9f5314c428c87271f513f8e0ac87a10e213f86448887e9fbf1eb442288969f3f3e7c3874315862a065a7dac53d1f693f7627e84ff062d3f6e2348fd98d9611fa7ebc1971dea0d427eac42101d13f4e779834e9fa339d443f4fcf8dee3c8a782c531098614647824fcd88d20de423d47e5913a1f927e5c87f0e213f267a2887c9f8f0e5c416c89d105a12727e2c7050e0e15e27e1c4f31e7d3f0629c845f09aa15423fbc7f90fed2076438881c9f7f046c7dec6cb1e393eee31680c308153ee67168fb789e2063a7dac72d0edd3ece03d815a9d831bbc7604fb1823605627d7c0c319813e1e29b833b1f0d3eb619683669f57130c28d85469f531d847a385469f4f14fc1a18e3a890f04c42434543898211442a14fa588e614427d1c5b50bf53e8605580249f3f125c1e04f9d8e4e3cfa7ccc5e51f3215e27bfc3231efd3e6e03d81569f3318dc39887509f2b14fc7ca4f878e4e3e1c7174f978982114c2a24f95867a38ea7c9c52d090d3d7644e889b1e81)) (q (ReplayFast.packedGroup 6 0x452403d807316d224ec00386fd0ebe20b432a86570f0147fe17c8fcaa3fb44ec5c24eff823614840ba8eff1c5147ee88b8418a3f313ec2a851f7a3da1d4a8fad1e7164d3d663968f590e0242243b683571ff1444e41e883f1cea20247c59112a3e71b044178e34a3e302a412a51efa20a20ea8f6c6a30e3547ae01e8392a3d30dd428851e785520d7a8f2cf6b1c61478e03e8106a3c314542a251df9ea638c28e2c6c11efd05c60b887648dbf1cb438090890eda0d5c81487210eae1b7c36985af238947762f5871aa3b71b2c87951d98b861a428ebc5af1ee9475625981b0a3a701ec2e487a0a3a318740598254a39f1fa43f38f011f8722847e151cd8ac609528e5c5e30bda15e28e4c781000d40de3ab85931f6a40dc3b851c78b2647163068578a3873bec71a51c18e720c5a8a6c0dd229a105a8dfc5f50e4143e687c815aa37b13c420551bb81ba040a5b7c0dd16dd46e606e8194a29301c40a99149210146de41f8f8b10761f9409d815902b6045403882d504820acc0f682e8a36b084c6e34b71a36a27d42628b70a36b12fc25c89f6a36701e47c747ff8ffe1f1a6a0cdd508f235028d8c66d0cd615e28d7c595071d46b601291ab8302037c0d551a982ea38ba8d3c175032d46961bc8e16a193037486451a381ba43928d0c51d1cca430c23d4fd188f63f44387519f8f4a3a6440c9153a2a606528ced00b0d02102a8cdc599071546662f9845f07c5465e7348546a32b3dac2a35193828e02528c8c5b31c89463e1d08426a31b408c3a850b78f4e3cbc85b518b89de102a8c4c82f1012424a894c62d225210128c3c175031946167b58548a0f718f483d518380860e328c0c4b302d545fe2f89052a2fb0e5c841517b89be45e62f88720a2ef145425c844506f243028bac5f10e354316862847ea2e7019c0fc51718b9e41428b7c73322db0c9c3ac516b8e021c828b4c72d22cf1c043b64d01818634028b2c4a1096205b28b1c6fd217545862f585789ec703540798f63085d457e26f816ca2bb16741c9515b85a23a3c16d5159896605ba8abc81d108145560a2816ea2a7126420a5151886a420a8a7c419082e12648a6c4f10329452e1d08464a2930ddc23e51478c1a19228a2c0c306f2201a8a1c0610475450689e879aa27f1e9c0c5513d8186443a89dc13b05f23ec289cc377080d44de2d786729e530de428e8f2908f944d67f3847ea26719443af513180860e3a897d0730e8544b625981aca1d7116c8755095a12a11fa895c40b225313bc3a150f189921b042458377078643c41df5127807a024a892c0d50361448e2059121902a1eaa88fc05d01254466067862d223144761a1911b8e721dba88cc0c31a21445e40e87b6a03b1b0480e511388fe055c360849922261c6a88ac7270ebd444e2e183c0a22312bc390510f8a4a1e9c408818b221b13c4203510b9e360552884c4ef0ebd441e2798760a20b3a647a28fc39f8638ba750c4cd1d41440e2bc910187e6198c21350ff8e4e1bdc3af47a1a1d21e8482750fd830606c287dc039012543e63c288a6a1ef15b437950f587863c9e793847a9d0f02bc74e481b8f6a206c74350f3a1d21e8471a50db8676436c79f50f189321c340ad50ef8dee1d82830c6c120c143b630a842307ed413e17c904ea1d70e8421450e982760be40ad50e78dee3ea2872c3970829438e2e9883110a9438601e838c9f3f17247cf50df814a034286ec4d70ab1436e4528f010335432e8658820a1b3135c2a84e718a4e046c7388fd8a1af04e40ba8194a1ab1c9c3a150d38a2a1b2c71890d19cee11ea867c51b0a8e05d4866c83b21973a640ca50c983163bac0ca50c788fa431673a883d0a8d430e40a8826a18311f473a883d0a8942ce8598774a17f052401250bd8dee42ee3938760a173060c0d550b7a0221d1a85ac62d0d1d42ce3288418a1630ccc3b2508189b617d484083e0a15f224c3a350ad8b861c7a855c599071d3f2e25f86cb0a3e11fc78e8e7509363f2a854c3e90829429e2788414a14b052408950a38b7607e2850c3330361427e3108752a13b1cb43b850078a4a046c7d88379200d426e3be8832a133163c1c750978996046c7ec90959e36055a849d0930e1d1dde3bb8792a127125c1de50918e5a1db2841c3e908254206257871ea09b3db47b88133071d4026023838ea00f3c6c23e4ff58bea0f7a7d5c58f07153e5e1d083da9f1f0bd48404f7b8d821d0a7bbc039007a1212792c06309693c363608eed822a1222750c5290aa13a5640c880e9d270bd47fa4e8d9d2617fa743c5332105120e23784829ce718347464e6b89be41ba72ec43d201139662988f8e913b14c47bd48918a6e3bb2445c5211e191ec629887b087cb14fc1f2488988d239ca441c5311cd5220625d904c90ef1454792487185e6401a433c45b1eed21962988f9683b316240ec48638a623eaa31ac57d0c6909260e3824890b70744750484f840e3a1a425c20f1d2921262698e58908b06d472e41998a6e06622a5c5310a950ad60e582b483df071c0f7424583920912125c1c90495091e0e48246849b0724126438186d60e0220ac533082911fe234847e88f711a423d45498a6215223b0c5350ec1067629b819c832b14dc0ca419b8a6e066a3b1c5350ec51d7e29a875e8ecf14d43b344198a661062209c5330825105e299841683b7) (ReplayFast.packedGroup 6 0xf261eb83c9096930362d985b10969288625c84bf09762882517ca2f098a3032839c81108153ffe2c6920a9f93072412c81d89137226c2a24fbd827605627b4c37908f93cb68398ef09e3b1c9c7e487609c5f1c446aecefb0a8931560058254970b0de48d04b83814609125c0c45d0aad057613b815c96ff02a48e64b7789ce139418a4b7185460a2a5b5c2510af12da625e86cb0a3e44d25b2c4d50aa904961bc8d5c817b049405e877c95c70e8422d83e295bf115c2a44adb8a36461a44ec335027e22741a6402d805a2d5a56cc4a10aa127de04c8c5c929347ac1ed49478ede1dc4382907b1eae23ee376875291f31f44125402d805a27c236fc0c306f234121d8c5cf193d00b65a883b1036e29b401689f711f2417425f81b70dbe23ec717894691f7417429584bf036e148486c843108ba23ec56c8adb00f6451247dce2f0dbf417429584bf036e23ec36f894795c22b6409d82f9200d23ee29581b709ae43645bb8b6f0d823ffc38d90290bca1a844a38949231923e647c8535097e046c290846915be135c47d86c108fe20845b7813b0dfa41e484a882d164e01c403d839523322b6256fc11b0a422b7c5718ae095bf485c0ba8f87170923ee06780c30e3617c42f78b2701320bd403c8c5491f32d945ae84d715be1b045b78ae511f223ec8374b6582364852571cfbd15c52b7e25f84d70e3640a42f885ef15ca2c9c5b4813905ea401a4fbc1b715be2dbc36089f7170214ac7bf49f796de1b040ba90cb16fe135c8148f8717050ec61d889f09137226c41d493f9ea647821d8c3b116e229b44fb893f16c92d8e3d38f2c927f14d408d852108d22d447b48941127e04ec37e8b6316f20be489d8f1d0f321e6c3608e99105a1e9c40891a9072a0cb456e87530c4218f4061818b02e613c4205843108721ccc7bf833d062e2dac27d82b91ce6109a5b1c13b16c60bd48bf8b2696c7046c2908f1d0d821c6c2f7900716c53da65a881bd02763da281bc0cf1f1f030c6774f6996fa0bd4593832d1eb30aa473bc33d06bd2e1e22680c311052df608d8e5896f701e42268f8e96cb00b45ad49f794da0ec45b8802d16a227dc5b2811b0a422dec4a0893f16f22df409d82f90df244ec3968f1d0f321b043f2832d0ea618f483d8fb50eda0ccc7ab82e705663d2a5bdc1bd0276148408d8b7b08fe42544158e750f5e20f42a280fb03212dee5bd8341241a3e2c41f8e3096f71b0473b8b8705f22dea73bc72d0ee20c8c1af86990ea52dee2908b7b1f612d965a88a6d005a2dc41d889f716ca250449f8f5916f92d965a88a6d005a2dc41d889f70236148473b920516ca2da477fc5ef20a539de5a88a6d16e20ec401689f71dfe2dde57288f911f63d624fbc52116ee2e0c4fb8b7f22762dee7c5883f0a8d27de902920715be1b047b443b194da00b44fb83b113e127e6365871087632dc44fc83b096cb01ec4328453222527f626d85ef07b527e65bd8b7116b2046c2908e31107a39d423f86c10e3617c47fe8b2687632ddc73b811b0a4238c441e8e7508fe1b0423e883f1f1620ec29a846902761bf47fe8e59105a055c1d88b2693ef2dc40168b5116ca27dc4fe89f913fe3c544fd86cb1c6220fc417833f20d640da5b2ca6d005a2d945a84fbd82760be47de4f039e061c6a84fc5b503f13da60ba888a96cb046c7b48e77240638c441f8f8b241a3bfc5b283410236427a73bce7716fd3da60de8f6923fa046c19e909f9ffa40de18f91f49ed33c545c14e7796ee39dc5c04b7b96ba04ec17c8b7a96cb47fc57043b1876245245b24e779c6239dc7ec4b7b82363f2c72c8b7a805b00b45ab4f438e5a0c8c19f90371efd3c4600580929713195c68946dfa38a2dba016cb5114da1b7c0164b6f827205d425f811b0a42425423f882110563a643d78f4303292db6360909e8dbf2e244f884bf023614ac29081b70cf61b7c71786fd16ce2b8417c8b6c96cf14ac80b46df897e046c2958521036e2d9c47c88fb15ca1b7c57082f90df22db68e291348dbf14ac36f4b6796ce05d408d85211ed244ea5b3c139097e046c295852116de2db45b3807b238a42525b6c17509aa154422c80c321922db25b7c13902ea12fc08d852b0a42436478880c3031622241bc87a516d23a6422c8b6f03293c46844920706661b040cb8f1108fd1b7e26b86de97132e2490989fc9713046c0db8b89242b48548ff5217a276393672691a8a3ff47fc571521596be432e09c81751ce23f6484b80ed21952e260db8b891c5e2b8c909c67b223138be08d852102ea030c0c587a51d3238ba5c4c67b171244645c24b898cf63c545c491198c964462908c0410191483e0578024a41b44ec5c3520b8b161d4a903d08906ae1c6c3a9858b0ea61cb438091470ed900b65a8802d240e29b2904c58b0e35481e1918f60a40b0d0484451fd9e2a2df2016ca6d005a47f45ab40738b7201cc00351fda3fa27dc901cb7b16f2480608d91fea3fb38c441f8f8b240247f44fe52019c6220f479788110a4248044fd86cb08ae480c2778fbaa40718b43a152019c6220f440887a70a42046c22b818d09e23eea016cb57005a27c249dc62d081500b65b88a6d16b22d4478a8521023638a441e87a7031a05e40bb84f302361484714883d1cea11f41b5847f0d8220fc7c5883b1e8a14c4234813b1ffa39640ab8b27005a))) (q (q (ReplayFast.packedGroup 6 0x4a4e0289284a52308ac03085bb03ed4a3e051824aa51b1824125528b8d064a262d185d4a50f0154942c5ab03dd4a0e33d9262a50301542d381eea4ff05d428d818a8e3b1c8438e85d91eb5478625c91e0a4fb20dc3e7527b8cf619d293cc5bb10a13afe75f824aa4ef13642aa51cf827e0cec8e782eca4eb137c390527380563892938c61304e23b0a90cc5a30b024864937c02f1c4949b61e98796a4d302841255267872e10ec20a5265806e48c236ac58d0b5e186472286d50af1498e3068644a4bb134429686e11ed9495633383a7084d02d606f80b4a4971944217524187aa163c01e8390a37710e48dd52238b16164c38c5221898210ec2a251898982152a3adc57d0eb53976033922499d3131c2e49188999f333c3af848f092e15148ab8412999f228c452881d1ed6104c246854498eb33646bf826b1b9d276638f816d125700f42c783d5071d233e309859704ea1922463c2732421079639683232442079400f8573118e1d5c467835f12530a9c49548cf9f6a422419188c70ea648840f2872d0eae1b0429580190e0e1bd44ec81f70a26256c4b2801f0022032c63a8929199e233a63ad25112bd276619188c72442079439687570ae6007c92b892b84aa309a463c8c7244207942b3857312561924191835f124b09c461348c79f6a128c463924d244207941ba872d0c4215cc00f856700320c8c3b886510e0e12bc844836106be06cc14686990c92495c92d867301c610a4218895f003e00440658965244623ac49280c30b960bdc67448c786461cb4760872d06461d5449586c12442079484488c711ee26a2495c3230e5a1dc434c835e91ef231417c892a918f0c8c844853d244207941ba8fb509521cb428881830eaa1b0400885730ace0064383867b0c92495492b81f72496231c04888f70b96267e4cf8d8b1ae6082c63a499f933e07fc10b8c7c933f32241008daa91ef248c47b88cf16de22c2495c99d118a40fc47648ef81ba3972463c8c7133e23bc4ec892b05ea4102911c4c30a96488c420522183a20c8c0e983129fff0eb42fb4c798b2a16643a94c7198e20854104822118dd31c6638821b040631e27a1cf431ba131c69208c709e87364c1328cf89d7b3af406541e586460d7c1918fb50e0e1c14934926703c9333e061925d0623333c16f8cfe83cb0794934872d0646498a0f2d26524d249b43968fb506463ffc2b184b324423b0c18882ad1e8606c429583610dda07940de82db02c608fa936c72d06461dc434c88faa4d704ec5be524fa49e364a934c3231f6a1cb43b892691f894926935924919a60984663524984c64922935ccf71b22097c6de526586461cb43b8926524d3183430c8c270ead49961918fb50e0e1c147e2926524cf38f447d52658e5a1dc4191885b24c71bb46138754a4c3002c00d8134a4bf002400a8134a4bb130c2258e2ea4b71a5476b5259833e02b4071525785460d7a92ac27b06bd494e3c88846927f12e449f525185ee48fa927ccf904be36fa926c1b920b5492e7ff85f8a49309ac6bc403f807e05b274bc52d0dd63a5c7b652478f361e9c0c452459cd2063a6aecd5d0e25490e10d82212483083c6b6523f8986172c82c8546a2e702ac1f580c8832316ec8b941898312139c0c8523d8986151a91dc52d0c7a1bac3a85239882e138c2a252378ee21dcc3838f7495c717cc571523581c2037c0125233808648c605280ca9f7320f440887a70a363ee2917c0a901953e36262845300f6152c7c690e8a45b1184915c6b308421aaa022c04500921212914c56f0ae619ca913c5630ce548960fc87070b761dd25bbc13f0df2130c19d8b7723df47bc2a34f7d905e3e2c7be41cb838e072c174522390de1a3a839d073107948861898317030e095290fc7b7103a1ed429b80dd072e1274275c4eb082944fe3d980c30a4a44fa90ec4cb02b1486e26685290aa9474e26591d29efb132c7be8e34a0c313bc2094f7da0c20562713ce3d0ead309e27e84ff063105c619d8171235124ee2df81f88eff030c22481028c5314cc09d86f909960e5c03d9149184e3df2236c3f500490fae01f804309090ece05280e6873f113c49d40bd8e8603148c5405389d60fa41f5882d1066014c1cf4075888a146426285311c4e056401483b300ea0ee441684eb08da101c202862910661dfc05e4f138e723c4a90cc5d5106e1f1a90bc5f30d6106be0c181aea42b129425883e0a3bf477c84752139c6a3bec714520d8b02389475dcebb03dd47262cc83e08b4b0ebc2d291c8a4171bf47d450c58a2a4312852c17f2149481e19e81aea40b12e4290844d01861514441883d09e2204473a840b16da11fa901c42108c947fe09d8e58a3fb02a48fdc037019547d61f484169f6f3edc20551cd8d823f8a8e2c6410ead466626a9198a17f052c85f512d823612fc0ba809a8a1f44b42aa84a3094a143a896c4ff09fa0d0489683410edd3f1e2998fc69fcf1b2c7f3503f8a4204ec81f518d82ea41928c3c4d508be15628a4c4cb00f643a27f3cfe708f506768fd819ca28b1be45b451358c661d22889c641051541ee83d9135222636da89ac25904ca334a889c25f19b141ee6bf907b1af1432e12c82671b7943261308dcea0f7096c66343d789860f5a04dc1390136419283cc04707253d1e3b28f470a89276609f813b13b10f5e25e84cb1455) (ReplayFast.packedGroup 6 0x10528d1c44907d2468a763c4cd1d8d4f3e26a83a108b20f729e6c29316c14f2e2248108a793165414253c78c421d12895c8111e5e44aa9e2c37725a54f0e26683eb271d4f060628d10929311641d084d512924d229dfc29f177d4ef63f88350a0cb0bfc26586f706724192405c44f018a18c4205477b8cd211745c0880b0aa1124e29b83e901ba10e49a381950926200c3d9417d86ee1b04984411f84b2364a02bc05702f605f43bd8795023d1c4637c82f30e214eee2c585f6a7730bcc77bc13f1ded4b663f88ee385fe20bc7c587e7209e38d496c8ee305ce0bac35a810d056a3a9442553b785b6164c98753b58d961d1a7c2c7ef09e63e123f1c7cb0fc60ad29d9c34506314ec638387748eb31bac3218758a75f159c2b785f8a70315849c053ad8ade15dc3849338a75730342fb53a984723adc12152ff8ade0dcc2b9837525fd4e9e138864aa74b017407153a380fa27929d0c2a306cd4e7e7a28764a73b0f4c1e8824322bb01248ae539b871a0e2c3cb803d0b1e090a9ccc07b18d94e5e63c838aa20f18c434950658e2221f474c8f45220e4192834c07920d14e5608a939383ba0b6a9c8c0a501c5021e8a18087048501ae0f981f500d616fa9c7c4cd1d8e42ac969538d87a63ddc1c7538b839a0744141440f8486472c9c444098812138c2075389848608e42da8e448f4301e42e587a0a70f07745b85385a70a1654288873d0c8942661e890989fb712f47ed53858b2a184432253838c2619129c0c56b0c894dfe17c8fe2a6fb037420a537b80ba0242985c7272615289e5198379144d4de62b185710de54d4611d935104854dce9bc9372a6174c2c85e53798aca15c43225377886a152a9bac24f06314dce2c986f29f871ed47e153718e5a1d5a9b7c33f1ca1450e8a18242a6db0a9c1af536b8c7215e29b4d2e103ba450e8a18092a6cf0cfc1b053658d9602f29b1c6cb0c6643529b0c633018a102a9afc33f06bd452e1f0914b07bd4d76251911aa6b70de4709535980c20252868c44506f243442a253578eea142c9aac42b085e0e842334e918a7a1ce47488318a6a718cc3a2535180c207e205ecf2f1022148c31980bca69f0734168534d8996056c38980710b860902241c4cf09054d2e004800b01c54d2626a84591e654d1e1f480dd032a445c20a53458d820b6a9a1c29306a54d063a4918b89ca462a418c62d0e8918ae3158625106141a62659068a67f1a4c99ec81710e54cee0ee8238a6730dcc23884b4a66f18c43474113856e050c08951818946460299ac14700dd379e23c8de6a6670f8c1ee93318b1e0e4a997c05d006e0252996c4690a3a200a472c8e511ce0092793cf2707793ca622385c91e51244e489891500494cae0478166a6531bdc19c8f22a64f135422c8552a64b148c1bc8fe69ed314747b452518df24942823c525208d43ce26590f28f43132c3d050ed89f643b286dc13f21b53ca625d8f28a5c7184c971526984b649a2874c32b24ad432612c90c8945f0f5c51750d38972434a827c4cb209d1ade26590e888d711ac35b478186da1e02986c53d26194c8e1968944a6431c9c7a0525b8b5e496a05ac3f50169231e05488c6a63f135c81448678a7a219a0ecc1c503b1430625c851521811c160a28704a5a71334969524d89b24932287c1b70a1d4c7629590d8a6371ccc98cc3271d813d2e15c8f4a9f7f149c7df531785e63be2830c65720c21d8a78cc72706723c62236c42d08560ea423653158a861144420877190de1a4a382c1b31f2910ee38387051eea3d5c3b8441388760e5c20953138a2243b605890ec9fc31bdc7f08ef0a623023c424530f85b60b4435d86f2a5df113420792ef23c14c36238837309be1c0425a49458dc61d4a4a1c943128a18c44d749438c5a18cc4a1530b913e3cbc3a15309899a14a47b653078e0249d2982c3712607134c0988484a603023c97e52ff8ce210ba975c23103d531c64af865712e1213e63892eb109e35cc1098c7ca5fb0dc41b984dd07c14bee9149166a5f3126c0cb52f785520d9a97ac30d0a214bce39987569c6f17cc71b4cb3818632ca978c7330a21263e21a8445131d41ce28b843507d241cc8f052ef902a2102976c64106621d4a975cc71190a360c1008da293fb0dc41b989fca5d3145492291e0a5cf134424252e5828a3d5249fc93f032d4b8e1388648a5c307741518242a5bf1b8c26f9028a5bb0de44bc52db932e0de44d052d985fe487296bc32503ba0b4a96ad2630c8a183c3b6512f8a3e44bc23f50b5889e42d27cbc45b1f2d4b4e2948484a2c317848b0488b897e222a3a5c29725a51d163a284e50e954b4e317868ea5a3136477e4f9189ca13cc7c852cf80864b362ca8392a5972d1459f86cb168d4b264b4896d0af14b1e1618316a58b074c0e8831a82bb02a40ae51cf8dfa473a961c4750af1212e0e3884a81a3003c06852c180860e4a95fc591257b01040f552bb8b6a07d295cc01304a94ade2c88235007607aa95ac22f25311f163c387c4a5672b1452c8abd16ee2b22958c3d901294abe57e837915f14ab6302824aa5570c946255069827241a2954c657174d4a9e2dd81f4a54b182447c52a38cae2a02950c06703e54a7e57380dd171900e601c8094a53b01840fb529b80c207ca94cc061252f16d40fb45038a0613dc8e24bcb89822f2a94ac7271e31)) (q (ReplayFast.packedGroup 6 0x4cac8358b26a3c705d49268b5916ee2d840f2893f8666477a433c1750d821b2c5af924d065a2d6409f8b7716c2079439683330eaa24fc27d844b088a10d45ad8b5310ce2d528a9c51b0a8d3c163658f049123046c4484199833606642489152a29f206474c914e9b2f0a648f1448d8f6e365c40e848d0831138e2a4854b09c65282a55c5190a9151ae2209117a14e20ec88b50ed8a1a43b27b4c4b928d513a625d8f6880a713a40294f7d85f23df27b1c0f51ec545ce23791729e33146478c46d583a21b5290fc43d243d476e25e91daa1eb12ec87a5007897e401a84ac4bf2129201e2198806a953177c38c54a7853a173408383c101aa44ce1ca8497226610baa52c5191ccd525e0748d38a2231284888548381ba2e929bec13f2905445e06e8441292e152c27384e3091a066488b937ca94702bca0b54a189224532a1ac4e70a91453606e9435082d1dd606e8441292e1524199883b0eea3a6440c86512299527e5b48846a91f4414a47549d845a0ac2a4dc5e50e3d526622090a6a313114c8c4549788821524853883aa92b17bc38d54939d323d143b1876509e64be27b7cf451edd331e1348cc6a9231c0c390548f90761522a46d16104852d2603d8b48a9171c9c3a44d21995603e46904ef18d823bc2a44c2ef06a1221644286d0a0c31d9424b9060913b1314178889ca8fb01e4a3e548788ae46caa42c4c502720cec37e91ef1f22139c18a54838dfa0c52a40c5191f3a115c8c288a4a8ff160c84d547d85ea056a419c6c70d9e20caa3dc019003e0dcc0718428a14f206474c80dd0336066424c90a6a42b023c90a5479811e17cc90a5477826e05b27a4c08f05b639ec0f18f488bb7179c2ed521589ba48540b6547581da32522edc5db0af151ce3928742a3d311c48f4547188ae152a9cfd39f10752f262208bc8a8df114c22b8bce88d711ac84d534f83a64d3aa36c0851cf5399e7338748a8d7145423d54698c5e1d22a33c07102d951962f983daa8c70a9c12a5461854e4d7aa2fc3a70b8151761f6909aa39b04548e6545b86ee44a28a6d45b088245328a7c0dd229d441e14b9106a66f0a5c99b4f9f80f63e7aa2dc4990831516614b86928b731b0c2dc52398d961c3a90bc2a9242d3e962bc8e471f49454e27385449b670fa406e91529b2f1edc74c881d107648e2209c41317b1326e64d8d97040236ca98ac6ed22dd49fe2e49314a32f146c8cb927e9f4312ac0a38fa0a2b3128c8ac54578b964142a2ac11b08fd4cb61989392a4771cb491d843a87f30fe49965453893a20fa245cf710916133c3cb443b88761dbaa28c3451ab14eee74c8e3e9c8b3c1c9dd8e450ea1513e14a834e88a311442a5544d90721f3a831c5c920c5512e24290ab1ee145461cb9189107620648a85195a32a1fd2089c1290225512609f833503353d4e7a98e3ea88f0c9c6ad54458dde3b1aa21c6c11d8d510608e909aa87f081c9494d4f8692353aa1ec1d303a20c4aa1dc4fd0edd50e61cb8433077d3d5e3b68f4b1ead50de2ca85931ed950d640f87bb032950ce1f98426a863149c31987e9285f3f7c3a4542d8d82122289cc3e9227150ae2b58646a8532284417870e9fb742f44118fda9c9f04e4727819493f312f44fc54258d96424a894c52322514c962639324a2e3131c8b854118d9641aa98bc34f207340e40c7488981860de44444185956a0de45524113830a044a7ebc089025a059a752c335027e3f5a442c55f10f11fa6292941c82f703745d34057a62e015c2619409108e1fdc41f882f10761f9474c86f905e60cd409f87e9110a38cc175871306a2066c361817b00aa169c10482b51d4a07ba02bc05715092da63fb834e80af50440a79425262e1b2c28f84bd08d214dc37c82f3066a04fc3888fe716d221f41b580331d321f944168e330336072c02b5427864a356aa12d21b262e2a0aa11c293069d508628f93298d964ca268dc0e91a35507e8078352a83b03040c7541b81560fdaa08d41105fe355aa0ccee30f69505e03380e2a82b0fac065417d880a05f43a15413864a29daa08d31713711ee63dc8196a81f1dec334845d09f613f421384af0ed94d0631685270186113c0c787ab0f5e205444c9340a2fb10cc8be540d87d24484203540b898650227edc51f1fb53c0626c85528fd31be409f82e70fd23dac780940a910b1c4443e88851d323daca05ce3309ce151aa04c5190a8d501e41c87c69c5f130c71754058a461d242778404a33f03741f4919f031d500e14c8a5ca127111c84951238186448c8234f3d8e4e3cf2a00c62d15714ffe17e93fd85320d429fac37927e94fee3c8882aa7f30bdc59d50938a3a0de42e49092a7a30fa49e853f783ba0a2a9fac4bd0a3a11ea9edd3db0a212e8e5da8669174534966718c8701da3492571c08f15c54fce14f8bb4a7bb03741f493dca7e309cc76c53ef85322cc28e4c4dd011e07748b2930f05b6456c8e453ed8b2a0e2a849c4c721254fae0478e7aa7d3148c89a53e78dda1b6c2bc53e588ba3a827e8c4bd1fa14f8e4278b26a04f111c81353e1822a0b6a65fc631197d4f7e26a84590aa1412e14282830c42412a9e4c79727920e3a9eec19b222e4f42849c47b104e39d4300887f21254f6e39c8e910632187630e83f6a7b30a7c1a953d7887239929eac5c31f2d4f4e3288772881b41d420653d18872) (q (ReplayFast.packedGroup 6 0xc9c7c04ea582ea3a9281bc2f31e7540c605380caa033074c0e8831c877b101433e83bc9e4b051c7924ff5a83614426bbc2631aed3e862b0942a96b3050c7d046c98c2a106c1fb415996b2056436489f09aff04b402546c98d9229b40da8ad702ea06e45a884d91afe154428980c31fdb063c6c8d3bb0f4935fe36481b9036a29b456b8d7f01d240ec0678b549aff11746bf4b55818632c20acc15916b12d4e2e5830120d10566536813b1fda2d446c88b5d09ae2d54750855116ae144c25f811b018606243d48f8b104a05640ab84e908fa0bec0388b5306ee3fd45934b558d923fb46c88b5d09ae10c42a6901916a6132403d90ad08ba2d5429280c3072e40c4403903716ae0ddc3d492d3022a0622856cfed1afd40c61cb8533099211a408d8521212a055c36087990f3e20b430086f5215a40c281bc4c910123e2c1df815706ee045408d92e716ad4066364854d1f8235fa7f6c14f0d920d1c0db802d15ae29b47508529027240646c88b5d206e1b2453681b715ae05d409c84c900f63fb281bc14f0d920d1c01681151c9f1ba47634d91829e1b246c88347036e00b456b8a6d1d4214a409c8e4f20332d4c7e0845916b61edc5aa4e4f829e1b246c88347005a3a84364807b14da06dc56b817509960be4727903b08ba474c5ad4d9194da2d4417f90369aff29b45ad8b51055e0a7c80c4d799af2432c8648db69af335fc6c8825d1af153f67c38bb8a9f70bd46f154f99bc6364c0ff8db0830306040d554f79c121c34701435586aa0d646ad54f5867e07929bac2a325c208ec0309224810b021404590f5804a3ae49ba48fb88920de487a463d8c7a23eaa79c663231d06761cb843d01ba0672a78c4df0e02051429f81b524ee13e427e84ff096a459c1d581aaa9df06d4a6754ed89be46faa75c1a701d153a62c2826b24dd481e0db92069f6f149c061948b112e1eb440b8fb6a9cf195c2218727216a21a4a72c8191e8a420c24b875e96e718cc3168b72a8d3149ca3454e3865e4db23fcc4df0ff153863209108a1cf130c87354dfa32a0d3aa6ec72729b101b603681f6882f105c41d54db82760be40ac54d985e23ceaa6bce051b2609846df54d58e660ca43ab47d78efa1f5a9c7cf77289548262948f77271d354e37392089a9f35646a78d52a9a70a843ef8779250d3ad675a8248a7471c043b94b498b6a214250fca1f00f22d2250fd3a3143d4a3e302928ea9a30f441c554cf89b21562a5ec3d529795336009800b0129532e009800b0121532635c86bd05b1048e0868122a98f16040ed54c58f9e1f64a61c1ef000a092aa60d23324ca0f727dec2f11f7952fe09f819aa97b163c2fe54bb89aa15427d9c4c91f6552e61a081e482ff05fc0d554b7837249da885d10b09d136ce40c8e9902ea36caa06c5251d8e4c2408a8377281a06228c9c16b2326059aa5acc93077237e2a59c3f3085d3b5e9c08ed6a963195c20b50cd82ea43342a441cf839a073c11c4d5d89863572a57c4c3219d52b61908366a943113406294999e9251be92981049df70d0c0c1911b1ca212cc74381b08a87130c2e485431df61c3aa2dc44129554f6e02e8093198f002c0734c7598ea331a989c34303061ce429e93daa3ab4c4c8ea544380fa4b1e2248c9c9cbb060c39c8f731d0e0c6224cc2c9258d0f069128e5d029606c20a8c4c9093205441e04ff189a63fc2a1ad05b094a3e529aecb5900eb2d7403a8ad6a6af130c2a5441790323d1420b48918a3e2242832c6cb20c94cae08a9442a43b19a48b4460f8c26183c18c51e3884e10ac1d480e2a33b0854937514b9afa362c1048d6e98eb452c63a826519ed452e135826719b1331e6c88cc718e91dde3968f6485d71bf417541218eee048288cc145036639e2884c33112893d2628b844d0a913b060da814521713a4e2fa8419811e4d2220bc419082e125c8844bcd907e1bdc09d83371dc5138e220914f107650d4271419988825264246883b03311ede1f4843901ba14940618175032a45343d987b710221e3c8ce49378e721db249ad46f179a11545f449338a5a1b847bf4867866e3f4c9904821866a04fc0ba87b88d9329b40678fae8c571c048bd45a5853e210c56f409b8c263b0a03aca6d16ee2d840ba84c300ea2d7c19681e50e5a0ccc4108ec113e22d5c17c811b013501d65bb8b61067e4d74536940b107a39d42d289f11fb22d5c41f8f8b027e0be490e811524261b2436186c10d6e20bc827831f16ee2d8419f881110761f9428d84c30df224cc49b8f7d09123f741bb82b31d260ba459385a71096479c03a87cb16b6014c315844b08091696536813f02ea502c41d8e99032a035418f8b7716c20cfc41f882f107a3cbc4088541127224d408985a516ae134c09888670d823d2c7b882db0912309c2ce87971d3e4fac8f38f490966094c81d93570cda15e2433c4d30986150437c906b0e1e2c9c2e191e716b617245a9808f2296112ca2d48218e0a2b5c19f8b7716c1169625e85210d96169488c8b53104243445ac45a58df204fc36581750a6e12f42348933126e06e45ac8e3121a6431441d883f0232047474c882d105e065438780dd01ae036c2d2482196a613644338537097a11a409f86f90ab24fd4410882d072e2d5422e909316b5446643391e326562d645af918722322d6a995c4bd1c62431441f8115105e) (ReplayFast.packedGroup 6 0x97470255cb8a5a1212ae4c09107b951961b8837309aa117ca3255c780f601e449055c589b646faae1c0e7036149160609244a1a312e486855c1919201ec4ca55bf92aa15cc2b7867b0cae19bc2328e1cab4f0dc408a811b2b4e2682adcd22922d14bf604785f525f9244e1b880110046007c00c890b24ba244a4d2d5b911d6149c29089a4ab731464adc55bd843a082c6d24ca581ba329270fc8f311e225542b9856f0ace19bc3228e1f11d9124e09c8492ab770dc4008801f136256dc90d80cb25b6030c65d5221a442152445e8431087e27f446255b98a361454ad955ad828a4c323cfc7012b5a5662300c0110046007c00c88e511c204ec17884bf1f6601ec1bc879f0c0250e2adbc45f13f956d629584d7208526961b889a524ba266aad9c3710022008c00f801911ca497447855b180f61052ad7c6c1263d56b684481a51e1d56a61b895a8ab571cccacf55a98dd24c22ad3c4d12b4b1ba4244414da23a0532ad1c337241556863749574ab3f14fc0c191e8aa4f130c08a9526ab3b130ca93559b86564e1aabac4d32ae9566629c84d7267144fe0ba913f234d13de27b84f9181951bea378544ab2f063c081912582e64492805c0dd0f16402a9b5c63f26d556562958550ab2720e43ec471989ae1c62ac8c35f06ce563e0d393a4ab1b1814934558b867e10eaac4c32b1ab548e625d85c92471331e53f8379150520160048cc6882b0e5c1bc83e92872201420a4f1d85f23c729bfc13b0dfa4dfaac3c43129dd56161be909aab070bd46ab55818422369284fc239213e090aabfc2f11aad55f632b94e4882f10fc32b8416a3cb479445249fb85e20bcc4fd4fd79fae1fc27bcc29f066e41847bc52d985f204ec37c833725b20d42722c72d1c8937be32b8deeaaf70354721557983fe37126eac3791ba955de33a8ddc910b547ca9585871109471e8e38f489cd3030c7a48e69031155d60988488aae70bcc752517989ae45e2830cf451032195c2219060aa3710e4a8d5571811e392aab7c80f08153f4e1578d509f6f18b42278fb68ec73f4c3b14fcb85fe3f2aab6c45d0ab1387e32b862d1c3d487e09c87b689db487c24e84ed2371530e0ba94c31fc947ae26b8fc108be17bc78f85290e3612bc8f54f9b89923e6a652c0c31949506e37c941b289155ae2a081589fdb149406181751fd9506e09f921ea3d70f6ca0d859923d5440e25786ff22053c9e25d837908660e5c793556185e240fa9fdd3fb20653bae0ba8adb1dd6065a8e3ce69208d370e0ba91a92ac21eca6d4c3d908cd368627e861e9b131c0c2ec87209b031c0c37f91c69ae335c46e18da903fa36226b8cda11b0208146b84da183fe08446d051c78d66471c3584f679ece055aab4cc7f18f607f463951f78dc647daab3c0a51c453e6629684d10dc23e628fbd1f706cd559677d83272379053600c8023029a4ce2ab1c13b05e24ef47d953a39b5608546ce4195832a20ec2488544a3af1c049d191d70edd55863d39046aabf0de4403555d8a7a4a9c035850722cd556e262947d827651f22dec1f5254e16f43b9555988b6463aaabc58d0de655562b685fcaaa701f447dc51d11f506760ba819caaa314948cf554f8376486a3bdc77b0cd2553627e91668c8f162c34a8646aa97183434c8648aa93478c074527d8b1e44c2014c1530052020274dc5a70baa49f474d47d3906a197a126c7d30499520ea418af2aa8f00dc86f554580260322885c5a700aa442a7d1c22d1f45550e1d69130aa83169c88552eb80764baaa9fc03d235d54f612b80cea35b0a64a444fd78df23b8a17dc1451fae0bec0b7816b08c6020c09491ac9f97046c7e5553b9d3e1222a9cd38f02d954de0988ec69efb04ec7be54938672524aa1dc4d508b247e48c74d47837250ea3ffc58907021ffc0ec4c679a92351c1008c6680ef019c073407380ee01caa9ac1c30382051487e512d866a0bc489650bfa17e12d273cc3391cf154ce06286330811494e1f49360882f105c8f04d97a4a6365aa98c019003e039aa97c4bd1e3b1b2c37b8f1ca26b149c89a552d8a3603041499500aa57046c23e5529867240929cfd39f1c51549e36590c4aa4b1c0488d504d8a521334374930928564132a91d0750e9154863f484f327d1547e2909454a15f209427990aeaa3b13cc0c7551b818636cc3c591baaa3300dc04995178026032aa8ac5210236062aa89c7011d89439621e90e4a1e3149406193d68e1b1c0488e4151a1e204540aa81570e1a0542a88c52d0a213c660ba8f18825f136429585510dc249747c9812f2a1f426438d550d9c7a4422a85c1750672063c3d28e991e8a469c24d90ba970b131c3658b84aa131c0c37f8e3ca07b0a4481e5507811205b2a82c4b320a9540e3748ff0aa0351bc2a454ffa8ce041a8cfc175018610e48cf54c39b661e92a1dc31f26cd4dd60ee93748c2f11e43a343f78c2e0fda9decf8b277950ae2c78718a837136c1f153bb884219d29d8c2c506254b9e380943b1d0946f60c1873906860c6264dc5ab0c12530a124c7c90fa23a6c2ae824883ab07546b8820f193507560ea821b1935442e0f7927d0ba5432e0fa92a72761432632094d4a15b0d0c84450698b1619127e7c51f0d963f3a73cc7271fa643ba441c0c3237a220a17dc08f1cf101fe17d811b00fe442a7a7cf4f1c5140ee07681569f03))))) (q (q (q (ReplayFast.packedGroup 6 0x66e28e895507d2037409c848f229a453c8fa8173101e207c23887bb1c3e23c40cd9361066657ca36fc0110032066400f80e512aa0374300c0cb16a9138e25f85210f6639d4ad7945488e314e41ba84710a564bc2221c9650ae615bc3808673126d0c1e24789650ade00640fc830712e223642b985770ade159c71f87bb114e4c845b392c8860f2554183896d11b2149c8cf43078e660dd4247853908e214ac2888965263a3c3c26b87012a4a45a4adc814d2b320c34183869b0d3e47140b0917b27c506660cc895b088625944aa801100461dd40da95a9026a230c27186df0c021c344d8460192aa004400f95b701961804386837125b6569c65946df8e1a232a271c1b52b520dc4008801f09c622b446288c12b6e032c36f88bc89c756a445484e311d922a6ad482f10276244c4ce8fb10f323d1499088a9135d244e09d82f10dfa56a42998011003e0064adb80cb0126244c6118990922704ec17886fd0a6611a425f8fb10f323d144169321072e22a44ca48c392ca1dd40da844312aa1c3448981b5118622d2489d5a911e62684465829f2b4e233625f82f1283e3ef2454c52b2b551dd622189651e1e22a43ba867b119a26cc33d80110ae6007c2b388f31223032c3228f2a919b3a1427e92fa8eeb135c454855512aa24c438695bb0ee922a67878955126222a4466890791862322466c29f29cd230e1788f7891533a14008801f01963ebc3bac52911da22b4271d5b70c01110e4b2844309c622a449888b90eea004401188dd2b5225e409a811b1a7922a60088023003e06d445c95a9026a23744bc811b0196030c65a477586e2004400f80192b6e032c271897511ba030c3ba81b5117256a4049807b25ba31623bac0c306e2486c96e8cba89c7007c00c80e70919110e0cc897d067a138c190936d033223ac4b28f15134e25542b9856f134619bc32b87750186110a3bac011003e032a221c19912aa268c22184651a11138e0cc88eb12ca3c544d3833d0e0a25540088573003e15bc4a080c9018254c487e84e3134619bc5c444e3896606644b289551e3e264c21e88c2891f06644ad43bd886a145c24784970a8a455c841419992ca255445483bd28ce233432889550882138c380911b0666066448a91f522ae516a271c65112aa11042718915122e1c9c3ba48cd8ae615dc2b78567259223344b888d38e0224da466d4670e4e436c47f47758a2e0fa466743bd877a006400f80e50a8225541b883730eea118426d85ef07c201c4a33873f0882234c4898517097223342a280c31207211c3c8810291a71cfc469951b2b65234ea8d844123c220ec423914f0f2219448dd8107018a0a34aec88d28eeb0dc422089fd0eea0374699837124ba25641bc89528eeb1cfc1b88011003e244c48383790196340446643bd92aa11042a0837106e6119468787750e7e24a406e89111206244cadc829f077a478448b89071082195c26d83db10de4762494c54108ca006400f80e5125225523bac54108ca006400f80e512aa11042b985670c8a4214380873928ce34dc87189110a2e1dd2871c44121c6445c271833327a5438e3168914a10b159c2b986450a82119400c801f01ca25542209339210a34e406e89109a1f15042328019003e03944aa84411e2a24a406e89112b7e245a494c4411a7122a64b2801f003224a40c188a9067a576c07381b1094a5412490c31f06bd22a64a889650e1a25542a080110ae6007c2b780cb11521194337844111b2030c6388d089153259438689710a2e2554220854910763d1445486fd066e1d92454d5ef0a2e25542208549108e1fdc41e881110763d1433d865b0cb2248419b8f41235a13bc39483691152438a490c9550a2e11042a488470fee0cdc8d689650022007c065837124ba255422085411a1e17bc2f8846112424d6c4914d0f9a1e030c46c55ef92ca24a4aed50e3a1c615fc2be8404a67326ccadf89aea44317d404849298e7e159c2b989290c8a1504232895508820dc4008801f1c26386c06590b98806342a498c145003e006485c49299252254439f89550a3211043868549107620fc7c58f4506e20dcc99c9221098a57bc09d82f116f63ecc0ad8931132e01c42f895f589b60f82af7c4410a32578c2a453398e1a060c29f84df028a4ce437a8145003e006407381b1066642ec4b849298e0a255445a833d0a321104846883d0f4e2044494895924a657bcaf9c8d32be30c849b655ef8186046c0c44929867a13441b88573003e1ba418f835f12523db2af6c4c12415519e06e88fea173039c85c5229822a519a69ec9550e1a48a46388d3cabd7195c4af4c6580f63192af4c6570dfa1d7a632c11b18c9579e1788b7cabcb046c7de52219192488446595e390763d14990448d8306481a0cac51b02ea110406e848d229e0652af0c1151cd1577e19e90e89fe7146c7f955dd89ba0dc41b983db07ba023c9d755db8ae615dc2b7856725913c8679087489187230c0088019012611844c9807b18b54546296837122a14f8e008801f0ace03340f5907b27c5576632086aaabaf268436589b2ab970a7c1a855c9822a572aa32c37100220dcc00c84d528ca117cae455d581963eba8a8c6ef1ed90ef621f91e1107e202441e88110a2a13041cb83e906f20ef48a855d386e257463779308ab9f0de487855c7ab8e22c2ae6cdbf1ba2) (ReplayFast.packedGroup 6 0x100c6fc40e58a4202fc08e818a8193255406488d9032603922bbc727286113860ee915a89330a4c73c44718a5643221adc52b0aae56540d7c4d903750396008801f0032032c07280dd16a90676060810483332ddc4b840c9819223fc0c1801f003212640cc419b85f241020ccc35b12aa066447f819b033a06bc0c184711172261446e86f905f23fa490d89788933039c903435b92aa066447f819b033a04dc0d78499030611c41a3870b06e200442bb80230ace358490d81350c021bcc69f8d6b08f225b41ad88c0893323fc0ce81b1896644720d7c4b3026e060c23881b7034a06bc88d81b11192232c247c6f905e60cdc79e41b186e20bfc0d8835b0c024b4c98486f923990d6e37b833726423b8c45041b1802200644d98907066e26bca3280930c5226520d7c1b7030611c41b888b9130a237437c82f91f7e25e496991cd2611067647f801f003206741a180e721f9067647f818308e2066c29f81990e164eb425b84d5099a06740d78f951c7622e44c28979131a0ccc78e41af836e22e44c2897912ea237403d813b212d06760cc870b11fe14fc9d684cd03360d1c47f818308e2123c0cc419b91fe14fc0cc870b028a066c06484d927590326064895a833706c447f40c991fe066c38280c8829b1be409d882c819303240cc84c30a8214fc3858955003e006419e81af09c211042a5883b107e3e2c07390fd06b6067409b84b30d820c7c337849903320534aeb466f872e130c29986f7105a11a44ac44998ade15cc00f801901ce43f4259911d0cf2255422081830a821ccc23083191c3a09549768c7086b706bc0cc87750cdd06be0d7833d030603241b8801f003212641ad80e721fa1294259911d115222b424248a98ade15cc33c854111522552456c1af09320d6c19e8183019215040cc895506e215cc00f856f0032039c87e84b3223a19e445a88ad1eda22a627e88a9131e11846388e1c915b1b044614499867a060c0648371003e006407390fd094a0c7c24c80110032024c2a0898f08c2327400c856f03f200440498d71213e571a24cc8ab09fa3f7424c82c5091122ae7b682cf09090c1e19e831f06c1032645688ab0d820664261895506e203242678f6d0a2611042a2883f105e3e2c18340c992aa110445688ab0022008c00f8019019223940cc84c30a9620fc7c5837105f2379ca6d40c9915a38a441f8f8b105e146c18f81990022007c89d82f92366413c35b89230b8601c4970893d0192030467348ad915625540088023003e110445888c123c220f440880cb026a22b487880c308f232d2458c6c106e2133c24495e1115922ae45588b50332133c19e818309860dc445e88c311621212461c31f022a0b1c18b873924264dfc47948bd899e130c1b88f6d1163144c8e185469157066445a87758eea06648e18e308eeb484c473466f915a230419e81830332130c4aa8011003e0fa421a9377107a20fc41781af0196030c8398621115a230418f88110a360d1c261906b11624e1c01693651016232447b8733115106be19e801f0032039c0d74369823643120cdc8ff12a2066c4b88369080a066c0cc853f0e1619bc2678775028a4eb23bac7751076502c43188f08eeb3d1499088f111921d6e5e688628cdf15040cd819906d21014261895500220064220854b10763d1433781c3012631b499095c08cdf066429f870b028a134c9d644058a5a56aa1b4c3692b3e1c94ad5896d12b23c140cc43698a8214bc4a8866f0a26066c0cc895506d225540cc84c326ee211c3fb887086d31cfc26183691156268447983e9086a4ddc41d883d107e2064408882f1f161be4179871122761c4c36288cb09ba4b6c4cb8407080a45f4063875a8cdf066c0cc84c30a7e1c2c4aa866f13424ddc41f8f8b11e64eb40a2913b119519be0cd819912aa130c29f870b0cde1dd49bb93ad028a2f34456477592b2218c41f8f8b0a7e1c2c9d681450dbf44ec45a466f898614fc38588dd12f24ddc41f8f8b275a051489d88b8891f123c300c98d134226cc4798fcb1195123e2b985770ade159c964895129ba22d2221d535035d0c1e71a8f0d29b506c61a18183003e00640a295c2833b2644470913b1179066e1a18183223a12cca9881b08333066447f8965091e2554183819b0c0226343809525126e110cacc83330ca256dc09b88dd033a25d2300c19b091e25944aa8f1511e605d409f86012b6e10e44cb8397268d180609f89651e2a066c47989550f6e26c20cdc48f12aa15cc2b7875d033614ac30084390eea153436f866f1186159c2b986450642250c70d48c3abd637f236fc19b0c021dd436f80110032123c0dc80930a9a007c065819901ca255421c84ff09fa0c7c4548359193a037469048a98ae6007c1af946306311dd6008801f019600640cc80e512aa329446c46df891e066c2b989652b6e1d742b7866f0c0206644aa8011003e006407280cb0dbe1dd432b8ca511d91dd606e8d188dbf135c1b8801106e600640dc854d07b648841ee419b8336180636f8955060e037400c8199003e0394247896506e21804adb897525ba34d236fc9652b52123a300c75d12aa15cc2b7897f0cde195c69d419b92ca123c0cc8955003e006407295a9033603744738011003e18020cdc965091e135c2a88431296e1d744aa86df115a12fc06e819b0cae23b4adb95b111c1)) (q (ReplayFast.packedGroup 6 0x640c9949301c6492a488c8b5023623623cfc8d90ace256c008801f019641122b3c0230ace032422e90d90a5225644fe879e8acf0324011856727ca256422e905d0f3f254c1bc83710e97112470945678192008ca07897112ca1bdc1b9837508ba109c328856712da43fc44f88a11cea20bc3a589590d9612f438785c308a225244a9474b81924f9401144518d964fd2011c79f1222257c3cf896d0c5a159c2b986450e96114401183710022006438095991272254c48d895925a6057c45a809300f6328249cc0c906e20dd400f8e53279e068c9d2491b92be1e7c4b6862d0ace15cc322837123491e7e2288023019214ec1b8852b0e5a47a40b9891b0e024c743cf925d2112566422c88ff12b20ccc09b89530a3a12ec0cb83790f6639d4ad7847a9237008c4af856f0ace259449c8959134a565426a891a934b259449c89590046257c064856f0ace116448dc9530bee17241bc891a9273574c011491b86e238523a5c4510046257c0648371002200643a58f0f0a563bf49688965264e133472288b512a625642e48379012601ec64c474b8e9624464b2895f12da18b42b385730c8a008c0648011003e15bc46c8b7b08b2032c4a985f701861724686474b92be25b431685670ae6191401180c906e2004400f921b21ba256422c88d90196254c06183791a051146064802306e60dd42b9856f0ce2109c22c89530032004422888b5012601ec008801f0dbf2364065905688a3008c00c801f10a2038c00881b52baa2362011c95f01920dd42b983730ade159c22880230dbe119c21389110ce1067614b819c8dbf008c23388f6804711442b3895f01920dd41b9801f0032008c071842f10a253d43a5402392be11444ad84570ace03241ba83730dbe008c06a842f10a22446a5c874b92da498c316874a8dbf152428d88d88047257c36f829d12360a5c49c828d0ade008c4b285f510cb07749a84023907a39d4228895f0dbe0a7448d829712720044011886509ba133c45a89590656077446c8135268a25e2432c95b0986211c3c8883f105e257c36f829d12360a5c49c845108ae0dc4008802306e6007c46c80cb0186040c03883e10b862194a7a832f12e21bdc38786c12232454409a939290cb15cc2b386452b351b7e4ad895f08ae21944b286df01aa23644d280c32a011b7e4ad845112be21447a4884110de53d436f896c90cb11444ad895f08ae4d5c42388410f2221bc46c891129ea25b443286de92232144432c0d51c811b7e064837506e610bc32890b488a3257c4ad895108a2259446c851b0dbe254c48888b505fe169236fc95f12b6115c4a8845112ca4d5c420886f16aa03241ba83730b921a443288427085e1b7c06a88651235244646c845112ca2d544af8011003e577436f80cb12364ebc15880c30b96337a228cb8912b223642288910971311dc5c489530022008c00c88d908a222d4049813503863192228c56f0ae6257c4ad89511712254c228883b1d3203241ba83731c7e23fcad6867108ce109a5c4c95b12a2257c5c489591c6220ec4238e990fee23645e692fd123638fc14d88ff066e56b44b84bcd92a2256c5c489591c62236441f8f8b0972579445a4b8992b625444af845706e249744b694ab108e1fdc5c4891186e249744b6895f002215cc00f856711b2070c4884b89a5fa246c5c0c2ef27b11b7e4af895b12a2259436f896d0a320bcc2d246df92be10c44ad895126ae211c3c888d90dbe55ec42846df9702032446c895f0862256c4a89357108221bc4238791107e3e2c5aa837506e614b44ac84671c8640cc7b185c326021b7a5c0c95b12be112c28b88d929ea25442a4883b1d321cccacf8e3f11fd2dee4af80c906e60dd4213856724c62364008801f0196113c0618d068e970324328895b08ae14645bd884110de1d2c49c86690d1e2d5414e891b0022007c065959a96f715244ad4b5592a20a7c4af4077814a108403b49b382c6545c87d49b18d3e480a4d7c3431cb9268e28d90cc9247147c491436989720da24d0c4cb29b51dd62918774933b149ca454997815e563a4cac51d1e4d1ffe28b8b7a806b00d43ff4993897e54aa4c8c4cd2411263e132919c931b145c868498584ba4a3a4bec1b728691c6638087188c8f18343234979897e547a4bac3f329e525562958b8091ef0dd447b4851a5fe032230ec50521d902ce059861c86df21442b58ec280a70dbc029440fa91a103a4a1c4c71f3d250639c8f56927b0a8c9b449318a464d8a043c009010d24a628b92ee924712f47f34917889e4cda48ac44f220d244e9ce939a920f061c74848f7a8f60322228c4c108a123ce29591c491e314a49e148ed8e0616d493a48e7889a5262472c52511ca13c4277942f208d239629280c30816448c40a84f3112a1d22432cd9710c923860ba941c91bb04fc77548c59b16083c6b748c198ce23144608d44918b081c1029568918735046ef48c18422352a33bc8c1118619dc10f821d18f9230e4608c7b1b3a08846d548c19182230c10382091911230e4608c7f041e3712460c205041a082c64248bd918222f48a58205041a360a460c8c12746084410c8da2918335bc6b6821f1ae522f60fe82032af122c664582011b1922b66b184031abd22a62c292728eeb10e492946f389ba022c0b4466f9a16386c1358d988c532bf43658b008c03) (ReplayFast.packedGroup 6 0x36f412ec26904ba334a670c5910b2e48aa662c46f2a21111e22383790811096612c8cc499a3183434a8ec8998b3384662826b1aed3316662826119a1308e0508c2329d1373e60685fc9b730a3407f80f31a4121862b090f68bf33c5419f85f910c21c1c3b94db78b2217e265dc2a3166126761bc89e49007051ca3644958e723c1a23ac2b908e90fee19c90bb092a1c9c29a852702ea32eca8587b31e5e200c1fd899c997705d465d443b8e7210ea684c44f0c5a34226d5c11b1fd63ec26d1c0c12079365e80887489b17146ca0e94232a5a05cc06a90a09207240c8f04d85907a3d226c1c4790e8535ee08a94769ae70cc49ca4ce184b236146dc825f19c1223e28f872705fe1bdc365888f13f135c606187ad102e44348234d6f8a4e113c061862d1a12411a6b6c8d905a5061e12a91d1030e14426b5c2ef13d5358e25491d4892f1bd424b90b29abf149c85b4d4ba61240247634d4588ba43726a0c1b525c934f673784e89a6b137c82a479f86861e7a699c05d08422d1605780e693d72d144f082f313d52d1617882f91689343634e869f07c530c62c0821b1c490d56050820104be23fa13ec6d308e906a6032869d04fa10849dd8e7f01d214f40d48c310792118a13ec27d24660d5265ec1d106164b0a1aac3550d3a019415882371ace31b407d8cc09747164411985f884fb09f4032844d1acd09f61aa869d1a1a10442d7806504fa24e4306858b0ce232f468c8ba284fb1a7413e82ae9a33113c6b34d0d8d3a3434157833d01d1343e26d83dc9a1b16bc4d2893904fb019413e8d5a997b43742ac84d50bed22b64568cbc9a1313c42799523081528de9328c92945f1bc47b843d7945e0f5c25c84bf146d340e86f800907653406a1b864499cf0dcc06480190cd210ba66fc58f0b1a3db2006c00d012933561788f4e999f0d246f14ccb9d66165c1414cc3a9f22c9a65dc33925f242ea659c1a70381329659c833b1595328619b8bc09933163ca684c8587a6438263fc209250131f611d88bd164d31c61928b509847308c3de4c678d2e498a632c22725391976304928d0d06168c3ec88390cb931663de87d10489308e3e892ac979b00f49664b898b02080c2d385d496f70eb404c49fd8d36480a4d2c69912e3183433949538b564a1ca26865e8ed3373c66c82631b6d096612c826504d2096c6bd42598ed2332c12c8cd48ed309741338cc2815b15842b186708033006400f80e280cb254c0d3835912e20d140d3835929d614ec20f81c10a9a12a40dd84d9083a12cc187845d05620abc7ea8065015a1da492c80170032019c041823f04f6078430f8fc492e3069c4a98fd506b224dc1a2495f89763f324a9c359034e06ec0d38359068a01940d394eb0a760d640e08953281e136415782b10aa213ec27e895f0eda109425a819102c2077411f496d89ba023c799495f895e1dac213491192221c824acc4fb084d25462278690927324e46828e130802385a49cc9391c360ffc688493987fa42e2255c0af01c5057e2248c9680cb0d64a7581a700ca0704a07834481632f4c1bc8be480cb0d64157832500c902b672f841d0aa101961ac82b1046608dc15794eb034e06ec0e084d9015a05b4255806524b2038c05280af01620a242c5893912a102b61ac81a70376070426c82b104660abca75815f014a02bc05680b10512162c49c89510a0e254c9d9415f86b2069c0dd815f026225644a9834492b3069c071806906b206ec0e084d9056208dc157934b29d614ec25a8c0d1222256427d854d0196109c999876b1dba3a324acc911055e4d2c4ac47c58056075c3e2808092b3154429d841d08b20c3c0658e8c92a7141c25484f906b2069c0dd81c109b21db47ea855092a3070429d895109fa15342958427095e4b549d949518a221ccc75949398b163f542a8891b8a56498a47fc60911fd2446380834491ff4a4c756824a861f0c3c97a48d9822204d245ad4a50a951e7e0c191c08dbf0e2c8cd942a8acf46c48b441998ace256c488896511fe25b4261879f086214642a2883b1e8a06644b886df264225420ccc37301920dd40118669085e03543cf845b12a623fc4b6891112ca159c4ad84c3086214642a288470f2206643bf88d88333008c064879f08b6254c47f896d122225942b3895b098610c428c8545107a39d42288959033201c403d88b5028a212247fc19900460324008837506e6007c46c80cb018623fc4b88669213a10bc0d38cc091ff0324011879f11b2030c22d89530ace256c36f8951231220f4408883b1e8a0664202895906f238b42778f408dbf008c064879f0dbe066648889650ace256c064802306ea0dcc00f801911fe038c21786690331244606480230f3e0dd41b9801f003224e448d89511222038c2178697264524462b3895b0f3e10c41b8893924ba256401180c908b6254c1bc891b12a2430408a8f0b1221246e0648023127248744b8879f08b6254c1b8925d12b20de42b3895b2312358441d8f45123623fc064837106ea0dcc37e83371c1a1d940d3924a9273008c064893912e219a4469493992da159c4ad80c900461e7c22d8953098210c42a5883b127225444af910511fd257e01180c90f3e1b7e22d89530022007c00c8705116a024c03d86de9273159c4ad802301921e7c22d8953098210c4af1854a923703241ba8373003e))) (q (q (ReplayFast.packedGroup 6 0x1fcc3c78e42960f2eb45028baf10ca149417f85a51755245e48b933d1015287e5d78a05175a2ec443282ff27b21fbc4fbc7a71add25f62938e7e91ef014484d4865835a2e3a1f9c3f30c3d06b60d68a8285d3088482841ad835a3b8c174876982ea471a249c44b088a2fea1b2c5f110c90ba60d682e906ca06b438284928a1b023c84f448da45e0a1221ac14702dd0e965888f27181d0d960d68d4717550d8e45283579ed63d22174d24d1755096e21a8437181506b65418a0505d20d8c12d8183067a06dc24681ad230e12940a5855908ba030c1b283b327b60aa450f8c5084b70ba41b1835720ba11c4ab580cf018e096c15489f684b70c8c82e8c6d0e6614ac3ab86370eaa11c4ab585391eda1174aca88f7093e061c83d81cd058a096c286925527cd0d5e1b182e906ae461c06183a505520a9c4be43a586c60ba41ab9187197e2dcc1d2449397623cac576435785d20d8c3b4835906ae117424984d51f8250ec1d084fb08524d2c0c8933326f617cc7cb915d0475124e174836306ae11743b48359067e124c0618b072a323c847ab4b2f9242427a583cc9d08920e92249c07b074b2ffc58343578ed20d5c1ac833f05d20d8c6028f610926135422f8b2f242e17cc1d286b3179a18e42aac3db074619e21d2c5f323320e9412044938ed20cfc2aa849300f63db2249c52517ee2ff4583872702ea124a636c07b1735301603c8f6c8ed3301419082e906c61da422e8c6d09aa3f041d084fb184e10a4127934b274a4cca636c36305d2479c50f809908ba32742248b9a8ed30c84a1e82a7019231b47ca8fc108be13f46138d5502ba0944ac586af0ed219e27cac32123ce287c7b6caed1ec7546c5d04c6d81d20c848f382a7018631b422f8f5799c632c407b8d0a9aab18fc2f386b298db030c4fbca1f13ed301618f8f6092fb033c50f8c6c8aef05d42bb49218012545a2aacb192aa230121b1cbad0186355417481b7067a38ec252897d12420c842aa8363184e09bc6604921818624826aacd551409397e061852507d236ccab74d55975a2bb41748e5f0a5604e43db8ba127be2d9c6aa8b9a9e9f11642ac4e5f9762241c5d64d55a3a62eba65fc33f06c931b604c8c5096e7030c03d8cc12a3231b2490c64b019e32fcab548e78e02488c96a48cf819e33e2174c2e915051ffe06188e685d328145b982e912422eaa174c7ff06462dcc19e873303060c5c159831929ea2eac5d682e926460d7c6a992e285d3030c714883f1f1620bc41d87e50a4a2ecc09d8baf0dfa355417c9213209e268435b82e90d82170c08a8071265a07b411f80cf16ae233c3188cea9aab2ebc37c82f9247e2cba5bad35508c92dce3ff94f516e9241e316844f11c91ffe5028bb1175638a441e8907067a2c543ff95f116ad1ffe5b98f15175638a441e8b15063e2d5c3ff8b2f089a030c714883d1e5e2044262852503ba2ecc3938bad0c5a102c3a184f10d824f845c34b739756241c4908907175638a441e8b15067a2dcc87487ff165d014e2d48052920f28144838b759756397c5d94b159e5e1e9ca9049078a5e2eac78a8739067e14f4714883f1f1620bc41e87a7063e50f458a91e71e264dbc86584a90cd2241c06483f7087614440b987e9175e4d74597904f0d6e0a9c0f49242962b2eac39c833f1e2a1d74714883f105e20f43d38525162a05d43f48baf26ba2eb4928904f165e170c9ba4b73868e2dd4016864b16e60be46aa4f3f866657c25ffcbff20ee2ff279ed07714653cae0ba8f8717653c9e83b8c109e434d2c88f4f1d9ba20d646f94e4589863912786c51b15bd3c2e0608293262d38067008ade98070a5ca80496d864a0774152933b0476058c270490b980617d44b649099212242c7354f05a30a1fd24abc9571eb53bce0e08d5a9dd73d0c0ae811e9dc71c145764d819b021c6a76ec3011bc53b2625984a50be21c7a756c28d00e2170c1108241165d3a4621784b121f93a3637c82f9269939fea0e84f328d12486714883f1f160cf449082a92ab62cba58ac54116323c5458a82f9037a355a1a8c33705e213141a844e585e213923f1c729040e1f8c94944e5866e13141a684e529b1397ea428aec9cbb3bec8de4e4d818206221a8cd8f06a2139627291949c8b51c47a695ca836306c47d34e418e72358a70fce4d0d6d358e0c1853f068644746b18e509c030a7ca4f47198d82170c38c4d8f9e820bc477949e38eea41d49f4499d933a278a67ace011b1e09ac67a4c7b840631ea70ec28b050650dc9c14e1b81660c3a455c7971155385e3938f211e7d05f632b87270a4618b41f494e5101e22340be4e15816614420b4c4d9036a05140b44e0d9926364c10d8e028ed733e470282631b7d14ee064853b23d11c263b586b98d721c226c3c5652aa935d60fe8b2698ef0024aa2485d90ba366c63b82211b0d096e399831a83ff374412d8dbe83fb35d442e92b503fe371c0fe8dae83ff07fcac04d759b1a361c10e820518ee4ad46ba4dfd90ba36346c3821d18ed217642e8c8b0422321a42ec2172369047e6df811f1ba10dce1b98375084e032215bc2b710b9379e6de84269bbf3e2483f4dbd9d0e47442144c5598aa07aa6bbc5dd0af133de19192f299a714744af47698d5e16bc35946d98a5a1cbc36c875481a30074068425b84b633e212ec76904ba334c12d8cf699a7) (ReplayFast.packedGroup 6 0x28fc4a88a348f3b046c25f879c92a312e49058f5105e2290230bc3970866206485445a59c6220f479788110a42254473490f109e6185a15ec2bd04b10f5e8ae8df8804316945fb83d709b2565496881b500421cb429583270eae2fec59084710d4a23f46e84b21964228844104bfb8e5a14ac1938757068e19ec14f8dd1055e09fc7af4bf797f631f46818325004234fc4be8bf69a7f00845fd81dd1a7e208459082a51ba134fe2908477051a2884579896d1dde04549874d0398fa008414f8bf6999f0bbc77c4c7d87ae302c2d24889897622225fdc5a507ae008460588fd17ef20845794b81851e5222502c28b22264eda2d2c0210b4a14845db84b90a8e20ec74c8e3f15e5265619a81751e15254622680c325d116964ca85a5066228141eb8145068643f4a1e8b8109d713ac4a8909c970312e42908547108e008406a87911c862ef2510c29f177916962d28021178528160108bb6932b16940109565178525b62b085e926a123366678df28b4b11dc1eb834303061ce41e080210e7e16948368a0512da14844ca8bb7166a12e44668546940b00841eb84770e7e41b42d2834303061ce41e08995028a43f406a8bb729422d724cac8fd12da25f614c8b3491fb0a4c5ae48cd85de210a461c12d2a0d16960108bbd00420f5c39f8145068643f445981910a42230c210829f176e12e4a6f84570b4a0b7c6da48c38686446c38384a31166051487e8739068e11dc7408673237a22ec3b7860d26f20abc68182bd057e096414f816d18fa490446143d780420f5c50547418f4e3cbc4be43d787ae00848968af287af1d0401083d7281e0d0c0648739030640642758bc3023612fc7de879b0f4e0bc409d890517ee100c0c4474187ae2fec3a0828d023623323f8d11d11fa22ca3a0c0211786008408d84bf05e240fc7de8bf70f363e2c31087410f4e3cbc3f88bbd031251a45c080b716ba2ffc59a43d780420f5c50544eb8e7213aa1ebc11b004211dc1eb8521176e28142a349058a423ec478d899291fb1c1c74048f580ba2d1245fd0910c763f1245dc325237922ce1a18e508ef744741a184b321f91dbe1a181830639138e21c8e5e86a700dca6680ca80ff03d4696402186a601fc01040d18382464a03fc07f03261c0493a862b11a61a5434e83751cd607340e884e3064a35d4068825889c70a146bc8d7480ff137c3808d8920561b9c36b870111a64474330837511fa15e2010c3530042135c380834700fe064c82184fd0ede0ccc3bd84e3231901fe03f877b8ef6032426b91eb263e45ac83786c10b8622fc4ca88ba812f1a8434a954d21b101fe380911d0ef6032426b870123d645e4837890500fe23d2010c353012e0084360819311a6198433283751eb62dbc4594021832611dc7a5837500423c0a1bac37519cd254633480c8812f025c1a948c19e62502209ac017001e024c730402183a6003c01081cd026a0b5a457c8d30cd2032439c8701064e1b8c80b863d09fe4b144a043c9897212fc4ea409791a619a4064870122360ccc1a3911d037e19943308f1f1442025c38d8f5b115e046c3ce40978e023c7c469866901921994330911d0bca17c434e92a7012e3d6c4a04097802e003c0e688f5012e23021a9c3531a7e25447f683c915e125461a984df053e549419987010e721db41a787f310de194438087210b862542602c56d18090f2626f87010a7a0514a7894ef1d5613e425a83c9222134fe6a38d4d0e1a34fa6b1cf7522cd35366a383530e1a35326aac3331c01353696f84b90a42151c41d8e991c7e20f43d38d6f15e935266e08dc905be367a6a3c70d27e620845774d3f897214842a3883b1d3238fc5784cbf89fe06aa607cfdf0e891a3619a813f0f710d4e1a98c0f1412303c26b83470e1a06ec77e92e71d0a0ccc27e91670ca23a2c506868d069d314626b916a981f0d1c08d870d0376303a38cc2f11f7a403c9ec435398a20d4c38c4c6d853e20821a9cc51140e0d1c0e181830e720d0c1e084b90a42151c42387f71d160d3c1a9834705be35246a68325055d31465cd870d225a2bba607cd3f1ab60b3498f4c058ae219ca5ffc32527ed2fde08d84bf0a423ef43cd87a71e5e365a38cc719139d2e8625c8f168e3305d419a8718973704ecaf34a05907e3e2c7de49478dc64c7a38cd1df140d1a3631687ef0fe63cbc43788310e321a323cec2f10f3a3ef23adc3332a491c468d580e1004905365d78a0510ca05345fb44cb88e255aa0a6cbaf140a132c50f8865029a2eac43188470fee20fc7c5882f06861ce417f818306a60f048278ead0d6d132e50f8865029a2ecc3ad8baa829b132c39c8343281e1dbc0d884a3096612bc87e8e410a9a030c06a8ba10872053468594c11735132e38884712ad60a4c17f83530fe220bc7c086c109951c465d98533a9ba2ec2265c4cb0e2113ae1938946829b14cc2659149087a0e5c3cc881909d605325b9c3372ac5287e5d68baf143e21945ff8c05181e2bb476080d517660cdc1798b732b95303e4328a1f17fe30145768c0b836a41b2602c29f2ae52ffe4328bab035a218c42387910fee20ec74c82f31c7e2bb4ae58bfd9c860ccc06a844296cb0d0c2214a1f943e2eb2583c1bb16c9287e5028baf10ca2c1c50f8bf717f62ecc14f92d897f71ccc2958d6297ef2bb40ba86f9027638cc19a941896e7)) (q (ReplayFast.packedGroup 6 0x13fc0d5918709be35048aa805d007245d41668d5a83e30a6401180210b4a1fcc0118299097238c441d8f45107a211c3fb93211cea1e9c3f2833705da0cdc0898183028a137c29f88c3284607c45af856f0c450d9619b93170d220d3a176d1ad166d07c62f885210dfa0cdc7a0942309e61c943958b5f01ca0c940ee82a50c0e4b1411d8365056607b40f887030b7e0bb4012871f027a050404e824f0d8230dc23d81c904960dac3eb47f38fe62ee49f788668fe714845dc85f109be3cdc43386c1051a1c7c3818365052605622d2c5a517761fcc089814509be230c5e38521104243f407080df12de21e60cc80248b4b2eec5e385a51751208625c9409107a3cbc73a85f10666537c14693cd064a0d940ee86070e060c2c38f82850d824f1a3f9cbc70972502442387f716720bbc802463d8e06188e15283648b0f0a1418586068533188c5b3863d0046188c14c85868e8334f40c44299a3d6148409a87f30d821d0451289ed0892257c14c807d27f51fce09a80990a421fcc51289ed018612ec1bc844900fa201c514845d19391fce23b80c31f061c6c2f2838b0f1e0bbc4ce478f9bf234143b3c325019d072e3938c00826b135c2f891750d821b9c3908d89026a1d044648a25018612ec1bc84492342072c51447418a423cda2c3c63d0042283a0e5c45d2205043e29a84bf08d2558409d8bfb05e21bf419b89050f321e6c7c5882d06d6161c3f28f451cea0bac0e5810f05cd18f608d80c30e81188e011862300421e3c3b38a071c6220ec7a2883d0f4e060c39984770dc60c9c31e92c50ea618dc70487f308f237e41b88ddf07151fce8088f408ecf188c3b380228f1f060c3998477068e1b8ca70832722ea18f43a992c5202a18dc3b388cb1f12031c83f9397144e033c6784767868e53843719175202a046c063874183121ea47c58bfa8c4700843118741141a4c844528f6b1c62281a3a0c13b29ba0bc45be8bb88da30bc417789ee80471b445b380228da31b445da8e31108e1fdc41e87a710763d1401180210a421b8c5e08ca11e8246b4a1184f316662d6c810932c8da30d1c3a0802100460d1419386d11c6220ec74c8767066e07046ac47679c7e2bda3a0c6d11c62211c3c885211c020d1c5fe41718dfa05c2368c02117764fcc19b834f0fda1fbc7a287a71e8213cc8234623941e046c178813b1cb22eea05fc1750672188a05cc0b9017d1ad64ee8bf7161909f61bc8df882df04b40b741d78e661bfc15c827c82df0cc40f382da81d71b8c6b940bf94762e844ee40b9a25a0bc49358b1e804705bc5df8021017202fc0b78bc700461ad40fd8bc700460a7c2908469068e0cdc37e8719068a095c19281dd15ea05d47e1910502e220943d292a901ca3a4c5cf84bb01d6181c1cd82b3239e4a143e587bf03ae36521e1c44f097601f42e68379206640d41e146b5853e148419b86fd0d6a05d4752813f220a05c417783150f161e9440786530caa24bc49684ef0e520394061844f1fca390c203811901b6035cac246b58dfa0cdc14f8ad318fa0a6c7bc87ed0fe62c3c7a2878f0eca19442278e432066035403e8e571615188e785956a8047044c14f84d7068e419c7608145036a35041999155025a01c4011957124ca0ac40618cb680470a7c06a802312d22e7c3888455174e041c830878a8c0f077496b84f5a03a0b420b7c021017202fc0b78bc10a4213d483b8af089eb1c9c2a090671a8204549908f3b10ce227c17782931666188c0ac416f9f6e05ba036c4b50b7e01b20b7c021017202fc14f816f08fb208457b416f853e135c8338ec1028a06d419980d502de0d3c03887f30f1e561c083418d8a4211f205fc02108d202fc0c68c21147e26b44d585350e81043e2d686b5097e14d42908469110a1b4439588790ece1e8c30382b5021e13d23a0c13b097e1bf45fd8799105a0cdc17887e505d616b4ab082e70d6a1e6c73a8f450a422c847a0418d817e06345064719866e55ac1a78f0b0d231fb42798f5c831b02fc0108bc7053e0cdc5fd82f1277902fe01080bf0d222f0205fc0bf03191a46a6e8e8b10cd0636010818c8c4707741928f2f0f4e357c80881890d821d2405b92d70c420c2c144447d911642bc4bc418d941e046c25f87188173254401080b9177e25440c6802101722ee419b85211c0106360108951017200845e340b981724c8443388a51ed638c49f940bf853e219a05ccbc10a4202e46ad8325017e0634718883d053e1d044108ae4831b31b458f40bf9dd235545dd40b981720c945dd8e31107a1d045b040b9868e07040a284df0a422eec25c8e31107a211c42087a71cea3cbc3c8886f053e380422b8dd10666110c06a94ff020e041408a80bf0172357c808818d08fa1b0436386cf0e9205dc1b5871b0c46170c76686911b62071c2d588f69473070c6ad49518042254251ac3370f3a05d489691df14710f26a6e9077079228d24a8c9511a0630545cd8a3e9a0725441a381c31ab60c945af82951fa525461a381c31ab625441928d030e4e5374990889f1e5e51a44f84d03868e070c6ad85211aae0bc451d8adf064a20f43a089fe98fb0bbc5694c0185de3cea23fcf2d08fd03ae37e8535235204fc0754a47948e2fdc6004bfb897e57923cec3370f3a276a5fbc13b05e2401a590c72b110928d64ea89dd2b46276a4a8cca10f3a) (q (ReplayFast.packedGroup 6 0x96a14dce3d1f1252a20b8c1711f26045428d8eee82e33e4c08a848702e2273a12dc415074a146c12d829b096e2eb214dcb1316322b3c22583371e0a0a6a12dc3a5082a146c5768335204a11f425b8c13291e10c412d890b092512de28d844b1ea6152223eca33145a112ca4744158e023b941a392df037e422419983a50a36105423e81750a3640943d88a2d0536279223ecb13159e274c225829b1e9a423220ad2df0a361b8ca899029092612dc2a2883b1d3238fcabf89d2874b2eac57784870ecd04d605c83470382008420a813508fa19543ae86b50ed20e9235acb170fae2c4232ac6550ed230444cd89991cd519564848b18826b3fb457686b50dd204d4486890f0e021b944a0441581720d1c0e08021082a11f47f6865488fb137c37481312b42059c8c086d0882b02e4010841508fa05d409f93bf066a1ee223ec767068e07043c7874108fa1d9a3a0c0eb0e81105605c80210caa10543b146e589a21b94a4d440d8c66031ca18913509e2103238ec6e90e3904d64ea8135163d0e0e28d83828f1f05d428d8f191ab6227452083350f62513c19289fe88fb1ba444e847d1c7e3be474c82ef107627a48a995130982288a23ec89d0a36134423e441595ea1ba44e78af109a238a441e87a71e5e204426284148ecf03ac503471da0021c723b1c0b915dd19565898bb117561954576474193a628ac5168a310cab112c7a994aa81d70bc477c40b981d62d9c05c4533866e363a05cc021017203aa0e5c6510ec502e631e80b91d8206d46ad8d4101860c9409690df198102e632a8533176253742928337039602e44f245338caa14cc7db94dd145914ce2998a308cab195431ec5290dd23b1c98481332a1e43622f2cde30ece33ba075c5e500421d0431e80eb028a2eac061844d1e9220ec41e88471e8a1e9c40887f71e82362c8c5862122122d5a075c63d066e2eac7a4883b107a211c7a287a70fee3d048d6942309e6045c4fa8fe501d627923a0c5e500421d043ce80210bca1e3c3f184e514191f8e2f280210f1e1f5e1b193208f1f1d043c7879d828a1c723c7cbb929ba281a3a0cbab1e9220ec7a2932117611cae7a48e69238e1c9441e811509e60ddc797942d0e8d1c960618fb91e911c7637481312b42457c495871a8e331344374813113b25682368c92b0e3d179601086550bca1b447c9853f08de1ccc0c1852d0a220f9c92e8377022a030c716912103111b468568bba8bcb008432a85e5089a030c292870d09a23d24734883d022a1e9c4088f2f208e13c4279840706ee12243608747178d1ad606184d11e9239a441e81150f4e204482384f11c5a0ddcad24351870a1222175c0c31a124d02173c4c1173d045e714883f1f1620ec7a287e5098a1bf419b82f102760d440b882eb1e824e7c173815b022e1f8a31ec4050c791a4623794371d6519563868bb28c7b1ccc0c18327258a14fc296818308de3e4c92e80470dc213440eb916f235e3ac4a1b8f89295215e2303c5f10c7a1c7a1c1c44b0a9220f43d388111e5e0e0a2f2c70d177511f62258549107a1e9c4088f2f141a0e0e41886c10c5a0e0c3a44415889618b445a8383a80a40441bb8eec83e30e0c244417185e247fa087ccbf0aa502fe25d84330829008e9148100804307c4290810f08fa008405f847100460ce40ba86fd02e2441409f878b0f4a203c18a80e5177a1ca439584ef0672008c290865512c2258c061844f1c8644fc203918b01b6035c08c947e83e31794010810f0a4207c2087c60700462bcc192847d021e06d46ad4607804211f4011852111fa1c62087c0210046282ca6e810e8bcb008c5e144f589ea0b4a23ec47d004238c441e87a710763d1425c80230a4211dc19b8f4129be13cc808828d031e045405b8a2111fa25f419281dd140911f60118bb6853313745714021804600845e241f18186542a05cd17922ea1bd43608f22804702e423e81f100460a647f691eb0b4a148423b85e516160cdc061844906f235c43fa860715a631f49fe460789be36248f583470be245d4488919b0c46033c67d45e5a3d6148423b86071e6e3e0c36082ef0e362b342f280c306f20e2c3c74607a2f245d437a86c11e6916fe09681e705a10a6623e8021004607c405c8299067216942909077068e07044ca8b5f064a514214cc5210b7e38c441e87a710763d142d283371ea20a643608f3915e90a662d2834726423d0463e90111d92045414c45bf8b4a0d1c19b8b1d22c63cdc7c182ef113e219c3608ad10f4e3cbc1468ec90532522c08a8621031202dc1348bff15b911f60f8802108f9169639986e31a6a414c19390170bca3fe43a984ff0c6e1a8496283731f1111f67f68af687933e2438e429983823d520c6ce3f1dea2e0209ad4dd163902e60f88347017256d40df94468173008401181f1026a02e40c6912d20ee333c4f6418d8f3a3e0ca6e82ef139502e605c818d02ea0cd43688ef6831b2c7c8f586b4826b008401181f1026a02e41a381bb08ee45d436083c9053247ac8cd8a4708ee35840c68a2687930d1c0dd8d57069211f2176c3250c0d02e62a080b8826b008c0f882ed23d645d4360956102690bb601083c914690a6658f8c1d112228ea0f8c02305320bb40f8447b81861d02176d0530dc61ccc0c183271ff21d4c96286a106e61fe20f8c299004607c40a281b51d56) (ReplayFast.packedGroup 6 0x3b46968fd5282e381c9498db0896f058c9c7830da1c21802093c1fb29d21f1c41b858513360c3464984031bf203b4696812702a72a8403d89c2824f07eca7487c30f2a00bc07d8dff024e1084701867d1c0d049e84c8c991bc6011c23b8d4302a6049a186c1fb046e08ac6f18e031b62169c56684b7061a1572566ca9513860bfc2e944b7988e312c342867d1bfe381c25b830f0abb0b7c6f942479bfe09161fe8df8800b1f243e88b83048a091c69680050aba18240f78e0724f236c255ec0a51a59254e6d8860312a52a4e39389e294eb0eb423045ad9d3a556202dc5ad00b607ba523cc7f1b6126566ff8cf908020ffc4ca4a3ba4e234b251ac4211d0101b625884af00da36c2519c0f701e637fc649808f08cd10ce540843314fd28c622f8a2d931e37fa515c2a5019d28a614f8a7c944f13547a74a258cea381c511d2a3151926b612b82b104f209fc0fd8d931c0a22a433e87bd1c061f243e8949d135928862328dff144210e46034a2188ca113c6ff4a05942201f44f0498f81fa03dc07f898e93ff29340748d2d13eb037454049ef94a20de452a49e983b2364a4f2c379154d276606e8a9093a729d406789cb818a33e24d9d24d150926b664d8db093572a5c3658654933b119c6ff499b97f2118c6ff499995322a5432a8a8f0c5a0de44cace0527da37e24c9c5232915263e6968a3719f125f64ba8a770c662b024bac6312ad525bea008abc89170b2c164848a8aef00845f2857715f911f626c847c92db00dc8a1496584ae25924b4c6310c662fb24b2cc7520f650dc75349638c6634424b0c7af11324d4a4afccf91926255e0768d2c92a305d4a7e494386764df2147c46f051d25060108b8c925f03e467c492d88f62f4a488d55117b5243e03d8079167524365c9865717191d8e72387629217046c23d490981da33e2482c021171d23de0108b9682fb10dc0be48e18f363e6a465cf7d114123260108b92916b00845ca48af80422e4244ec021173122460dc8d5a911707844b647138df20bcc3894885864a4e4a421ce4d15ad20c633e8712904303543ff40238182008c0c447f9aa8e029490882388fe70a9499d47e583ba08ea3f1c72728d11ec61798e4486b711741ad478f9c26460c685447188e255ac062878e8f3b1b0484944eb868613aa3c7c327119d1dbe19b8fce81d718bc60784048043008417980ea835713640a281b51d56330427f81ab24ca45523b3d13925a51d8e5b583188e830cdc438813b1fad1cee21c94c28b5700dc4d945058b56197a25bc505096d11b61b9846c8e1316dc384472584c2308a372c3471ad51b4621c8db28d931ce43b746b5805630c223ac73b08e9199629089928cc316044c74655835a2a4a31bc0432131187622d89748a03140430e440f8cca198433480c90af105462638150810b50f404241cf839e103a2fbc455128517a605795908bcb1c0c88144ad895a2d6225bc4fb0d91075603881d4892710cc5c244058a4e23821f9c529099a0a2c14280a928290a3e055941482e303bc63140eb81861792059c1830e720d0c05940b98d0e380a010c0b9004102ce294846f0a721444059831d057e0c6205cc171051e02e420283f3144205c4075834f0fde1e9c1a4900288fb06d47844415822a4f14203417182e203ac2948eab01722f0c05c8405141602e4a6e8bc4880b05c407583fb8a52390215fc2bf05823b1a0b8cfed02e10fce19b8bc48783337c2fb4349822a5112147c0eb099a14ac2a8843127ca02e45d280c30dde503208bc66304a20fca075c1170042134c07580b90e4a39a414783772b910a3e28d872b178504d60c1873906864064202923a825f0fa48724021817200845d741178172282c09a812f0172045ca948af2826b04bc08b80210172053409a8b1b02ea04e419c91a70f661eec3d388a707f6306429686ef22de19043f48b78825f0a3c09741178172282c08b853f026a060c1e08733004202e40a6852d08de1bbc193916f0c6e19040c3831906660d221e0c02101720534296828f026a306c19b82f10dde45bc3208b790a4a031ca6c834d09e640e208bc28f078202e408b8bc4878302e460d94dd18310a3e14780eb0172282c71482f110850a3e1e080b9051e0cd4579428f8172259414743c181d60d2605c8cd514150a3e39c834906660a3407580b9026a060c1e08a0b098a38a409d883f1f16056c038828f16ba22ec19282510f3e0ae420a8da71669105680c82410bd235da147c7390306406414680b9051e2cd412085e908750e967e28f728713306c58d907718310e0e7b79320826b04d407580b9177a02e40108a1f090e134c1c18bc286cb1bc41c4957482e302e45794135868e070c05c8a211aa2509c157412f81722f12075cbb70173008405c8135025e03ac38e817081d70e941a3954f2b6a0d943ae80ea874b0d1caa78bb3074a0d1c26b904309fa13ecaa78ce722ce19843328956874b0d1caa7931f17650d964e994dd162d04be09a836501720e947f68af1120e04bc57a43a586ca04d405c83472a9d0d9605c802102e33fb457640eb81d63cf45184135826a4c6c0b8418da4ba0dc47cc4171826a05c401080b9068e53848bf9015031a22bc1b281751b221fa21b2c0c70a362b3c1478365163106365888b4b066a06320b8c135017200840b8425b8f4e1fa20b8c3a502e2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16b667c8dd1005e150407e899c8b5703bc696441d807601749158235012910062d782350bf509f633d8c93005e150407d8dff0d4e1a7c703827d07671044230427d8c06380c2d18c93080637e43cb8d931c1a09ac45487d30f79027e050809f147636fa123c54108ce10020a9c5952261049e3248613023d00be5428153024e00bc6e8898f1bfe091c22f845d04fa33e493280372a3234b40658ec1049e356c9e485ab1bf223c44f780dd15520de454e427d805e37444c78dff048e117422f8257024e02dc0778d5b1a5a153402e8b451b7e0a1c14181c901421a8434b803b24da380c703911f1bf215fc304928d0b461974755816306d61f5442689910e52436c4f74247805e37444c78dff076600bc6e8898f1bfe049c6238c4b048e33e401b95190196093c6ad93c90a9a16ac0dc8df9015623c43998999053e2a841bc8ab0848f00bc6e8898f1bfe266c0778d2d083a049c02e8d5b0a9a02dc6238c4b24b214443998247036a4e941278ccb050d091e0778d2d00ba263c6ff8d5b0a9a153c04991271eee091a093cc93005e37440938cf904fa28c4649812719f209f40178dd1131e37fc1d9cd5b0a9a289213ec02f1ba228b40798d5b1a5a153c2a680a524665054123ccc71bf1049e0178dd100db03e4649402f824e01b44e980cf19f2091c13e802f1f8213fc27e84fb230e0aac0dc81b706b2532c4ff85ad063100be1d6867b03f617cc118822b1c06364c6d8802f171221543df94c684fb091c093806d019e33e44e983b30d4a38142eb827d0555175e1188d9304d605621d9c0cf0765091e649806d019e33e409382471c0a1a94200c0fb1bfd091e649806d019e33e44e9812701f637fc22e89ff0306091c6df826302b1091e8e88c47189603b46ad8d2d0a9a3b0c39e851080db2a1409382a504ae19ec6238c4b048e175c1d684d51f82117c29484010d321a8c13f827b179a381c70183db19f2364c90c820300d9100609385d708be37fc12382a51c0a2b3c137840119f1175e1238127054a0d4c67c88f50bae1a944a248f5848e049c1528099128a11744ff88f51d8125161a983b2848f049c64982471f82461c22f8dff128a265607d8cf8928b324c1378c2700ca01fa123c127048e1a9413f83b39d422652123c1271c0a0ecc67c827907ae3834353927d048d0f5e1528a5c8767324c09382a50bae03ec1368dff0d4e383452e4127824e2ae44e9844f1bfe119c1d98a6507ae0f64701894504f6364c4b7c2191bc5251655c8a650b962aec702894512dd0f5e5328ab9089e37fc64983d704fe09ec67c8d931c1a03b41008d2d1d9a36c21ebcc9314ca38144b794d50a5a26b41eb8cf904f2364c510c2171bc50f5e70280b708060f5c14449ad84da09bc7068cf907ff0f4430043b3824e2ae42278dff08ce274c15183b3011e28e21d9c12713a60a8c0fd82571442311c6258c93135a09c413f827b1b7e33e46c980ed0766356c6968df9038232cc0708c2707fd26b609389d305462ae42278dff144238144b7875315a233e4137827913592b4623384031ab637e40e081c3079e1c8c186c14502d9049e0938153819e33e4062956a824f0c340a98271024e2b4c512830d82a609ec0938add15a2324c572830d15c50d5670383551b612b966498d931c1a08042c58fa31b612b8e4da807b14c12b761388c271237246c1584ad181320c36a5b82b082a7049c186815315a22b4e61382b106b20cf451389fe95a328940a94acf959e499401b8e5b0196532c76089fe959f381467c8289080637e48ae926d1d41054e18681270bae33e41a98c931c0a0ac40a98c2712370d64ac445d79c0a02dc14487970c010c36702812704de0ac467c85d711b2324c07d8dff08b227fc287830c91b3100c6fc83d3112310046ff45d784de33e409382b11c0a09f464980fb1bfe054c2a6958882a752dc67b81530c5a29a403e8aa484fb224404c412784ae07ec093827104fe09ec6df8cf91b26028413e8a2509fa13fc295852906364e042eb8c9311b24b342ca80091236381c1aa81f91b6123666fc93cf03b226943de92a51c0d175e1d681fb011e08dc115808d179a23647018db11bf2350c2c085a703b200d423c87c71c1220dc9b9870b0bad09f66df81fb188e312c4cd827d19260ecc6fc91af27da002490d80ed0a5234b41ffc06524b20c643999384876702840ec87bd0fa2092c07686091a5a0ffc70384211bfd09f66df80a103f608dc701858118b249ba093ce05024e09f45128529076609e48ae8acc876712dc6498dbf1c0a07ec12b8d93051222a43de87d1255a027405180cb1a5a002402193cf076528969ef89ff1c820c365128a8684fb049c70281fb04da09bc6c98cf929d21f1c41b84031bf209f464980ed1a5a2b4426a93df0aa22d141e88067047d09f61d6823704560f4c7018db11bfe1a145c441279c0a266c56781270a520c3414489ad23062a8413e8ab0861b14a41378cf9061a324c568c0fb1bfe15346ad41279c0a2b3c4cd8127135a2a1a567c2790f2e2b363008cf8935b12dc6498dbf1c0a0a8c0fd82571b260a2445489ad0f7a381c3e892ad013a028c0658d2d0086108412344b79c0a36fc30281fb04ae08dc118822b1c060a246d892650b4e3ad46964127854607ec136824f04de364c67c94e90f7a1f240938eab09b249dc2a884b71926) (ReplayFast.packedGroup 6 0x37e40908e031ba2311c6228c49189603bc6ad8d2d083e447c0a7816502c605846a184b50dea03140188a6f231202ec085883a814300bc2a08467005200d40518cf904ea36fc05082570242380c01785410cf61a5c703928d0fb220e41d98e48824300d404d8029256e0a044c78029013600bc2a085fa806b37445168d931ba2026c014802f0a8200d467c8121075a0f6470185810cc104866c9802f013600a401a8cf91e8637442a0953f1bf2175c2d687bf0cf61a8434b87dd1c06381c07782151a5a23c46df8d5b132e2334150409b824200a404d81271395048604d8121005209ec5364121992604846ff89950136049c01441219926364c04d8029024e33e432e8120824f09fc067409b99263744497809b0052028e14080ce8137324c6e8892f1ba2324c014802f019e095c04d83ad145a364c6e88541024e380c0a986b481373744014802f145a324c2a081270136380a014c0a31c0a33e444880a319f2381401481c51b2649b430041c5805e09dc01480a319f2381446c8541135a380c21884670cf61a7c703896f0b46180c13581c50afa01c4a74921908061ef43e384c11bf21e0c41b854b007a42ac31a85d3107e382440486c3077e0db42af4029814633e4649895719260ffc701802904fb088c6f1402984ee00bc2a089b11c0e0ffc7018e050afa09f41d684011926028c67c87fd10b21e1c2018df90b3a01241eb825703d608946d88de300a200a416e8d43058637821ebc27d075a38141ff8e030afa09dc01785411362381c3fe8853106a168c33e860307ae1194208865e87af29b41eb827684fb09dc0518cf91c0a00bc2a0827d08cd0ffe6498277014633e4702802f0d4e0ffc12345178416378a200c0a319f2324c13b8e05005e100413e82468803028c67c8e050a2e18021fec69b080109de6e88a2d04ee324c0518cf91c0a3744017854101de100c46c8d2d1bf2119c230892b245509de05185d119f1092e0338b448147028c702802f0a82033c13c8d93023e160c0f7c9ff13a5047e06782791b2609bc6df82570a82324c2268dff109a22a43de87d1023e4a3c696411f819e095c13c8d9311521f1c41b87bd0fa21f242c2826f1b7e48cc4d88df91c0e1bec64d84671b620eb476687fd1c05028e05180371ba238140178541019e032c05482850b42141451640a39ba2324c0518041019b032c05280cc8147324c7028dd11b26099c10988a90f8e20dc0178541019e0a1405480cb008637e41fe8dff0146381c08f8e030d0e52d45c480f31b6201dc696411f93fa03360798d2c8147324c133821311521f1c41b87bd0f921614a1f80f31b6234b475b8e03296a1ff204ec30b1bc100062c085a71712214c42a87c90f7e07bc0008e2480074a340018e24806b364c6e880370c4202dc2a084310bf6380c10a80a31db203346df811f013a23c47038697228e119c3258c79075a00d2051c5410bf6380c10a84310c4202dc12b82771b7e23c470386972406119c69683ad07a6028c01acdf91f9200d43de851523c21f4441e824b1022182c20548f18bf6380c2c0821511e20eb41e9928b1bf221543df8fc891e317ec7018683042a1184a9f84111bf23924a038fc88bf71a846d4458981e6324a1f6c697228d054e2c082130f8e20dc07988f08137364c2c08c931ba2084c23386971c0e054c6fc94b5251621543df81d901e6095c08f809b1a59049e6c98dd10b161a841f68257024d0fb631b8df90b1215043508467075a10c41098621016e49cc01a87bd0a2a47843e8883d01e62044696840b0bf60fb4703928d02ba36fa4ffc9ad12de380a4e9c0371d0636fc13085850c0a26b470189d3075a0f4c6fc835503b2381c3e388370ff9274e4d68e03006e3a0c6df84670d3e381c2d189d3265e025469680611d6a36c24e9c0371d0636fc11582a51b62033475a8abc935b1a9c6d4450583f600dc9f88dbf0a0a254e70187d3843e378a282c60507b226742338461265e018433d869b082234b46d88e07130a564c28245a18a8210742c1c44d1bfd10766e880371c0a49b46fc858327e236fcae6841d075a0f643e98e031a5a1a1c4c28e9b0faa36c442b85d50b42319220ec03727e236fc6e88e0508ce1184208841d1a5a254c4c28e030d561f54333877918ca291a4a9c67b046a267434d806112a6381a4cec0372561266e2b081f68fa73814701857d1ba21a1c02080a5019a09cc6df8605133236c403b8e070d564a2c2d1846510a610443e949998b4e175441b94c4932348b4233484d9b26288464947fd8cfa4a2237dc67b0d4e1a7c7018e0707724a2232ecd931926097c6df927112ad145e64985170ba303e46e845179b2609ac64983ad005e150428b8dff07a2380c70680ed1a5a26c4703867d2431145e07d8c92839336fc0e480a10a2e03bc69685fb1c0e1a0c30485a3251a19743ea88570ffa213494585d107021bec10f86c51c5d263e6e88cf901fa37fa4a2c59704f64baa47ac26d1d0d198633082150f8e20dc07788f1a51634b470385fb8d2e480a1d7c96f0c123afc0ec435593624a446968db1040609243de81d88243027c01785410242380c35a87bd0fa203b469689b124e2381c9468dbe82431a9401785410b164b8c6df80ed08ca34b42108ecd06a9042e0e3836b09820ebc1bc882d00b2042c09045d79b260764108c2111bc5)) (q (ReplayFast.packedGroup 6 0x8dc6c98c931bc604846df82df05ba00c2090c1c5024234b220ecdb1096e374420e8cf901de34b42e98de2883b16ac7018e05096e37443438db1000207ec2eb8661083a1acc6ff8583118e38146e886870afa36fcae68605088a2662330c5ab096e08ec00045d78b5612dc1208000879b38146e8868700520084ae683cc8b5b2d441528034896f175c2d580290042381400085ad046200dc7418d931b7e098425b8b508b5b16b46498e031b6207ec6c986610cfa1a147038dff017626c46df81c51a59198651580348ba303cc6e845ab8052008470280010ba237442d58cf904d22d441458635846a01b22d5c5d11ba2381400086350cf61a043448e071bfe198411a85ab192519862d78dd10052008470280011b26099c5a88285146a34b46ad8a33038518d631a88c700520084ae681dd16a118d67028db11ba2182c6968029004207ec6c9826716a20a1451b81c784ce00a4010857f1c0e03fc6ff869b038d182e0fd860b1b2608d42c4460b80520084133858505421f7c3e0927303b2324c4958df88ba336c400082371926378c2e88cf901da34b42e9c2df1be632cc6ad45d1800236c42e881211bc517461198d93046e324c70281fb1a5a07141378dbe838b09840e24401880237322dcc0c1150d091613c921083d70eb423341c78b5e28d20e2c2490f7a22a202dccb901da345a01ac8c9150d00060e28e051b62374402d80351c06071c000803b03d6091467c80ef0ba109166e88e0304122c9c02d8e050d0e071c000857d083a09cc6ff8dbf0c1618141d6899883d707146d8805b006a380c0e38dd11c0a000401d82572b9a09a40f58b7f19f100066e882091c0a1a1c01480211b26099c593828b00020a841d687df265e1de463f8d2c838f374410485a7192609142e9892f04122c9c0288e050d0e249c2be85a7038e09cc38a8dbf0ea6382430294c5169e16e4aa045d39ba2381412b95cd04d20f5667c8b7f257909167028dd10d0e1bea01ac1c51b62016c6e88e05006a174c649824516661a243408dff00b2381a122c5d3192638146e88635006a2c9c14582451bfe0f641a942458c160f5412245d380b600a46e88e0501fe37fc0108635006a15fc70385ab81e6480c696457f8d020b8a02dcdd11c0a19ec2bf870b00b6380c35986ab0b4e15f4104910b0ba634b442987c90fa216ac38b8d33083a36fcac68cf88b57212c649405b9ba2381401480210bde18d401a8b270b56324c361869b1bfe1984145803b01ee016c69646619bfe3744305d32f01ee34b22d5c0350cc115fe33d8dd11c0a182c70186b30d5608242bf8717083a33e41348b27050e34cc2d547179ba2082470280290042364c1338b27050a34cc69685d59d5e31fa2bfc67b0c16380c2d38dd104121bec649892f1ba2380c1048e050afa169c359867b0e2e0eb42ea88c7106e36fcae6857e8e2f374407989911a591c561628de305ba378237dcc931c0a15f46e88d9304ce1ad459387c7051603cc41b8d2d0baa48cca5a460b9ba2381401480210c16198464986c30d3637fc70285af297a0912361ce051ba218d4593867b005200843578e0707b2534c696805b265e00ec14546618c6a19ec1718e070d36197607f8dfe8c6b095c134826719f24afc6c9460b806a37421e6ceaf10950d5638a8717079a0d52300c07d17a507160e285d799f2030c01445d19a5a017446c80948b072fa40108ab8838b160c156891b1b6207146f945838b0609be13780ce8b07160c2d6c279019d160e2c182a71c0a36fc6c982611985160e0148db11b2600845948b910406380c35385828b432e442c0c02115090efe1df8eca8aff1814a62455f8abe37dc1dd8c8c8abf0ed41db8c908a9707d40f98561001207aa230c619226d107e26688aa8807571422d80c91f11100607a8d1e87ff272403d8aa682cb05940b084b487fb28a454343ed839a0f221ebd40314f90f2e2d785b70e410efe29f90be876716bc2c885fc840b081464780f718c10ebe11d838f8b764d421c0c96d04850db64fa8a4c86d712a4283876c86af45741e88ea08123017c0484355812a026426f8f2485c73abca1f4277875a118a126c3ad071d081607f80f31a55072630282631d69071616f8de282a71a7c7ea8a35277616dc88e41219ab601942ae40bb8c3202ea085c24d0f96145c94940bb84de47c2050cecd1a5a3b3c3ea87c1144222a204ed5471a59026e1398ede80b7017404a405987b20ff201ac2051bc500c604e8df2805f0184117899c805300a404d8031128a00d46ff844d005d00d601880291b26049c67c80c5006a026c0178541006200a4352846707a637e41e589ad1c061194218812719f2027c146862114ee0164328868f06ae21ca02cc64b1c0e016421794b309f6142c069864880b349c41d78dbe806b026c0178541006200a4352846707a637e44d68e03024e33e404f825704e236fc1aa83af1c0d00c66e88a2d0242380c04d8035007600a42cb8dd1005e3114624843124da37e42bf80a319f200c405083ad01760fb40f58e0703f6089c34185a30baa36c46f1885310aa1f243fd928500b60e0402c82e30972514c8f040bb81420eb404d803524da37e401480a319f200c40908e030afe0dac2188dd1005e150412b827503910286017854108c2026c01a803b0052165c05081eb044e36c40518cf924da) (ReplayFast.packedGroup 6 0x26e07e80ef1a5501de6198c3904ca30aa036c733030d00c62f885ef012900be5ba800509f6142c06940058c9218445ba40038c8622fa000c001000600147518dd1005e089c6498031013624ba018c005000200bc0018ea31ba2089c649803106ce047c1af4031800a000401782291c0638140018ea30d56374434388c9005100be00092a7000200140018ea31ba238147038681005e2ccc0008003000a3a8c6e880311a5a2d244a94031800a000c000803104e633e475180ef1ba100c67518dd106de34b407783d4805f3a8c6e886ab0d5e2d240368030800b000c0008005005e0334145885a805f01dc01781fb1b2638140028dd1000600a40008e070242380c35581c516e202dc2d186030d02099c2c280210542217c5da87df0fb6149c3e08857106a22a40ec87fd0cbe130440341c5800a00040018d931c0a3744133802f00ee381c34081210d562d6a090cdd1045e0d9c1af8c93023f03cc0908d2c80ef00146e8800100ee428c0c88061006103366e881911a5a47f42c44077800a00a40108e051ba2381c3408b931c0a00146e88e070d0200bc0fd8d9304ce00a401080010d5608bc64987cd115100be6c98e05000a37441338001019a2c9c145802f1ba201dc7038681166500be6e88077005d03366c982111ba101de2dd92791a5a4a742c4402f8d561abc5a4802f0063162469640059b2600140018031017633e4000822b019a324a018c031000208b47018e051c0e19f41158c9303f6000c014802100ee2fa41378cf904d648641d6824680ef00a401082a5019e02845a840058002000c002929124f202ec4af40059b263814703800500ee0724701867d16660a9c59380cf014309ac67c40058052008403b8b28800738140008003000a02846e886871c0608a495d40a1800a000c6df8e05000208940508e070b764a4493c8c93257607dc6968e03038a09f4593827912110286112867d2576380a002c0031b7e38140008d9304c200146e882850d0e380c050822f1926174475b8d2c814308445934005800638140008005045a08ac7018c930cfa381c05082a3019e33e4066c0ed032234b2050cd93000200141158dbf1c0a0984014802116a20a2408f8b90800b36fc7028d9304c2000403b8b27051200140e38e06800b000c6df8e05000a000203bcd93019a0002002c2610cfa19fc7018dff005e02846494003800201dc0028003044a089c0a9cdd119260d9c1af85d11a5a054c4974003800a07ec03b8e051b7e00a401080011b2609842c280311ba2000c703838f005208bc1b3835f1926174469680c302a633e2001c2a10fbe1f6c3e087d1000500c601482a31ec100160188dbf1ba2573401480210392380c10282a1000a1f6a102c7d31ba1072695d8000838b095c1318c7719f100c60008e0500ee07140188b331bc64aec70182232536324a018c2a71d3e00c456641c59c0a36fc0008d9304c207146e88285164e084c10a8c93256a380a0e2c0771b7e364c7028261000207140668b32838b0a9c59380cd9bc6085c10c820480ef00a40108001019a07141128229044e3744ae68c9316a217441438d2d039201dc32e41c98d5600d20e2c0cd1c0a36fc01480210002364c1308b5105120a1411582a5023e2fa2066cdbf005200847028001038a07246e895cd16a20a1c06692791a5a26143e887db054203cc07b8c930a0a37fa066c1c5039200a401095cd16a20a1c6f180290042374400080cd1686087c10e82059c064a6464940cd8082374400086ab0d5e00bc0668c9283df03d46ff41c9838a00a47af8279055507167028dbf005200840008d9304c22d4414481c5038f16ec49081f6838b00a40108dbf1c0a364c1308b51050a0a246f182b100520084702800112424a5c70186a9043207bc08f8b4082a7019c0d393908243069ca51409d840a1004640406d84520f6401d935880b7016c63440558ac2158c95c81f68063091495e80131335000600081fb005238146d88021083a00c46e88055013a33e413481211c061a1c2ea8d2d0bd201b2090cdd119f207ec0778d2d0c6a38146e88cf904d200a40108d93051653a474387bf1c0e1f7434082a0813b36c404e88c7047502760548dd11c0a027433d86810d12381c6ff85af146a34b46e880f323f6324a05cc25704a902766e881fb0c1634b44638d93038e17a464940558062374401480211c0a00040fd8dbf2b9a181402a8cf924d21c943e88d9301f21f6c64982a1046a02e202ac0312b9a374401480211b62381400081fb00aa380c34383cd0baa324c9328d2c80ab00c402a82851b623744ae6841d00520084702800103f608d4649835f0ba215fc19e8d2d1c0e3f5432e4055806257346e88029004236c4702800103f601547018687079a175404e8c9280ab00c4ae68dd11b62381400080550d1237fc31b8df902421fe46964121ab9a36fc0fd85d10492324c3de823513d10156014802103f60a8430587df1a5a1f04aa380a5192622a49088d92806310746d88e0500020a8c0188e03024236fc0678cf9038a19f43428e071bfe054c69680551b2608c40768c9280ab01542d381fb1d7653a20e2c2a3019e33e415485b916b504866d885a705460aa40fd81210cfa1a147038dff1bc6033c67c81c91a5a4eec7ea83410ab9048615182a916b6098c4674031800236c470281fb0466))) (q (q (ReplayFast.packedGroup 6 0x2d42102cb51152e030c4c08983143214e408d847b03122f443d487ab09aa3f048c38825102a13e427d84fd09fe06ec33282cb1ca60ddca1d83a10c3a3e5c0d181a71d0e12d42ed86bd063907be31980c3226a239444b84310f5a3a840c4811b021501fe03f8029064a2d4410281ef1535081619280cf00522d4403f873f0c6603144c98d11111a225c3258f45102e20a487f87750ca207bc548845d28763a84102810a83df18cc47281ef08623a8203fc2a1005300a433d8021064e018e192897d019e55ac32593c0805300a4010806303922aac1938475004211747508327064a033c53c851705260314319844919c6344455186992875018e014824900fe0c940108063155e2b0c53d821108ba3a8455b40638e4e150417f815900c64d0a124c02106dd00a61938029053e19ec19289750c9609a2014c3270051084e74b8d4a8053084c294802109da10f419280cf0a2e153466080c5005229e2109c021064a084c5638475152629e2109c325004213b41d684110a721414014846f2a9e122c0c1824904be1c9c4e483ff042629ea12fc0cf00420bcc81b8d8d19de36ec12f8a7a80531414010802913922adc1088a7a80530f34393802913c627ea282c021138e1d0456444ed804213b453f852b1f8200d2276c4ed0a0a3f0422f852908720c9428bc021019e342c1a480c514f226dc53d888f16bd14160108aa7154a1c9c4f1832514dd13b60108ac315821c9c4f19412896f0e5c2638537027e1be4276881a8933131c06e941a88ff05345594475958a00845f8441d955a00845ee440197da008456043d59606008452c4263887a037469b8cab04c634720aad01b02a90ee609d83b8879b0084559874113810b2e3ba8bda81270fa432b891680bf017c049421d85964adc38f4063843a1fba02fc05f00c63a2210ac021042a0b8a109c2ff079a4d0a0f7c70b021607bc385810b0426046c50043cda01e1ada1dcc4bf02363d9c0c4438f897e046c0ab436f864e2a2a1a4c0c514e50cae294950286131c9c9f442e395fa008452a42dd95f20084528427b865655aa0c7c18f0312148413d42a1864e2e5a140c90d173109f607c80ff19f909ee1a48a1e84e7046c9238fb084df1be483e426b94f21dd45554269855e376a133c62f052a513c3dc84e71f0909960108261868e0ff4433425586ee2044797940484930c2470a42478526219a122c86d0d2506460da8190845f1474aaf422da7d208a67f79422844f374c66d80fb190508960108a4c843f3f3c541421d9e5e4fa210ac49914e5084e25e86cb0a3e11fa108c2ff26861fbc79786cb26a5083e0108a8c81fb03dc07e8c4e840f03ec653420588a22a3a0f7d2011439076617b89ea838f0084544419189b245520aec0211515054e19c8a4c8217053432a40d38a3e4ed204fc021149a008473c8a8a80ff00844dc405580422972017c02114fd00a628f86cb097a3f82000c02f000200a40938f5e805f00bc6e88005192600a401080551c0608845944055805e4aec6498dd11b62081c002802900422ca4017cdd1000a324c10280f901fe33e46ff8d5b014a119c0e181c10196051426e88c2800b324c0008005005e015435282a9054e37fc04f8b2700fe49c40ec8dbf1b26097c467409f805e000402a86a31c0609f46494055805e00146498001021601546df80d324f23b340ec8e071c06364c30482ad04ae09fc35a8cf90f7a027c47c405584e20154971410b805e0014649802900020a8c11682251c06364c06992711b7e064470380cf0c1233e404f80c11d7e1ad2069c213005f054c002cc93000236c4002802f0d321a943518e071bfe380c07a81c6805f001433d8db1192600a40108dd1040e00bc70382e304ae03e4467402f992600146e880010d2e1972002cdb119260004002802f0216380c0ae8e0701a6071e69692711b7e071c0938cf8838f083c0148211000105766498213136237fc1078b3308ae2cc2085c02f000a324c6d8800103de49c46df815d1c0e18240e38cf9013e042a0e3c127000106a613d82ac82bb00042c58c9324b6057466885170842071c1b881a91232475a109cc9301a634b20f7cd2d005e034c649415d8b5e2692069c001024e2422017c0051b62324c01480210002374410380d31c0e50fc07f87cb0f9e37fc3df883702ba380c34182e3005e15ec2ca94b5251505766e8820702b900be12b80cf005e0002069c20519263744901865c805f07fc0698f42800b36c46498029000207ec00281ef24e20a8c6df802f1c0e033c67c8211813e030447f402f800a07bc00082a3005e4eec7ea842129723e844d241ef9926374432e80051b62324c1208dd103f600040f78e07287e1f2c3df815d8002119c1e88df901f233e40ae80cf1b7e0a047e48d9283df18342109136800b324c696800503dd00be6ff8c93019e2652002c20505460004002802f0c95001610282a3000a0004151954b0b2e08fa002c0010b1600142c5954a840b34b42e88c9283b3089413d854a8243157c090417f82fe23a20e4cbeb00422afa0e3c60d0b5e21ec33984251a1d071629e830e824337ec64783b91be9026e090809b038905fe010897a829305240bf4121824232a20e2cd1f01e23732036c61300d9048666c80f719e5047e0098f1081a709d43098c54819b162c30981d10bb23e242bc8f5b08e9) (ReplayFast.packedGroup 6 0x27c03180c704ae00a4a078021064e06c40918c0b019e03a494f821504b218cc6568205012e3142102c0211221048e0318021116e048c50c41b1813e018c0108029029e06c4102847f12ee048a102c14f00520c9c04f825700c60084102821516de1b0498f8b94842b018c010890102462c02102c70d040a11d204fc063018e095c014940f0042027c0c980cf045d027e1148327042a00a439c8063018e095ca0780210a72092404f89d105c613642949173045f03a494f8cb0842b00a43858063018e095ca07802108ee08bc0c982590c661b2c06780e9253e32b410a8cae84b3503caa8841c845f095ca078249013e2bec24982dd019e03a494f845f045d027e605877b1166284c06a86510872027a124c3d51816286a114c14f0e16018c01080290362042c063813b05f209ca0d8c5291c82553a091c0290193503c06484d720dd018e19380630052503c0d88123032627d468d41b1864e06c210fc295006906c618f81b1064a192c4be83fd04d106c60d88029281e03240918193063e1ce419281bb019e03a426c821f18a2459c83786470d36074446f88e304c6234210fc123063e00a4a0789f5064a06c410f8229158a2ab424c8aa4843f2a5c5478a91086612da0d8c029036217bc628408b811605b20d8c02908be503c0918193063e0c9406780e9043e08a44ec8a9103622d42117c439195508a619a8229069e0d3417988fc84531fb43f788111e5e09ac1148a710872429a114d3e909e64ee210fc19301d22ab45af817b036310e40628caa8247048c52681b10051084e62891690dc63b4c3a84123864e048a0d5c4cd0dde084a091c0290e720c94067812318a21c348b3864714b2076c5254123864a033c014831f0356048c42289bb16a2293c54b80c51df6390417c86c90a520b044d58cec82470c9406781ab043e292c0918a56843f0c940678029036a3bec72088b30d9214a4160821f14f2271431980c505260bc46758cd70d32192a10fc2f319de37c4365834883570c9418f847516be2a64091c0c505e633ba06ec617101d027e3ba8e9523e900a618f8028807306ac571807d137900a60148b67013e00e444e40bd9f564fb435940398052027c05e803901ba14946e1802116060bac57f40dd9b8614940108b03004247ac16e844906564abc6b888970e4e008489a8c708073027c010802920ce3b040c88d4101ba499402e82cd0592048c01c871b046e0c941828b510c96096205ec0bd013e00840f7c325019e07ba05ec09f0a4a008401484d70c7a02f410f8a11116e22e450a83790976030c22482290be245d436086e70e424684509845d0bc908a65088449142a12ec1bc809913c201f44038a1308ba316c8c18c96843f18f4482821f0d8225e441587af023600840c480c118e1087e8ba8021121e030c1dc4211804224b2086c4bb045d027e193809f021a0c9456480cf0c96076c53d410d813e2a2c1308a7c81bb53bc0c8810d1a81027e53e802901ba1174750809f156e47ac55389e50892384c8cd915d1f5643848ba8d991c32327410d8a6a813f0374545809f042200a422e91eb043e0ce4114822d864a29b2114c2290611087e7508a5113de1124192878f018a292a108c45d043d037604f822d13922abc21c824914b60374108845f154e468c40f87bb28910846557821114b5092601494ef08be048a116ca8b04920c94393825f067208b4536425f94a6278c52542498052027c545821f08be148c39381231e6e3cec17786c122ea26d210fd4ef137107be5a8864b12d24f020b8c17118b9076e0628962813f027c1078a9a813f027c53e41ab829e01e4571409f813e00a205ed1eb0051027e19280cf0356031405e8325019e06ac14980c519c647ac04f8ea10dd21a9c38d409f8526027c4338ab4835753745af409f818a0a4c433809e82473b0423e819100ba0b348ba8038821b0b341ec871a817b192c4be8d10813f07bc5524029863e00a45ca8029038d00ae1cb91a327ba207424d88a3217500a601484d9013e00ac54d8987131602f48099595160a10c4aa8817517be411c1ad84590f521eac5f78bd51012209440a810d090e2f9a086c5c9098e030c292837908f6409c6698447080e047408c839907361b34362862528b902f654d8bf5017a2f9c750921b036a2c14aa88bdf08ba241c5f740bd97ea1b2c54d80c315362fd40d58b05064a05d45a889610fd100ae1938029043e486c75084310a5211dc04f84d909160afc0988ff125a628bc360938d029e0c945a880cf017a03046668cb518ba33bc672802b021a085c09187930f2a1e8c3e182b50ab6076a05eca99108a02f444f8f9c843f027c014832504920c945a880c1019e33040da8577043e05d482387af113224c45cb421f96a22c0c314821e8493033c5a88a99018a26ac10fc6331a2a344410ad3790e9d027e1078029013e121c247815c813f027c10a832700422a9c2248ab713ca2b242288827102a54cc1928a7a842b0c9c014821f0492008455a8325042909263b7815c843f419c1998021043e2a2a04fc021013e2a32108c0dd292d027e19380211506027c01082651515027e014845f29de0c941088293013d08460108b5f2842292a0f7c07b06f231748708d0482ab01ec9e5407fa6123b1c1bb811502aa50e2014c02900fe0c9c1928bf317e21c9c54b8a1903de)) (q (ReplayFast.packedGroup 6 0x6fca3e90532646354c0c181d7166617843078578837f38a441f8f8b177a3e344d0913b037e2e72108ca090393041c0e480d1263606b408d92048393041c10884c30a3614c4068833d141e1bdc22b8f0d107620f441f8f45102249444ef931b03061ccc18c90e9035a47441af89f108d20a3406081c901aa43f409b849d0c62024c8c591331405084608380d1067a282c829932308ae3c341af85c30c4221041468770837f04543f081ac820f08540838211141238a441f8f8b098a0cf45ad947d21d22cca083c211020e2d7caef81be820f087c08380d1067a08948748204844b38a441f8f8b0a360344a438b35044a1ada083c1ef067a400487e80d51c52211c3c880d108ae041c112c0710001052e19e81dd0546427c9d4814a843f0cf428d8a0f08ae3c3437e8727107620f47a288112bd21d7c5018651043a2084748421d87ce3eea0f9d2a103e6052e0a590fc8423084410ac28d0427034473b421184ae0344102cdd11ab60ab40008de31e3a08ac0f8c2df1b6107be36086e906d206b20e4c51b0182115ca3741bf8a3628340d8d487166d0346193801181a200441094123907620f47a287a72a3a1d82068c02100222a2a011ca590236276a008c31f024600440688023041d034600880230361031e52d80211609008e192831f00462d440108a6c8047008c28c86331c2d008e0118225063e2b9c011c0110046083c18f81c90047008c1928021048e29b2011c31f064a2d443938519018e0c7c5ca80230e4e1464192831f16a20344ad08377081a29f2068c31f14fa0c7c1928b5101a207c471440d1863e2802011c023064a0c7c5a880d104222f8a068c31f0e4e12e40df86cb1729008e06881ef063e0c945a88023040a1952011c31f14fa0c7c28c8e31107a3cbca458621108e1e443d3883b1e8a1c9c25c81bf0d820c945a884df028a03040c4811522be008c19983031f520b5c37a821c8047051418f832516a203040c4811522be01c426f80290886565c06a843108a6008c14682910dfa1d7c32886ad0be217bc59d41ef8e4e0344014831f038607bc4dd8655098a38c490581bf107e0ccc3608f8b1c76556c7648a5e83df0c941028b50824700a42d040d181a2048c01480d1063e22ba068c0d1063e23dc54541c980222e620d8c31f1731034606881c903de1c9c7a088a70fee22947b5833709ca00841a389c3064a29dc0d8834705e6087c1a541ef866e1c9c1c141c98022083c06841b183921c747188ab081a30c7c01a825f14f9005e37391dc802300441178016802306c43808017068e00a40f7821509be08a4315801120563c7c16680d0845307bc00b8021068e0c941148a5916be100414a83350d1a0d3c27387f51ed62b7a114c347044a0cd401a851900420a7ca6f849104ce29b210ac1b1002e0084a928333151600844dc84c52812211c3fb82f1069907be38681b18452005e18f81ef036200a410a84df0c561c048158f1f059a005c0688011801e004473540178e023c7c31584df028a56b40b68e6b002e003c04a426389722f2a130c1d303a21b2212fc325012e2d42124c1d1241e0f920d8c31f036106fe28c88c0836300a45c8821504be06c44dd89d102ea3b9c50a875b23bd06c612f81b115320f54714883d0f4e092463841b18052097c0df81b104c2560c52f4261898a502441e8325162a2d4212fc70d042909660cc916083630c7c0148b91063e06c45cb424982ea1fa20d8ca01098a0c945a881b104921b0436b86e70dd20964a04883d1e5e1d143178035081e234a12cc97706d2236a124c32516a206c48ba8701098a1464a04883d10821e9c797886f04b200d431782490e92170c279871f09a22e3c7f98a7c8493146431782490e9219443b983331f222b9a12cc4c528122104437883d0f4e20ec40c91750e023b147a5873900520d0c0c18f732032194412c825f0b8617ac1248a95179e2f844bf8ff3236213c4209425f8e3e12940e18e3a84b3134438f85c304922c5454a42498c5e112c345422f80521602116c145214a1bcc388422983620084116421598e206c610a81b102b908560d88213863e2e5a0d8c21303622a22109c2110425031e31980c6842706c40914211a81620f440885190c660314226918b018d081658a8d848363008418f8b950362130c8a981f1962a20f20d8c021063e00a45c841ab822a04c456d8b630359025e2938096831f149c922940a82a304cc2678350824700a454240c79cce502a04fc4cf03e1018e22a807b105e20247c58062812f3c3441e87a71e5e39fa031c1510bed00a618f812300c60cc4014872d0a56084a031c063116a025c03180290e16027c0c980c7143e14a4091872d090e2c1c0d54123812e018c47b89070069031e031809f02ea1c2c04b80210a42031c26c81230a560cc4aca956b086203040c787ab102a2e4c318844708160fa45c693df1715048e03188f70d96018c04f8097006a18b43a288970f5a05d401087e918e1031e031809f012e0c9c01080c70d962dbc4838a16818f064c0dd80210802286c90f811b083a289c108409f8e16025c0318021013e287c0918aff0a4a553c24380c682470fec014409f80c6025c010809f15fe0c9c29080c785d60f5204fc32700c6008463880970052095c067864b1df60abc15e86c8812f025c13d809700c600846384097863e) (q (ReplayFast.packedGroup 6 0x51498680d102261e7c8de89af0572040c91a91b1025a079c091c6e70525040e26f8e81168a16bc02e871f058e457a080c14101b3036401681f309ba060c29f82210e6633141f3852d0a363d2422680c3107a204420383772bc2121206cc26f00422e3c01681f301b2040414c8e31108e1e4441f882f10763d14115814504de00845948eff172a1bdc0f180d51fee43f432890b0820338c441f882f107a1e9c25c802d03e605141378021172604045ca9003022a4faca2b8b28820300b406c81990186113471888470f2208ac0a2851b0dfa040487e833302450406016826f01aa0b9417040d984de00845c7810104c638c441e881110763d1441f84b908d207cc016814504de14c40108b8d1296253c5ca90f10dee0df41bf810301aa036487e833321de1d942798729170e0464097410384de008441e8811171a43c41bb88470f2220ec40c802d09ba4f4408183951c6d098e11581f31dfe0406137851b00422e344868b93077a0402115c75d04de008406989771c6220f473a84b90eba146c06981d3039a08aa0f9c75d03e600b41378021129a121c06941f3805a0514137802104c611340f990fd06660c2416d413d81a2190409e43098a36151c41e881100422e3c1bc80c30dfa38b4277889a83e7008413782af03e6088428d82630a8e20fc40482db06120c46016826f004225340cc8b8f172a22044c6917702262ca43608115036248d2184c5a500590abe13780210a8224d42338b8b055e09bc0108b8f172608bc4c6917716521b0408a8884855f00845a882af019e030466e829717250b960c1873306524b14371811302de48d2171c56f0ae619c41b942e180422d440ce8b9283e708840f98487005907ce13780210a360b8c2a4883d10222e3c0f980212b9e2e2a110c75d037f09bc010894d01a504be32d81be820312e42a084170cae10fc06a8f470666110a069c26f113a09bc0108b9701a615041378101005a0b7c873833308860354097822101c2037c26981450a7e044c09893ad01160092110d40b108e1e4437b826f005a051498881038a3600845c68b290882030c8068103209208846ae412f84de150416f90e70666110c06a812f04de150487383330886037c07080d52816211c3c8802d028a044c269802103322e2c01288c3165201f43bf412f84de0084a05883b10322e340978b8a81a704041378021172e09bc39382df281620f479780d312090a4628d872a83e709bc4a04101861204040a0c26f113904f60ee82a50b0d040601680d109be051429f810108de04c438c86e92b42540c1818291013e4fac37a86ff05260dc474f84fb09fa13fc9b58f890ec60944199861f0ca20d8c3b2410184de00845cb8727030600b408980d109be09bc0a28541004206645c784b91c62479437e920b0ebe0ccc328844301aa04f45c680e101be009409688c322be2ca40f9807100760404139829316a20ae437387630e061764a2f413d84de00845c78e31107a3cbc28d865b0cb23bc41378021171e38c441e87a7107612e490586fd129e252c01684df027a0084a4a8b8a827b2064199846900423f1c8728141027a0b8417284f107e203940e4877d16a220cc30381f31b590c26137803504de00844838b96860f0464a20430382621ba4ad0879705250ba608a825f26a10b8e2298bc885bf09bc45a42db804209bc5c542d989a654e216bc1d3039a09ea16ac48d05150a46381908684df1c1401642138082032a0f6c2db03da09ba0f7c1e10af106fe32c909b02820e7424e415b837e218a083c0d11ab500b601680d10a8228e2016c0d1020e3d6419e802d2be2041a016c15b004207bc5af931b005a0c1a0f7c33d03e6033c062831119dd076ea7b8de282b7076c068810704260a9c714883d0042056c58a8ea882b704ec2a08e29107e3e2c26282f502b601c400241db820e0cf410982a903e603441538e5d03b6277c17b8de283b7283c0f784b9098206b450582a70dd21c6c06785ef0d46076c4f941ef81a2482c0f88de283c7030c22684c30ffe0ba408141bf907a3cbc06941b183c60a4a080c8470f2220f43d380c103920a44892810082af07bc8ba414b889a40ca083c1b1020e06fc504813b098a1ce41a080d1287a3c540f28e29107e3e2c16b82a326ea052c16f80711352055c08a8302837f2824714883f1f16556c59941b1820e0d040f282d905aa0b8c0d882a3037d06c628d81b0837f06fc5064305a1f6427a0dfc2df178506c60d881be860722ec12880d10f3e0ae48e581dd0526097c37886d507490bae378813305250b8e22b94ab13ee20f216ac2d5020d0b7e71484c50df2484c360826685b704ec74642d9820e0b5e0688e5c85ab0d04a924267907e20bc17c904f0b86099a083c541020d0b4e21b957c850319ec14042d18052380a166d38d19090b2e0148de284df0be413742c98a52107a160c3570f2d045e39e8116857f03442df42bd81a2532215ac02911e50a8606882d8852b034416a429381a20b6a13dc0d105a509ce06882d084d700a43bb426981a24d3a133c0d1236d099630c8cbc84bf0344270424781a24eca008c011239108be14e83c28457034427a422981a24eda112c011261d087e0148df2842b0cb48fb4211805237420e4c527283906fe521925113d9041e08381c9042238a441f8f8b098a034419e819912ba) (ReplayFast.packedGroup 6 0x46c4e78115107e20bc579803328ae1be40278075159602060ee82a3006101d6016801100e9013e28d802d15e6115c08a80d10a822ba423385430d8211e4149915d1be900ce28d802d0022001ca7a81ad0972151c57984570236273c08e8115108221bc4238791107e20bc06884690a62030414b812d0212013c03894570df200cc1d68e7b010204dc3c4849d15ee024c0d8403381b22ba2018c8030a1900560198011800e00b42a080110b4a045a006c0150019008e81595090ea500460038011064606b42a0802309be53d40eb86e320a64c8c80b82d70526400427b816d256e17ec171950c8023001c19181ad005a15040de80110047045490240118dc6414c99182931f5a08cc0d44007805a00c40ad800726de19443348af5032a2e9a003c1ad097200c40ad8f150046022c0bd841102ea11a428d85310a8e20ec41e88410f4e21bc072813f219e25ac4b38bc3177e036c06b86f924a220b459b81ab173e2e1c08a81190022001c5af81b18f02171448a41ab827e06b425c851b0a8e20ec23485310df220b486780d701b600c401185c90a860e6436086cd0d8a06c45af81ab110906c622b84b90a36151c420886f018251648cb8627060d05ee0bd813f219d022e018808a82b706b425c8031012f00b428d8af5006f47bc5e3403181a2025c018833f0e724d9c9af91e721960a340a040318a3606b404b803102ea12e42a3883d0f4e101425c91ef23be3cfc5b04031812e06b40ad81ad097200b401895f10666482c57b4031835a12e428d8547107a3cbc3d380d1005a150456b80c10392001467c84f318ee00dc3a3803120e105066f181f11e39025e04b81411e2a1ce419f81b1035a12e428d8547107a20fc3d3882f177a1014ace86cb20d62d6c08a819d166506c60f1809681a700b403a4097805a2bc40d684b90a3600b40a08f150a8e20fc417802303de025c25c8af32b3a515c08a80111595025e04b84b90a36151c41f882f005a06c4570959d0d96434c37c811506ee034a0f7c1ad0972146c0168f150a8e20fc4178ae915e61be491c4141828207bc5e081e38a3606b425c8547107a20440ba8457018618b48c581e283df05040d6851b097247ba0f1c4b90a36151c41e8f2f018618b44948d83170d06c628d8547107e20bc016809715c2515c5934141835a05040adc02d15ee056c5794141835a12e428d8547108e1e4441f8809107a3cbc408883b1e8a00b457b8af103c61f8c393920b08ae2ba456b95e906662bac87481b102822b2a0f1c4b90a36151c41e8f2f102220ec7a2802d15ee2bc439386fd08ae57a43af8aeb0ca206c41d0842f01aa030c31689290ffe240c3a18377053a01c43609081159506c628d821c828301f4a53413588b60502011c023035a38c425c8135141a06b42a0802d037a38c441e87a7080a56240d684b91c6227c409ac83f1f1620f43d3883b1d3205d408d813921ae40eca8a4023835a04d4011851b035a12e40168547107a39d44e78fd9006504d60d68541005a06f40688f1503620d841998134836306c40168541037f06f4ac441b1805a2bd40d684b90a36151c41e87a7005a06c408d8842836300b44eb80971399056e393815a833b097c9ba415781a20ada011c02d0045050678f85ef1b0104d609a817523bd04d6016813513ba046c0ab8ffd15a904d60168af50972146c2a3883b1e8a458a097c1bd020d045e0de821481a71c3c2e19214811700b457a40238046276c59182f923fd00ce579802d811609bc0108033020204d40168b96809b4dac08b81ee805b00b401984d3052100ce019808b02020984275403384de150401681bf16ca03540a28739004209840c1808b022600cc3348f73094614bc29d923511860504431883f108e20bc3c8804d03c62cfa026c02d028a06fc137854116ca0354019808b0cd23dcc251802104c2044c39c81830a5e14ec91a88c30282218c41f882f107a39d426186f501a607cc5a392cb21a627e4387845106ee4f549fc403384de00845c7826f0a8200b40df8b6501a246f45a2805d0282092c0a2808b004200cc3f989af09462e5ca93816c806709bc2a0802d037e2d9402e804d089a05140a08863107e20bc41d8819107a130c068879f0566035439c834301a600840ce849703e62d1c965891f123a434cace81b10e1e00cc1bd81190b8e04ba0f9c863108e1e4441f882f03c506c6ace89f9022a39ec9fc419d97ba504459e414181a60b7a097d26709de0fbc1f8846a825b115c601408b811609bc0808541005a2d9406a826101a2044c3cf91bd057222cc3f881f323620d9491a408b804209bc0a08101005a044c4bf81450a822d94130812f246a04b415784dd011504be010854104de034c0808b65143e050428d84b90a8e211c3c880d517b2110409782e08283008413781010a8200b45b280d508ae034c50f84b90a3615144238791033a2d4413080d1022622ec0a081b1025d07ce5aa87fe83630e8407084dd04a21ce41a18145223a22cc21095dd010a09247e2838707b90506080826f0a822d9422b80d3143e12e428d8545107e20240a0831105b50506010826f020215045b280d508ae12e428d8545108e1e440ce8b51025f1fc445d4103825a06c206cc54316da49fa069c0d904de00b401081030e1a26242d280d282070404016826f0a822d9413087011ee6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a6c0a040078036001c0488bb91e2a07ba00dd5890122001c0de871d0021001e0488007003609bc5db401b8122001cac48edd002b09bc0d98a06800f001c0489589006e0d6400d838903e2005200dc037054e001c048801b0a36494400f8af0806f001c04880370122001c00d9589037a0044269846f10c6130c41f882f009e218c42387910022134c2378c3f1b8e01acade814a803f130c00f404f85ee4144620820900d636ba003d589037a0244a308007009e2edc08c8af2809f56240038f130e0e1bd419f8739219651840de809105ee044c042818b009e2bc2042cdaf12b62ed42e58deb0bfe2e8c04288b0809f03940c58bbe800f0cfc39c90cb28c256240de8091009e001c0bd8bb705ee518419f87392196256c0898d9d176a172c6e285f90bfe07a40428d7d0402322a027c4d308de0cfca1e94610e7214f402781310de2024c33b88bd03ce4ec416282511fba0c5c9828eb91f8a3c9209ac9b906022a2206ac1150449024604881352b1206dc0dc8a8d13722a2c17a813b0e4e293488290db0f3203544fa8fb31cb629fa09ad589026a2a1409b81bd02df0cf49b64135ab1206cc048816f03920a9c0c3936d066629345428a8d03324414a35883b150204d48c48a7e83932a3452681e3151505be54481c9149904be6cd8deb042e327a048d589025e51840dc850f0a7a05bc10a84d70e024c7c390955d2a4a0d646e38c3d03fa56f4643803b01220d5210ac2150df22a2210aca89150e26e45a98a4c825f518478a812f1511081617b8a0a83e7283c83b89ce83e32eec19d8aee83df2bbc0ba8f871775078e5429481150d075e014836683932a140d8cb77151904be542812f150d004e190833f0e72004a0d5cee123f506a637b86cb285242f20cac63b0535063e7f28dab022a51140d6418b8986172c82c9470822f079c0058029099a14a408b4187803a003c065938a82f70a745da416f853a2a1a0adc3211efe24943a9415189aa4cca09ecfc5223504de5458519150e521c4dc40eba0ee2c6a01bcaef12a22eea00fc51b01ae00da00dcaf301d62f0a009c01f0026002c00d809e825f494428d8519151504b68a089a0822f505470e401980322142084d0310d210366190833f24ad034e0ba801101a2033c06c80d7023a0424154935f01d6063c069410981ae03640678011026209a4269802d022e1bc4084833f06ea10ea084c011019e134c09880d7022e1b0408e8175005a03ac261940b107620fc74c882f211e41ac65240d78022033c06c82a70e3a03449af817502120ccc06b4109abe20362075d0771789013e089813109a603447f8957505260a5427e837103ce013c401809e81b3033c008813109a603442a080e5023a0364075812d0e720cfc29e811d026209a426980d108de0d7404586f1021202240418161011e48949d5823b058a3f7418b93051d71042604587390a7a034423788490966051c3b9909f058a0c4c7ee8619030d022e39c81312aea0a4c08183710f2e200c047922501160902075c54101a2004401681170d820424261940b107e20bc835935d01d62cca084c2ad02122c9c0758b4c81b3004406780e5023a04bc19980d8825f1504068835f025b0a34102411d8262134c3748303022e4fac2598ec4822f54ec14940e5819e039408b82a3051a004439c833f022604c426980d10232502c420886f023a446c9b784b30ca205b40cc8b33010a418c595411d8232502c41f882f09860044098833f0e72044c068945722e241ac0cc8b9d0d82200c0a8809e82330cfc39c8011054604fc865828d0e3a00b40cc8bbd1e1a115c42389a30f220354a41811d00e2052a08bc011019e039439c833f0e3a4aac09884d301a211bc1b38117010222140ee937527121bc40b093aa822f034419f80110e721c74089813109a605d428d90cb022e130ca05883b107e3a644178093027e1be4a57819901aa046459991b9165a04740b080851656150c16c86c11fba013c149411d8e7204c4134811309a603448b2816d266a12cc04f8773057e079c17582b9236104660cc945722e219dc0428b9c812717fc2fc85610125045e06880110e3a2cd4084c33f0e72432c5de829d1a91039600880cf0e3a00b428d80d9066643a46529077178a49445e040d982ea035e28d9295178a502c41d8e99211d033e2a0802d025d027ea1e90f4812717e476a809e8117055c068943d004a3ae418b83190572094c8e5407585060a2c1288644809f0b0c3cb84888067030c22688110a36035c797881123163dec08a8255091100460d68033000e01d40ba8011127e538a008c075011605d40d6800729ea00cc00880d116c2033c06091df009e0ccc8f38b38811706b425c851b0a8e20ec8828075800e00cc00880d1035a12e428d8547107e3e2c417883d1cea00b42269205227604544e7807525da538c360813d20d62b2a03ac0c301a206b40678d0b009e2b2c15489131bf251e41bc8ae8802b0bdc6f24011800e0044a7a8bc5035a12e428d85471076441400a40338ed200b45788457035a146c25c8547107a00cc43b86c1005a0044003883f1f1620bc40880d115e6022c03a94572276273c0b7809303ba0a8c16a862101af146c4414093805a2b2a045c51b0972151c41e88110f4e03040c584f11015013e17b8cee806700b4578802d035a12e428d85470022) (ReplayFast.packedGroup 6 0x56a00cc007000a562419781b30032008a00dd0231c4d005e02283eb051500160198017000a562400d81b715e6001cac481b70a56432401b8af1036e2bdc17c91d315d24f7c33a8def15d500deac481b7139d006e0029589037a006c5db826f1511006eac48005037a00dc003832f05f2013c02f9589037a2ed43d08cbb0035013e01b82f92b1200140de8007065e013c02fc2a70c82538c6e38753034e1b0469380f321e5013e01b9589000a06f41378007065e2a1c13787a1067a495c52e4037ab1200140de8a0704de26e2019c017000a562400394b903ca0d64019826b0d82273c57982f921e6371c07c80f319de349c49093908067562400394b9000a06f200bc037000a001ca7a8733002e14ac15a94d51efe1884360803315122dbc98c81ac8067291437e8032806f001401b86f9027e001c39980170a560ad4a6a8f7f0c421b0401982f91c6a21f443f91050f4e2a340ba818e806704fc4dc8175141e0cec8828315101e2824061844f2315005e0c981be800b00cc00295890366005a002c033000e49345db8007090e56240278175006e06cc0198007249a07c409f81970f6a1be40d684690a6e12f424e8395105e0cbc02f82a70c82140ca7190c925da13e4360870f0b861aac38481650009017e0039589035a06cc92681f1065e2ed425e852102ea04fc0cb87b5105e1ecc73a881128ae113c5dd8b3112860a8c87482ed03ba13bc185904a809f00cc4d980068067001c0279589006606cc5264033800e00cc027c487002100ce0198037a9ea001a019c1b11511005e003924d15dd004e692817101e603e46584007802e004c00381dd0546024c26b804e802f001c1518037002d004e0198013000e077406882a300be4d7c445806100d61334294807500123ddc84f40338066004e00382a3010a004c043808b1771024e00382a3002e0246190801b037a0d9a00bc017002602445dc8085000e004c008809305ce025a049c5f529da023c71c871b096612048af409180262ee40098705002e4acc045c09709862f0a043c32126bd02160098a8a80eb3a8429481dd00520a8c7e083f30d4224f201bc1b903ad004e0098007054600dc0eb84d703720774027c0810c46135c04093510bea00a4027807481031784a484075a6a217ac03a4037802600a400382a326be14e401b81dd00be4db4445806100d611bc2948ea108ba013c70d828280d7020411240618be6018202fc00703ba0a8c0358085099a14a408b893d078216c42da805f0471021600381dd054602149708087070243ec114959a810b077412f8081a4be0c12035c00703ba0a8c26a806b022e14a4014853907e6042470e406b800e077401482a300d6077412f85ed24c2388c03a406ba5c202349a8856110c235b411240619f82135422f8529242e1acc4a483af0c1a45742aa404faa322cba012ce471d72009418b82bb0ec500de00980338052001c15181b906cd007e0418434802b04ec84a4013800e0a8c00d801f002a3c540f78012803f0054009801109a20a4200ac0070546006c00b80d10026001c151801f037a0d7419980cf009e2eec83b801513a9007e00b80070026007c019804f000e004c00b801f010a00cc19981dd01a2149c1518061030e222c01b8131110a09cc36086dd06160a141418621261624844d3806b213e4e449b5866723f60e9c35f403781aa00da030c00703ba4aac151806108de134c098888501021bc49c4808302c224ec9d587e480c3001c0ee80130546018401b856105d100ce19981dd01a20a8c00880d309a604c4040827306160a143108033164a57b45844085800e03449d0406b963e138c6044061844a045401b804f81d6306a01bc1ad1fb62eea019c4c310c600cc41e401fa1d2001a00bc0d9000d00568b188a1105e3e2c3f381ec8027001c1518015002603440ee801f0be245d400b92e104761ba436b8061035a428c97b91750d820a8c2f8823b030e1aac35886210c7210c4201803711d64dac476801b037900de28f91e1107a39d47978f6921aa279200fca85006e001c28c82a3151248f4261801f137100de0098a850e0a2a3454490e706762932009c013002900c6149811104f5007e37c883f23e6099a00ac0152bbe001a00dc3211ced0056526801503c62a3200acf15000e0a8ca5681bd15120054542846f0e720cfc29e80070546130ca05883f105e4dd40ee808b0262170c01886c10e1e46449c486f502c900560038a890e720cfc54281ad0d9621dc08a819c800f001c59b801f2b12001c00a801b036e2b2c83b8b388037005400f801b000e3c5439c8f13094614e409d8b3505f23efc0d68529051e3e3a00fc0070036053cac481bd002a09bc598401b800e562400d81b913bd006e0039589002a007c003801b1595007e0d9826f13cd006e00380d7166100560038a5c80270c84a3040078642562400381b7037202440098f1529f60052009d589000e06dc0dc80910026005403c81b905ea322ca65803680275624048800700360a9c0dc8013003e0bd403c8c8b006f47ec7c7401f941a08145058a090b9637ac76b8dec803706dc0dc935f002a007c00d807905ea322c04c94cb274a117c69380f71bd1007e0dc81b7002a01e400d829d177a2bc470f8bc080370bd46e3401583e62832003c091000e56240b7826f02f6005403c82f51916)) (q (ReplayFast.packedGroup 6 0x1a6463845d00a9018622e81d109ae096c30c81b680ab03fc64e80fd01ed01360ee845d015e038c034910126964e9410b859103a2013402a81990d5d01562c88d8709ae0722026c4d502f64ccc13a864e806711741a38061035e00cc05e810f08ba018405780e300d2440405c934b274a045ca078153068e00a427d91e30d3a09bc16093cf068a0422019c0bd021e117403080af01c601a488080b926964e9408b940f02a614e40e89349006613e427d852924aa0e3402684d72456073c10a81930282167a026c52926920d1c1ad802108ba503c026809100aa2a8a048c021068e082c0638a5914aa0b7404890bc8417008402b8aa500ab1124456404d88ba48ac032825c8067043c0578061274a4d2405e845d01c601a488080b9068e0d6c9a58117281e054c014853903a24364019826f0d5a199c2118055009a11cc18781098042089c13e92c714fd01560a982c900aa510c084403388ba436408780af00c24e949a480e300d2440405c94a3068e0d6c9a5940f02a60084100821504160e340198a69149229845318a6708920de402b80651c1500ce0a98033089204260108aa3153e0bf4084420ba6960d1c266864f289604c40dd40bd821e02bc22e806101c601a488080b929460d1c9d2820b042e02f4129d54903ab13ec0d7c551035e155a05ec021068e1174a078cd1269208f44278ea1017a0f5c5308dd514c5045e0878061015e3af2087c021281e043c54640f781ee317a087c117281e01840a9810f03aa0e84010845d14fe2a2454590bd113e39d475084511505054e01081531519043e22e81d5074212bc2508ea1021d083e22e825a83ab117421484fb0aa2117421484fb21b2045c030940f099a136401089b900422a245458a8d15064194526411788ba565412d84a104ca132a030c45d00c256544aa849f0942045c214850b04aa094a08bc52b0a72067c01184ca80c3503c0308d45022e069c10f8337041d045e22e806121b213ec75084d71ca610a4257810f8dbe008453f8cc70e95018622e940f02ba018426c81b5028a043c2a9864f09fe422c0e38333036a136401081d106162a0c01086f9028a045c1799145124604540ea89e4822f417c7ed406180422a240ae940f05e601840108a83151a0cdca974061804214a42668a8d00c226e2084c117154d03fe08480fe84f700a4a9e8c7484f3184c2c581f284eb06ec138c6dd2a6d09767078c9501f633fa12dc42d085612848fc40fd81fa36e464e40fd9b7203f20ccc5af0331095e20d83f6840f14f430a916681ef03dc0788c52821303d408440ff9a4203fc103411d823625e47378e4c821336e469080ed19b9040612e91bc81a708d435940c1859e0b148524011950e00d4060851b00220014080817501a604245208e2b04b620f2084c33b290a41dc5bb88dd147e40b451e40d3820200d406080110a82121c069811d18422ddc60f4101806a03040808af080d7095c084402384ae008a02fc05f00d5005e00b806a809f013c0354025804a01aa026c04d00d509be16a806a813f027c0354005800a01aa036c25700d909b615f806a84d3221403542678c4601aa001c00300d5099612b8dbc84c7095c6f3425f84be01aa130d33b00d506760ce806a84bb095c77d425584ae4742129c2b500d50946976806a849f095c95b424b84ae3a1a124c2571d39090612b90de8477095c76d422d84ae3b7a09fc257027d04be097806a845718ec03541df83be01aa0f3c1e700d5088613c806a843b09fc035421784ea01aa10ac26d00d5082e138806a83bb0774035420984ae0aaa102c63900d50806152806a83e7095c32641f1851601aa0f7c64300d507860f0806a83db18fc03541e983d201aa0f2c28300d50656127806a81cb14a426680291f261b8492e86d903ca03943a980470e6246bc0ca84828037006c03541e5805231e4375930883c7259470e806a81832a1c5da800500d603040028029119d0476002811d035a078c00884b90a2a47bc56141e39572305c83b8c148303060443c41998c32046200dc1990035013e0cc804e832b06640ca402583320092026c1990099075e0cc9234827b066409e409f8332027a0eac199045903360cc80cc839f06641df41c983320fb20dfc199246d06f60cc8d62836f06641e440038332000a0d9c19904c906c60cc8566833b06649b5419783320bea0c9c1990bc9063e0cc91d6831706649f34187833212b20bdc1990bb505c60cc8fa482df06640e7416183323ae20adc199236105660cc8e6a82970664811414183323d6a09fc1991ce504de0cc8e46825f066471e4119833215e208bcaa32a5e2a92088c12f0222086410d8c8a8223407c6c641099d3a0212075c5bb134903960148f6481b3190403540d78042235206ac0cb0109033e0e881cd271641ec03540a1850a35e403540978ac2489a049c19903a2483a048c82308a1022e3938532810f0974143806a810b0a24924806b82b229b40168ad714da05d40108b5100d600444998b5f1e2a3e1c5b0406b94da01ac536956b00424d745a840759b4a082c643406b805a0562030c8cb2641017e2968758809f07445b5403780aa2ca2019c1d51939008e05791d10c36144200cce050142364a003ce750f4e54541fc8664800b001c0028b67000a001ca7080051e2a001cac486e305ae00640de8091067a) (q (ReplayFast.packedGroup 6 0x1b622e81b900da07344a286b10c1a199c09f818b03e501b60dc81bd0d321834058807700d906f622e81bc837311742cb81b9037b096c3589271037906e62cb86990371062e0e6872f0a56062c10d406d83e614e406c852b00d90a5e22e8ea1129254f410e86b1075e0d4a0d8c45d1d421acc14b859f129206c4042953d04020d4a0d8c45d0032003410081b0852f117475090e1007a396c932805d010a00c404942958ac2158c33c845d1d420a542cf8043071a0e8426a8e5b24ca4cca14ac69d014202a47118292852308040888036851f00145c6428b83b6071a144c07d005d09ee1ef802e842b13ec2858214811f023c01741c7838e09ea143c6d120150a168c7802e85071ccc10a427f836a041a13ec1dd048509ee0028b9484f301f401b42758c5a0412017c02f000a2e2a0afc5f103ba057a0e1c0050385062608d87a5031100de002803684df01f40bd4199800a066210cc21902f60edc0304193800a064a131c0050b4106de0028a7c827b22cc1a1813d049d00d601a8005800a0316062953d021d048608281cb0cfa06da068c0d1024101de068807681ab034406a425d81a230d204ec0d101390406068810080d7034403540cf81a2033a02fc0d100bd005e06880168037034400d402581a2009212cc0d104dd027e068809e83b703440ed409b81a2026a02dc0d100b5095e0688cf483c703440f1425381a24dc2043c0d1010d093e06891bc84930344989404d81a20132120c0d11a9d02c606880b0847703447ee422781a2310a10dc0d10ea908660688df8842f0344646421581a21d5a105c0d11a55081e0688c32810b034404240a181a202820ffc0d1184907c6068831883cb034467941d981a2315a0eac0d1191d074e0688ca8839f034463041cb81a2380a0e4c0d11b6107160688d2c837b0344927400181a200020dcc0d11dd506de0688e06836353bc04c41ad8b1a03720ccc0d11de5064e0e18106831f03446f1406181a237fa00cc0d129ae018400c418781a21d4a0bdc0d119250066068801882bb03443b5405980b205720afc201048505764cf815d18f631ca0aec21b118904f630c813c80b3267c10c8058823f00142d68b28821f034467c410581a23812064c439019103de861866481931494061873b0da20454407876681030104120406589f63682030c0a904760a4a02cc20d044631ba014cf1509ae016403082b1019200a407b91670cd64c7c336814080530194380806100b20ac426b80c901ee459c04b8c05021e3fec199828d00521c340dd94ed0e42020411980ef12e2021405b8bf906da2934082878b1d3252fa032c70100c2016415884d7019203dc0878ffb00ca0084386929f037653b42318bf91a71043e26b8559237e118a07bc7010e6a1cdc12c872080b34c7c06480610e02135c014811f00b213f427f8ffb22ce1b5c373815b01ee0b143908461063503de02680a101520c2c711827280b3047c26b80290aa2043c02c804d014202a44698257038a549202cc4d70e021c8498f80c90b361b5c01484d71e2a047c7428551021e0b3c02c8495023101660c7856b0e6e03dc0de81a100b203bc04380410376061c0b641178052045a08fc11f09ae1c04911931f0192018447386d30361047e39c84d70e021c8403091671e0e25c208bc52b26e1035630c860d014103264a3806109ae00a40e881cd001e007447380d480c3018406480210e02047c26b81170dbe503c014870d06da03a46948b670309018603080c9823e045c0ae850f29e2032445b897312ee242c46d415da81e3c5494f80e9005234b2030c061023f1c0478f4061a81e1c0426b8029022e018438084d7022e1b7c010940f0052047c0ae84331be9057608b8cc6823f1a9c8b541178e024132030c0210a461b7c6638a8114fe2a0c0308dca821f03446234109835a285401089c081ff03440ff40fd805214ac97940f988921e3a07bc737040d03ce0a98a7c81df07440cc40dd83a61aec08c407f899201fa05fc565039102f6511801080c310e41bc806101f203cc06e8e64812300844dc8091017a00845b98a7e817b02f40488021150229fc541807b00c102f6010809114fe02e6014845d089237fa058c1ff03c9024601080b115020d1c8c3809103763f0427f84fd09f600a40198e53034e0c62048d187036a02c404887271f82144c27d845f0eba00841a391eb0172463c14c815307ae072a05cc02115522aac9948a528163117c01484391bfd024682e815c80c302fc077810c809b31d40f8403f83b21b9402689ea807300fc0108038809b0bd450c403f921e2812006c033001a29f4019800d15ce503c019800d06b62e5c83b8b98801b003422e8029000a0954a9e8ea104c612841d483a12b2a12ac21586190492002c1c6803f0d3224e201fd53d0d6607cc2cb8f42801b1174006800504aa54f413184a107520e84ab684ab037210ac124869d023e0152006c45d001a1a7412d81af015e13ecaa4400d86b61174a078029001a013401f80af269609bc6688252807f117401f81d5085100fe006802906b60134030845d094215640dd84b104de002c0f891fb007d01a65e980b1168e18040af406188ba503c668825a809b09e413d400d88ba231c0068255049e098c1d484ab00a90036026859108ba07440ee8069007601840068e5b0765003672a800d08d9) (ReplayFast.packedGroup 6 0x7340fe8036815f030c07b93d6800b001454540a988b200ba052c6e3030e0364a9e818723da061c06c80ff019a1c6a04ec44900fa173c44088fb101a1b043c88da304a1026e0f4804c8133137401740938042031c90f81f2811b090c42e8036810f04dc1234081abea00ba036c515218d01ae5408021051d01a607a80fb03a501760ea805d0415019605e80210501017607a80ed03c901561f0802e80a301342c9803a808301442d38203241900fe0a28149030100ee0269383016100e61d0802e806700a40e340258b86172420c802e804713540174019a97600ba006c0b9005e0094011806d08ba00cc042800d29de0062019c4d5074253040d54019817200bc012802300da4f9400c94cb23f60134019869d287500ce0368023004a4f9405c802f09aa0e8422e83db129216640d84019817200bc26a83a1004a008c036845d0be602341ed89490b3200641008258804b0194017804127ca0094019940f08ba00ec25084d709b2099426580390b86042c0e38055007e017201cc45d007612840348038807f148c36586f7007d00ee032804127ca0094011806d08ba020405d869d007600bc03582570cde002c1dd83b5071a085a040c025008201b4011804d045a198c26580a9010210942588065005e199c9f2803303a2503c22e86b30b860034711816921fa0ccc18582a10282071c08584c700aa06a402e408180da008c034804d004a503c22e80410cce09940ca8e23001a198c29c85510ab21acc27c84fb0852026c0d384b504760af40d6829501dd01a6020845d004a0994032803b840200ec0bd406580824f94011806d08ba0e8426a93cf26663434021804c80834f94011845d008243640328069005e13549e78f330bce41e41124069804a010403293e508ba4364019800d0102042c0e3806d281e015437b805d0a461b2c01f85c30d510196036828280bb06f4485820480ab06e448581f2808313ecaac802f08ba4f9403686a91f56086201fc3791fa1009622e8ea1004601b4042845d004a460c02183a102a100ee13c802e804b008c03680a1010a117401d8025042a14acaca89550942136421381bb2a7a1a7404c403b804601b4042953d00764f3c017802300da0284042845d040200dc03e803f21b213ec92a80d10d3a1634107806501ba559c139403f806e1cfc01781c72aae0ec201dd3cf005e008c03680a102f600ec10082788077008c0368018804b4f3c011806d010a02dc050845d004a54f41008068804b00bc22e8021030a03e2011c02508ba008c294915d012600bc01d803f040209bc01b403f841208cc06840258076024c020845d004613ec92a84fd09f20734036853900aa021c35986af19c202bc00686630496079c070809b03ae009401f80c1094606ca01dc02309f6117402e8429075200ea02ec05d007700ec049806d08ba025411a82310d65024e02080230a52457427d806d08ba0e8426a90eb279e55641ed805d00761a7411a808726f6044c0494041804614a48ae84fb008243ac93293ce80831174020806d2a7a0d4c11080d2807f07342c8803f02310106020845d2a7a032c11080a5013900fe05f81dd1b9d008e011806d08ba00fc3544081836a3c0201fc03f02c2038401f85010cce198c040853902b9026622e90d9038e080401b93df29de0a2404c83b1005d058622e81ae82bb07340f481e702c205c2040c45d00da008c01f80810d520a6447a815c85331ab41258086800b001447b4069800a01a20d7c005035d05fe002817e81e7001407940c7800a031a140c0050501091e0028246838300140e04297800a253a145c0051295096e002894c841300141044255800a0ac20ddc005037508f60028bd6843700145094213800a2bea102c005143507ce0028a1c837b001454c41b9800a2a6a0d1c0051721067e0028a008317001457e4165800a2b9a0abc00513a104fe0028344814700145cc403f804601b422e86b3000a008c22e90d91f8200bc0518201038e00dc2e7807d035e00147608099007e3222051c00508ba008c7e08797005e082411880d0807301b4359402388ba43647e0802300720fd405182350466084c02a40a38b2217f41d985b3085900e622e8ad90851008e22e80230aa213642ab86670cc6164429c80050a0207340dd819f02e1008e22e855700723f0422e90d90a7200340cf80e1034e008c285825503ce055c04f40238b22495421385fd094e008c0ee403981463f0422e806d010e08cc2a884d90132001401c817a81470104918406d82ca01b4051869508ba04fa051c06d0d2a117427d8427075214ac051943b1d42068c0c5816321f5062e11a818b0525068e22e806d0d2a096c93284fb084e0ea4a1d86a3012a026401d94ef001a02c20c5c5f1046a3a3c139416588ba01b434a943b04b6162c2a884a109b244040b2805d013243ec2ee823505260374139416588ba01b434a813fa87600bc75093ed043101b622e806d269200bc75093ed01a1028e2ac85570942256204dc4a50346156203bc84f047a00da036c06d00ee028c14b4077aa7a07b2036c45d00da08140f68ea1129201dc04d8099040211741d786b08137117426c94cf0aa2058c27d829304e6495406e407780da07b422e8ea11292503c29c81cd128a1ac4333819d08e601dca67809b0756059437f86b9051501de01d911f0135)))) (q (q (ReplayFast.packedGroup 6 0x11540cf832b090e4c0ca9b81c7000a0ddc360809c802f018c02f80210126018c0168e4f038e51140028017006a3b1c36092d306ee115404ecce91126204c894401780c600b476386dd25a613342948a2f00f20774126807f002e3ddc0ce85dd048501e601680630a521334003803700f2041c0dd9303026228bc12681e71eee37f203cc06300be008403c80938262067a03cc28d006e0114031802d1c9e071c477814304a9018e003802102ca00b403181c7012600dc2e7807903560b4203cc063038e024c01b85cf00fa01e4002809d0d96554a04ec02d001a3d8a049c07900c600b40108093001a080404e811501461cec11e40a382ea222204ec1dd04be08a4121804d23fa0282049c079000a018c0e38035284a287a03cc063038e00b40108079006e01f4a8d8093001a027411e4093806a08bc50f407980c6071c0ba802d004221942388889006a04543ce826880e7017c0864063805a00a401080a3005a41dc5b3800480bf053c039805f0042001c0b280730186149401681750272018c72781151cda3e6a031c007029e06ec0168529099a01cc485807b00f2024c01a80c3038e066c03180370f521e340ee8fe502aa04541469445145e4b4caa181e2812700b4010800d243608f203cc007005a0084a8d921b031501ce0618525000e053c0dd802d00f201cc03580291e1e10e41f480051ace034c01a8093073e1c9c169880e80e700b4003814f037601e4010807301a600d40b2921f00d501ce0168007029e06ec03c8023018600846b38073087205d41094079801a02a468c803480e7071c0a7802d0c9e154c0a6852b1ce20012029c02300720632022c00701dd00560068034800f01e40398007005a0054011867b0a72113c05780050c5a060c0918529008a1a44055812b00a6142c016802101ae028c0be806b015200e40eb842880a700b4294846f030618b4061844f0a72008428880a302fa01ac05483f500a502ae016852908de001406185250a724b4c76383770d821024688881501962254a3980aa815f001c0168021015e04540d140af80f202bc2278007005a02fc1bb95d1000e048a05fc02110ca030c016910f10fe1e6c06b80e5005a0084068819e80e7001c01680af005205341fd802c80a7032c68340078a4211dc00a8079005a008422780c3023a12fc07c828b027602fc05186fd000e00140298dab05f22d9c0e340538dfa00b427884f316ce071c06082f90f321e6c3c28f451022221c3af88310815001e29a84bf0236030c29084690c5a1c9c89786c70d9e001c278817702f206241cf8f45105a204c88a85a91f16194c039838e800f1c9c29a84bf0a4211a4a8a80070f4a1e6c44f88010fd60e3c0299114817f11dc0168029017e071c9008004802b02bc00a805f8042067c4858864802b0054360807908aa02bc01684cd0a523dc4984811506ee00840cf813b227a238200ac0af00f200b40c18015019e1ccc377944500be4c24099824c819f00b429484cd0cf614e400286910c5a033c3748e20802b02bc2928021033e219408d8021033e219403d8014819f033c0e341238042219208ec0af021b00840cf40cf8042474c0cf40af84fe00b203cc035005a01e40da921b028a0034010806b10ca030c05781c71c964374038810d01a502be016800d00d613640da905b000a124c06994ee80f300b401a800d004201e40e380af019e3b1c984811506ee067c03584390259033e29286c1005a14a4266800d0042067c035813b0872030c1f482f90df23df47f18813082902be0e38021029a067c09d82f9207e3efc36081bd000901fe00e800f0196033a03cc035023a03140af803700f21ba40574079805a0034010806b033e02bc03c82f50a5201fc00c40af805a0034010806b033e2194057837906ee034c0a8827a823b00d401684d71b12048c8ba86c10dd200840cf8267023a2192091c1d3095e135c5bd863d01a6054438d81a9007a1c8c09141d389ae45e43908b7b02a1073e33d825483475114432402d804200b40d140f183b203c40e740eb840225c40758ed082d708dc12a4143801a01aa094c129028605aa0cdc03503f617340d58b7b18d503d6222844b02a200d205bc0b701e900660698018809700f40d6404587d604cc7bb80450336012a091d15d02460e4a0acc159006907361008034831b00bc99881a681eb148c89540af8a4a02ba036c4b900d900b601680f481cb063407241bd81b2061a02fc0c500bd06e6062822a81b3031406c41b3818a07ba04ac3ad012906c61d6838a835f0eb41c841ad875a0e320d5c3ad0bfd00be1f1802e83530f6c01741a787ba00ba0cdc385005d061622d802e83030f44017417187a600ba0b0c3c7005d05761e2802e82a317bc017414b8bc600ba0a4c5ed005d05062ef802e826f0f64017412f879e00ba089c4cf005d042e1d1802e81ff136c01740fb843600844df40d781ae096a07cc2970042235a00dc0c5003503de1789321027643e2001c0c50006094a07ac541033103be0108164819b172c06640dd8bea00ba069c45f005d03460e380c11c6a4cac4d040cd804a00da063d42521260014360826a8183053c01081c72276042a05fc13b029e008413580290d82071c0cd810a817b33fca3a8d3080cb03140a5812f22d900460328010817714f438384b481731c040ac862b24ea) (ReplayFast.packedGroup 6 0x11c08b4095805201ca004c009013501a617982f9033d017602e806901e1024e074809d012604fc008927b1a5d024633d8d0080fb19ec0f540778cf609da037c67b08c9004633d8010806b19ec7ff4019803200d2036c0b9006901460528034809b19ec0284049812200d2023c0d9006901162388034808719ec05640418cf6065a01ec67b20d100ee33d93a6806719ec9b9402d8cf605ba013c67b25c5008e353803480271a7c01a400d8d3a00d2005c669006900260f68034800f36646da82031c310006019800d0002034c01a80a9030204bc00380090016004c33a8efd1ad20012009c00d0002034c01a818100120482005c0d3006a02a42a681bb0242092433a4009800e00cc00680010152034c0ae812f001225c401e8675017616dc77e8fb5034a06ea004c02d043a1654003800d0002034c01980a90a7205c421881070a9a06ec31080350046035c0358009002201cc3478ca31a2621a407694b08013000c0df81a11d65001e016800d000202a40b8846f0012000400680d308de02a40c08171000e002c1b5809707264b040138085040e089c731825d008207fa005c0110cea3132004c21d259a002400580e7002500b6006800101a600d401180a9030205c4097800700ee013401d8045095211bc0238e63212200b201dc5950a7200ec02192cf0196029c2948690808b000400680d3006a008c054804504d60044abb4045801a000402681b90a5600cc0548539025e001c3a6905b008a06ec05881831c2900ce006800101a606040b88007006600dc12a885c808b010c06580a71fe900ce000800d0152034c0c08171025e001c01981c7032208fc074809d008a12cc0a390a3126e004469d4045809205b2019c029002219d40c880e9013a024c09f8d2e800300340198001006e0134100819304c6009402281c1028a05c4097816d06ee0454036813100c50116131817100de00d40ae87b1038e059c8ac804480df0ccc7748059866a017a000c00d02e201640c2800080b3001c006817103021194352808c808f028496780b0807b16546334033800e00340b88181022100b60088c3a801b0034003803d008e00b401981af009a163c1488000805b010c0048047007a003400381eb193206c42b081ed005a0162023c03d001a041c0e181c1028a134c037804702d901be01e800d020e070c0e08145006601340f58a75049a01f410083a90ac203840fa806e807b041c00681c3000e00f40b182930b32093202cc059006d01f61268561213200cc003804d040200dc04a805983ee0162026c007009900ce2ca824c802730b461480ed185d00360038033009a0034009803508620ddc3108595049a06c40238f931d8e071c360802300b500ce0098035001a10c41bb828d006618842ca824d0362011c7c98ec7038e1b0402d403381fa0032009c4cb001b001c0198035001a01f402681ed049a00240058043007a004a03ec033006a001c10086a7006e01f4055803d022102ae12681ad0b3214a4266921b02f63dc40b18b7a8027039c009404d809a0284021922e80b7172467482448067016c055817b00f600cc12680090016010c023810f01da03040e240338cf615842b185950b1e048416886710b9200ca055c54f0a9a24ac166859903b602aa02dc00500b600f4126859504e9016e00282752732165412680090016010c023805b0183038c0b48078817f027407481c481571c6c0e340498e46076a003c10722ba001c05f859d0092093408980ab038204c418640ab925607740558036817f001c0ee803722ba04c472781c705ee02fa003c193000e18f48ae40bfa2ba14a42ce8049049a0b0400c80350b9637aa003c1dd006e001c0c740af8e3e058425a40aba53607240e5820d031d028e0698034800f001c09a409d800e0db2049c00701e501e600389b880eb001c55b4073800e2a32031c0071505017e0038a4c808b07ac07f80dd00aa1c8c38f402d840207840264023800e008a012c007036d008e14f81b68043042c0a58054800f0314003802d001a0114aa8806a802f023c13e4007806a009400b8021006e0a7402f8007038e172c0118dd9006e04dc6db8dfc804700d40108025006e017c14e8017004604dc2da80751b8d008e0108037006a009402f8007038e172c8174007805a00dc14e8073004a005c0118dc7000e042c0a0870311da0f2c2e04007806e0a7401280071bb2088c1068c87253a3692003c02d00e6005c0548023026e001a02fc035089e00d40108037053a00946eb4021806a01cc012807f005a005c011808f03ba098404685b50292008402f811904e2018c029800680c7040c35d826c80bf01cc012802d002e008c06a8007007250ca010c01700e6023c01a802d004602a4003c00700420594035873b1af61eda012c025000e00840318164804b00b40068035002e02a403c802500be001c010915d02ca067c12a80c3089e07ec04780530012002c0218c9d01c632ac66480db0f8901e6003802102ca00b400b802300c602a401c81a7035200b4006816a80c70a34143806a804b017c01680210a520094981819e804b005c02f8007005a008401281bb02ae193c06480a901f500961bb8487000a00b419581c7051a001c010816501860324035800d006a0954227862d004a4cfc204401780be00b401080630a5201e40fd8017023e)) (q (ReplayFast.packedGroup 5 0x2d4020801180223592011c01d005e031401b80190122164c13480152a6e07742ca873f007a15840148153027e07e411f808f02c60494031401d818a00bc0ee803701221cfc01e800d043a00a400a8083032208fc0a9813f00ce02f200cc73f00320242007c569003a003c0e885750196006404240178e7e00a4021804701210036062802f03ba00dc01480230e7e002400a802b001a377406a8ddb00860062006c0c503ba004400685c300da005c04681c70656012c6ea8062801b03140ee80230e7e0034434886b1e8a39d401986c1016e0132019c011018a09a40819537022a4c8403a84e900a500a60118105002a00a40e3873f001200bc01b84d9018a00ac02a81b50422087401985292a6e1bc403e93030d82011c30883770002016c142808f01d20172019c1b50046041401481c70e7e00cc0ed85c3001a21d402c8b6880ab00dc00a8029038e015c605805e80a7023c022c0a900a500e60088045013a03a4691403780f200e400a8095006d00e601580390116001201cc03716ce005201bc1c705fe0b2c00a402f802a00ac0348210802b00bc00a802b00d2371a017c01505de00da00ac263005e0054030402f820e070c0e081450a7e098c00a80c500d601ec00080390132023c0178055038e170c2619357107e20bc389402f89be0374047915f018a0204017827b095e129c39180ae810301ac00080390101001e0498006812309d4003405b80b6001a03ec091000d01ee03e800680ef01dc003406f818e001a036c0cd000d01ae0378006802300440034035806a001a034c1cf000d013602680068087010c00340418082001a01ec03d000d00ee01d800680a3424c00340338066001a016c02d000d01267948006804f009c0034047a506001a022d27b000d00ae14f8006804718b400340199cfa001a00ac457000d004e2e48006801b1a4c0034009889e001e012800904c6001c0228004800f0024131800700e6041c00681b500f20124294801900f6132407b400d8012098c00a806b0872001c039815300be02740748d390146011401580048017141c28481f0801300240e38051000a001c3eb807280133d2442387f710e201cc003c00701ae025c3bd824f116604f40808195001620140658008800f026c2268f49108e1fdc06281cd0046071c0128097006e4ffc19985bd0ef6093c45988f5001a004c003402380d2011c0ac806d260e05fc07a802300c1026e023826280d3064c023c0970052071c02380a329de01a40c74047812e302c01481c700d2011c00286f90136028403d8029038e011c00291db00c5028699281088137025c00a80b2812f066400a80be808f) (q (ReplayFast.packedGroup 4 0xbc0ee803700120014243801516ce0004295802b0016064412182390b6a00e4022803503664c52005c037005e023c003807f018a005400480050a56136400786c104d2058c7808241008204fa003c037002a00240028b67038e121c01780c5001a09a408a800700e2023c0248062800f00240028037001a00541358b67038e121c000819102a604fc00585650ada001c022806d006a3842005c009000a0054006826b006e00bc062819102a62d9c0e38001001606cc0c3400b84d6064409f81dd00620b5c243852b09b214e41c980650042004c708873322de027c013814700163032006c02f018a00dc00a8009000a2d9c0ee848700021b0436d86ed001a003c04780450322001a007c037002a00240028b67038e121c0288062801b071c006808f00de018a006c1170a56035c00d80030cda03aa000c01500120014017803709b2031404481df001a09ac08b95950372000436d8d7f024e00b2006c02f006e022400a8191002a054c09f821e801300dc39f80c5005e07740078015001200a400b8011001a15ac2b18571009e021c0b980191f0e017a00cc02900e5004626c8145036a230c00f8129007e010443c80df0021003639f80c5005e07740078017001a00dc0148009002a136400c8091043a00ec2c981030062007443c8023036a) (ReplayFast.packedGroup 1 0x12801500120014295802f006e136406281dd000e01fc000826b022e565400186db0dda06e40ad802d00ee023a000c007018a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32269 : (runProg 6 (evenMask 217) (s32269,get4 s32269 0) p32269).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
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
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2738 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3918 := (m.poolC true [22] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [16, 32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4313 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4333 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4409 := (m.poolC true [22, 59] [16] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4413 := (m.poolC true [22, 61] [16] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [31, 62] [16] 0 0 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [31, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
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
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 30] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h23 h27 h30 h38 h64 h72 h78 h87 h90 h92 h93 h102 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u91 := (R u27 Z1360 27)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32269 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3649,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z992,(R (R Z4969 u23 23) u87 87),Z992,Z992⟩,⟨(R u38 Z1959 38),Z5816,(R u38 Z1959 38),(R u38 Z1959 38)⟩,⟨Z2680,(R Z7787 u30 30),Z2680,Z2680⟩⟩,⟨⟨Z165,Z3860,Z165,Z165⟩,⟨Z1140,(R (R (R Z5108 u23 23) u78 78) u87 87),Z1140,Z1140⟩,⟨Z2201,(R Z6820 u30 30),Z2201,Z2201⟩,Z2844⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z4214,(R (R u8 Z374 8) u16 16),(R (R u8 Z374 8) u16 16)⟩,⟨Z1433,Z5274,Z1433,Z1433⟩,⟨(R u109 Z2319 109),Z7016,(R u109 Z2319 109),(R u109 Z2319 109)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u109 Z659 109),Z4578,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1755,Z5504,Z1755,Z1755⟩,⟨(R u49 Z2526 49),Z7428,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1008,Z5024,Z1008,Z1008⟩,⟨Z2032,Z5871,Z2032,Z2032⟩,⟨Z2734,(R (R Z7851 u64 64) u128 128),Z2734,Z2734⟩⟩,⟨⟨(R u1 Z200 1),Z3883,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1223 u23 23),(R Z5161 u78 78),(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u107 Z2228 107),(R (R Z6880 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z2878⟩,⟨⟨Z481,Z4280,Z481,Z481⟩,⟨(R u93 Z1547 93),Z5307,(R u93 Z1547 93),(R u93 Z1547 93)⟩,⟨(R u45 Z2336 45),Z7112,(R u45 Z2336 45),(R u45 Z2336 45)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z753,Z4692,Z753,Z753⟩,⟨(R u107 Z1815 107),(R (R Z5566 u23 23) u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2575,Z7506,Z2575,Z2575⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3761,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1040 u92 92),Z5053,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨(R u8 Z2058 8),(R (R (R Z6568 u64 64) u92 92) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2775⟩,⟨⟨(R u8 Z261 8),Z4100,(R u8 Z261 8),(R u8 Z261 8)⟩,⟨(R u90 Z1340 90),(R Z5188 u78 78),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2247 43),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z2946⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4352,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨Z1608,Z5377,Z1608,Z1608⟩,⟨Z2435,(R (R Z7237 u64 64) u128 128),Z2435,Z2435⟩,Z3163⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z4915 u78 78),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,⟨Z1862,(R (R Z5583 u23 23) u87 87),Z1862,Z1862⟩,⟨Z2626,(R (R Z7643 u30 30) u92 92),Z2626,Z2626⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3817,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1102,(R Z5079 u78 78),Z1102,Z1102⟩,⟨(R (R Z2097 u72 72) u102 102),(R Z6739 u30 30),(R (R Z2097 u72 72) u102 102),(R (R Z2097 u72 72) u102 102)⟩,Z2815⟩,⟨⟨Z344,(R Z4156 u78 78),Z344,Z344⟩,⟨(R u27 Z1366 27),Z5219,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨Z2294,Z6978,Z2294,Z2294⟩,Z2984⟩,⟨⟨Z596,(R (R Z4409 u23 23) u87 87),Z596,Z596⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5430 u23 23) u87 87),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u113 Z2506 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z922,Z4942,Z922,Z922⟩,⟨Z1887,Z5775,Z1887,Z1887⟩,⟨Z2663,(R (R (R Z7704 u30 30) u64 64) u128 128),Z2663,Z2663⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3654,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z996,(R (R Z4975 u23 23) u87 87),Z996,Z996⟩,⟨(R u38 Z1966 38),Z5846,(R u38 Z1966 38),(R u38 Z1966 38)⟩,⟨(R u49 Z2694 49),(R (R (R Z7796 u30 30) u64 64) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z181,Z3866,Z181,Z181⟩,⟨Z1146,(R (R (R Z5112 u23 23) u78 78) u87 87),Z1146,Z1146⟩,⟨Z2205,(R Z6843 u92 92),Z2205,Z2205⟩,Z2856⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z4230,(R (R u8 Z379 8) u16 16),(R (R u8 Z379 8) u16 16)⟩,⟨(R u93 Z1501 93),Z5282,(R u93 Z1501 93),(R u93 Z1501 93)⟩,⟨(R u109 Z2324 109),Z7024,(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R Z3047 u91 91)⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4586,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1777,Z5508,Z1777,Z1777⟩,⟨(R u49 Z2532 49),(R Z7447 u92 92),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1019,Z5040,Z1019,Z1019⟩,⟨Z2044,(R (R Z6026 u64 64) u128 128),Z2044,Z2044⟩,(R u38 Z2742 38)⟩,⟨⟨(R u65 Z226 65),(R (R Z3918 u23 23) u87 87),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1245,(R Z5172 u78 78),Z1245,Z1245⟩,⟨(R u107 Z2233 107),(R Z6892 u30 30),(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z2887 u128 128)⟩,⟨⟨(R u90 Z488 90),Z4300,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u93 Z1554 93),(R (R Z5330 u23 23) u87 87),(R u93 Z1554 93),(R u93 Z1554 93)⟩,⟨(R u109 Z2356 109),(R Z7138 u30 30),(R u109 Z2356 109),(R u109 Z2356 109)⟩,(R u45 Z3117 45)⟩,⟨⟨Z767,Z4712,Z767,Z767⟩,⟨(R u107 Z1828 107),(R (R Z5571 u23 23) u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2587 49),(R Z7525 u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3765,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1065 u23 23),(R Z5057 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨(R u38 (R u8 Z2062 8) 38),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u38 (R u8 Z2062 8) 38),(R u38 (R u8 Z2062 8) 38)⟩,(R Z2783 u102 102)⟩,⟨⟨(R (R Z294 u72 72) u78 78),Z4116,(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,⟨(R u90 Z1350 90),(R Z5192 u78 78),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u43 Z2251 43),Z6940,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z2957⟩,⟨⟨(R u107 Z551 107),Z4368,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1630,Z5384,Z1630,Z1630⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z7308 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4920 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1869,Z5754,Z1869,Z1869⟩,⟨Z2645,(R Z7652 u30 30),Z2645,Z2645⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3826,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1111,(R Z5086 u78 78),Z1111,Z1111⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6770 u16 16) u30 30),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z2821⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R Z4170 u78 78),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨(R u27 Z1384 27),(R (R Z5226 u23 23) u87 87),(R u27 Z1384 27),(R u27 Z1384 27)⟩,⟨(R u45 Z2303 45),(R Z6996 u92 92),(R u45 Z2303 45),(R u45 Z2303 45)⟩,(R u90 Z2988 90)⟩,⟨⟨Z613,(R (R Z4414 u23 23) u87 87),Z613,Z613⟩,⟨Z1678,Z5480,Z1678,Z1678⟩,⟨(R u113 Z2510 113),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3250⟩,⟨⟨(R u90 Z927 90),Z4948,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u45 (R u38 Z1892 38) 45),Z5779,(R u45 (R u38 Z1892 38) 45),(R u45 (R u38 Z1892 38) 45)⟩,⟨Z2667,(R (R (R Z7758 u64 64) u92 92) u128 128),Z2667,Z2667⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1000,Z5012,Z1000,Z1000⟩,⟨Z1996,Z5856,Z1996,Z1996⟩,⟨(R u113 Z2713 113),(R (R Z7811 u64 64) u128 128),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3875,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u8 Z1213 8),(R Z5150 u78 78),(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R u43 Z2214 43),(R Z6851 u30 30),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R Z2865 u64 64)⟩,⟨⟨(R u65 Z440 65),Z4240,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u93 Z1509 93),Z5298,(R u93 Z1509 93),(R u93 Z1509 93)⟩,⟨(R u109 Z2328 109),(R (R Z7033 u64 64) u128 128),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(R Z3075 u64 64)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4600,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1781,(R (R Z5546 u23 23) u87 87),Z1781,Z1781⟩,⟨(R u113 Z2552 113),(R Z7457 u30 30),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3719,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1027,Z5045,Z1027,Z1027⟩,⟨Z2049,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2049,Z2049⟩,(R u38 Z2750 38)⟩,⟨⟨(R u65 Z233 65),Z4060,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1252 u72 72) u87 87),(R Z5179 u78 78),(R (R Z1252 u72 72) u87 87),(R (R Z1252 u72 72) u87 87)⟩,⟨(R u107 Z2239 107),(R (R Z6900 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z2891 u128 128)⟩,⟨⟨(R u90 Z501 90),Z4312,(R u90 Z501 90),(R u90 Z501 90)⟩,⟨(R u90 Z1563 90),(R (R Z5335 u23 23) u87 87),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z7151 u64 64) u128 128),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R u109 Z3139 109)⟩,⟨⟨Z776,Z4720,Z776,Z776⟩,⟨Z1841,(R (R Z5575 u23 23) u87 87),Z1841,Z1841⟩,⟨(R u113 Z2603 113),(R (R (R Z7538 u30 30) u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3774,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u93 Z1077 93),(R Z5064 u78 78),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2066,(R Z6715 u16 16),Z2066,Z2066⟩,Z2787⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z4130 u78 78),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,⟨(R (R u90 Z1354 90) u92 92),Z5203,(R (R u90 Z1354 90) u92 92),(R (R u90 Z1354 90) u92 92)⟩,⟨(R u107 Z2271 107),Z6959,(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R Z2968 u26 26)⟩,⟨⟨Z573,(R (R Z4384 u23 23) u87 87),Z573,Z573⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R Z5421 u23 23) u87 87),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R Z2482 u128 128),(R (R (R Z7342 u16 16) u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4927,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1875,Z5758,Z1875,Z1875⟩,⟨Z2649,(R (R (R Z7659 u30 30) u64 64) u128 128),Z2649,Z2649⟩,Z3517⟩⟩,⟨⟨⟨Z141,Z3830,Z141,Z141⟩,⟨Z1125,(R Z5095 u78 78),Z1125,Z1125⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6781,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R Z2835 u87 87)⟩,⟨⟨(R u8 Z357 8),(R Z4184 u78 78),(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u27 Z1419 27),(R (R Z5231 u23 23) u87 87),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2310 45),(R Z7002 u30 30),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u90 Z2992 90)⟩,⟨⟨(R Z617 u92 92),(R (R Z4420 u23 23) u87 87),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5494,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z7405,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z972,(R (R Z4952 u23 23) u87 87),Z972,Z972⟩,⟨(R u45 Z1905 45),Z5786,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2672,(R (R (R Z7768 u64 64) u92 92) u128 128),Z2672,Z2672⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1004,Z5018,Z1004,Z1004⟩,⟨Z2021,Z5866,Z2021,Z2021⟩,⟨(R u113 Z2720 113),(R (R Z7836 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z192 u72 72),Z3879,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u8 Z1218 8),(R Z5155 u78 78),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u43 Z2223 43),Z6864,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2870⟩,⟨⟨Z466,(R (R Z4258 u23 23) u87 87),Z466,Z466⟩,⟨(R u93 Z1516 93),Z5302,(R u93 Z1516 93),(R u93 Z1516 93)⟩,⟨(R u45 Z2332 45),(R Z7065 u16 16),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R Z748 u16 16),Z4674,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u43 Z1792 43),(R (R Z5550 u23 23) u87 87),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2556 113),(R (R Z7478 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1036 u92 92),Z5049,(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨(R u38 (R u8 Z2053 8) 38),(R Z6458 u30 30),(R u38 (R u8 Z2053 8) 38),(R u38 (R u8 Z2053 8) 38)⟩,Z2764⟩,⟨⟨(R u8 Z249 8),Z4084,(R u8 Z249 8),(R u8 Z249 8)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R Z5183 u78 78),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,⟨(R u43 Z2243 43),(R (R Z6923 u16 16) u30 30),(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R u113 Z2921 113)⟩,⟨⟨(R u43 Z519 43),(R (R Z4316 u23 23) u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1582,(R (R Z5339 u23 23) u87 87),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z7162 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨Z822,(R (R (R Z4907 u23 23) u78 78) u87 87),Z822,Z822⟩,⟨Z1853,(R (R Z5579 u23 23) u87 87),Z1853,Z1853⟩,⟨(R u113 Z2613 113),Z7574,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3799,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1096,(R Z5071 u78 78),Z1096,Z1096⟩,⟨Z2080,Z6724,Z2080,Z2080⟩,Z2801⟩,⟨⟨(R u8 Z304 8),(R (R (R Z4136 u23 23) u78 78) u87 87),(R u8 Z304 8),(R u8 Z304 8)⟩,⟨(R u90 Z1358 90),Z5213,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2275 107),(R Z6973 u30 30),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z2978⟩,⟨⟨(R Z588 u16 16),(R (R Z4400 u23 23) u87 87),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1659,(R (R Z5426 u23 23) u87 87),Z1659,Z1659⟩,⟨(R Z2486 u128 128),(R (R Z7362 u16 16) u30 30),(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3209⟩,⟨⟨Z906,Z4934,Z906,Z906⟩,⟨Z1882,Z5770,Z1882,Z1882⟩,⟨Z2659,(R (R Z7681 u64 64) u128 128),Z2659,Z2659⟩,Z3525⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3842,(R u8 Z158 8),(R u8 Z158 8)⟩,⟨Z1133,(R Z5099 u78 78),Z1133,Z1133⟩,⟨Z2175,Z6794,Z2175,Z2175⟩,(R Z2839 u87 87)⟩,⟨⟨(R u8 Z365 8),Z4194,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R u27 Z1423 27),Z5268,(R u27 Z1423 27),(R u27 Z1423 27)⟩,⟨(R u109 Z2314 109),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u109 Z2314 109),(R u109 Z2314 109)⟩,(R u43 (R u27 Z3009 27) 43)⟩,⟨⟨(R u45 Z627 45),Z4568,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u38 Z1742 38),Z5500,(R u38 Z1742 38),(R u38 Z1742 38)⟩,⟨(R u113 Z2521 113),(R Z7414 u30 30),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3322⟩,⟨⟨(R (R Z988 u87 87) u91 91),Z4962,(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨(R u38 Z1950 38),Z5798,(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨Z2676,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2676,Z2676⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3651,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z993,(R (R Z4972 u23 23) u87 87),Z993,Z993⟩,⟨(R u38 Z1962 38),Z5839,(R u38 Z1962 38),(R u38 Z1962 38)⟩,⟨(R u49 Z2682 49),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z175,Z3861,Z175,Z175⟩,⟨Z1142,(R (R (R Z5109 u23 23) u78 78) u87 87),Z1142,Z1142⟩,⟨Z2202,Z6821,Z2202,Z2202⟩,Z2847⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z4216,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨(R u93 Z1493 93),Z5275,(R u93 Z1493 93),(R u93 Z1493 93)⟩,⟨(R u109 Z2320 109),Z7018,(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),Z4580,(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1771,Z5505,Z1771,Z1771⟩,⟨(R u49 Z2528 49),Z7429,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1009,Z5025,Z1009,Z1009⟩,⟨Z2038,Z5953,Z2038,Z2038⟩,Z2736⟩,⟨⟨(R u1 Z206 1),Z3884,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1238,(R Z5162 u78 78),Z1238,Z1238⟩,⟨(R u107 Z2229 107),(R (R Z6882 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2879⟩,⟨⟨(R Z483 u26 26),Z4292,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u93 Z1549 93),Z5310,(R u93 Z1549 93),(R u93 Z1549 93)⟩,⟨(R u45 (R u38 Z2337 38) 45),Z7115,(R u45 (R u38 Z2337 38) 45),(R u45 (R u38 Z2337 38) 45)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z755,Z4696,Z755,Z755⟩,⟨(R u107 Z1818 107),(R (R Z5567 u23 23) u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2576 49),Z7507,(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1041 u92 92),Z5054,(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨(R u8 Z2059 8),(R Z6582 u30 30),(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2778⟩,⟨⟨(R u38 (R u8 Z262 8) 38),Z4104,(R u38 (R u8 Z262 8) 38),(R u38 (R u8 Z262 8) 38)⟩,⟨(R u90 Z1341 90),(R Z5189 u78 78),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u43 Z2248 43),Z6933,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z2947⟩,⟨⟨(R u107 Z542 107),Z4356,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u93 Z1614 93),Z5378,(R u93 Z1614 93),(R u93 Z1614 93)⟩,⟨(R Z2456 u64 64),(R (R (R Z7264 u30 30) u64 64) u128 128),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z4917 u78 78),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,⟨Z1863,(R (R Z5584 u23 23) u87 87),Z1863,Z1863⟩,⟨Z2628,(R Z7646 u92 92),Z2628,Z2628⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3818,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1105,(R Z5082 u78 78),Z1105,Z1105⟩,⟨(R (R Z2098 u72 72) u102 102),(R (R Z6747 u64 64) u128 128),(R (R Z2098 u72 72) u102 102),(R (R Z2098 u72 72) u102 102)⟩,Z2816⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R Z4162 u78 78),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨(R u27 Z1369 27),Z5220,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R u45 Z2299 45),(R (R Z6981 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u90 Z2985 90)⟩,⟨⟨Z602,(R (R Z4411 u23 23) u87 87),Z602,Z602⟩,⟨(R Z1675 u128 128),Z5476,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2507 113),(R Z7384 u16 16),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u90 Z923 90),Z4943,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1888,Z5776,Z1888,Z1888⟩,⟨Z2664,(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),Z2664,Z2664⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3656,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z997,(R (R Z4976 u23 23) u87 87),Z997,Z997⟩,⟨(R u38 Z1967 38),Z5853,(R u38 Z1967 38),(R u38 Z1967 38)⟩,⟨(R u49 Z2700 49),Z7797,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z182,Z3868,Z182,Z182⟩,⟨Z1147,(R (R (R Z5113 u23 23) u78 78) u87 87),Z1147,Z1147⟩,⟨Z2206,(R (R (R Z6847 u64 64) u92 92) u128 128),Z2206,Z2206⟩,(R Z2861 u64 64)⟩,⟨⟨(R u1 Z408 1),Z4232,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u93 Z1503 93),Z5283,(R u93 Z1503 93),(R u93 Z1503 93)⟩,⟨(R u109 Z2325 109),(R (R Z7026 u64 64) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3052⟩,⟨⟨(R Z693 u16 16),Z4587,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1778 u102 102),(R (R Z5542 u23 23) u87 87),(R Z1778 u102 102),(R Z1778 u102 102)⟩,⟨(R u113 Z2549 113),(R Z7448 u92 92),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1021,Z5042,Z1021,Z1021⟩,⟨Z2046,(R Z6066 u30 30),Z2046,Z2046⟩,(R u38 Z2746 38)⟩,⟨⟨(R u65 Z227 65),Z3970,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1248 u72 72) u87 87),(R Z5175 u78 78),(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨(R u107 Z2234 107),Z6895,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z2888 u128 128)⟩,⟨⟨(R u90 Z495 90),Z4304,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u90 Z1556 90),(R (R Z5331 u23 23) u87 87),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u109 Z2358 109),(R Z7139 u30 30),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R u45 Z3119 45)⟩,⟨⟨Z772,Z4713,Z772,Z772⟩,⟨Z1833,(R (R Z5572 u23 23) u87 87),Z1833,Z1833⟩,⟨(R u49 Z2588 49),(R Z7526 u92 92),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3455⟩⟩,⟨⟨⟨Z87,Z3767,Z87,Z87⟩,⟨(R Z1067 u29 29),(R Z5058 u78 78),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨(R u38 Z2063 38),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u38 Z2063 38),(R u38 Z2063 38)⟩,(R Z2784 u102 102)⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),Z4120,(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,⟨(R u90 Z1351 90),(R (R Z5194 u23 23) u87 87),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u43 Z2252 43),Z6942,(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z2958⟩,⟨⟨(R u107 Z556 107),(R (R Z4381 u23 23) u87 87),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1647 u30 30) u64 64),Z5403,(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z7310 u16 16) u92 92),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4921,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1870,Z5755,Z1870,Z1870⟩,⟨Z2646,(R Z7653 u30 30),Z2646,Z2646⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3827,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1114,(R Z5087 u78 78),Z1114,Z1114⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z6774 u16 16),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2827⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R Z4172 u78 78),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u27 Z1385 27),(R (R Z5228 u23 23) u87 87),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u45 Z2306 45),(R Z6997 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z2989⟩,⟨⟨(R Z614 u92 92),(R (R Z4415 u23 23) u87 87),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5489,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),(R (R (R Z7397 u16 16) u64 64) u128 128),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3255⟩,⟨⟨Z932,Z4949,Z932,Z932⟩,⟨(R u45 (R u38 Z1898 38) 45),Z5783,(R u45 (R u38 Z1898 38) 45),(R u45 (R u38 Z1898 38) 45)⟩,⟨Z2669,(R (R (R Z7762 u64 64) u92 92) u128 128),Z2669,Z2669⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3674,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1001,Z5014,Z1001,Z1001⟩,⟨Z2017,Z5859,Z2017,Z2017⟩,⟨(R u113 Z2714 113),(R (R Z7822 u64 64) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3876,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u8 Z1215 8),(R Z5151 u78 78),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u43 Z2216 43),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R Z2866 u64 64)⟩,⟨⟨Z455,Z4246,Z455,Z455⟩,⟨(R u93 Z1513 93),Z5299,(R u93 Z1513 93),(R u93 Z1513 93)⟩,⟨Z2329,(R (R Z7035 u64 64) u128 128),Z2329,Z2329⟩,(R Z3077 u64 64)⟩,⟨⟨Z724,Z4604,Z724,Z724⟩,⟨(R Z1782 u102 102),(R (R Z5547 u23 23) u87 87),(R Z1782 u102 102),(R Z1782 u102 102)⟩,⟨(R u113 Z2553 113),(R (R (R Z7460 u30 30) u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3733,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1028,Z5046,Z1028,Z1028⟩,⟨(R u38 Z2050 38),(R Z6314 u30 30),(R u38 Z2050 38),(R u38 Z2050 38)⟩,(R u38 Z2754 38)⟩,⟨⟨(R u65 Z239 65),(R (R Z4066 u23 23) u87 87),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1254,(R Z5180 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2240 107),Z6910,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z2892 u128 128)⟩,⟨⟨(R u90 Z505 90),(R (R Z4313 u23 23) u87 87),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1572,(R (R Z5336 u23 23) u87 87),Z1572,Z1572⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7152,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u109 (R u93 Z3141 93) 109)⟩,⟨⟨Z809,Z4732,Z809,Z809⟩,⟨Z1847,(R (R Z5576 u23 23) u87 87),Z1847,Z1847⟩,⟨(R u113 Z2604 113),Z7552,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3793,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u93 Z1088 93),(R Z5066 u78 78),(R u93 Z1088 93),(R u93 Z1088 93)⟩,⟨(R u8 Z2067 8),Z6719,(R u8 Z2067 8),(R u8 Z2067 8)⟩,Z2789⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R Z4132 u78 78),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,⟨(R (R u90 Z1355 90) u92 92),Z5206,(R (R u90 Z1355 90) u92 92),(R (R u90 Z1355 90) u92 92)⟩,⟨(R u107 Z2272 107),(R Z6962 u30 30),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z2973⟩,⟨⟨Z579,(R (R Z4388 u23 23) u87 87),Z579,Z579⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R Z5422 u23 23) u87 87),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨Z2483,(R (R (R Z7353 u16 16) u30 30) u92 92),Z2483,Z2483⟩,(R Z3206 u128 128)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4931,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1876,Z5759,Z1876,Z1876⟩,⟨Z2650,Z7661,Z2650,Z2650⟩,Z3519⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3831,(R u8 Z146 8),(R u8 Z146 8)⟩,⟨Z1127,(R Z5096 u78 78),Z1127,Z1127⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6783 u92 92),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R Z2836 u87 87)⟩,⟨⟨(R u8 Z359 8),(R Z4188 u78 78),(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u27 Z1420 27),(R (R Z5232 u23 23) u87 87),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u45 Z2311 45),(R Z7003 u30 30),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z2993⟩,⟨⟨Z618,Z4554,Z618,Z618⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5495,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z7406,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R (R Z983 u87 87) u91 91),Z4957,(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,⟨(R u109 Z1930 109),Z5787,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2673,(R (R (R Z7775 u30 30) u64 64) u128 128),Z2673,Z2673⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3683,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1005,Z5019,Z1005,Z1005⟩,⟨Z2025,Z5867,Z2025,Z2025⟩,⟨(R u113 Z2725 113),(R (R Z7839 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R Z193 u72 72),Z3880,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1219,(R Z5156 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2224 43),Z6869,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z2872⟩,⟨⟨Z472,(R (R Z4260 u23 23) u87 87),Z472,Z472⟩,⟨(R u93 Z1517 93),Z5304,(R u93 Z1517 93),(R u93 Z1517 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z749 u16 16),Z4676,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u43 Z1793 43),(R (R Z5553 u23 23) u87 87),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2557 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1037 u92 92),Z5050,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z2054,Z6482,Z2054,Z2054⟩,Z2769⟩,⟨⟨(R u38 (R u8 Z251 8) 38),Z4086,(R u38 (R u8 Z251 8) 38),(R u38 (R u8 Z251 8) 38)⟩,⟨(R u93 Z1299 93),(R Z5184 u78 78),(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u43 Z2244 43),(R Z6925 u16 16),(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z4333,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1591 27),Z5373,(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z7171 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R Z4911 u78 78),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,⟨Z1856,(R (R Z5580 u23 23) u87 87),Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3800,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1098,(R Z5072 u78 78),Z1098,Z1098⟩,⟨Z2081,Z6725,Z2081,Z2081⟩,Z2804⟩,⟨⟨(R u8 Z305 8),(R Z4150 u78 78),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R u90 Z1359 90) u92 92),Z5215,(R (R u90 Z1359 90) u92 92),(R (R u90 Z1359 90) u92 92)⟩,⟨(R u107 Z2276 107),Z6974,(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u90 Z2979 90)⟩,⟨⟨(R Z590 u16 16),(R (R Z4404 u23 23) u87 87),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1665,(R (R Z5427 u23 23) u87 87),Z1665,Z1665⟩,⟨(R u49 Z2492 49),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R Z3210 u128 128)⟩,⟨⟨(R Z907 u26 26),Z4935,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1884,Z5771,Z1884,Z1884⟩,⟨Z2660,(R (R Z7684 u64 64) u128 128),Z2660,Z2660⟩,Z3545⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3854,(R u8 Z159 8),(R u8 Z159 8)⟩,⟨Z1134,(R Z5101 u78 78),Z1134,Z1134⟩,⟨Z2176,(R Z6796 u92 92),Z2176,Z2176⟩,Z2840⟩,⟨⟨(R u8 Z366 8),Z4196,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1430,Z5270,Z1430,Z1430⟩,⟨(R u109 Z2315 109),Z7009,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u45 Z631 45),Z4570,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1745,Z5501,Z1745,Z1745⟩,⟨Z2522,Z7419,Z2522,Z2522⟩,Z3323⟩,⟨⟨Z989,Z4963,Z989,Z989⟩,⟨(R u38 Z1953 38),Z5803,(R u38 Z1953 38),(R u38 Z1953 38)⟩,⟨Z2677,(R Z7782 u30 30),Z2677,Z2677⟩,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3652,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z994,(R (R Z4973 u23 23) u87 87),Z994,Z994⟩,⟨(R u38 Z1964 38),Z5842,(R u38 Z1964 38),(R u38 Z1964 38)⟩,⟨(R u49 Z2688 49),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z176,Z3863,Z176,Z176⟩,⟨Z1143,(R (R (R Z5110 u23 23) u78 78) u87 87),Z1143,Z1143⟩,⟨Z2203,Z6824,Z2203,Z2203⟩,Z2852⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4218,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u93 Z1494 93),Z5276,(R u93 Z1494 93),(R u93 Z1494 93)⟩,⟨(R u109 Z2322 109),(R (R Z7021 u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),Z4584,(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1772,Z5506,Z1772,Z1772⟩,⟨(R u49 Z2529 49),Z7430,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3339⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1016,Z5027,Z1016,Z1016⟩,⟨Z2041,(R Z5994 u30 30),Z2041,Z2041⟩,(R u38 Z2737 38)⟩,⟨⟨(R u65 Z221 65),Z3885,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1240,(R Z5163 u78 78),Z1240,Z1240⟩,⟨(R u107 Z2230 107),(R Z6885 u16 16),(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z2882⟩,⟨⟨(R Z484 u26 26),Z4296,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u93 (R u90 Z1550 90) 93),Z5311,(R u93 (R u90 Z1550 90) 93),(R u93 (R u90 Z1550 90) 93)⟩,⟨(R u45 (R u38 Z2338 38) 45),(R (R Z7117 u64 64) u128 128),(R u45 (R u38 Z2338 38) 45),(R u45 (R u38 Z2338 38) 45)⟩,Z3105⟩,⟨⟨Z756,Z4704,Z756,Z756⟩,⟨(R u107 Z1819 107),(R (R Z5569 u23 23) u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2578 49),(R (R Z7511 u64 64) u128 128),(R u49 Z2578 49),(R u49 Z2578 49)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1063 u23 23) u29 29),Z5055,(R (R Z1063 u23 23) u29 29),(R (R Z1063 u23 23) u29 29)⟩,⟨(R u38 Z2060 38),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u38 Z2060 38),(R u38 Z2060 38)⟩,(R Z2781 u102 102)⟩,⟨⟨(R u38 (R u8 Z263 8) 38),Z4108,(R u38 (R u8 Z263 8) 38),(R u38 (R u8 Z263 8) 38)⟩,⟨(R u90 Z1342 90),(R Z5190 u78 78),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u43 Z2249 43),Z6934,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z2949⟩,⟨⟨(R u107 Z545 107),Z4364,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R (R Z1623 u87 87) u91 91),Z5379,(R (R Z1623 u87 87) u91 91),(R (R Z1623 u87 87) u91 91)⟩,⟨(R Z2457 u16 16),(R Z7293 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4918 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1864,(R (R Z5585 u23 23) u87 87),Z1864,Z1864⟩,⟨Z2633,(R Z7647 u92 92),Z2633,Z2633⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3823,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1107,(R Z5083 u78 78),Z1107,Z1107⟩,⟨(R (R Z2099 u72 72) u102 102),(R Z6748 u16 16),(R (R Z2099 u72 72) u102 102),(R (R Z2099 u72 72) u102 102)⟩,Z2818⟩,⟨⟨(R Z348 u72 72),(R Z4166 u78 78),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u27 Z1377 27),Z5221,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u45 Z2300 45),(R (R Z6991 u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z2986⟩,⟨⟨Z609,(R (R Z4412 u23 23) u87 87),Z609,Z609⟩,⟨(R (R Z1676 u92 92) u128 128),Z5477,(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,⟨(R u113 Z2508 113),(R Z7385 u16 16),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u90 Z924 90),Z4946,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1889,Z5777,Z1889,Z1889⟩,⟨Z2665,(R (R (R Z7747 u64 64) u92 92) u128 128),Z2665,Z2665⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3660,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z998,(R (R Z4977 u23 23) u87 87),Z998,Z998⟩,⟨(R u38 Z1968 38),Z5854,(R u38 Z1968 38),(R u38 Z1968 38)⟩,⟨(R u113 Z2708 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z183,Z3873,Z183,Z183⟩,⟨Z1201,(R (R (R Z5114 u23 23) u78 78) u87 87),Z1201,Z1201⟩,⟨(R u43 Z2212 43),(R Z6849 u30 30),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z2862 u64 64)⟩,⟨⟨(R u1 Z414 1),Z4234,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u93 Z1506 93),Z5284,(R u93 Z1506 93),(R u93 Z1506 93)⟩,⟨(R u109 Z2326 109),Z7027,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3067⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4588,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1779 u102 102),(R (R Z5544 u23 23) u87 87),(R Z1779 u102 102),(R Z1779 u102 102)⟩,⟨(R u113 Z2550 113),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1022,Z5043,Z1022,Z1022⟩,⟨Z2047,(R (R Z6098 u64 64) u128 128),Z2047,Z2047⟩,(R u38 Z2748 38)⟩,⟨⟨(R u65 Z231 65),(R Z4052 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1250 u72 72) u87 87),(R Z5176 u78 78),(R (R Z1250 u72 72) u87 87),(R (R Z1250 u72 72) u87 87)⟩,⟨(R u107 Z2237 107),Z6897,(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z2889⟩,⟨⟨(R u90 Z499 90),Z4305,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1558 90),(R (R Z5333 u23 23) u87 87),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u109 Z2361 109),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u109 Z2361 109),(R u109 Z2361 109)⟩,(R u109 Z3134 109)⟩,⟨⟨Z773,Z4715,Z773,Z773⟩,⟨Z1837,(R (R Z5573 u23 23) u87 87),Z1837,Z1837⟩,⟨(R u49 Z2591 49),(R Z7529 u92 92),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3456⟩⟩,⟨⟨⟨Z88,Z3769,Z88,Z88⟩,⟨(R (R Z1068 u23 23) u29 29),(R (R (R Z5059 u23 23) u78 78) u87 87),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R u38 (R u8 Z2064 8) 38),(R (R Z6706 u64 64) u128 128),(R u38 (R u8 Z2064 8) 38),(R u38 (R u8 Z2064 8) 38)⟩,(R Z2785 u102 102)⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z4124 u78 78),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R u90 Z1352 90),Z5199,(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u107 Z2269 107),(R (R Z6945 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z2960⟩,⟨⟨(R Z559 u91 91),(R (R Z4382 u23 23) u87 87),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),Z5412,(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨Z2476,(R (R Z7311 u16 16) u30 30),Z2476,Z2476⟩,Z3189⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4922,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1873,Z5756,Z1873,Z1873⟩,⟨Z2647,(R Z7654 u30 30),Z2647,Z2647⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3828,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1122,(R (R (R Z5088 u23 23) u78 78) u87 87),Z1122,Z1122⟩,⟨(R u45 (R u43 Z2115 43) 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z2830⟩,⟨⟨(R u8 Z354 8),(R Z4176 u78 78),(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u27 Z1386 27),(R (R Z5229 u23 23) u87 87),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u45 Z2308 45),(R Z6999 u92 92),(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u90 Z2990 90)⟩,⟨⟨(R Z615 u92 92),(R (R Z4416 u23 23) u87 87),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5491,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),Z7399,(R u113 Z2512 113),(R u113 Z2512 113)⟩,(R Z3258 u128 128)⟩,⟨⟨Z936,Z4950,Z936,Z936⟩,⟨(R u45 (R u38 Z1899 38) 45),Z5784,(R u45 (R u38 Z1899 38) 45),(R u45 (R u38 Z1899 38) 45)⟩,⟨Z2670,(R (R (R Z7765 u64 64) u92 92) u128 128),Z2670,Z2670⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3675,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1002,Z5015,Z1002,Z1002⟩,⟨Z2018,Z5864,Z2018,Z2018⟩,⟨(R u113 Z2718 113),(R (R Z7826 u64 64) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3877,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨Z1216,(R Z5153 u78 78),Z1216,Z1216⟩,⟨(R u43 Z2217 43),(R (R Z6862 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2867⟩,⟨⟨Z459,Z4248,Z459,Z459⟩,⟨(R u93 Z1514 93),Z5300,(R u93 Z1514 93),(R u93 Z1514 93)⟩,⟨(R u45 Z2330 45),(R (R Z7036 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3080⟩,⟨⟨(R Z746 u16 16),Z4616,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1784,(R (R Z5548 u23 23) u87 87),Z1784,Z1784⟩,⟨(R u113 Z2554 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3735,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1031,Z5047,Z1031,Z1031⟩,⟨(R u38 Z2051 38),(R Z6366 u30 30),(R u38 Z2051 38),(R u38 Z2051 38)⟩,Z2756⟩,⟨⟨Z244,(R (R Z4068 u23 23) u87 87),Z244,Z244⟩,⟨(R (R Z1279 u26 26) u29 29),(R Z5181 u78 78),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R u107 Z2241 107),(R (R Z6916 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u49 Z2902 49)⟩,⟨⟨(R Z507 u78 78),(R (R Z4314 u23 23) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1578 27),(R (R Z5337 u23 23) u87 87),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z7157 u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u109 Z3143 109)⟩,⟨⟨Z810,(R Z4905 u78 78),Z810,Z810⟩,⟨Z1849,(R (R Z5577 u23 23) u87 87),Z1849,Z1849⟩,⟨(R u113 Z2605 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3794,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1091 u87 87),(R Z5067 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u8 Z2068 8),(R Z6721 u92 92),(R u8 Z2068 8),(R u8 Z2068 8)⟩,Z2792⟩,⟨⟨Z300,(R (R (R Z4134 u23 23) u78 78) u87 87),Z300,Z300⟩,⟨(R (R u90 Z1356 90) u92 92),Z5207,(R (R u90 Z1356 90) u92 92),(R (R u90 Z1356 90) u92 92)⟩,⟨(R u107 Z2273 107),Z6967,(R u107 Z2273 107),(R u107 Z2273 107)⟩,Z2975⟩,⟨⟨(R Z586 u16 16),(R (R Z4396 u23 23) u87 87),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1653,(R (R Z5424 u23 23) u87 87),Z1653,Z1653⟩,⟨(R Z2484 u128 128),(R (R Z7358 u16 16) u92 92),(R Z2484 u128 128),(R Z2484 u128 128)⟩,(R Z3207 u128 128)⟩,⟨⟨Z883,Z4932,Z883,Z883⟩,⟨Z1879,Z5760,Z1879,Z1879⟩,⟨Z2651,(R (R Z7672 u64 64) u128 128),Z2651,Z2651⟩,Z3521⟩⟩,⟨⟨⟨Z150,Z3832,Z150,Z150⟩,⟨Z1128,(R Z5097 u78 78),Z1128,Z1128⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6788,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,(R Z2837 u87 87)⟩,⟨⟨(R u8 Z360 8),Z4190,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨(R u27 Z1421 27),(R (R Z5233 u23 23) u87 87),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2312 45),(R Z7004 u30 30),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z2999⟩,⟨⟨(R u45 Z622 45),Z4556,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5496,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2517 113),(R (R Z7410 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3263⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z4960,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,⟨(R u109 Z1931 109),Z5788,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2674,(R Z7776 u30 30),Z2674,Z2674⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1006,Z5020,Z1006,Z1006⟩,⟨Z2026,Z5868,Z2026,Z2026⟩,⟨(R u113 Z2726 113),(R (R Z7841 u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z194,Z3881,Z194,Z194⟩,⟨(R u8 Z1220 8),(R Z5158 u78 78),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨(R u43 Z2225 43),(R (R Z6873 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z2873⟩,⟨⟨Z477,Z4273,Z477,Z477⟩,⟨(R u93 Z1518 93),Z5305,(R u93 Z1518 93),(R u93 Z1518 93)⟩,⟨(R u45 (R u38 Z2334 38) 45),Z7101,(R u45 (R u38 Z2334 38) 45),(R u45 (R u38 Z2334 38) 45)⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z750,Z4680,Z750,Z750⟩,⟨(R u43 Z1802 43),(R (R Z5555 u23 23) u87 87),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u113 Z2558 113),(R Z7502 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1038,Z5051,Z1038,Z1038⟩,⟨(R u8 Z2056 8),(R (R Z6490 u64 64) u128 128),(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2771⟩,⟨⟨(R u38 Z256 38),Z4088,(R u38 Z256 38),(R u38 Z256 38)⟩,⟨(R u90 Z1338 90),(R Z5185 u78 78),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2245 43),(R Z6926 u16 16),(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R u113 Z2934 113)⟩,⟨⟨(R u43 (R u27 Z528 27) 43),Z4348,(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u93 Z1601 93),Z5375,(R u93 Z1601 93),(R u93 Z1601 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7185 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z4912 u78 78),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,⟨Z1858,(R (R Z5581 u23 23) u87 87),Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z7601 u30 30),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1099,(R (R (R Z5074 u23 23) u78 78) u87 87),Z1099,Z1099⟩,⟨Z2083,(R (R Z6730 u64 64) u128 128),Z2083,Z2083⟩,(R Z2809 u23 23)⟩,⟨⟨(R u8 Z309 8),(R Z4152 u78 78),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u27 Z1362 27),Z5217,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2277 107),Z6976,(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u90 Z2982 90)⟩,⟨⟨(R Z591 u16 16),(R (R Z4406 u23 23) u87 87),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R Z1672 u92 92),(R (R Z5428 u23 23) u87 87),(R Z1672 u92 92),(R Z1672 u92 92)⟩,⟨(R u49 Z2495 49),(R Z7370 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3211⟩,⟨⟨(R u90 Z920 90),Z4936,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1885,Z5772,Z1885,Z1885⟩,⟨Z2661,(R (R Z7686 u64 64) u128 128),Z2661,Z2661⟩,Z3546⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3858,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1135,(R (R (R Z5105 u23 23) u78 78) u87 87),Z1135,Z1135⟩,⟨Z2177,Z6801,Z2177,Z2177⟩,Z2841⟩,⟨⟨(R u8 Z369 8),(R (R Z4198 u23 23) u87 87),(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1431,Z5271,Z1431,Z1431⟩,⟨(R u109 Z2316 109),Z7010,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R u45 Z633 45),Z4572,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R u38 Z1748 38),Z5502,(R u38 Z1748 38),(R u38 Z1748 38)⟩,⟨(R u49 Z2523 49),(R Z7424 u92 92),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3325⟩,⟨⟨Z990,Z4964,Z990,Z990⟩,⟨(R u38 Z1955 38),Z5805,(R u38 Z1955 38),(R u38 Z1955 38)⟩,⟨Z2678,(R Z7784 u30 30),Z2678,Z2678⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3653,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z995,(R (R Z4974 u23 23) u87 87),Z995,Z995⟩,⟨(R u38 Z1965 38),Z5843,(R u38 Z1965 38),(R u38 Z1965 38)⟩,⟨(R u49 Z2693 49),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩,⟨⟨Z177,Z3864,Z177,Z177⟩,⟨Z1145,(R (R (R Z5111 u23 23) u78 78) u87 87),Z1145,Z1145⟩,⟨Z2204,(R (R Z6828 u64 64) u128 128),Z2204,Z2204⟩,Z2853⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z4220,(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u93 Z1495 93),Z5279,(R u93 Z1495 93),(R u93 Z1495 93)⟩,⟨(R u109 Z2323 109),Z7023,(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),Z4585,(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1773,Z5507,Z1773,Z1773⟩,⟨(R u49 Z2530 49),(R (R Z7433 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨Z1018,Z5028,Z1018,Z1018⟩,⟨Z2043,Z5997,Z2043,Z2043⟩,Z2738⟩,⟨⟨(R u65 Z225 65),Z3886,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1242,(R Z5164 u78 78),Z1242,Z1242⟩,⟨(R u107 Z2232 107),Z6889,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z2885⟩,⟨⟨(R Z485 u26 26),Z4299,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u93 (R u90 Z1552 90) 93),(R (R Z5313 u23 23) u87 87),(R u93 (R u90 Z1552 90) 93),(R u93 (R u90 Z1552 90) 93)⟩,⟨(R u45 Z2339 45),(R (R (R Z7136 u64 64) u92 92) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z758,Z4708,Z758,Z758⟩,⟨(R u107 Z1827 107),(R (R Z5570 u23 23) u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R (R Z7522 u30 30) u92 92),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3764,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1064 u23 23) u29 29),Z5056,(R (R Z1064 u23 23) u29 29),(R (R Z1064 u23 23) u29 29)⟩,⟨(R u38 Z2061 38),(R (R (R Z6598 u30 30) u64 64) u128 128),(R u38 Z2061 38),(R u38 Z2061 38)⟩,Z2782⟩,⟨⟨(R u38 Z267 38),Z4112,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u90 Z1343 90),(R Z5191 u78 78),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u43 Z2250 43),(R Z6937 u30 30),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z2952⟩,⟨⟨(R u107 Z547 107),Z4366,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1625,Z5380,Z1625,Z1625⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z7295 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4919 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1866,(R (R Z5586 u23 23) u87 87),Z1866,Z1866⟩,⟨Z2636,(R (R (R Z7651 u64 64) u92 92) u128 128),Z2636,Z2636⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3825,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1108,(R Z5085 u78 78),Z1108,Z1108⟩,⟨(R (R Z2101 u72 72) u102 102),(R Z6767 u16 16),(R (R Z2101 u72 72) u102 102),(R (R Z2101 u72 72) u102 102)⟩,Z2819⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4168 u78 78),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨(R u27 Z1383 27),(R (R Z5225 u23 23) u87 87),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u45 Z2301 45),(R (R Z6992 u30 30) u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u90 Z2987 90)⟩,⟨⟨(R Z612 u92 92),(R (R Z4413 u23 23) u87 87),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R (R Z1677 u92 92) u128 128),Z5478,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2509 113),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3237⟩,⟨⟨(R u90 Z926 90),Z4947,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1890,Z5778,Z1890,Z1890⟩,⟨Z2666,(R (R (R Z7753 u64 64) u92 92) u128 128),Z2666,Z2666⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3671,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z999,(R (R Z4978 u23 23) u87 87),Z999,Z999⟩,⟨(R u38 Z1969 38),Z5855,(R u38 Z1969 38),(R u38 Z1969 38)⟩,⟨(R u113 Z2712 113),(R (R Z7807 u64 64) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z187,Z3874,Z187,Z187⟩,⟨Z1212,(R Z5148 u78 78),Z1212,Z1212⟩,⟨(R u43 Z2213 43),(R Z6850 u30 30),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z2864 u64 64)⟩,⟨⟨(R u1 Z423 1),Z4236,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u93 Z1507 93),Z5296,(R u93 Z1507 93),(R u93 Z1507 93)⟩,⟨(R u109 Z2327 109),(R (R Z7030 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,(R Z3073 u64 64)⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4596,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1780 u102 102),(R (R Z5545 u23 23) u87 87),(R Z1780 u102 102),(R Z1780 u102 102)⟩,⟨(R u113 Z2551 113),(R Z7456 u30 30),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3718,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1025,Z5044,Z1025,Z1025⟩,⟨Z2048,(R (R Z6166 u64 64) u128 128),Z2048,Z2048⟩,Z2749⟩,⟨⟨(R u65 Z232 65),Z4054,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R Z1251 u72 72) u87 87),(R Z5177 u78 78),(R (R Z1251 u72 72) u87 87),(R (R Z1251 u72 72) u87 87)⟩,⟨(R u107 Z2238 107),Z6899,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z2890 u128 128)⟩,⟨⟨Z500,Z4307,Z500,Z500⟩,⟨Z1560,(R (R Z5334 u23 23) u87 87),Z1560,Z1560⟩,⟨(R (R Z2381 u78 78) u102 102),Z7149,(R (R Z2381 u78 78) u102 102),(R (R Z2381 u78 78) u102 102)⟩,(R u109 Z3137 109)⟩,⟨⟨Z774,Z4716,Z774,Z774⟩,⟨Z1840,(R (R Z5574 u23 23) u87 87),Z1840,Z1840⟩,⟨(R u113 Z2602 113),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3773,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u93 Z1076 93),(R Z5063 u78 78),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨(R u38 (R u8 Z2065 8) 38),Z6713,(R u38 (R u8 Z2065 8) 38),(R u38 (R u8 Z2065 8) 38)⟩,(R Z2786 u102 102)⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z4128 u78 78),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,⟨(R u90 Z1353 90),Z5202,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2270 107),(R (R Z6958 u64 64) u128 128),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z2963⟩,⟨⟨Z565,(R (R Z4383 u23 23) u87 87),Z565,Z565⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),Z5413,(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨Z2479,(R (R Z7334 u16 16) u30 30),Z2479,Z2479⟩,Z3202⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4923 u23 23) u87 87),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1874,Z5757,Z1874,Z1874⟩,⟨Z2648,(R Z7656 u30 30),Z2648,Z2648⟩,Z3506⟩⟩,⟨⟨⟨Z139,Z3829,Z139,Z139⟩,⟨Z1124,(R Z5093 u78 78),Z1124,Z1124⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6779,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z2834⟩,⟨⟨(R u8 Z356 8),(R Z4180 u78 78),(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u27 Z1418 27),(R (R Z5230 u23 23) u87 87),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2309 45),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u90 Z2991 90)⟩,⟨⟨(R Z616 u92 92),(R (R Z4418 u23 23) u87 87),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5493,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2513 113),(R Z7401 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z959 u23 23),Z4951,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u45 Z1904 45),Z5785,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2671,(R (R (R Z7767 u64 64) u92 92) u128 128),Z2671,Z2671⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3677,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1003,Z5017,Z1003,Z1003⟩,⟨Z2020,Z5865,Z2020,Z2020⟩,⟨(R u113 Z2719 113),(R (R Z7829 u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z191,Z3878,Z191,Z191⟩,⟨(R u8 Z1217 8),(R Z5154 u78 78),(R u8 Z1217 8),(R u8 Z1217 8)⟩,⟨(R u43 Z2222 43),Z6863,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z2869⟩,⟨⟨Z460,Z4252,Z460,Z460⟩,⟨(R u93 Z1515 93),Z5301,(R u93 Z1515 93),(R u93 Z1515 93)⟩,⟨(R u45 (R u38 Z2331 38) 45),(R (R Z7059 u16 16) u30 30),(R u45 (R u38 Z2331 38) 45),(R u45 (R u38 Z2331 38) 45)⟩,Z3092⟩,⟨⟨(R Z747 u16 16),Z4620,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u43 Z1789 43),(R (R Z5549 u23 23) u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z7474,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3737,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1034,Z5048,Z1034,Z1034⟩,⟨(R u38 Z2052 38),(R (R Z6446 u64 64) u128 128),(R u38 Z2052 38),(R u38 Z2052 38)⟩,Z2762⟩,⟨⟨Z247,Z4082,Z247,Z247⟩,⟨(R u93 (R u90 Z1286 90) 93),(R Z5182 u78 78),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,⟨Z2242,(R Z6920 u16 16),Z2242,Z2242⟩,Z2916⟩,⟨⟨Z512,(R (R Z4315 u23 23) u87 87),Z512,Z512⟩,⟨(R u27 Z1579 27),(R (R Z5338 u23 23) u87 87),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7159,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u109 Z3145 109)⟩,⟨⟨Z813,(R Z4906 u78 78),Z813,Z813⟩,⟨Z1850,(R (R Z5578 u23 23) u87 87),Z1850,Z1850⟩,⟨(R u113 Z2612 113),(R Z7569 u30 30),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3795,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1095,(R Z5070 u78 78),Z1095,Z1095⟩,⟨(R u8 Z2069 8),(R Z6722 u30 30),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2795⟩,⟨⟨(R u8 Z302 8),(R (R (R Z4135 u23 23) u78 78) u87 87),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R u90 Z1357 90) u92 92),(R (R Z5208 u23 23) u87 87),(R (R u90 Z1357 90) u92 92),(R (R u90 Z1357 90) u92 92)⟩,⟨(R u107 Z2274 107),(R Z6972 u92 92),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u90 Z2976 90)⟩,⟨⟨(R Z587 u16 16),(R (R Z4398 u23 23) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1654,(R (R Z5425 u23 23) u87 87),Z1654,Z1654⟩,⟨(R Z2485 u128 128),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z2485 u128 128),(R Z2485 u128 128)⟩,(R Z3208 u128 128)⟩,⟨⟨(R Z904 u26 26),Z4933,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1880,Z5768,Z1880,Z1880⟩,⟨Z2652,(R (R Z7677 u64 64) u128 128),Z2652,Z2652⟩,Z3524⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3835,(R u8 Z152 8),(R u8 Z152 8)⟩,⟨Z1131,(R Z5098 u78 78),Z1131,Z1131⟩,⟨Z2155,(R (R Z6792 u64 64) u128 128),Z2155,Z2155⟩,(R Z2838 u87 87)⟩,⟨⟨(R u8 Z363 8),Z4192,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u27 Z1422 27),(R (R Z5234 u23 23) u87 87),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u109 Z2313 109),(R Z7005 u30 30),(R u109 Z2313 109),(R u109 Z2313 109)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u45 Z625 45),Z4566,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1731,Z5499,Z1731,Z1731⟩,⟨(R u113 Z2518 113),Z7411,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3317⟩,⟨⟨(R Z985 u87 87),Z4961,(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R Z1939 u102 102),Z5796,(R Z1939 u102 102),(R Z1939 u102 102)⟩,⟨Z2675,(R Z7777 u30 30),Z2675,Z2675⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3688,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1007,Z5023,Z1007,Z1007⟩,⟨Z2029,Z5869,Z2029,Z2029⟩,⟨Z2731,(R (R Z7850 u64 64) u128 128),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z195 1),Z3882,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u8 Z1221 8),(R Z5159 u78 78),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u107 Z2226 107),(R (R Z6877 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2876⟩,⟨⟨(R Z480 u26 26),Z4275,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u93 (R u90 Z1546 90) 93),Z5306,(R u93 (R u90 Z1546 90) 93),(R u93 (R u90 Z1546 90) 93)⟩,⟨(R u45 Z2335 45),(R Z7109 u30 30),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3102 u92 92)⟩,⟨⟨Z752,Z4684,Z752,Z752⟩,⟨Z1807,(R (R Z5557 u23 23) u87 87),Z1807,Z1807⟩,⟨Z2574,(R Z7503 u30 30),Z2574,Z2574⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1039 u92 92),Z5052,(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z2057,(R (R Z6492 u64 64) u128 128),Z2057,Z2057⟩,Z2773⟩,⟨⟨(R u8 Z258 8),Z4094,(R u8 Z258 8),(R u8 Z258 8)⟩,⟨(R u90 Z1339 90),(R Z5187 u78 78),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u43 Z2246 43),(R Z6928 u16 16),(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z2942⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z4350,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u93 Z1602 93),Z5376,(R u93 Z1602 93),(R u93 Z1602 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3158⟩,⟨⟨(R Z826 u78 78),(R Z4914 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1859,(R (R Z5582 u23 23) u87 87),Z1859,Z1859⟩,⟨(R u113 Z2617 113),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1101,(R Z5078 u78 78),Z1101,Z1101⟩,⟨Z2092,Z6736,Z2092,Z2092⟩,(R Z2810 u23 23)⟩,⟨⟨Z341,(R Z4154 u78 78),Z341,Z341⟩,⟨(R u27 Z1365 27),Z5218,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2278 107),Z6977,(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z2983⟩,⟨⟨Z592,(R (R Z4408 u23 23) u87 87),Z592,Z592⟩,⟨(R (R Z1673 u92 92) u128 128),(R (R Z5429 u23 23) u87 87),(R (R Z1673 u92 92) u128 128),(R (R Z1673 u92 92) u128 128)⟩,⟨(R u49 Z2505 49),(R Z7377 u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(R Z3232 u64 64)⟩,⟨⟨Z921,(R (R Z4938 u23 23) u87 87),Z921,Z921⟩,⟨Z1886,Z5773,Z1886,Z1886⟩,⟨Z2662,(R (R Z7687 u64 64) u128 128),Z2662,Z2662⟩,Z3547⟩⟩,⟨⟨⟨Z161,Z3859,Z161,Z161⟩,⟨Z1137,(R (R (R Z5106 u23 23) u78 78) u87 87),Z1137,Z1137⟩,⟨Z2178,(R Z6819 u92 92),Z2178,Z2178⟩,Z2843⟩,⟨⟨(R u8 Z372 8),(R (R Z4200 u23 23) u87 87),(R u8 Z372 8),(R u8 Z372 8)⟩,⟨Z1432,Z5273,Z1432,Z1432⟩,⟨(R u109 Z2317 109),(R (R Z7015 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u109 Z657 109),Z4576,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u38 Z1749 38),Z5503,(R u38 Z1749 38),(R u38 Z1749 38)⟩,⟨(R u49 Z2525 49),(R Z7425 u30 30),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3326⟩,⟨⟨Z991,Z4965,Z991,Z991⟩,⟨(R u38 Z1956 38),Z5806,(R u38 Z1956 38),(R u38 Z1956 38)⟩,⟨Z2679,(R (R (R Z7786 u30 30) u64 64) u128 128),Z2679,Z2679⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32269 ok32269)
