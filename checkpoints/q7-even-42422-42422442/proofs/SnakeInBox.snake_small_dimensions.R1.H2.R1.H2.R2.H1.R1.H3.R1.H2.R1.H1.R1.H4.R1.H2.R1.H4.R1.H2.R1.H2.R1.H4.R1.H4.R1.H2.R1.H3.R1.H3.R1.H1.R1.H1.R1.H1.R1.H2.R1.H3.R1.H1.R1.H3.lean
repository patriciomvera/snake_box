import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s19855 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139646432821272) (lf 57349) (lf 57349)) (node (lf 31339638579221) (lf 140746884087820) (lf 31339638579221) (lf 31339638579221)) (lf 1925315) (lf 3178761)) (node (node (lf 95117487743115) (lf 1117009263874179096) (lf 95117487743115) (lf 95117487743115)) (node (lf 17181450430) (lf 93462515286058) (lf 17181450430) (lf 17181450430)) (lf 7315742763) (lf 3162443)) (node (node (lf 483355) (lf 98962489376814) (lf 483355) (lf 483355)) (node (lf 130305886822541) (lf 140753058463804) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107241) (lf 3473789)) (node (node (lf 128104447402121) (lf 954875277631717452) (lf 128104447402121) (lf 128104447402121)) (lf 729171) (lf 17181909224) (lf 1080943082922508304))) (node (node (node (lf 9463472261) (lf 112155286749208) (lf 9463472261) (lf 9463472261)) (node (lf 99517816152213) (lf 9002812830075578630164) (lf 99517816152213) (lf 99517816152213)) (lf 15906676933) (lf 3227941)) (node (node (lf 13892722831) (lf 1135001675372658728) (lf 13892722831) (lf 13892722831)) (node (lf 8412634141899923931268) (lf 130849266171952) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13429734148749317144652) (lf 3359067)) (node (node (lf 319523) (lf 1144013269854765108) (lf 319523) (lf 319523)) (node (lf 1071971074416656526) (lf 1153052362060709992) (lf 1071971074416656526) (lf 1071971074416656526)) (lf 2007157) (lf 13086703640)) (node (node (lf 128654404575370) (lf 104459175182396) (lf 128654404575370) (lf 128654404575370)) (lf 5973286937) (lf 14020088513050675347516) (lf 900825488254631952))) (node (node (node (lf 40133852209159) (lf 138546787074072) (lf 40133852209159) (lf 40133852209159)) (node (lf 31339772813337) (lf 801730897652367396) (lf 31339772813337) (lf 31339772813337)) (lf 1908841) (lf 3244337)) (node (node (lf 3288473613) (lf 8855337967672552390696) (lf 3288473613) (lf 3288473613)) (node (lf 114912455598217) (lf 97860561862706) (lf 114912455598217) (lf 114912455598217)) (lf 69826572574799) (lf 3211625)) (node (node (lf 1026915284316102788) (lf 112156629106742) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 53331750395921) (lf 139104664576213) (lf 6442827811)) (node (node (lf 26941189316623) (lf 8560027915313891016712) (lf 26941189316623) (lf 26941189316623)) (lf 6510321749) (lf 14093884496544365527102) (lf 918826688060915736))) (node (node (node (lf 5033271307) (lf 1144024264971190296) (lf 5033271307) (lf 5033271307)) (node (lf 94905178124558541550665754) (lf 1071947978161651750) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 132506789388489) (lf 3440955)) (node (node (lf 3422724115) (lf 11543511098) (lf 3422724115) (lf 3422724115)) (node (lf 1679437) (lf 140751447654456) (lf 1679437) (lf 1679437)) (lf 1974385) (lf 3178869)) (node (node (lf 57727112241189) (lf 927851487286640712) (lf 57727112241189) (lf 57727112241189)) (lf 1080978823360118928) (lf 8523817079) (lf 138551552344160)) (node (node (lf 11216124826914795094032) (lf 1062924286098374664) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 6510288977) (lf 141304358904001) (lf 11543511064)))) (node (node (node (node (lf 1138821) (lf 900818886352863256) (lf 1138821) (lf 1138821)) (node (lf 64325524299827) (lf 8781397854696597929998) (lf 64325524299827) (lf 64325524299827)) (lf 7852597349) (lf 3195149)) (node (node (lf 112711552868493) (lf 136347495694360) (lf 112711552868493) (lf 112711552868493)) (node (lf 1614019) (lf 1062942977796046890) (lf 1614019) (lf 1614019)) (lf 15906726059) (lf 3359055)) (node (node (lf 499733) (lf 6442926126) (lf 499733) (lf 499733)) (node (lf 8707854109071898132620) (lf 140753461166140) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507192074449) (lf 3383707)) (node (node (lf 1044928033423917192) (lf 1144027563506270286) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 974931) (lf 8523833403) (lf 864783497095872528))) (node (node (node (lf 10000375941) (lf 131948911968280) (lf 10000375941) (lf 10000375941)) (node (lf 134152566751396) (lf 140747420925972) (lf 134152566751396) (lf 134152566751396)) (lf 15369543845) (lf 3211559)) (node (node (lf 9346855575561) (lf 864790095776350248) (lf 9346855575561) (lf 9346855575561)) (node (lf 6912811079) (lf 1071961172301299760) (lf 6912811079) (lf 6912811079)) (lf 139104396091621) (lf 3318163)) (node (node (lf 10773348927599102173218) (lf 1116998272784728116) (lf 10773348927599102173218) (lf 10773348927599102173218)) (lf 44535523156041) (lf 68727597867109) (lf 112163272884248)) (node (node (lf 130303739125901) (lf 17180647484) (lf 130303739125901) (lf 130303739125901)) (lf 680011) (lf 141304224768237) (lf 1080969473349779472))) (node (node (node (lf 79791760605869320014209030) (lf 113262583201816) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 66524279136281) (lf 1098968476816965668) (lf 66524279136281) (lf 66524279136281)) (lf 66528037642281) (lf 3195187)) (node (node (lf 44533509398537) (lf 1080956277062631464) (lf 44533509398537) (lf 44533509398537)) (node (lf 114362699776136) (lf 1062947375842558002) (lf 114362699776136) (lf 114362699776136)) (lf 110620845065368920025317422) (lf 3178861)) (node (node (lf 88858040197222780681601030) (lf 138546787385398) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 62127843385361) (lf 139104933028021) (lf 13087014966)) (node (node (lf 61026049810471) (lf 7674593206973476683784) (lf 61026049810471) (lf 61026049810471)) (lf 6241820749) (lf 141304358985919) (lf 1080956277062172696))) (node (node (node (lf 9597722763) (lf 1080976068271767576) (lf 9597722763) (lf 9597722763)) (node (lf 8389107771) (lf 855775192826708006) (lf 8389107771) (lf 8389107771)) (lf 136905372803241) (lf 3326269)) (node (node (lf 3556974613) (lf 109962706288712) (lf 3556974613) (lf 3556974613)) (node (lf 44535388872717) (lf 1071986461069115448) (lf 44535388872717) (lf 44535388872717)) (lf 62129856913489) (lf 3375481)) (node (node (lf 31338833174537) (lf 112163071721548) (lf 31338833174537) (lf 31338833174537)) (lf 679955) (lf 2039929) (lf 756683904919994384)) (node (node (lf 32439284424723) (lf 8560226073697495678984) (lf 32439284424723) (lf 32439284424723)) (lf 876647) (lf 141303956250817) (lf 139649520484376)))) (node (node (node (node (lf 872488965) (lf 98962489376792) (lf 872488965) (lf 872488965)) (node (lf 64325524332597) (lf 140747018207246) (lf 64325524332597) (lf 64325524332597)) (lf 7315693605) (lf 3424531)) (node (node (lf 918828891447050372) (lf 1135039055815114776) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 46734412128261) (lf 1071954575231434800) (lf 46734412128261) (lf 46734412128261)) (lf 15772246187) (lf 3375445)) (node (node (lf 12819062927) (lf 112156629106734) (lf 12819062927) (lf 12819062927)) (node (lf 61028331806735) (lf 8781713133058793504830) (lf 61028331806735) (lf 61028331806735)) (lf 1153054011731837160) (lf 3506559)) (node (node (lf 32438747488267) (lf 1144030862041153620) (lf 32438747488267) (lf 32438747488267)) (lf 6510288981) (lf 16980599027) (lf 94567664042000))) (node (node (node (lf 13221666949) (lf 12885377048) (lf 13221666949) (lf 13221666949)) (node (lf 31339772796967) (lf 747687701318516772) (lf 31339772796967) (lf 31339772796967)) (lf 7047274535) (lf 3162411)) (node (node (lf 1140973577) (lf 105564390998056) (lf 1140973577) (lf 1140973577)) (node (lf 57729259986953) (lf 140751447654448) (lf 57729259986953) (lf 57729259986953)) (lf 132507057627309) (lf 3473761)) (node (node (lf 95119098552453) (lf 1116991671688233012) (lf 95119098552453) (lf 95119098552453)) (lf 53331750412361) (lf 68727329300565) (lf 131954482479128)) (node (node (lf 1062944631225090188) (lf 7674476113383164837896) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 104576584825608356753915930) (lf 1153060609606975724) (lf 1116971880478933008))) (node (node (node (lf 110512261111941) (lf 136352327729176) (lf 110512261111941) (lf 110512261111941)) (node (lf 11511025036863824265240) (lf 1098968476816998436) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 108807751488355205487591464) (lf 3359031)) (node (node (lf 114908697059465) (lf 98967589650478) (lf 114908697059465) (lf 114908697059465)) (node (lf 1663051) (lf 1153049059901898802) (lf 1663051) (lf 1663051)) (lf 140203907735759) (lf 3342701)) (node (node (lf 1376423) (lf 112156629106746) (lf 1376423) (lf 1376423)) (lf 114912858284177) (lf 139104664461525) (lf 13087801440)) (node (node (lf 91277957943850287122169870) (lf 140746615554056) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 761933) (lf 140754603163838) (lf 11543101464))) (node (node (node (lf 10403045515) (lf 954876376337989656) (lf 10403045515) (lf 10403045515)) (node (lf 34638576148527) (lf 882796790993616934) (lf 34638576148527) (lf 34638576148527)) (lf 9150666052579048063144) (lf 3195205)) (node (node (lf 12080816260) (lf 131952938975328) (lf 12080816260) (lf 12080816260)) (node (lf 100344237589254090412032012) (lf 140750239547452) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 62129722695729) (lf 3473785)) (node (node (lf 57727649128485) (lf 116561118232660) (lf 57727649128485) (lf 57727649128485)) (lf 102762974726248130400632900) (lf 13872496543863466033208) (lf 79168461275152)) (node (node (lf 92487031301390908245950482) (lf 1153035862943596552) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 1892581) (lf 1157564758855909568) (lf 12885278744)))) (node (node (node (node (lf 2483134469) (lf 1144013269854748696) (lf 2483134469) (lf 2483134469)) (node (lf 33538661720085) (lf 1062927584633257998) (lf 33538661720085) (lf 33538661720085)) (lf 16443580645) (lf 3391773)) (node (node (lf 9961448974183116652550) (lf 1144052852273938456) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 125907840344261) (lf 130849266139184) (lf 125907840344261) (lf 125907840344261)) (lf 68727060930661) (lf 3490133)) (node (node (lf 794649) (lf 139646433230894) (lf 794649) (lf 794649)) (node (lf 100949364644900102929432590) (lf 8781695128555888640080) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 1153054011597586640) (lf 13087637528)) (node (node (lf 10994736874783047434250) (lf 1135043453861691488) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 6510288969) (lf 2072701) (lf 79171280027664))) (node (node (node (lf 2617319431) (lf 116553870163992) (lf 2617319431) (lf 2617319431)) (node (lf 11437512784544570728498) (lf 90163980402724) (lf 11437512784544570728498) (lf 11437512784544570728498)) (lf 16040927463) (lf 3326251)) (node (node (lf 44533509398543) (lf 105564391342120) (lf 44533509398543) (lf 44533509398543)) (node (lf 57729796874249) (lf 1071986461069115440) (lf 57729796874249) (lf 57729796874249)) (lf 9298240007368016167116) (lf 3228003)) (node (node (lf 99517413499013) (lf 138546787074102) (lf 99517413499013) (lf 99517413499013)) (lf 62127843434513) (lf 112434528969722038816768052) (lf 139646432993304)) (node (node (lf 26941189349415) (lf 7674512142180183867400) (lf 26941189349415) (lf 26941189349415)) (lf 2056395) (lf 1153060609204256988) (lf 92362064068632))) (node (node (node (lf 900812294115631236) (lf 954873077803057176) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 33539064487979) (lf 8781415882289246978086) (lf 33539064487979) (lf 33539064487979)) (lf 136904835915977) (lf 3178809)) (node (node (lf 936828446616682632) (lf 11543511086) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 15772262603) (lf 130849266171960) (lf 15772262603) (lf 15772262603)) (lf 1080995317913796814) (lf 3441009)) (node (node (lf 1384489) (lf 138546787385402) (lf 1384489) (lf 1384489)) (lf 132505178579089) (lf 9298276040563618382004) (lf 113262784675918)) (node (node (lf 62125695688721) (lf 1044909887320424456) (lf 62125695688721) (lf 62125695688721)) (lf 16980353229) (lf 141304359002353) (lf 12886310936))) (node (node (node (lf 13624500363) (lf 1135020364117164056) (lf 13624500363) (lf 13624500363)) (node (lf 17114341567) (lf 140748628918310) (lf 17114341567) (lf 17114341567)) (lf 9150666052578913616040) (lf 3342661)) (node (node (lf 3825410069) (lf 98959670804526) (lf 3825410069) (lf 3825410069)) (node (lf 130306155323589) (lf 1071971067906097212) (lf 130306155323589) (lf 130306155323589)) (lf 13577312605488510992432) (lf 3375485)) (node (node (lf 57728186064937) (lf 139650862661728) (lf 57728186064937) (lf 57728186064937)) (lf 134155184283844) (lf 140754200461544) (lf 918813493921251344)) (node (node (lf 1982643) (lf 7674485122781442850828) (lf 1982643) (lf 1982643)) (lf 1925351) (lf 3252619) (lf 6442827800))))) (node (node (node (node (node (lf 90117) (lf 98959670804504) (lf 90117) (lf 90117)) (node (lf 64325255864371) (lf 1153052355886694412) (lf 64325255864371) (lf 64325255864371)) (lf 1990851) (lf 3227913)) (node (node (lf 112709673787531) (lf 1135023662652096536) (lf 112709673787531) (lf 112709673787531)) (node (lf 2097345) (lf 8781451913285289263146) (lf 2097345) (lf 2097345)) (lf 7449960491) (lf 3244363)) (node (node (lf 3959644179) (lf 1080962874132037678) (lf 3959644179) (lf 3959644179)) (node (lf 8707854109071898132676) (lf 1071986461069115452) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 141303419363565) (lf 3506557)) (node (node (lf 128104447385737) (lf 1135019264605683788) (lf 128104447385737) (lf 128104447385737)) (lf 729159) (lf 2056315) (lf 1116971880478343184))) (node (node (node (lf 10000343173) (lf 113254932594712) (lf 10000343173) (lf 10000343173)) (node (lf 134702322573477) (lf 1153019371074240532) (lf 134702322573477) (lf 134702322573477)) (lf 15906676901) (lf 3309861)) (node (node (lf 13892706443) (lf 105564390932520) (lf 13892706443) (lf 13892706443)) (node (lf 8412670170696942895236) (lf 17180360752) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13429788191944845590604) (lf 3391835)) (node (node (lf 352291) (lf 98962489425972) (lf 352291) (lf 352291)) (node (lf 130855844044942) (lf 1153052362329145452) (lf 130855844044942) (lf 130855844044942)) (lf 68727597867123) (lf 12885188632)) (node (node (lf 15704875146) (lf 107757710114876) (lf 15704875146) (lf 15704875146)) (lf 8120901657) (lf 14020088513050675216444) (lf 918839886764146704))) (node (node (node (lf 40134926082057) (lf 139646432919576) (lf 40134926082057) (lf 40134926082057)) (node (lf 66524279136309) (lf 9002812838871671652388) (lf 66524279136309) (lf 66524279136309)) (lf 66528037642343) (lf 3309873)) (node (node (lf 5435957261) (lf 918826689403387944) (lf 5435957261) (lf 5435957261)) (node (lf 128106595131529) (lf 1098976173398360114) (lf 128106595131529) (lf 128106595131529)) (lf 69826572574767) (lf 3228009)) (node (node (lf 1026919682362613892) (lf 116554675683382) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 62127843418129) (lf 139104664576181) (lf 6442999854)) (node (node (lf 61026184060967) (lf 1153011673687425032) (lf 61026184060967) (lf 61026184060967)) (lf 6510321741) (lf 14093884494345342271550) (lf 927833887449874456))) (node (node (node (lf 2885804043) (lf 927853678659469336) (lf 2885804043) (lf 2885804043)) (node (lf 94905178124558541550600218) (lf 140748628820006) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 132506789388457) (lf 3506491)) (node (node (lf 10109185075051814354963) (lf 131952938975290) (lf 10109185075051814354963) (lf 10109185075051814354963)) (node (lf 44535388921925) (lf 1062977062656868408) (lf 44535388921925) (lf 44535388921925)) (lf 62129856946281) (lf 3277173)) (node (node (lf 31339370061863) (lf 109964048465992) (lf 31339370061863) (lf 31339370061863)) (lf 1080978823360086160) (lf 8121147447) (lf 139646433230883)) (node (node (lf 1369155862660448272) (lf 140746615652360) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 12986944728738600517712) (lf 141304224751857) (lf 131952938975256)))) (node (node (node (node (lf 1597573) (lf 918833285130780696) (lf 1597573) (lf 1597573)) (node (lf 64324987412517) (lf 765690006005432334) (lf 64324987412517) (lf 64324987412517)) (lf 7047258181) (lf 3162383)) (node (node (lf 774698310208405636) (lf 138546787385368) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1663171) (lf 1071950177185005610) (lf 1663171) (lf 1663171)) (lf 16846282987) (lf 3408207)) (node (node (lf 499725) (lf 12885688366) (lf 499725) (lf 499725)) (node (lf 8707854107422429315212) (lf 140753863868476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 141303419363537) (lf 3408255)) (node (node (lf 127554691580040) (lf 1080980466318442580) (lf 127554691580040) (lf 127554691580040)) (lf 974943) (lf 8255332411) (lf 756683908678221840))) (node (node (node (lf 11074117765) (lf 136347495350296) (lf 11074117765) (lf 11074117765)) (node (lf 134152566751380) (lf 1062930883168141332) (lf 134152566751380) (lf 134152566751380)) (lf 1892455) (lf 3227943)) (node (node (lf 1140973581) (lf 810740298346299432) (lf 1140973581) (lf 1140973581)) (node (lf 6912860231) (lf 1044949469739221040) (lf 6912860231) (lf 6912860231)) (lf 132507057823917) (lf 3375457)) (node (node (lf 10773348921001831055364) (lf 900818887963639860) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 53331750412365) (lf 68727597867093) (lf 113262784528408)) (node (node (lf 130303739076749) (lf 1071986461069115487) (lf 130303739076749) (lf 130303739076749)) (lf 1007699) (lf 139105067245805) (lf 8855364976076177129488))) (node (node (node (lf 79791760605869320014209028) (lf 116561118134296) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 66524279119913) (lf 140748494667812) (lf 66524279119913) (lf 66524279119913)) (lf 62129453998121) (lf 3227955)) (node (node (lf 5436219409) (lf 1116985074618466344) (lf 5436219409) (lf 5436219409)) (node (lf 127556839309448) (lf 1071954575231516722) (lf 127556839309448) (lf 127556839309448)) (lf 140203907735787) (lf 3195245)) (node (node (lf 88859811120685952419553314) (lf 139646433230902) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (lf 62128917192721) (lf 136905641205973) (lf 13087014970)) (node (node (lf 61026049810447) (lf 8560036922513145774088) (lf 61026049810447) (lf 61026049810447)) (lf 8389369941) (lf 141304358887615) (lf 1116985074618007576))) (node (node (node (lf 10403029131) (lf 1117004865827602456) (lf 10403029131) (lf 10403029131)) (node (lf 8389107765) (lf 1044926379994841126) (lf 8389107765) (lf 8389107765)) (lf 132506789159081) (lf 3350935)) (node (node (lf 5704458261) (lf 112161729544268) (lf 5704458261) (lf 5704458261)) (node (lf 59928820162573) (lf 140753461166136) (lf 59928820162573) (lf 59928820162573)) (lf 62129856913457) (lf 3408249)) (node (node (lf 57727112241161) (lf 1080976073640771660) (lf 57727112241161) (lf 57727112241161)) (lf 1744981) (lf 66528306077753) (lf 94567663861776)) (node (node (lf 63225878470707) (lf 8707800026287440527368) (lf 63225878470707) (lf 63225878470707)) (lf 942183) (lf 1157564759124410608) (lf 98959536537624)))) (node (node (node (node (lf 1409359877) (lf 1080962874132037656) (lf 1409359877) (lf 1409359877)) (node (lf 31339638464533) (lf 8781451897892126474254) (lf 31339638464533) (lf 31339638464533)) (lf 7852564517) (lf 3408153)) (node (node (lf 1171471) (lf 1144046255204073496) (lf 1171471) (lf 1171471)) (node (lf 97926681079912863791333380) (lf 4026990640) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1941613) (lf 3391829)) (node (node (lf 1564815) (lf 131948912312366) (lf 1564815) (lf 1564815)) (node (lf 100949364644900102929465414) (lf 1153035866970128452) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1085498367919587536) (lf 3539327)) (node (node (lf 58827831894059) (lf 9372081013107238862932) (lf 58827831894059) (lf 58827831894059)) (lf 5973385289) (lf 16980599019) (lf 94567664451600))) (node (node (node (lf 13221798021) (lf 109955995090968) (lf 13221798021) (lf 13221798021)) (node (lf 34638441930791) (lf 747687702123823140) (lf 34638441930791) (lf 34638441930791)) (lf 7449927719) (lf 3195179)) (node (node (lf 26939175854089) (lf 92365419626536) (lf 26939175854089) (lf 26939175854089)) (node (lf 57729796874309) (lf 1062977062656868400) (lf 57729796874309) (lf 57729796874309)) (lf 139104127590573) (lf 3490145)) (node (node (lf 125905692598437) (lf 1135006070466150452) (lf 125905692598437) (lf 125905692598437)) (lf 62127843434569) (lf 68727329300533) (lf 136352529055768)) (node (node (lf 129753983303820) (lf 639585917098639368) (lf 129753983303820) (lf 129753983303820)) (lf 1810635) (lf 1153060609606975708) (lf 1134986279256850448))) (node (node (node (lf 110512261177481) (lf 138551351017496) (lf 110512261177481) (lf 110512261177481)) (node (lf 11511308765289750364184) (lf 140748494700580) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 108807751488355205353373736) (lf 3408183)) (node (node (lf 114908697043081) (lf 11543167022) (lf 114908697043081) (lf 114908697043081)) (node (lf 5302231115) (lf 8781713126461723738162) (lf 5302231115) (lf 5302231115)) (lf 140203773485263) (lf 3162479)) (node (node (lf 15436415143) (lf 116554675683386) (lf 15436415143) (lf 15436415143)) (lf 132505178595473) (lf 139104664461493) (lf 131954483134576)) (node (node (lf 91277957943850287122137102) (lf 7674647250169005228040) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1024093) (lf 140754603065534) (lf 98967589650456))) (node (node (node (lf 11476787339) (lf 113256140750872) (lf 11476787339) (lf 11476787339)) (node (lf 69823216705591) (lf 1044926379994873894) (lf 69823216705591) (lf 69823216705591)) (lf 8855486620552901755048) (lf 3227973)) (node (node (lf 14228299908) (lf 136350985551968) (lf 14228299908) (lf 14228299908)) (node (lf 100344827885064449117683724) (lf 1062957271447273532) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 62129722499121) (lf 3506553)) (node (node (lf 31338833158153) (lf 131954281152608) (lf 31338833158153) (lf 31338833158153)) (lf 102762089264516544363790356) (lf 13872496543862660726840) (lf 79168729710608)) (node (node (lf 1474739) (lf 1153049057083326472) (lf 1474739) (lf 1474739)) (lf 1925349) (lf 1157563659344281792) (lf 109955994992664)))) (node (node (node (node (lf 4630618117) (lf 3892756504) (lf 4630618117) (lf 4630618117)) (node (lf 64325524299813) (lf 1071934784022216718) (lf 64325524299813) (lf 64325524299813)) (lf 15638241477) (lf 3490077)) (node (node (lf 81605370723237347941498886) (lf 105564660367400) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 117111478853765) (lf 17180327984) (lf 117111478853765) (lf 117111478853765)) (lf 62129722662989) (lf 3359063)) (node (node (lf 794641) (lf 98959939256372) (lf 794641) (lf 794641)) (node (lf 131405666967695) (lf 8781713142954398154832) (lf 131405666967695) (lf 131405666967695)) (lf 16846332147) (lf 13086605336)) (node (node (lf 11544125578) (lf 1144050653250650208) (lf 11544125578) (lf 11544125578)) (lf 8120967257) (lf 68727732084845) (lf 810727104206766096))) (node (node (node (lf 2617368583) (lf 6442926104) (lf 2617368583) (lf 2617368583)) (node (lf 11437512784544570728486) (lf 1071946878650023972) (lf 11437512784544570728486) (lf 11437512784544570728486)) (lf 15638257831) (lf 3457327)) (node (node (lf 1140957193) (lf 1080969474960392232) (lf 1140957193) (lf 1140957193)) (node (lf 99135754527527676485877828) (lf 140753326932016) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 9298240007368016167084) (lf 3309923)) (node (node (lf 125906229502117) (lf 12885688374) (lf 125906229502117) (lf 125906229502117)) (lf 53331750395977) (lf 139104933028083) (lf 139651063988248)) (node (node (lf 26941189349391) (lf 6125057697579801018376) (lf 26941189349391) (lf 26941189349391)) (lf 1663131) (lf 2089087) (lf 810740295393411096))) (node (node (node (lf 109962438189188) (lf 109957605818392) (lf 109962438189188) (lf 109962438189188)) (node (lf 67624059232307) (lf 801731996492890150) (lf 67624059232307) (lf 67624059232307)) (lf 136904835915945) (lf 3211577)) (node (node (lf 114358941237388) (lf 131952938975278) (lf 114358941237388) (lf 114358941237388)) (node (lf 13758980235) (lf 134148203708472) (lf 13758980235) (lf 13758980235)) (lf 1144046262788374734) (lf 3457393)) (node (node (lf 26940786663461) (lf 139646433230906) (lf 26940786663461) (lf 26940786663461)) (lf 132505178546321) (lf 9150688575524852891828) (lf 116561319559252)) (node (node (lf 1369121227842846736) (lf 140746615619592) (lf 1369121227842846736) (lf 1369121227842846736)) (lf 794719) (lf 141304359002305) (lf 109962706092056))) (node (node (node (lf 7453250302387237781643) (lf 1144027563506122776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 17047224511) (lf 8781505954281794551846) (lf 17047224511) (lf 17047224511)) (lf 1925227) (lf 3375433)) (node (node (lf 31337759285257) (lf 98959939239982) (lf 31337759285257) (lf 31337759285257)) (node (lf 114912724033677) (lf 140751447654460) (lf 114912724033677) (lf 114912724033677)) (lf 13577312605488510795824) (lf 3391869)) (node (node (lf 57727649128457) (lf 1117024661869101168) (lf 57727649128457) (lf 57727649128457)) (lf 120960574849172) (lf 140754200461544) (lf 927820693310210064)) (node (node (lf 1482805) (lf 7010510422517748121612) (lf 1482805) (lf 1482805)) (lf 1990887) (lf 3293443) (lf 131948911902744))))) (node (node (node (node (node (lf 90119) (lf 98959939239960) (lf 90119) (lf 90119)) (node (lf 33538661834789) (lf 747675607227482126) (lf 33538661834789) (lf 33538661834789)) (lf 1089999768121016514) (lf 3293449)) (node (node (lf 95117487743109) (lf 1144030862041055256) (lf 95117487743109) (lf 95117487743109)) (node (lf 565315) (lf 93462515351594) (lf 565315) (lf 565315)) (lf 16040960235) (lf 3391821)) (node (node (lf 1269899) (lf 1135006070465789998) (lf 1269899) (lf 1269899)) (node (lf 8117504253868195217548) (lf 1099008059235991612) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192107217) (lf 3539325)) (node (node (lf 92919873962120) (lf 1144026463994642508) (lf 92919873962120) (lf 92919873962120)) (lf 974937) (lf 8523849851) (lf 1134986279256260624))) (node (node (node (lf 11074084997) (lf 116553870131224) (lf 11074084997) (lf 11074084997)) (node (lf 134702322458773) (lf 81367887446036) (lf 134702322458773) (lf 134702322458773)) (lf 16443547845) (lf 3326245)) (node (node (lf 113259362508938) (lf 92365419561000) (lf 113259362508938) (lf 113259362508938)) (node (lf 8412670172895966150788) (lf 1044939574134423600) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139104127639725) (lf 3440987)) (node (node (lf 417827) (lf 105565196648500) (lf 417827) (lf 417827)) (lf 130855776895118) (lf 66528306159701) (lf 12885450776)) (node (node (lf 95119232770189) (lf 129749620514876) (lf 95119232770189) (lf 95119232770189)) (lf 761931) (lf 14020088513050138345532) (lf 927847086018904080))) (node (node (node (lf 79790579942186610048679940) (lf 109964048269336) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 31339772715033) (lf 90163980468260) (lf 31339772715033) (lf 31339772715033)) (lf 66528037642341) (lf 3326257)) (node (node (lf 44533509398541) (lf 927833888658145320) (lf 44533509398541) (lf 44533509398541)) (node (lf 128107132035209) (lf 140749434191922) (lf 128107132035209) (lf 128107132035209)) (lf 62129856700463) (lf 3309929)) (node (node (lf 1368103) (lf 131948912312374) (lf 1368103) (lf 1368103)) (lf 62128917192777) (lf 139104933028069) (lf 13087014958)) (node (node (lf 61026184060943) (lf 747672308155727880) (lf 61026184060943) (lf 61026184060943)) (lf 8389402717) (lf 115457101795695841518534718) (lf 954855485616750616))) (node (node (node (lf 2885902347) (lf 954875276826345496) (lf 2885902347) (lf 2885902347)) (node (lf 4094124085) (lf 8781451911086266007590) (lf 4094124085) (lf 4094124085)) (lf 136904835899561) (lf 3522875)) (node (node (lf 1220629) (lf 139649520484410) (lf 1220629) (lf 1220629)) (node (lf 59928820162635) (lf 1071984262045827128) (lf 59928820162635) (lf 59928820162635)) (lf 62129856946257) (lf 3342709)) (node (node (lf 26940786663433) (lf 1080973874617516104) (lf 26940786663433) (lf 26940786663433)) (lf 1080978823225868432) (lf 8523800631) (lf 139646433230915)) (node (node (lf 1466419) (lf 7674701293364533772296) (lf 1466419) (lf 1466419)) (lf 843877) (lf 141304224751809) (lf 136350985551896)))) (node (node (node (node (lf 1597579) (lf 927840484519739416) (lf 1597579) (lf 1597579)) (node (lf 33538930286629) (lf 78069352497166) (lf 33538930286629) (lf 33538930286629)) (lf 7047258149) (lf 3244303)) (node (node (lf 918813498284261508) (lf 139646433230872) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1613893) (lf 140748897353770) (lf 1613893) (lf 1613893)) (lf 16040943819) (lf 3457359)) (node (node (lf 4093812749) (lf 131954281152558) (lf 4093812749) (lf 4093812749)) (node (lf 8707854109071898083468) (lf 8707908142365311565886) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 141303419347177) (lf 3441023)) (node (node (lf 127554691563656) (lf 1117009263874277460) (lf 127554691563656) (lf 127554691563656)) (lf 974919) (lf 8255266875) (lf 8855193839290336739344))) (node (node (node (lf 13221601413) (lf 138546787041304) (lf 13221601413) (lf 13221601413)) (node (lf 134152566636692) (lf 140747420958740) (lf 134152566636692) (lf 134152566636692)) (lf 7449944167) (lf 3309863)) (node (node (lf 26939175854093) (lf 8855247895680004816936) (lf 26939175854093) (lf 26939175854093)) (node (lf 5302181895) (lf 1062963868517138480) (lf 5302181895) (lf 5302181895)) (lf 139104396091597) (lf 3408225)) (node (node (lf 88255274414891845003001860) (lf 954862083492184116) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 62127843434573) (lf 68727597867061) (lf 116561319460888)) (node (node (lf 95119165653132) (lf 5239505895649074839560) (lf 95119165653132) (lf 95119165653132)) (lf 1007691) (lf 141304224719085) (lf 954842292282884112))) (node (node (node (lf 92918464454789) (lf 12885688344) (lf 92918464454789) (lf 92918464454789)) (node (lf 66524279119897) (lf 1044925280483246116) (lf 66524279119897) (lf 66524279119897)) (lf 108807751488355205487820840) (lf 3424565)) (node (node (lf 79724190736521) (lf 1134999473396383784) (lf 79724190736521) (lf 79724190736521)) (node (lf 127557309112456) (lf 1098976173398392882) (lf 127557309112456) (lf 127557309112456)) (lf 140203907735783) (lf 3244397)) (node (node (lf 88859811084653856798556166) (lf 12885688378) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 114912858317001) (lf 136905641205941) (lf 12885688355)) (node (node (lf 61026049777679) (lf 7674611221371986198536) (lf 61026049777679) (lf 61026049777679)) (lf 761941) (lf 140204578824383) (lf 1134999473395925016))) (node (node (node (lf 11476770955) (lf 1135019264605519896) (lf 11476770955) (lf 11476770955)) (node (lf 1423205656064114740) (lf 140748628885542) (lf 1423205656064114740) (lf 1423205656064114740)) (lf 136904835670185) (lf 3547567)) (node (node (lf 5704687637) (lf 113261241172046) (lf 5704687637) (lf 5704687637)) (node (lf 59928551661581) (lf 1062953972912341052) (lf 59928551661581) (lf 59928551661581)) (lf 62129856716849) (lf 3424633)) (node (node (lf 31339370061861) (lf 113262583349326) (lf 31339370061861) (lf 31339370061861)) (lf 64327403610181) (lf 13872496543863466164312) (lf 79167924404240)) (node (node (lf 92484965266054652776169490) (lf 8781587002582412951560) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 942187) (lf 1157564759124410560) (lf 3624255512)))) (node (node (node (node (lf 2483101701) (lf 1116991671687872536) (lf 2483101701) (lf 2483101701)) (node (lf 64325255864357) (lf 78069352562702) (lf 64325255864357) (lf 64325255864357)) (lf 6778560549) (lf 3424537)) (node (node (lf 43433863553039) (lf 1135043453861691416) (lf 43433863553039) (lf 43433863553039)) (node (lf 97926681115943859833552900) (lf 127550328602672) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (lf 68727060930667) (lf 3424597)) (node (node (lf 12751945870) (lf 136347495694382) (lf 12751945870) (lf 12751945870)) (node (lf 100948774286038799349235726) (lf 1153049061109858372) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1153054011731837136) (lf 107212047581200)) (node (node (lf 10994520702000933650442) (lf 1135039055815114848) (lf 10994520702000933650442) (lf 10994520702000933650442)) (lf 8120901717) (lf 17114816755) (lf 810727101253926928))) (node (node (node (lf 7231862348606289805445) (lf 112155286781976) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 65424767508519) (lf 8560036937906308562980) (lf 65424767508519) (lf 65424767508519)) (lf 7986798631) (lf 3244331)) (node (node (lf 44531361898505) (lf 92365419659304) (lf 44531361898505) (lf 44531361898505)) (node (lf 44535120437257) (lf 1071984262045827120) (lf 44535120437257) (lf 44535120437257)) (lf 130307497500845) (lf 3514795)) (node (node (lf 99517145063557) (lf 1144013269855109172) (lf 99517145063557) (lf 99517145063557)) (lf 44535523123217) (lf 68727329169461) (lf 138551552344088)) (node (node (lf 1062944631225090188) (lf 7674485120582419595272) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 2056413) (lf 1153060609606910172) (lf 1143993478645809168))) (node (node (node (lf 92368641532036) (lf 139650862661656) (lf 92368641532036) (lf 92368641532036)) (node (lf 11511308765289616048152) (lf 765703199339659302) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 136905372803303) (lf 3424567)) (node (node (lf 79724123619464) (lf 11543199790) (lf 79724123619464) (lf 79724123619464)) (node (lf 99740291179273090748661770) (lf 104457765879864) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203773452495) (lf 3285391)) (node (node (lf 15436415143) (lf 131948912312378) (lf 15436415143) (lf 15436415143)) (lf 132505178579145) (lf 139104664330421) (lf 109964249792584)) (node (node (lf 91277957943849737030778894) (lf 74770817679368) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (lf 14832804045) (lf 140204511707326) (lf 11543167000))) (node (node (node (lf 13624270987) (lf 1080977167783411736) (lf 13624270987) (lf 13624270987)) (node (lf 69823216705583) (lf 1062940778772791334) (lf 69823216705583) (lf 69823216705583)) (lf 9150634525732254580904) (lf 3260741)) (node (node (lf 14228553877) (lf 138550008840288) (lf 14228553877) (lf 14228553877)) (node (lf 100344827939109294114947084) (lf 140750642249788) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 62129454063665) (lf 3187075)) (node (node (lf 57727112224777) (lf 136352327729248) (lf 57727112224777) (lf 57727112224777)) (lf 102762974726248130400632852) (lf 13872496542763149099064) (lf 105562780139536)) (node (node (lf 16241819827) (lf 639588116121894924) (lf 16241819827) (lf 16241819827)) (lf 1990885) (lf 3187075) (lf 113254932529176)))) (node (node (node (node (lf 2483200005) (lf 12885344280) (lf 2483200005) (lf 2483200005)) (node (lf 93089501971846011145191444) (lf 140747018305550) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 15638241445) (lf 3178789)) (node (node (lf 9731956875) (lf 94569275064360) (lf 9731956875) (lf 9731956875)) (node (lf 117111747289221) (lf 104457765879856) (lf 117111747289221) (lf 117111747289221)) (lf 68727060930637) (lf 3424599)) (node (node (lf 6509764625) (lf 105565196304436) (lf 6509764625) (lf 6509764625)) (node (lf 130855844045002) (lf 8781713156148537688168) (lf 130855844045002) (lf 130855844045002)) (lf 16443662515) (lf 107214463729688)) (node (node (lf 15704883371) (lf 1144052852273938528) (lf 15704883371) (lf 15704883371)) (lf 6510288921) (lf 68727329366077) (lf 79171280093200))) (node (node (node (lf 4765048839) (lf 131948912001048) (lf 4765048839) (lf 4765048839)) (node (lf 11437512784544503578662) (lf 140748494602276) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 16040911015) (lf 3178801)) (node (node (lf 26939175837705) (lf 1116998271979421736) (lf 26939175837705) (lf 26939175837705)) (node (lf 99135754527527676485877768) (lf 1099009158747635760) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 8855504637150434525356) (lf 3342691)) (node (node (lf 810742502202318980) (lf 136352327729206) (lf 810742502202318980) (lf 810742502202318980)) (lf 62127843418185) (lf 136905641320661) (lf 11543511075)) (node (node (lf 61026184060971) (lf 738665108900970504) (lf 61026184060971) (lf 61026184060971)) (lf 2056347) (lf 14093884496544902529118) (lf 92362869375000))) (node (node (node (lf 1006739467) (lf 1117002666804314136) (lf 1006739467) (lf 1006739467)) (node (lf 94902964506261946789871642) (lf 91263223595046) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 128108608430249) (lf 3359035)) (node (node (lf 114358941237384) (lf 98967590010932) (lf 114358941237384) (lf 114358941237384)) (node (lf 15772278987) (lf 17180360760) (lf 15772278987) (lf 15772278987)) (lf 1144046262788341966) (lf 3482023)) (node (node (lf 31338833174565) (lf 1144050653250650170) (lf 31338833174565) (lf 31338833174565)) (lf 1080978823360118984) (lf 9298262528114529304756) (lf 131954482479200)) (node (node (lf 1369155862660497448) (lf 936823494652952584) (lf 1369155862660497448) (lf 1369155862660497448)) (lf 778319) (lf 141304358969585) (lf 113261241024536))) (node (node (node (lf 1155085) (lf 116554675683352) (lf 1155085) (lf 1155085)) (node (lf 1581246) (lf 1153025969352065062) (lf 1581246) (lf 1581246)) (lf 7449976939) (lf 3408201)) (node (node (lf 3825410057) (lf 105565196288046) (lf 3825410057) (lf 3825410057)) (node (lf 130306960662733) (lf 1062977062656868412) (lf 130306960662733) (lf 130306960662733)) (lf 13577312605488242360368) (lf 3416479)) (node (node (lf 92919941079177) (lf 954873078608461896) (lf 92919941079177) (lf 92919941079177)) (lf 134155184283796) (lf 17181909236) (lf 954842291477086224)) (node (node (lf 33538930286643) (lf 936825693676109836) (lf 33538930286643) (lf 33538930286643)) (lf 1892547) (lf 3350935) (lf 136347495284760))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 105565196288024) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538661834773) (lf 747675607495917582) (lf 33538661834773) (lf 33538661834773)) (lf 7315726437) (lf 3326217)) (node (node (lf 112709673787525) (lf 131948912312344) (lf 112709673787525) (lf 112709673787525)) (node (lf 614467) (lf 1071950177184972842) (lf 614467) (lf 614467)) (lf 16846266603) (lf 3457357)) (node (node (lf 172045) (lf 6442893358) (lf 172045) (lf 172045)) (node (lf 8707800064226900869260) (lf 140753326932028) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 141303419363561) (lf 3359103)) (node (node (lf 127554691580068) (lf 1135020364117311566) (lf 127554691580068) (lf 127554691580068)) (lf 680007) (lf 8389615675) (lf 1143993478645219344))) (node (node (node (lf 13221568645) (lf 6442893336) (lf 13221568645) (lf 13221568645)) (node (lf 99517749035156) (lf 1098959680723943444) (lf 99517749035156) (lf 99517749035156)) (lf 16443547813) (lf 3162407)) (node (node (lf 1187857) (lf 1080956277062221864) (lf 1187857) (lf 1187857)) (node (lf 5302198343) (lf 1062953972912341040) (lf 5302198343) (lf 5302198343)) (lf 130307900154029) (lf 3490139)) (node (node (lf 10773132748219717271556) (lf 1080969475765698612) (lf 10773132748219717271556) (lf 10773132748219717271556)) (lf 1712209) (lf 68727329415221) (lf 13087801368)) (node (node (lf 130303739125925) (lf 17180549180) (lf 130303739125925) (lf 130303739125925)) (lf 1007709) (lf 14020088509751603462204) (lf 105562780729360))) (node (node (node (lf 79791760605864921497911300) (lf 112163071557656) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 66524279136297) (lf 1044925280483213348) (lf 66524279136297) (lf 66524279136297)) (lf 66528037642313) (lf 3162419)) (node (node (lf 3288473609) (lf 954855486422417448) (lf 3288473609) (lf 3288473609)) (node (lf 127557309112516) (lf 855781789896507442) (lf 127557309112516) (lf 127557309112516)) (lf 69826438094895) (lf 3342697)) (node (node (lf 30239724216359) (lf 136347495694390) (lf 30239724216359) (lf 30239724216359)) (lf 53331750363153) (lf 139104933028053) (lf 107214464090164)) (node (node (lf 25841409253391) (lf 747672308961034248) (lf 25841409253391) (lf 25841409253391)) (lf 794717) (lf 141304358985967) (lf 92365419511832))) (node (node (node (lf 5033517067) (lf 112156629106712) (lf 5033517067) (lf 5033517067)) (node (lf 68723570860085) (lf 91263492096038) (lf 68723570860085) (lf 68723570860085)) (lf 136905372803273) (lf 3178813)) (node (node (lf 5704425491) (lf 12886311008) (lf 5704425491) (lf 5704425491)) (node (lf 59928820162629) (lf 140753058463800) (lf 59928820162629) (lf 59928820162629)) (lf 62129856946225) (lf 3252619)) (node (node (lf 57727649128487) (lf 927853686309896268) (lf 57727649128487) (lf 57727649128487)) (lf 696403) (lf 7986798647) (lf 139651063988320)) (node (node (lf 32439284441139) (lf 7674728314962298044424) (lf 32439284441139) (lf 32439284441139)) (lf 876645) (lf 141304224686273) (lf 138550008840216)))) (node (node (node (node (lf 13020250244) (lf 954862082686615576) (lf 13020250244) (lf 13020250244)) (node (lf 33538930286613) (lf 936826793187737614) (lf 33538930286613) (lf 33538930286613)) (lf 7315693637) (lf 3293455)) (node (node (lf 7527046280383705464964) (lf 1117024657037197336) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 46734412161093) (lf 97860561813552) (lf 46734412161093) (lf 46734412161093)) (lf 16040943787) (lf 3490127)) (node (node (lf 10478164998019837231116) (lf 109957605818414) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 1695823) (lf 8781695118660283990078) (lf 1695823) (lf 1695823)) (lf 141303419314385) (lf 3473791)) (node (node (lf 1400875) (lf 1135023662652194900) (lf 1400875) (lf 1400875)) (lf 12618104422856315781190) (lf 17114833147) (lf 9150341744470226436112))) (node (node (node (lf 11074183301) (lf 139646432886808) (lf 11074183301) (lf 11074183301)) (node (lf 34638441930803) (lf 9002866873271107174420) (lf 34638441930803) (lf 34638441930803)) (lf 7047274567) (lf 3326247)) (node (node (lf 44531361898509) (lf 9297969753449839362088) (lf 44531361898509) (lf 44531361898509)) (node (lf 1646665) (lf 1071971067906097200) (lf 1646665) (lf 1646665)) (lf 139104396091565) (lf 3440993)) (node (node (lf 99517413531813) (lf 1080962874132398132) (lf 99517413531813) (lf 99517413531813)) (lf 44535523155985) (lf 66528305913909) (lf 13087014936)) (node (node (lf 129753983303844) (lf 630578717843881992) (lf 129753983303844) (lf 129753983303844)) (lf 1007643) (lf 141304224653533) (lf 1080943082923098128))) (node (node (node (lf 110510650499205) (lf 131954281152536) (lf 110510650499205) (lf 110510650499205)) (node (lf 66524279021593) (lf 1062939679261163556) (lf 66524279021593) (lf 66524279021593)) (lf 108807456308923179341512744) (lf 3506485)) (node (node (lf 114908697059469) (lf 1144006672785342504) (lf 114908697059469) (lf 114908697059469)) (node (lf 1044949476249731208) (lf 140749434224690) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 132507192058063) (lf 3309933)) (node (node (lf 88859811120682653817520134) (lf 138551351017530) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 114912858316945) (lf 136905641074869) (lf 12885688387)) (node (node (lf 91277957943850287122169894) (lf 936823494652854280) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8389369933) (lf 140754603163886) (lf 1144006672784883736))) (node (node (node (lf 13624254603) (lf 1144026463994478616) (lf 13624254603) (lf 13624254603)) (node (lf 1564735) (lf 855775192826740774) (lf 1564735) (lf 1564735)) (lf 9150666052579048063176) (lf 3178821)) (node (node (lf 117110136283269) (lf 116559776055380) (lf 117110136283269) (lf 117110136283269)) (node (lf 100344827939109294114947140) (lf 1071961172301299772) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 62129722695761) (lf 3449251)) (node (node (lf 26940786647049) (lf 1080977173152399438) (lf 26940786647049) (lf 26940786647049)) (lf 64327135043605) (lf 13872496543863466164280) (lf 810727101253746704)) (node (node (lf 92487031319406406334308386) (lf 9002947931467330224136) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (lf 106994141370981130044981282) (lf 1157564759124345024) (lf 3892690968)))) (node (node (node (node (lf 4630585349) (lf 1135006070465789976) (lf 4630585349) (lf 4630585349)) (node (lf 64325255864341) (lf 1071934784022183950) (lf 64325255864341) (lf 64325255864341)) (lf 15906709733) (lf 3490073)) (node (node (lf 43433863536651) (lf 1144050653250650136) (lf 43433863536651) (lf 43433863536651)) (node (lf 117111747322053) (lf 129749620293680) (lf 117111747322053) (lf 117111747322053)) (lf 62129722712141) (lf 3473749)) (node (node (lf 204817) (lf 138546787385390) (lf 204817) (lf 204817)) (node (lf 100949364644900102929465358) (lf 8707908152260916215888) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 1153054011731804368) (lf 107212048171024)) (node (node (lf 10994736881380318601250) (lf 1144046255204073568) (lf 10994736881380318601250) (lf 10994736881380318601250)) (lf 5973385241) (lf 17114816747) (lf 105562780319760))) (node (node (node (lf 1006706695) (lf 113254932627480) (lf 1006706695) (lf 1006706695)) (node (lf 11437260579666835947558) (lf 1153012775078117412) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6912794663) (lf 3309867)) (node (node (lf 3288473615) (lf 900825489865244712) (lf 3288473615) (lf 3288473615)) (node (lf 57729259970569) (lf 140753058463792) (lf 57729259970569) (lf 57729259970569)) (lf 139104127393965) (lf 3162467)) (node (node (lf 125906229469349) (lf 6442926134) (lf 125906229469349) (lf 125906229469349)) (lf 62128917192783) (lf 112434676557187077582389300) (lf 139646432731160)) (node (node (lf 129753983254668) (lf 666607515668217864) (lf 129753983254668) (lf 129753983254668)) (lf 1810587) (lf 1139548161054703836) (lf 94569274605592))) (node (node (node (lf 109960827576452) (lf 918844280247222296) (lf 109960827576452) (lf 109960827576452)) (node (lf 34638710399019) (lf 765703200144965670) (lf 34638710399019) (lf 34638710399019)) (lf 132506789404873) (lf 3522871)) (node (node (lf 936828446616682632) (lf 12886310958) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 13893214411) (lf 129749620326456) (lf 13893214411) (lf 13893214411)) (lf 1144046262788374758) (lf 3375473)) (node (node (lf 1884327) (lf 136347495694394) (lf 1884327) (lf 1884327)) (lf 114912724066449) (lf 9298276040563618513076) (lf 112163273048140)) (node (node (lf 62125695688745) (lf 936823494652919816) (lf 62125695688745) (lf 62125695688745)) (lf 16980353237) (lf 141304359002361) (lf 11543199768))) (node (node (node (lf 11476885643) (lf 1117005965339246616) (lf 11476885643) (lf 11476885643)) (node (lf 69823216672815) (lf 1071947978161750054) (lf 69823216672815) (lf 69823216672815)) (lf 9150666052579047833768) (lf 3293509)) (node (node (lf 1677893641) (lf 139649520484448) (lf 1677893641) (lf 1677893641)) (node (lf 100344827939109294114897932) (lf 1062963868517138492) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 13577312605488510992464) (lf 3219847)) (node (node (lf 31339370061833) (lf 138551351017568) (lf 31339370061833) (lf 31339370061833)) (lf 134704470204565) (lf 141303956283625) (lf 900799095143333904)) (node (node (lf 16241819827) (lf 639588116927201292) (lf 16241819827) (lf 16241819827)) (lf 1876163) (lf 3219847) (lf 116553870065688)))) (node (node (node (node (lf 4630814725) (lf 109955995058200) (lf 4630814725) (lf 4630814725)) (node (lf 93091568025198314593337364) (lf 747678905762365460) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 16443613413) (lf 3195173)) (node (node (lf 113809185431691) (lf 1080958479844114472) (lf 113809185431691) (lf 113809185431691)) (node (lf 8412670172896167502018) (lf 129749620326448) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 13429788193594314408036) (lf 3490135)) (node (node (lf 303139) (lf 98962489393204) (lf 303139) (lf 303139)) (node (lf 114363102478478) (lf 1153051262549065832) (lf 114363102478478) (lf 114363102478478)) (lf 137455330025650) (lf 13086670872)) (node (node (lf 128654404575370) (lf 5570527280) (lf 128654404575370) (lf 128654404575370)) (lf 8120901705) (lf 14020088513050675347548) (lf 79171280125968))) (node (node (node (lf 1122313) (lf 136347495383064) (lf 1122313) (lf 1122313)) (node (lf 31339772813353) (lf 801730897383931940) (lf 31339772813353) (lf 31339772813353)) (lf 130857454854310) (lf 3211569)) (node (node (lf 44531361882121) (lf 900812290893873192) (lf 44531361882121) (lf 44531361882121)) (node (lf 128107132035269) (lf 140753461166128) (lf 128107132035269) (lf 128107132035269)) (lf 1957999) (lf 3178857)) (node (node (lf 1026919682631073957) (lf 138551351017526) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 62128917192781) (lf 136905641320629) (lf 13087637600)) (node (node (lf 34637904994343) (lf 738665109706276872) (lf 34637904994343) (lf 34637904994343)) (lf 137453719077018) (lf 14093884496544902398014) (lf 105564390883352))) (node (node (node (lf 2885787659) (lf 1135017065582231576) (lf 2885787659) (lf 2885787659)) (node (lf 94905178124558541550665770) (lf 91263492030502) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 136905372803301) (lf 3391803)) (node (node (lf 114358941221000) (lf 11543511094) (lf 114358941221000) (lf 114358941221000)) (node (lf 13893197963) (lf 1044949469739221048) (lf 13893197963) (lf 13893197963)) (lf 1144045712696983758) (lf 3506545)) (node (node (lf 22542605918217) (lf 918844288031883336) (lf 22542605918217) (lf 22542605918217)) (lf 941365585509941392) (lf 9298276040562678857908) (lf 136352529055840)) (node (node (lf 11216124826914795094032) (lf 1044909887320457224) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 1040479) (lf 141304358969537) (lf 116559775957016))) (node (node (node (lf 9887797105876965343236) (lf 1080980466318344216) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 17181450430) (lf 1153035864956862502) (lf 17181450430) (lf 17181450430)) (lf 7315742795) (lf 3424585)) (node (node (lf 10330573028832560971784) (lf 918833285130780718) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 130306155323533) (lf 1071984262045827132) (lf 130306155323533) (lf 130306155323533)) (lf 13577312604388730732592) (lf 3441021)) (node (node (lf 128104447402149) (lf 1144024264971386952) (lf 128104447402149) (lf 128104447402149)) (lf 134154714382484) (lf 16712106216) (lf 79171279847440)) (node (node (lf 31339638579237) (lf 1062926485121630220) (lf 31339638579237) (lf 31339638579237)) (lf 1990891) (lf 3514795) (lf 138546786975768))))))
set_option maxRecDepth 524288 in
private def p19855 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x8c40a586290bee18cc32489dd04b207bc1f68196821b234c4eb864708f227244e68123027e056408689e50466052c31485f70c66140c5ad8b5e8a0704fc0ac8647139a048c4e4847911a6275c08689e50466052c31485f70c66189c2fa86bf0cce062c20e8b670bf2088c5ad89dd13de065c5b5826d07ce11ec28189ea8bf32d9c323847911a1043646b88d30dc6191c23c89c9139a04fc0ac8b67139e277446881350442088c4dc85f913d6120447e85f5021917e609f818b083a17e421c84850a02235c25d8903097a0f6444f85b29207173426b489f913e062a2fcc9ed139e191c23c813f11ae05644e689c911a6120c47e85f50c7a076c0538b670dc6234409a82211372022c2fc48fd8246189c318814d000a066246bc8d30c8e11e44e489cd024604fc0ac88d713da120c47e814d000a066431885f50c7a191c09f847902b2273c0ee81db164e06ac06089b091fb191c4e689ed0906048c09f8159139e189c31485f50bee18f4319819900be26c40d58b2703b9182637b860891af04fc0c5813f025e07d41ff889f13e1234e09f818b13ae191c23c89c907d210cc4f688d311ae08c411989d313ca240c31885f50c7a23f2481c13f025e191c4e6812316ce066402f81f513620ffc28e81ab13de27744f5889f0b3a0ed448248fd93ae272446b823313ca08c44e9813f11a604bc21989ed0856191c23c815916ce273c0ee84e111fa09e426b83ff03e9235e09f88d3025e191c23c8b6711f1234e46b864708f2234a46bc64708f2275c09f818b139210cc4f6823113a608cc4f281f907fe227c14188d6821b18f40ed80a7021a022c4d848d58c8e27340918b7716bd22be31a862b168d1b8e09f86e3025e191c23c89cd16ce22bc4e989dd04b223ea457c13f0dc604bc0f9479187fe135a371c64708f21b8c4da89cf016e03743c846e38c8e27345b388d100d226c44ee88d50dc5191e32389cf115e01b403989b101b226d40568791038a27b447fc48f033922be323819a8f2b02b40ed4647827e2d9c4e781a5025e26c44578073136a191c06c80ad13921e545a88156915f22bc4e481a307f2055a457c9d713ba069c09f812f026605140c584dd115d227e21c8507113d07be090823103dd22be09089cf13d604fc0ac8b6713da2c9c21981c303ba240c47e863d08d214542fa85e70c4e24140a5859d046227bc5b089d2915b189c37a88a98c7a076a450c4230975191e32381a513622d9c4e789b501b202b40e087948c8f2d9c4e78b4b11a1140e2cc84bb13e21384281850d13da27a42b58b488b732d8c0f045b18dea191a09fc13f13ad0ed62d883b50b710a9614482a4913f172c26b46e393a608845a746d5887211ca09fc13f1362042c4ee41ed887211c20a0c6d50dc504fe4ee813f13de2d9c0158141034a06ac4e68b7913d6048c2ce81ed0286227c4dc822113a609645af8b5904d9227e08489dc893f127c44dc1dd0c972e0c36541ed93d62d9c4e7841d027627a42788179115a22a40f688ae8283273c4ee813f13de050420e842313d227ac27881790b3a227c44d88a103db179c28c413f93ba2dfc21381ed027e069c5b881a5139e2df403984dd034627b41fc81531392048421988ff0446275c4e981630c962db247fc9b113d62d9c5b989e7060e0bb447f4b7d93622d9c4e789b501b202b45be8794970b18245c1c6f70c7d2dfe0f68b7f13922d440a94b7f939e070c0e089ed136a2dee03984dc96a3273c1fc843d034627b403981c51369192e1188151139104fe213813f028208940158b5083db109c0f6813f0282089401589b90bf3277408689b083db2de44e68123084e2d9c4e78b7b16e227740d98b7f00562d7c0a186310c6a089411185f50bf226e44eb89d30c7a192c0f681dd046205e44e489e9170310ec0aa4b7f939a109c12c81b313a600ac111814296f706ac4d889dd16f62df61128b4e96f706ac4d889dd084e050c0178b4e96f327344e78479037a054c21e89ec96ef09644ee46d18bfa1b425b6cb6d03b92dd637a862696e700cc214814296e327ac4e784e109e22c9c4f489f1087215dc2384b6f8a0627c25b6c641029618ae2fc862a8d7b0fbc2fe86bc96cf2d9c4e989d703fa27725b5c481032d2da627084d70b9627c25b3c1fb03e52d960ee8b638c4e1bd431e4b618a3a155a5afcb5f032e26c424081ab13d52d7e02f819496bb1bdc3194b5b84ae27720f6c0e103d92d66186866696af0a24019842905412d562e585f096a70a2401984290545068624481a096a326c45a7c10d13710c3637a8630860f0c341d983068ce71b9c3394b4d8056022a310c6e70c4107de28e81f68d7317e435c83ee969707040e189b513da01cc247819e969310b42264b47824600ec0e3814c968b091c127881c96872c842b58aea968300e4218814c967f062c0c2841d08dd2cf60398b3b8912068a46ac25911a911e64e489cf0372273223bc47907e211da59cc48f09b12cde082800e86ef0a241bb84250549122e246848b077d2cd635684538dfa1a4a228c45307ca1142599c6fd0d592cc616982f08d1f0b7c19245ff8bfe1a3a597c2d7069a0c7a26ec48f0345136e26e83f909b52cb6080826504c1129625284b308092cae0f3823896530e8c12485709253214449e824112512c9e4f689eb09ce273a037c06b00de0efa592c11f0255) (ReplayFast.packedGroup 6 0x16fa37ec24916f91bde59a83708deb014c2368b988dbf0c644e985c08bff17fc36f46ef8ac21bb62c285be8d4311b4165455f898a0c622acc55f07ea156223dcb2508f6078a18ac2d30629001e00386a08dcf106c15046dd87a6161c13485a28da7163c2e746cb971e173a363c2d306250aee2bf828d08820aea35dc2d7063d1ade26182770b851ad623682ce8d53008c013837a8cdb0f7444f453f8bba14fa149c56516a104ae20a812a84af048412b41f182d62d02091c12316d505260908148824b04940f8414d824205320ccc123033106560918194832f048c0cb4285850a0a4a14ac285052904a608f8128862b0f7418a437586ce0dd21b8c36706e10f8e1ed83e28b7f0f7c2df45c187be17022dec3df0b7917161ef85c486330f7418c431387ba0c4a18bc3dd062d04b608f812c824f047c09346658cda199234fc6b50d3d1a0635a86808c371ad430d46038dce180a338c6f70ce1187e37b861e8d4f1bdc36546878dba1a1a1c7c6ef071d038e37780e28d4b1bbc376464d8dde1932341c6fd0d051a1637e86848d3b1c2434e465d8e121972335c66b0d8d19e633586788c1f1aa430746058d5218121f7c6f507dd0b5637a82d48d471bd4369460b8dea182a1f7c6b707dd1a8635d83ee87631a941d8469f8d4e0ec234ec6a107611a0e35183b0871f1a741c746818d3e0e3a16ac68105a9184634182d481c718440714b9f8862053e090814e936b0f6c4da48d387aa234a2e1c3df0b852ca62b18b2887db048c1f64b9d887a2ce214fc289053d0a8e14482a285430a241504b9b888215ea22ac5970b2a133422a889d0af52e661a882cc972f119c2bc4b9593ae15c25c9c03f01fd2e461ab82c8971f15442a086e48ccf14d41b383d304d6199a5c6c6990e0511ce20e84728ccf168c07686668a7f15f42c0853f08a92e2e04e800e971315842c283d304d614b459985a2970f164c2c88404877b0edc1de85b68cff1bbc33f46778bb2163c33b4b838ae61ba4383c70907be1c1c2df465f8b120f7c13985650b7d18c6318865e91cf162413989c88fb31f64473489f89ee0c4c249889e91af0d4446b4b7f848e2df62b1857296f301f417a4b7789a2173a5b8c087001d0dce1b38372857b0a9c15e4b6f89fe1bb437786d88bf7175c2be4007800e1aa42fd46998d6a1a62344c7090d112db62a485b296d30f7c2b08b6896a309dc5a84b69898613f42e18b678d861b5a5b0c38504752d7e1b3839501da14bc1e683748db71b7436d4b5b889215ca5acc3d70aaa0df25a8c147047518ee36e863a8fb304643ec4b338ae21bee59986fa969f03bc0074b4b87ae16da5a4c2d7077d1a4e1e5869296671bf43754b2b8c361ad438146938b0a15841b383950a561a4a593c5870a5a27c613385a293df0d9c29583748d270dd434986990dfa1ad4375870b0e0615b42de84e30b3d27b62f382828c8f158432349eb847227a613089e78ca6279637e865e93bb0d9c14783708ca31c2432849d78d861ba234dc7090d360e3a4e9c70f0d1b1b7434649cf8aaa0f5c2d949cd8ac6090c59549c983ce2cb24dcc39f088e15ca4dac399068a0f8a4d8c0a1165d24162c885b292070d4c19146558dde195230ac6ef0c2923f62cb85950809236e0e58aa091af028418f48d587aa0df2469c29706f123461a782d70609227e168830a8d671ad4359445588be115244ec53f0a9a10123dbc5df04ff09e413f46e58996133420246578cda195a371c6ab0d871c24383469588ce146233bc3d9095a16d2334c6fd0df5199e37f83750c931bbc34a464787be16142fc85bf0c671bec318c6fd0e15184e34986fd0c25189e13c85d08c331edc08c889c8c2f10e42e7454596661bea22ac455080a165c26585ce8a7714ec2a284048c031bf430c45fd8d661ad437945f98b0a168a2fac54f0af904ae00f812a8b3b0f5414b837a8a6f011c281c6270dea180224fc6b50c2d11ee5c1861e88f310ec0ab407780ee0efa1f6c4830396018c0cc437782361f1a136c1190f15095e03181c7033108ce236857e83df1aa433b413f82ae0fec0fc413780620dda086c9cf027e056432389cd024604340bf89e9026e08cc4ee826d13ca095c5af86310bea18f40ee84eb03dd09b64e7813f021a27741198137025e05fc4f48647139a056413689b1035627ac24084f1080e127c0ee859d0c7a27bc2fa863111aa07dc4e9426d939e04fc0868233026e05fc4f4864702b201f40d9826d0c6217d431e81dd09d627b421e848516d109b6119813f026e04bc46a81f313a504de11989dd0c8e273409b848113d6108c24189ed08f60fb41f3813f021a05fc4f489d716ce11e44f2825716de12ec4f885990b5a09b44f786690ad614dc2fe86e488f3043432389cd026e120c4f6843d090227ac23d8b6916de236a09bc13f021a05fc4f48137085a140c4f6413793ba04fc086817f13d2275c0ac89cf08f204dc11189ef081215ac119850313da13ac0ee844d0c8217de37386c28a07052c08641378c8e27344e98259046604fc23c8137139e04340bf89e90c8e2734091815916ce065c31885f50c7a199c0ee826d09c213ac278859913da27ac24284ba8467043432389cd0466273a23cc10d0c8e27345b389cf11a208ce0de81ef93da052e21e8156821b191c23c89c9139a048c09f815916ce275c469810d13a6)) (q (ReplayFast.packedGroup 6 0x1bde19d828f0dee0f8a2b9c4c5062d0e9e5b7857285eb0e9c17a4cc9810202140074cc7804201622bac70b13ca0982025c36707921a0a024c0490002012a2b7c56f070a15d24e9c5c313a60c5a28ec22d044e14740fc4c0786a20c7a5cac5610b1213045d246fd87922e5235bc16718fd15c62b0857087830f3c60343af8aca1ada0b7c16f19190e765fc839c86d30e8c37e40e386d2038a16ac28705a904ae1e083ae812301b4048411f823e04aa349c3df0d25331619882a70625330e2f28cc18a920ed265fc5e9050532f65fb87028b3f1c2c334859e9633068c0d64b17962e2aac2738b189977135c1924cb98ac6090c630c3c318c1317e62f875c996f022465ac1170e2d2f8e1ac8be298fb28c40d74be385120a2c5f14c6d895e0ed25e6c1190e4d2706097818c85bf2b641188a76813f027c16f831e937717742e7448798da12e424385ce875f0e441f1425f9376270212ec25f075e09722d3c5d3179a17422d0c5a1074e169a0cdc07303352fae1d18beb0df907c601d8c7c824304840f84cb380da066a658c181170132be162805880bf017c250c481033111f623e84a0995b09bc13e4cab85c20d72654c4eb03b9329e01c8c96994b01f40c781b09947187c31f81de994300e40a74c9f8906066264ec4eb085a113a0e6c03b039a325a64dc0a703b5326607e8044992f10cc0a64c818906320264ac4a70809324e335862e9923018c0dd8c819902076a647c43d02a5006600c8126991b00545924c8b80be320a282c485087a1414644c31b09b1321e00c8b24990b0b045ab4c83890606f40ef8c8197d2066263fc03b18fd2e160ef8b8500fd31fe2188c7d8382077c5b1814c98f70f941f484a098f3011c63bc6790c0d31d602f81b9033131ce12089e698e3131c2e04c6f8042033462247e782321f9a636c485097131ae1eb854706f10a8e161841b004e0a8a634c39906620f8a038c071001d319e1cc83c507c52e8642288d3108d29ae2c48ba0948f1c3c388868d0d660c4c1c183e2946b0e641a28706946306740d1806d036d2766013841b05860a824e5c4890846069c25e48bf8892111c45f4091834a00ac04849c58482251a4e0c9c5148e28d40b489c0938b27140ae8173139527164ec815f14d526f61eb83d9054910962108425076926ee4de817102ce05ec4dd49bd937a05d40b089c4937b28c44de419f891e067a632c8df02321f52631c00901e531861cd833f17e9317e3af84470ea9317662e8c0f981e209a62ec11b02321dc25f9cbf30ae528c60b58a3098b704643f64c5991b204643e84c578f32045c3fc4c558bb60a025ffc5bb17e22ffa629c83f0a5a2102628cc5106820d2c4344c518f020cfc3bc4c4f87860f8a626c2791715312e1e1833f07c53126051800e988f00b4622c0690119310e29088d2988301b40464c3f86be30f628c831b0a212bc6138826915e130ee017803306f530e61f984d88bab055c21e85d4986f0a5c60146cb8d9616ca61ac3a9062530ce1be8379006203c2618c089036530be1ad846b059915c62c2857113ae16f228dcb870a3530b618f82df001d30ae1fc846e84ff178413f4c29805200b41bd46cb8b1e1b2a5c5cb8b166f2cdc08a4c27809a003a612c5870b45308e02980dc9807014c6014c21841208e260fcbc705091bee2b886fb0b4d30761ec84b70b69306e08d8782843f2d7c076826503ce087a60cc82d03ce210260bc44f008e1b1630286c4982b239c318865e98270c6c1b04c118042023218bc2d3062d303e08b81190f39303608c88249817045c08c87ac8d031a042b94c09836e2cf40d64c078b0e12742d24c05878a2cca327c69f0e05087e327821e980711ac1ad82ce966714b45994c018a5a14ac4964bf987362fe25ffc56510552ff64eb857297f71954386865e8dc7170c37183e297f30e541d1887c97bb0e441cb839310b50e76440839d1319106620c8bdc97a72f4c07f47078e0e0f8a5cac28f06e516fe2968585172a16fa5fbc6b307c52fd62b88bf38bfa0f8a5f8c5610ac620ba389c5610ac6252a32bc6570e25193e34c864e97df1af43124bed8a5e14b44414beb93ae197a599cb33164d279e0f382730aca239c4f3823897d32d7431f4be78aa60ed25f2c6d109411c1e38386aa97c70f64256830288ab174422a85d297c3130c2e14bdf83b2130c27e46b980e6003a308c6b90c212f7620b83b4892b12540034bdb86360d8a5ecc5850ccd228624488a097af162413a85be97ab1a94594419f80da067a5e9c03f059d1196232857a97a314d44f84bcf888213f25e6c5810b2e165421c841908092e8613a8ba0883f107c24284049797177c2be49f18b0e27c25e4c16f15352f1e33c8624978b10841504bc381da28b2340c6810de51c162b2838f0e19199613086650e09146e28d8556811701a40454bc1848615c217ac3ad05e92efe169869c977b0a9c3634bbb88d215ea5dcc0a101b92e8e5d185b6976f17742c04bb58bae1b4a5d9c5650dd92ec621482a4975f1a343584bad86561b1a5d5c68d0e1e170a5d4c02d05412e9e1ef85650d021c442de4ba58626274c2de4ba387720c2a5c7c561171d2e8626185c0971f13042de4b7d85b210125b5c3ad0b792d4614d82c896830e8c1268b888d8311f4203844f09421a9c3604b358ac216f202bc02300ad227e2c487098ac2) (q (ReplayFast.packedGroup 6 0x239e5ca8cfd0e151a4e07586928c63046c3be45178aca162447386310b89107e28c841f0a2d14be2a3857c843f14bc121821e8b4f09e42d3857c9553005c5544a5b86ae0c2252aca5f141a071c54049e994aa297c12c8a5a846f27a411b4d6d991e1b4a6b5c11911ed35a608b87928c27184c07f4d6782321f92365c3d70b1e1b2a373c53d0dc91a8e17d86e68993106c5d441258d461322070c0e10249053e01c843102d6053a6b2c027178935162908c329a57175c2c04bc7978e047a348c6910df90cd608b881086330a9c19a83188dbf131c36f4cc58caa2d825b5cc69098e1aac34486c316d633124a2c0eb06e520a64a288288d231a443448bbc928b04644a24c93879a34aa077c0ef006931c62a788d4989f11b41664c47969e0df25f9c3d7077d2cae595810e97cf0f0c1958c70974709d426385890b892e361ec84b717452d1e17d8c46844b109c1124aa9881635120e4c433090607245f9425796ea0c345a383e904ad2a9e0a68c9308992a9620b84b8948b0f5414b8302947f06b43ec45ff812a17fa058caa51552138c55340ab816202ac4d7412d882604b205dc9b3017627d24f7c52b0dba2e344f7421b843628fa520c20903fd082e1058203042a2902105ca4504162b02254c4a917cd0e3634486c30d8e0e342de47ad8c660f023bec7ad02321df22a2c545189d15d60f385750cbd358e11580e5021e358603e81b29abf09e413e4d5d8bca0a0a130c58704d204041304c71898e0b4c5238c7099d712bc2f18cc0972703945c94c058ac63012332c5870cca168a133c58703ce099c6754bbf8656313c5df86aa9ab70774320862b039922be45782569ab3172c26d4d5785ce0ad41424d5589620c1a5d5c2c31755354e004805899d3139c23e4c5589ca11f2092c231024918e6317863917e7053400281989757106c23a4b2384f2315256dc6ab0d8629aa566c84d02361dd2561c9e3056e2bd2528c2dd0649292627584f11645290e1968baa93070f441e989828b630e6c5f9442382ae061a092cb750b6232841f58124827b108c0d9813c8bfb0e6c22389b50bfa15b20a1c41d028508961128ce88ce300dc00880a9008d08362058121050a19c4314420580e6068a0ffc1ff14862b341068ac283ff081452881ff15b508160fe82051491354656b82311591074e0a381d29a9f13442c789ba9a9b017403f4d4b807607040a64d4982fa016a6a3c56504752efe1ee83c3177d29ee13b814714f5351615b8284998f029c1a38963069225ca602c39b180915ce19685728dfb0e4c37e4491819a331a03cc49100f111562ee84549a8711642bc4d4188b20b1a69fc241127d1576213855c9a7b26d44224c8785160a241854a0f8b0a16924fcc9f9017a283a4b0c5dd0af924761228292866324741988964923b0d144b04461923a201c121881c88af0d4404f42db88c2115c202407b85b601ea16cc4b106120b6403c81b28f4318846434347868e1e841a589649a77111c27b4347868e0d143d44d39869e0c8616b83209a6f12dc2db4b6f96522dbc4034d358a8a1692699c2d706490d3616b834d063934c6262866c86630d141984b5f8a5e0e545b786eb08a62d7a4b0c33712c12eae2608bab0d8d34be01882c899bb0f0c66e4ccb867e332a696c44916fd31862908c609a5703ac1ba4d29896e02245744b778b1e2dda693c0531a0125be1a2833f12bd10864f2826286630cc44b742a588420a92692c4110251348e2b189b896c7077c5b181489a43022406d4b838ac22e0a68fc3d9011212dc6834d1d82ca329a680c3571a012d2e2aa8b4a84a319641284d1b896206da68cc07d021d345e2968b6e8bff13142ff4d15805203ca340c3a30492158c34046bb869e1aea689c1191061157e153855e9a230d5c14b83049a1f1c0c35989b49a1b0d6406f412d802a04b22b7c521088215ba685c35901b5342634f86629a0f0b5c1a783089a0b127441a4d0380a6037a01ac29b0d5230a461d8034977b0ca45de49ef879627ba680c08901bd2fd61cd8bf48bff13f42ff831899ff0d6c28c431586560c52600ccff180224ca66bc1a519ad2dde2ec8b7699ff07ec600852f131d154e2a985430809185e30b846e96f306bc0d6849316f124761268249123916d65c385b499fb0e1c3414cfb882e11ba67cc2d3009533de29585a299eb0d4419145b58b6a16cc2a084a499e70b4c344869d19e30e1c3634cef81be0c6c06a4ced80563342675c66513e1155e1fb84030aad2b8e1f88ae29977061423c818c97630ff4200828b19751096123891e876300cc5d8438f871e0ec214fc425053d33a6017814299cf0b1423b4ce580a6062a671c12f045933860fc822894bb075c52e4bfd8ac21c242248bfc85ef111c670407980f2068a179c2f3074a0bda103c207158933860ec8b6895d304bc0db46e7857e1b9a4f7c39513dd2486574881904922482574c24d048620ba211c42302852b8e1fc84b8952f2a5c57184eb15d12bae54d8aeb09d62b9a66fc3f507fe12e266ec2d30656131c52385c299b7051c53f4cd98656313a66bc06d011d33562f0828099a7124c0d94cd1884e050a2dfc5610b7d2f565ea86fe97a709242b186a50caa2ca411c852103ca08aa1b7c28d06de2f4a667c2750e0d3336097818699970cac4b74bf786762fda5e0c279014204525b7c5631781) (ReplayFast.packedGroup 6 0x1b7e0168301059a2f12336c4111649155e0dd806309410dde08b8556823b04743d78117110d047608e811b0f01047608e83768b7b224408c89948ae31ee448b455782321eca19ac3350f3604643b7433582360cd226fcc510efe221c1a188668977046c3b544b988223232225c787182a1dc21bbc1190f5d09b6136811706ed09b613687688803056c05b81db0c8218843158b2507ca352a1bfc52b0ae10dee2b1869a80170a2400580f10aae0dfa006c37b001a1d2a1c6c3c305a6291c1c685bd0d560e141f1437b801a046439042bd88960af2181c3d506f5003600683030ebe046439943f78782193c38183810d66312a181c72b038e0c0c1cd83c707ee0cdc1f186ab0d860ff4200811916461cea200c303078e1cac1cd83f7066e0f8c3568669080212e436e852b02321cb2200c72b06060fdc1e3839b066e0f8c3568669080212e413483c102321ca2200c337080212e608c873488030f541e3839b07c61ab4334858704d2046408d85a50e321c542498089190d0ff62c48b8e87ef137c18181190e610c0e26f875d038e1cac144872f074612e41818b230ece16245c7870b08a61bdc3ad8c930a421cfc65b8b8c86071cac0e384df09721cbc00687610b0e09a41fe875b07aa32d43b08289051610041fb866d06060c1404484ba8cdb0f4c3ae832706ae317c3aa866d01121cfa336c2a705120a2c18584930b4a1be438086890db619b4262874489730404200875d07ee1d5c169832d07a21b7c3b38b230ec212e4134849d134a193a36fc3dd0b122cd226fc1c70e560f7438d872f0202045c38b84df0eae0b4c36f8b230ece16242b086f70eb6012c3858ba30e891b7e3b082690b0e0f44169810107ba0a2438f827f0ece1bbc38589e50cd21a0c13185a5070e26844cf89a301f206ec17386de89bf0a2426f471f84de1c7c66a87668e3f09d43a2471b838e1cac3fa871f17c60f1c08c872916460cac39d85610ea21c6a38fc1010736046439a858704d222943948cd9177e1aac361871f134e197c2f0873a914b0a2420187188feb046c08c87148def0f5c144800b06f61bdc1bc476d8ac21d461cd8589199d1d266258baf17791bde2aa80f08c9f161c1ee82d30c9d137e39f840386b202246aa43fd81d627ba12cc4b7198507561c886f6801b00340ea873b02321d9a0eac7b7038d003600681c7979a1d42006c7f30b761cac20083fd098e137c3a481c70126131c13a840307fa07e438f81570aca2e8c387863b001a0754532825914ed07560dc8a9104622a62006c401001a068c0ea87f51505071e200800d0346100c1fe81f90e3e055c3b681c7150629643fac231150d071e0e381bb14c11d262dd83fd0802137c39587490aca2e8c38589e507fa055c26382751aba04643b0826905be09823a4c1190e911fce07c827c8edb284c50b82311411086e0c784931ac108460ff82110436082a108c1ff0422082a3acc5df0ba51d0e13483c08e0b1c1432f47418722199a395c75902321caa35ec087009e037a10ac3d706f104b610a812c8c2313cc06281e28b7f120463a457585f60232294c1e503162e4c11542a9854e0aa430840f981f2315c08c852382361db207cc0f90fea148c65f89148a4709e407c8919121216242ba89070e821d0c3f9826f074609243848b830b7e1c2c386890113ca19a435286150caa2ca46a385290a4610c41e982690202169413184810d7a18bc09080ff01ca2f4a3fac0f9122603e4484890704f224643f9865f0e1619a44f2826f0b120f4c13481010782169413188d91222124c0c78c308fe703e413c891901f2242407c87f31aba245a3f9c5890aea03e41378907122a245c2b2865f04920e8c3868b830d4a19542208d47028a0a0c2f38913137211244878ce5114915d63fc80f981f2316c13c826f02321fbc40085750fd503e607c87b918b609e413783c502321fbc400858717661c2c30089e50cd2040413482610dba098c2d281e50a42063c249822b01ca043c03e81b30fa11ee608c87fe81f335744f680f9136e09e43dc8c5b04de0e6c2b183c702321fbc3fd8589146a1c1c3f98327066e014c5dc87f481f327b46ae80f88f73046440040f998b609e413789b701f21ee24dbc1190ff91ee608c87b881f30e6c12381190fde20043fd858917f903de07b8a2501fa26da07bc0f901ee2752472cacf04622b72471cc590c32051c471815114f629a4472827102322382472c61911c605440a388e50c32238c0a88a7b028e35bc13b87e90bc229743f14d6f91c618640a88a7b1ad7051c5344a7b828e091412387e511ca17a42f285df0fc21f8c3f387e9078a130c2c2856504ee28d453d87db09b629f605088d707760452472ca7d04e21f5a471c61904de09e44718d6b048a091c3f288e5050609e43f4865f0e16279413785e504c21f9a472c61904de09e44718d6b048a1fa432f870f0c76091c3f2814703ca0a0c2f487e303ae130c0e7818f04b227a46478aa080b7009402d48e38fae239448e86550e1a0ebc5d98d6f11c535ae13c8d7b1ad61fa26bdc26f0c32051c2b2865f1af31c3432a823a9aef05b45314d7593ca09826b9c3d9169135c64f687e69adf35bc3f345758202162413285749adf27b43ec4cfd828a339266ec4690a312e5613b8cdc91eb111c5c147e78fce23d259ac4c111ce2cd2327c64f0781)))) (q (q (ReplayFast.packedGroup 6 0x7940c785211ac6300224cc0e51a310eae170828110fa017c4c585e111de1f1460543498b2a174202fc05f05c20a04477425983b217fa02fcd5f05c20a044c882e105020eac02f805190fa26344a18beb0cbe09cc220844708921c344be88c713822f4c02880f280bf0eac17082810ad20964318899103f621f44a1898f0202197c139826907a61c2c386860113ca19a432a826104c61b742d281e503d6148424c8229045614e409780e50dc2231c087830d123a017a17bc34905ed0eae170828107561a6e43e899118e6250a1d5c2e1050224b210bcadd145a083c10b81f716150ab62498ca4800f0eac2c68007055a1a6a004c00903451f7e5bd85128f8b02243e28d0c81af035c00747c586b212c420182a30a3118c62c4858713250a0641c83a905022cac3188d5f02320e741e387f7104a221443f827117fe162451a87070236216419b8b350ef918c660681190f8a177c3fb87df0c62220c13c8af08fbf177c5b847c5878e108408c87f7110a21fc1388a6b0e16279433487df04b2220c1348261184a07942908229025e1f140a88147101f075c52f463187b2163c5b6428185022caa210c80f15810a0641c83a90c622c9414084210bc229945c14421981a04644f681010fee220c44282750b0e09a45c1865f09620224385842103650a064078ac10bc20a02560c119110929961ac84b10806022457481b314ca2b02592cb25170704643ef4b7196e2203e08c8825182a203a140c119050209e44424b718232260444249bb8a5a26ea5b3c08316e12d1e17d81b6966b26c44384b2b8232212a592c40309621ca434a8b52930309e454148658232220a1d4c3a910c9239e04e8c26875304644c042bd974a0ea45d340438742010c15e43fd87fa0b4c4734719978e1c6254dc4cf1205050e0158142951714ec1da4a3d8142246c1a98a37801e288e06e802101b528160dc81bb1409277626889db8142240a107c20f03fa2772107cacf041e288a4e8c0390862305a4e1ca8b038a282a48dc28b123505ce12b863c82bb270c0b98cb102ba2a6c0ad8a6c82bb05746bb49c3949628f40bb8163138632c451b417382e6276c0b689d082e705cc5e443c98136183c32142118792084248dc91b00192b361ee8cf8958303645bd851494af070452b491b86a60c7a47dc3450b610bce19e828f05e523e648d88fb04e623e248dc27504ee246a553c46d031910860c784209523032405989f88d1f158c2fe4471883a11c2051c0a30d1d1e461fd8790950f0f6469b4a838a5a17421bcc3d506f129ee1ab84b7060d1eb632f82690f5929de1218b8894d303b41ba475f8962100c04483590e5206cc5a980790ebd29962f085150a3213345d54305826a32ea06bc3bb076e021c1a780a1060a009c06b4a618142036a350c0530d4129762ec8c6c94b32d9c27b4a478bba2e5a520cacd02321d5a052c31b01a20292111c22319a111f6271847c917b103c00d82848d83138c36040a580e60292458c7bf1162092445e4503808a140c6534175881a05d45924a338232011250bc11109151b9605981bb0aae2fa40ef439d873a2fe41c88397111114b66af852c8ba7238c63245958b2a1b942e949d5803e11ea4e3c23f046f079c1388147046d151619f85450781268e0fa8ace927f268c4e3452d8a5a2074296893e8b8f12744b9457184e21fc2296c52d142616540fa857104d227542e485c703ce09a4563827102321fc24eac59503ea15c4296826913aa284a2e3c5c71099284e40381191249282607680e91095253e40e893f823224ea2c1c00901e114b629685830f6e25322c1c11910621edc296ca090ae224fc13583d30b06255c29685a30dfe1a9441d8b29126d24fe49f8119107d24fe13583d30b0614b408c839b0b461bfc3528d171035171e12089a08ae3285c509858f0ae2253c132858f129e16540fa893f1a7e26822b8ca130b8e285c08c858f0b0609e43ac895913320994080824d0ae2252413881e70ac627aa50bc5c71426163c420885304f21d6444a882d1466194c50b89cc9467163c420858313ca272450bc2710ffd173608d87848b8f173450b85c70501285e50b858f10a5285e08c85c70b9a163c14089769427163c40b8119126528264028119124527be01d843103822a9a4eec201145927560f38ace9347268c53949b787a6040459586dc9073046441c49a5829629e24d1c175146526860f38ac0930703d45e149458b0e04046848262922b02b40f847b982ce1ee2487c31b0a163562480c17d02a523660bc8ca8914b06f464048a1837a327a3fac7670386059445647b98862352a152c02705491e0620681610862113a3b7c0c7008d1d9e0e18d1c841b0adc1064761806e02cc0234401838210023afc3d5061108461c989dc841716842d2852b079e26020ffc211041607fa108ca4104211d7600880bf008d1d5e42681170f4d1d5603480cf06360292106c01704191c5600f87148d7b0d5c35e451784e6145a3a8c39712891d2e2078d568787090c60241d58786075238cc4150e311d160d388a0825b05cc096473f819e2d1a39dc39719251cce0128d488e630f1c4c1472f976200321b7c39706dd1cae1ee8cf28e53022468d472187962f4238fc053185d1c6e1ea8d108e33007c14a469586aa17a434a47178042022a38ac415183e047a37bc0f904f5) (ReplayFast.packedGroup 6 0x174615c82b51602171e2648af48b072c04176c17915b9065e03e8b07036e0bb42c1419596ea0c340ca8197000a0fa4241814d1612323c53c458396ae2bd221bc93b1216051c45c403d886e00f40a645678f7229e229ac31b167114ce4b48971051e258a297c40b1939149e55183fd04c512d653c81c1154512564ad894b04e224621fec1b9037a244203bc48900f201dc0d14389871225da1c5c3cf141d0ab615687e68713171c4b442ad91e21274475428182020f4c32f82730e1618044f28669055a043a11bc84b0a56214210ec65f04e60a0210dc53517da225203ac07517e5080e0448d0a81d303b437e404190fa01044a080e9126a247c101895315ba14bc12489308407247c2f289310492248c080858904e6197c56a870b0e1a03e454989e50caa098c0dc8d4681d321f4020894101d21794297892e81d3086c56e821b0406179c43280e9144a160c08b84b504fa2a4c07c84c315b2136c26e814b01422814542421b849a2712101c99b049a252c46d895a80c30cb41fe404190fa2504020806081ef17a45dd40619266237449a891f04fa16141e9874704de03e45d989230e161c3408089e50cd2195413185a5123a063c24988ab0366018419a808101ca309c07b40418efa174443e80411281018608083d30c022794334810f04c6086c2d24041808203a413e8cbf04de03e40308a25152621942c184c315b2052c26e8a6703722a12030c585048224dc4148a6b0e1627943348b2d04061c82020c95b123225844cb894b0b0e04043b2876307a603a412081e704e208dc33289c913d6233c29085270a661984331865d07160e141c485670466193430a80e30c361a7c37c897f043a03fc08780610b4a0054020849492c317a44ad894b0482079c4aec1f31589174643e85d10efb1df44ce45d192ba2d042e8495d87a6266c1d1824d0e262ccc4ad495380a203d40758a2c928716142c3895c857b0ccc15e43a186aa0b1a15ec3a10aca130415382bc83a7075c0e942878dfa0a1a2e8c99b12ae24c460a8946865f091c2e84095898e0cbc04a89d28ccf161c333472187a617e2376cbd90e420e1437686f890fb2234413887d10752506492893b12f230544a6492f93060142323c3d30c8d24b624e8846923704bc0c44911934a2c2247ec56117c2275c69648ef828a061a3bec77d12911cbe00680a112361cba46dc1f3134123465e281b6832716340c98262918f0a343a848bd81e6338a12cc339088e09621c6c32b071915d6016857488fb101c23e4201811229ea070c20101c105d600a8174910b0bb445e4717819a1c5a3a8c3cd0ea11d2e00b874a8d4700b435144d1899a132c268800d08090aa65da84cb099a353c006853a850f0a1c15448838382356a1bdc3a306f51d261cc874881c305a407046c1885a1b0218cc4c706311b2e2ec86ca855b098c15685a49103028467a46e780a61ad22a5c865132d117e2ee89bb12c21b9c2a5845f0af121fe44e8bba90fb3054408477d8efa2562438c54f188d2196414892f13ce255204fc09f147921664888941028e230a41cc31f001917ee2a385fa894f129c58c482586ae3502376c6c30dd91fde4a588cf028e246225ac79b0f3a30543cf430981122e32183c3d911a10a6625a830706120a645be47c584f62e2a3becc1512651d6e30780988eb31cec44644b5896a3252396c5210e751bee21c8c3903d91b8650688db150102360108d5301191aee0d78ced03651a061fd86808d3723f42e7468187fe1362318c0a11a71189e098804d197517fe05086ba80870ccc021413585a60cb41e884c307be040453585890269176e2628319812a0c622e8c14716c234b22ccc32d0e8613142cc43fd8b120f7c1fe45a787ba158c1248447066626e415386e90d021a2461a45998e561be22cbc0510b2b2cac210c05112e10f0604281b684b30a9c12c43ab88d204bc21143a9988206ba140cd750e15082e1cd8544826b1c2c38786830d1a33c202fc5651729014609a88390416014409a8d5d00be10842ef898080bf220c396805f07520a0444288250f5a32fc43f42818bbe09e431387590b2e0a02105c119026b01446ae8134831b0ecc1dc85b2826b254c0288943131e04d465f898a826b1d6c02f83a90f5a26442ef85a680a3014441c818d00a204d44f68864831b01441ce805f0752063443f8c4b0d561b0c6af888514d61fda0c6c11900a304d44a9898f00a227b44c54051931a21f402880f5125a03a4126869b0bb628a2028c8ef164601444c84135826a20e4141813500be0ea41e7839d0236161c3be818d0bc204643968881104a22145f882730fee1c1c5f38327067621c442c80a108ae28da0c6c39d04d2151408c887e826b017c3ad887d12a62634080858704d2165409a85e113222d0449689430cbe09cc477870b0e1a27943348655022e098c105877d031e124c0d78139025e2e2c463891d01f104d62ca8269131a21f43ad805f07520f3c2cc839d131617ac24e83c10dfe1a9408b877d189a250c12483691a5a0eac22088c7026a01340c6459584d2263443e894304922b722c0cbfb12390a065e585810872227202fc05f05c20a044a943ab97f2158c60086fa80bf0eac02f82e10502262c4c881010b120a0c2f385e9131e263413483d30ac21fcc13a8bd70e1623bc30089e50cd212c413082630dba)) (q (ReplayFast.packedGroup 6 0xe53c8003007a2c045518167160e13c4488403d94f2000c5518b070e3200f44f18065122213cc2738afb0aae2c22032c03d13c62c1c55180030e32186452981b701162bec16280d30d46023457a82e100c9022e27988c901160abc16185d115e9022e27988c109220cec3258a1c807b000c091856915461c64583808b02c22bec0908b09083a0abc15f8af5007a280405e876518ee221201ec16115f61c640908b09083a0afc57a8017081e0abc30c89a71352050c01581a503f603845468b0b037212041068a1d0636033c1b082e1050a19bc33a81ef0cf22dd4186819502821b3c31c803d0942040425183eb086a019c1e9859b0a720db41c7420d816632420b0c71909e6032446486c903c62c24320841d0c060abc08c804881172c1c55187190c32294c0d7808b09720abc30e86230c3e2dd40f7863f0ece2c2421c86d508362bd43a58afb0a6a287405981c103b5048e5838aa30e32048c4f18ce715f613cc488412388ee0abc5838aa30e32186404581ed1612048627386c8811700e45518b0714a606bc00a84b90c3a188c5ba86050ece011c3b08b090192287421c853515f5000e5518b0709c2000c2b4808b160214642888431080e059c4f7844d143a1afc3358b75061a19140908161014a023c54685bf1401048655181670862278c173812107fa2a340cf8a01017a078a045caa3160e119c38c86190116278c23a850915f6083450081b305d6192c091420d95f62a8c5838491143a192c17085c68117119c38c84e10d922c242848afb0192078c320863f0c4218ac33986a709721d2c5298af516ae2d4c5b982e10a9e235463d822111ca3282001c4e11546000c58085190a2210c40b3808b02c2023c50086190366029448a8a1c811f0bb404741619546059c30c81af014a287407dc1c116ca1ee2045caa300062c040b38b07080e10c428c84e113c60b9c04580a719fe0d645ab8af515862462045c4e100062c0428c84311546059c17389e300720c9c5838407134e26a40458a01017a00443c7878b13a2078c1e3839b056219041f1862b0c061aac5cf837b0089022e5518b0102ce2c1c20384310a32138404582af06aa113c048866b151a06e40b0408b80562a8c5808167160e101c21880fb143a022c33281a505c21b4207dc1670cc2070417082fb041a2bd2070c225044628b456e8acf041e03ec11880e104a10b9e4f18b07080e2a8c529801502ea186423d8625036e02cc3358a1d089e1cfc561400395462c1c49786190006278c23a84390a122eac57d8af505ce1234201847d918604643e0447595461864270851516120b144418a1d0c36124401281b68007186427080390d922c242848afb0192078c320863d0c42180c18684b914a611d4157847d008e280400181a5151a06e4250492f8e322a8a44dc89b14a9246600b89d092230a0c45d48db8a861342246c28309191d9601c876482d305a456b48a196e615541d8478988722ce2246c8b902361e2220ec41d0da90c7e21c84db09ae123418f4161890218e20afc93f02be05840b589be82bf29344ef815f14e51aee1188a5e8013334400486ba83db10740f6489b9136282c0dc8a06913706ec52b44758872107423a4865830e10f4211478d856e1d823bec02500a90b7e16f8aca8ecb00440234763816602f44fb4721817a27fa366c62b0eb9072618681c88d931d9c0e18b648cdb270c0de81bb1435032e0658af680031c8436486cd16ea188408f866d14e200043aec1c3192d1d6e30f863f016e077a3a3c0b70f191c862088ce88d83180c64c464d818e11ea23ec2af0ce6180c442875d15ea0afc57d40ad815a1ada176cb0716020b841768407154613c4170864d14f2059c21886c5151a067e0d2819e85db2c1c5808aa316120bb453c81c302ce13c444d847c85db034c0128b07154605f402c82af05da1b0238cc16315b9155e16285568da32a34362c48103722f9431c464b89e602e40e081f103be192c63d429582b6104462a81c30d921b345ba8621192e0004336406594a6007c5838aa30822269c4d4823514f2056c33687150e321874312839316ea0c343688ce916120a5454681b9094200f4002806515b90a5603684dc846b0604390412396f62872032c481081e1874311862516ea0c340f786d1029212840918295094608d403280670796161c1c7463785f62bd420782e119d21b243668b750ce61d9c5548a791602054e21d817f02a518d609b8a2c8bcf0c344504567857e2d5a2abc50908e5133e05380cf143a00dc2ab806303761d6c31b435f837229e20ccc9e315ea2b0c00b840b0ec21b1464e408f9546008458380d319ae2a341af82af058a023c5808a1d09e2018c05b819886bf00840698cd7151a2a8c583836506be179c50e87470aae2c042888635099e18ac48085668e8f060c390c02101a632ba2e8c2e70e2910b656e828301fa213a092cb570ba22bd400b8c790e95023e5838b01080e2a8c278802b00d2033c04781a5151a12043aa8b090a22327421681bd06c21afc18781248d3f06e4218844f0cd618e2332c0cf187e0d92330c02b06ca13843728cd7151906666418b090cc2077c320863d0bee0c340cc83e707d2113a330c1b914f219360be8c8e8c37034402c416d82da2b722f3c025187a060c02c44738872060c23945c795f62c1c28c82e70b8d) (q (ReplayFast.packedGroup 6 0x2a8c53c8165050601cc50e81c1114501ce55189e3018e01fc03989e315f62a8c58084f5085901fe03f8159000204840bf8add167a294c551828313c62a3451f812d0c3e18fc1fe81da825b0054000811f024e04b457a821316160c0431a412180e62bec03f815915460a0c4f18a79034a2c243ec812116f62a32090c039000206e40ed814d0c8218f41f283e90c420c340b78c7514a606ac500407380fe05645518283000201cc2828b0902422c0427587a9019e28046458175967a2a32090c07f00022cf4039817f00fe00042828b0902b22a8c14189e3151a28fc0de88a503b6033c17f80050c82180c0f7407380fe056455189e3000229e401c812116020624218817500e6069c0d04175951a06e40a6412193c629e401c800100fe05645518121161210cc0e1814c8243121421c8c8880ff2a8c14189e300022874059807f1602048457d84f505721ea44b280d90dbe0b3a090c07f16022a8c4f18a1d016600dc0ac800102422c2427581c50332078417c86410c7a18843058175151a018c04c4121829601fc5808aa313c62874059803702b229e40e08431029901fe50e815915460a0c4f18197161207140ce817f00fe2bec276890c80ff00040908489082e01fc17f81a9097901fe5298015154602cc01b8a0100ba1e5410686410c7e0c3c3018609033632ac03f419d9546287458481c513c602cc01b8a79086605320cbc197134904865298aa301662a340dd8c9103b60f9c09041978002121455189e3143a02cc01b81590382065c112819c832f065c5514225800206a40d3814d03b6280452983e50f4219020bac001139605d4529420d80ba0f243ca414d915a05320d2c0c9038606920f7c365055e0afc57a80170edd0696276822483370abc15f8761002e2bd20cbc1c1032a2a320b6c84d049224ea0b0c27b166d05265c3851f0949049629e857881c30a2c41c40458482011205ec117111900060008b0701c20494551816102b205fc0be8b0113c613c40b6819f140202f40f186410c7e180c3048b7b143a23fc0088aa3017a19c46a682af029105b61418125000205840bf8b01160e03842888aa309e21d4c0b68a1d00e6066c098800e82db2c2455181c5121905860008283191e2a8c5838b0909ce058445d8b810b05049614180e10fb206dc03684dd14a62c1c55187d9036e04940ac84111612139c0b68973121a071450e811b08f61ea400a80cd13c505b65838aa31612139c092815914a6104400085110302278c00a864c824b00041418a53191e2c1c5518b0909ce049445d816197021442092c16d154503860708b0700022a8c27884791601038614180e082431904310816e81c32a34000812502b203840bf817d13c61f6409081b3143a05843aa8519085905865518b090a2206f448641258002323c07087d903662a3456e8aa30002049445d817917022c02092cb0900562a8c58380010a22145411a89e302ee18dc37284cf188a2872070c1af0fb1023e0d28cb2811719b4370400382fe0b14012805880030a0c53c8b07000605640008b010862101c55184f10116280405687d9143a06dc0d9812f011e048c4938add0182078c32085f7109e0934226408f815a28744f186c916f62c22045c00116022c1c55184f114f2000c0ac80e10116023c28c8afb12e604940d281610e2e029c63f8a1c824b2c1c55184f1080e10c454684810d8a0cec34f408b81c200045808b07154613c453c800302b21f640d780fb143a033404581238a32029428840e18246000653c8b0700060564070846908b611b4551800109ce13cc5848afb024a28043ec81b70366060c29a89e3143a1d8c00881c103b618fc3048d4d02930b840cb4125960e2a8c00084f315f6139c584800301c211b423481590292060c4f1819f024228740678bda82432a8c5838a8d09020832000caa3000603842348a7902b225cc0008a010fb206dc0c189e3007202f400881e30c82180c519400188d22a8c53c8b0704a2000450e812515462a340dc890c81c329e4583800302b22a8c0708a010fb206dc0d9818313c602f40908b09087207bc320861103c6076c57d84e1038214d450e41ef954629e40708a01000605643ec81b70306278c00880bd00721b0456e40e1954629e4583800302b2038427084e709e62c2457d84390d462bd420781490306278c59f8017055e095c50e80cf0a6a304c54682e103720a140f78643018e076a12bc017038202cc3b086050c86076a0a4c6a315ea10e45518a7914a6007c3ec81af0a6a100450e40e1954629e45838251143a00040c189e315ba00e4070897b024a2a8c0ac8a8d03721f640ee812f0c82249c3158243029103860c189e3160e2a8c1288a1d02b211ac0708125834a066a070c03915462c1c54681b90242077458486410c7e142431586a715f6053406480e1024900065838a791546094450e815914a61f640d7825713c631bc1708b7b1612000414a86a315f5095e2088015024211ec58480c915f60196284806484a305640e0825114a6060c4f186e501662a340f086410c561d9c0cf8b0884a3070420881dd0c8218fc310862b0d4e323408f8d4b13c62bd463d82e113b108962dc8766832b095c454416180da06945a6414182321dd2091c18b000503861708c7a811b163c60e408b8f52046c4b94065887214d201ec11b0ead) (ReplayFast.packedGroup 6 0x1c2412381471af10d1613e826f01f20a4c1e382690ba60b543e7882f048e051c175c15114cd0b562c38709058706443854293878e225c41f882b0cbe1c2c2e981918c022794334819084ab32fc00c42538a42039411640199abe006210dc5d3097507be1e981ee81f7059c07d410386d6086a070c0e11859038e08180e2825b0924096403d814e00f2119c17d0ef9001e1ee8006842f07ec10b416b84d22512094c16b13a100a609c822d005206b2026c2330fcd006608c82830252006408e883d1126179444787e310521fec1e3876d0cbe1c3432a804d0f92091c149404d9a5204bc434804d03270cac43a41298506046400c87f3032604a417585e5112e0e6c3f983c704a60f8c35586ad0d5e1ac430086a50db6210c3448651105e179444b856303f60404138832f0f9e34a4097886f009a21ec12a84c5062e1cac5de80930382218411e80530a3a096c24c80d4809b01342f280a10a3a03cc2aa8ce107ea0fec3c8842319ea11ba12ac6890e721cdc26d887b098a1cac36384fb09fa28ec2c5858d085e101c1614253866e0cfc43d8d1f10dd04a62f283c717fe04a41298c1b0736130c12a8cad0dc509561a5877284a717945ff83c70b1209d451a811b0f061ddc1cd876d04a60cdc628812f0ef60f6425b834d04fa2cbc50b8c7c825317941e3812903ae049c2f28bff0b1209d45358a350e221acc12a839b0eda312c193833705a909562f2885d0f96014c0978cba825317941e381270bca2ffc2c4827514d628d438886b302520e6c3b68c4b064e0cdc12a88fd05ab0b54694886310ae028461142d58f82347c3e142559042347c411412994d61c3c36d82750bca2ffc2c48a35098621740948d2900a621ac4e0833f179d04a64158a6b0e1e18ec386865504ea2ffc26181290f95064e3f48019032612ea129c11b0f061dc43b481f984ee23f20c9c5e517fe1fcc1e381270b1209d43f287d5146a1db447187db064e0cdc0298bb90fb9049e5ff84c3107e206c1cd82770dc60cdc19f8345106e20d44d88832803300642de811900320f1c0fc40198506049c3f380190bd6064c08c87ff03b21e120c9c3c704fa09bc07c81d70232226441688410f9a15942c48a350326217a093c283023200642f58253024e1dac0ec87d084a700641e387f304fa075c137823304a6210c3e7858704d204bc12a886f0a8a0a2c1cc887b0dea218212ac0891a4e06dc43084931a6a26d2129c3c7003a1c2c388860113ca19a435989b503221ef40c988328323161408082690322098200cc0190b7a00641e3811903f3224c3f1858504fa20a41378bb3107a1c2c0808269043a18044f28669032317e4507826303ca1484249818f1ac5006614180190bd60d843f383c704fa09bc07c8119105a2264420856509860ebc2c48a350e1a1c3c42f86550c7606440c9c12f00a62a9a0c8c82d0f9a04a60a381cf031e08f40f2815113d100661418119003217ac119812785da148c1348587078e046c1758771075e09dc2b2821d0f5a1c2c51a81e50ef219a43bb8c250a4208ac11488d3027203ca00cc2830bd6046400c401d8986076a00cc2330fe615a41e383db04fa09bc0c8801904d2210c1d785850aca130c3878711146a1b6c3598833024e0f8c00e8337014220da093c39107c2014427d854f11a6341200ec3e318960c9c690883480331fcc0fd8a930326210c0fc8159025e095451c865b0c3e00640948127082600744db41f98f9e051c0a88a5e83272a4c1d784c30e162a8433487910bf2148467081f9025e2a3c64786ba832307ec40d882f0202161c1348a6b0986267c549870b1542094c4f286690d06136c32c835503260484187819105a908ce3ea87e90fae09a411943618232173206bcb49020a035a1aac27503510c562eb85f48577312c15d4313888e23ea186cb671a0d0c1613a85890b8a2e8c25f89db130d0c0605e87b485ff0d4c53040f78a4203da176c11b02321dca0b7c3c50e4e05bc05d81010e16279433481a9141e063c24987c5027202140d8404d809a0c12175c11902361e1a0f4c27304ea1fb2071c1e901c50b9e08c88988467161c1e285650cbe09cc51a870b0cd217e4290811902361f6c3b5823311c50aee42382bb1089093e1278b5a859f11245f542c58a9a1192161cbef1a49074e04981d2822b172c08a42bf91ae115c1d9887085630d1419b82b110890aee08d83e30eea0cdc158c9b110910a561e2829507ee2e8214ac337078a0e644da82a70a8a1abc423867f05760de2145c1010b0e0f4c2cc4285838a0c5212bc7f10f7e05445a28d6a828300f40a0425197aa1b72112c36707961a0a109c833067620d2106c3cf0c9d07be2c381010d39078633d867d0d12114c18983a506e9076e2e085c30b0a16242b289388353162413141a58df216820d0c3df0e090676230892883372d14122893c817720c432f881c8157066c05580ba8337031c05b80c1135906661f98c2a832f24b442941758c66283a0b7c83104e62072096c5630475048624e838a818b02e406289ac817f02fc4fa407f968a22c2039c3cb19ed00060398aa30506278c0008a79191e2c2403f8b0102f613ac45d407f80e600045c08a78800301fc0398aa30506278c0008165114606e40ba407f80e62a8c14189e300fe0484580817b117613ac6478b08824301cc5c0807f93c6))))) (q (q (q (ReplayFast.packedGroup 6 0x3c3548b98820f038c0508007012e1cbc02683c70bca041c087881b075e1c4435989b500320d4422b8cf5063e0b34027800e821f04040f48a6b0b12099438589e50a4d041e2f28007012e0f1c401880511f215942c48a350fa6006468f83510dea202c0a887bb067e336a071c007012e01341e38d5d020e049c60a882301c620aa083c7eb100a203440a80e3866e1db2026c119000e013405dc0bb105101360268007078e025c0838899108620bc40c80e70202079c2c383c301c6099c13089c7112e148433187cf0d6626d42bd846d0031041e0038097078e043c0838565182a038c1d788410e16161413586690e8228d409085a300a200646218834820f025c40d81e9020d025e04b87ec821f001c1e388030fd6201440b88f90aca130c1d787ad0b1228d438787d31016006431d808906ae349c06d81d30f75013608c800704fa09bc07c8107017601340738109182a09ac4204109900a09a440b404d800e013413e826f01f2041c1e381091132210c40c85870202271c4e487cf0cc6197435986f9136a1d0c00c8d2710dd0426003827d04de03e408383c7075e1c4435989b5003207cc26185eb0212054437a846d09b62a845658aff09e205d460c881682130b7c26d80a111ae01e444d4107878e20b440d8829105e200c53586ed0e161c4402886690d661d0c36e89b510421484469881e81cf2264135881881c709dc13888428177204c4498c151079025e3f58801182a1fba026c5eb009a1f8a00cc80910c2207c60a8832800f006468981190032050409580190e4e05ac0878007109e12bc36586770bb2165c423813b18da14842a181d509a221141ad8514800f05ac095858f003202ec428839b103a0f1c10d86af0d4a34b43df8007109615541eb8b4b021e04bc00c872700ee06b40408c46800f0064087812b103a02ec428839b078e086c35786a51a5a1efc69488470d5a1aac2b1833f021e04bc34286890cba0064392872302020f1c1ed87f104e2041c0d781b7031e01e403e8109075a162c17a82f109360a3c148884511ae21242628573175a025c155800701ce038a084c4530202065c13181091089041e19f810f025e114c3428019078e0f6c2498107108a014c0cb83ad05ea2de403e8b3d01a9065e0258acd05a2235c42441078dfa041c179412b8032050405d801910a604ac1348587103a05ac080810f078e065c428839b13ba21243f8816f108e33641958bbf0d561cac1c3899f0d120a120cbc01910a609a42c388510736043c1e3884f0436151435686af108e19a435280890b4a34b42498ae90f7d05ae08c801904f605ac05d810f0e4e214440e8855032e07a4257814104ae2e2c09783c082d704640b54197878e214442a884f0fe20e6c56d821a82df100c14b875e82d700643f880bb10a620c4095810104d2161c428839b021e0f1c1ed85ed10aa269c3b68561064e2f5c0a0870b0e2219a434186b30b4a0b44172821b0926211c4278a450ebd04ae00c88510736043c1e383db046e212c36e836702821be438181ef0d661a6410d83e306e2213c171828d0806211a05dc119017503be5ab88d0817704ac2a4810f19d600641e38727109e02ec08d821b136a1dd41c183850722211442583d7174203bc5c5826f062a215452182bf109102ee675884f0a921aac35886c30db602ec42a858f0bae2ed45438cc1097e211c249833f173613da095c1190032214c0958019106220743f8827104d2043c1e383db02820954423816f0bba27744d38aa310920ff4169816a82df00640a08269021e05bc42a412b8032213c0a080190fe2214c418858704d20f1c1ed812b032e211c2d2854505161be41c08399109207bc42282d111ad04ae00c8831103a1fc41388587020209a408783c701120ac4140818f00f2098c33186b3136a04ac422871b10950a06087808905c2161c080826900320f1c140884b0a9e0f545d089b50d5a19a42d284931a0e0a54424428180320ac408780890b0e09a41e3812b0d5a19a466985a484ab12c43af820306b202240d984670fbd086e4da82ba8213042437e417582ea0eba087c7d9003300644f6801904fe043c17381190032043c10d825504fa32fc07c812f078e21042e688950e521db4436833b0e3e217a10dc01913da0a0400c821b021e04ec08c88990e6a09e42f0834882770fcc09d84ab18f90a0600c89ed0502043c1b0428182320a0400c89ed021e21043e680f913da20b40a3856504de32fc44a889f048e35e2140c21b003227b4087811902a216ec3978841105a1ffc3e681e91716051c5378085021627ea12ac10f1ae2006210dc119043508ae3f688231042131c1c64213905609c43fe410f803209fc08c801905260f1c08788430fde206c2c2856504ee32fc41f839b05da1c1c3eb812f0e3e1ca4109410f82360f1c13e826f04aa043c3c3878305aa1daa087c01905260a0c12a83c704fa03e4137810f025e1ca4115839b05aa21bc1408ce10a421b7438f870317ee2182140c3fb07fe108c2868c7c8457161c134889710560874113c28103ca0394113410f8e5e359c3f4826902020f1c3b6889f0c8e3194193870b0a42087430081e504560394087807d01be239c06d4293803209fc08c811b078e095414987870ee61e0c3b8827305aa086a149c27d01f209bc1498bf1068a210c3de881b0b0a) (ReplayFast.packedGroup 6 0x1c3cf8007024907e66af816a8013002463e41ef923a195c00e41e98ff2221c0a3882683b72dec1a641d5907606c44444147848e051c1d7827703f2331438641d384da317400381d303aa076c62b41d5911a222c41d8273182a0f4c32f82c31021074e3db8c5d1abe001c13e81d3133622244cc80e701f1074e13e826f023203e40e981d503b70ddc08b80e70f69075644681b11115074e07189588397266c161865e83630f4c16a4197849610920c9c88d110e222417b885a820f1f1c083888882eb350c252416f84ca01020b5c007023101862908101079a1d44146836f06120d4442c80611189057602082651261038e4ab895b107624dc0718908828719443748d2c82830f4c599413b8082099449a412b808209943cd412784d2049608b883a82431e7c13487b282330104087895904ca24ca087c26b04d2248a085c959122e09c44a44109822e2222083c887111a07e44134103872a0dfa07bc2f9168d03b61bb888a81cf247413b86571765038e48e82770caa1c3437740d784d6010205dc3af0e1a1a9432a8c211651027e66f8ce0812f0a5c469882506ae14f414c40738be6000202fc3a9036d01360858a028033138c557400b87e631f2003c00b02820464003400d828a04b2003c00b05da001c00c827900be2c8c006800b02361e143c183c30ee1006600582ed001a002c08d844a801b002c003833480170464005800d103a01344288b5f10960e6c0038019078e20c41e1885307ae01cc5bb884f04361abc3528d4516dd01ce005800d103a013442888310786214c0f38007033a00644248073109e17644ae40738016003440e804d10a22d7c42583c310a60f5c2b18007033a0f1c19b8d4517e9013608c8019001a002c0038727103a01cc3f8804d0bf6117c429884f106209ac1e381010b0e09c44e389c90f7e198c37a86b31a7901ce00c800b000e1c9c026845f109e002c0038019009a17ec4298831001a20740f3810104d621241e380f7108e0f540398831103a07cc2b88ac680e709bc6a28266809b00340058019000e212c1c880f51096282441882650cce214c2eb8a2c801b002c003804c8017006413f811900e6001c00c827900be2c8c0f980bb001a2f0405083b707760414005800f064a30a43548cee801b001c00c82791646017c03981f30176039c1e3800d012e035c04f80ed01c6040c41e883f18a632e2081c073000e006413c805f16460f1c08082650206223c1e18890820709e402f8b2301ee225462682430ac60a6c02785b108820b2a07bc20d07021512076c829105a20ac40d826b0415039e00c827900e6001c02f8b2303e602ec06b859d052e0d5c07880230591035e0398007003209e402f8b23078e035c073888f11220f0c41e40e7800e006413c8b2300be01cc1e380e7107e314c347883281cf01cc003801904f2017c59183c701ce26d435586af0cba1a9407688950486348a076c07303ce001c00c827900be0f0c109826081cf21741e1885e81c720dc43c83c310ed035e414882d1056206c40f8d0f164d02ee1e3805101ea041c2ac80ed020619245138a2f14421bfc0fe822f1832309440d409f906a21ac436839b197a2c9a04bc097067e064a04bc869066e218a039c007003201cc13f881280e7001c40180191646205c13c805f102a0e6c38e8c4d0a5a0f1c08488050a8a202c5b3807300a20a741ea80d7101a0cdc1f186ab0d621af434486db10121fac22382a71a6101ce1cd85451016158c29585fd0175017e2ef8a82809b04644034019823201cc00c8007100e20c413288550b12040402683c700be21243f884c704ea17041c6870b0e22211c4f286b3095a0d5463487d9031e211404484030362349c5b94073803221544188589000e201c02688530e82212c418858900be21243f884c7071a211c0b787d8803304640398007009a017c39789ed078e025c00c8899108620bc0738587020209c41e189c704ce225c07b87ce803327b407180191036210441f839b14ed017e1a9809e803317a404b89ed078e043c071881b1082159402f85850e822dac41a805100320d6423388d3052e0494412841e81c7025c08784c7078e07a42c4851703b608ac416870b0e221d0433486b300a227c4634852101c5043e4118c15106d041e1e38051073a040c53440bb8d7a2022039c00710320f1c02687eb100627b440b827717661c2c33485850e3a042440285f90a421f4c05d88150eda01cc1938051020e203405082ff1446020400741079032200c2b283c700be2dac40580e391a6006205dc00710320f1c02687eb100627b440b827717661c2c0848669141e124c2f480bb101a0d4c17f8cdd0a32050c0ae87ba817720644018565078e017c5b5880b0d2a0062026c119009a21540038807103a3054418404d8232001c05d804d000e0f1c071882f1032041c050810f0bca225c490856316be01441eb831300322cbc4378c611865043e003804d01c6041c421881904ca20bc0f38097021e1e444d1410f814209940f38271000e0f1c67a8b09003226d4355865d04ba072c0de8a10820f210c40c8265105e025c13883c709b621ec26283371612179444b839b07c61aac32889cc81c7001c04b872f078e0f6c07180a1020e2ffc0938bd7020207a42c4870b146a006446b845719ea0ecc16882dd0d06135c1b3843900a2)) (q (ReplayFast.packedGroup 6 0x1012007c09f001d046e37786570259046607e8ad6821706dc028410783f60482005c2ad00160e2207dc33112c625b4199897281f30d1c66387a68047008c69740f7895e0142071c1af00a102f604f86b88177019c492409f80ce071a04bcceb00a1019e005805080c306cc0284057836a014600380510f26045c3f0405180c21f6404b800711c201843ec8cbf11e21f8446f800700ce23dc2c283d3013e015c14682890cbe1eb438588eb08a619a43a88a0f00a2124c1ea829711d20c3415e88ec813f001c03087d911c209a404bcd5d0fcd015e02b80678fb21edc03040578fb2019c00380610fc2045c3c988f70e7a014446f85d31aba1f9c47080570d4223a2033c0610fb231ac3f3800711ee019c2a7837911d6237c65f88f10f5a2382033c7e701ae2372030c061000e23ca030c061000e237c3f08d690fb22c8c47b82490746238c4f68c5911e209dc1d788e10e1a16245f5865511ea11040968cfd11d1018600388df0fc209242b187d90fce316413e826f04f223dc4708bd7020209a4385870d1526279432a8355037204b202bc0eb04d2161c080839306ce0f4c1ef865f043a09cc38581eb13ca114c334822503521b742d2847f00ce14c414381a080a301443ec401d803a00a200cc01915562acc2728ab48033006427784e91571006600c8aac80532c5c27684f31639007627584f51635003627a80fa8017002c65f8007003a015c00589ed021625644cc89490ac6245c006827f133a0c14386865511162fac096891d0882051466688cc803b002c65f83d3000e0034005827f04fa09bc00e89570396251a00ec00d04fa09bc005827f0052001c030858503621c2449b80e30e1a22d4352865500390186003800b04fe1c4c006827d04de04744ad82490b0e0404134825113d614840f28229025e1fdc1754029800e0034005827f04fa09bc0ea811a803b04bc0ab8368801b001c00589ed04fe0462005c01d1aba001c00689471112255c04b899b0cbe1c3432a827d05061bdc005891d1195003600380970506002c030899712aa221c41489130b022322005c00d003a015c09780290aaa33841fd800b00a632ea014c00d025e007402b80290b5a32ec63e805307f2002a030c007003a025c389800d00ae01842aa80bb013e0e8c13e80f904de2f8438686a50c2a042445a88b304922fac5e98441117e039446980ff118600fc09a8b99118902ee4468495074602ea030c27d00a200741ce8007012e1c4c02b826f0dee041c05d8be10e161c3422986a50c2a195439d8109116a22cc1248beb025a110403088be817704743fb88cf028604b204fc1e90f8d003600e8007001a255c591815c801b001c02b809710fa0104095809f0e260e8c124854b0176248c2c4865f059e09cc5f588f50e1a22ac220892b0caa003467240bb849209f407c826f0175027e0938936812f2c8c00e408981120f5404b401d850609f413780f904f217ac07b8125017a05ac0038995111626744a4801d0e161c342298655123a2334097819315d2153c04f40bd824a015c13e827901ee09bc07c800702d607bc2c28197017a1c2c398819112aa254449b849d01ce076c45a852103a507be4c2895b132e07f4080858704d20a2c37c89890cba028413180db01aa063c1a881ad0e66226a0e9c12f013e2ba2092c05704fa09e43978cc8817b02f4092883b0f5a219a07bc057050609f413c85eb04de03e40e9816b01ee04bc0038995111626744a481ef119903de04480f718e207d20e9c057050609f413c85eb04de03e4003816b03fe31c407b812f02a20f4c0e941ff80ae09f413c8089000e05ac13780f900a207d41e5812f02a2074e0e981ff032e1c2c38681910caa24dc48e88b483ff256c4cb88cf0fee09a440741fd930a256c3a1899683a720ec44682c303a507d60fa8c630a3907e614b83570dcd03de0448c0903ea036c63180f70a9e0de20fac4a7036d076e1e9859f032d074e4438a6b0ff1065e2c28bb30b8220a4261890683270144396802882df07dc48281f482770f5c2da410f842e083c087412b8276256a093c16f123d04960038826823b001c4a5411b800e223205ec007110d015e02b8d5d017904261d1824e817b02f408d8109024902f605e805713da047205ec11b181e015c4f68125023602f4093827d04de03e41418b23022e15845f0870d0d4a076426181930f8e20ec60a8811025e04ac0cb84410ad6108c4328abd07f216b463e41978ac22f8438786db03b2130c5b484f90672137c2498873165e076c0d7412b95321e44432856f19c1049e08b81e8817b015c591811b017a049208dc11b024b049c00387b10f3e1e6413a889f0e1a1954352812500ae04ac4f687af0f3a0cbc3c5812f0efe2fac0abc12d088223ba093c125000e1ed2092cb2300ad03ce0bc89f281db065c498823f128d015e02b800701d900a6097822d18c603cc68a802916762ba2090c1f303fd002e211846f19f6002a087c2071451015e0e981250f6e043c0978007197e0a0c13e826f01f2047402b842307f20fec63e8ce1092614842a780510242168437c87030d861a6400e87588243049c090405788da116c2bb822d02ae015c0c2410f84fa001c08782790081049600381d303f204bc6af8125128e250c4cd8957043a09a41134125824a07e40038d5f04fa09bc0d88300824b) (q (ReplayFast.packedGroup 6 0x5cc0ee400595ee1384174801b160e141c5818005008f058c56b400583862e140ef80050d9a1902009c169001a020c27080a70026011c157804915e62d5c0438afd05722bdc54f810b019e024635b8a18810f020c5ab84c90215012627080a703360ad457e804515ed004e01c8017002a004c0088af3149e28ac4ff8b730442024456b8ac915122a7c11881b916c5011e01c800d09c2029c02386070cd6012457e819b0f0204a40a78af3149e10240198b0504463542024c0a7160e141c581820d153d003600680de808b143c583400d801a01844ff8a9f09c2019c02289e102fa060c53a8afd015a28640438122808b04bc0548133017e2a7c0ac808309c2029c0f186410bee180c56b804515fa09b4583404581de01241268450801b020c06f809115122a7c0ac84e1014e078c09786410152180c006846b030605fc26489e114ea2b5c57981b90072005c0228b62801b2a7c27080a702b2078c32086030bee037c09780a9026600ac0418afd001a278407784510092093456b40ef855e0adc1508af2801b034c066817d0019037e54f815909c2029c52780e3021601b406f8afd081a11ec00a81af13c1037e0858a4f153e056404184e1014e118c2358ba915e610544ea4087953e1384053815903c619042fb80bf0106021c0778af301be143c28580d115fa2c0c4f082b70a5d037e4ff8af701be0ba40c1895f05662bf2041c083040d09b6283817f16061fd453a400d801a2bda135c06703d101a60108069001d099e03381fc846f14440e9823716422c7c2738ab6846f292455d84e309e22afa116c5d9076908960038968823b15042a8811c801b2a7c57e8a19001a29d20e5ca9f15fa13ac58140b189de13d454f40998162026427884e7161d026604c8b0c836b019c13041ad867e072a0a7c0390a6e053a04cc4eb162101360978237040601340d680990bf615241168224835b177426681b4813308dc5528ae3084501360978203036606b40a581870bfe013202ec05d01310986003884c84af001c21b425586c635cc1b241c982fe0722128c0670be502fe04280be80a30ed402885b2849f06b403b810a849729642e142438af210fc095423f800e22e2101c203046f123c24280e2845f001c3bf421780ce29020aec5cb02b902362eb808c827b04f40d642039462038a0cdc017045d0586199855e8293019c0b0410d83d6052206bc28f04050316040812480ff01fc458819b10a102be0fd80d6803b0074103402f805e043406280af136502fe098810a805f00bc05f420d807214dc3b340c5818a2a4408640c595220312101c329162507fe121894e83fb001c3d341e9800e25d20f0c007121502d654a84e3153102be05c80af135d00be05a802e817f27e406480be83970cf44b1413982721e9c1a181ca82730d0419f87a8820b1384665833712cd02a600380ba810f0d6c681407b80ce228a026c5010f1100be54889f9015227f2014c0070002020c2ff8681005200bc2eb85cb0002163c1ec81db03d20134043807b084e003c09c8c3b0ab5021e26e807980f204141df402f80020234014c5ff010600bc48580290e8a121426c8043087a2a8c1af8a8c805300a4089804c8053020c01785ff00522e740d98060809b027426e808700c100be04180010bfe1a04026802f006604c409c80250be60c0c2ae8b91083a15fa026c5cb02d5010e4a6826912ed00a64858175129a09a425a8a1c8003020c00e806703a600a40038043009a0d3c16b88d7129a09a40008afb08e62c0427a8aa2809b010c04184da8087019c00e808303a6001c4bc8043161206cc0264043897e1304318896c8053019c0ba806703de007401481db076900a600e81b304260ee41ec85ab0aaa0c2c52d8b52803b019c00e808303fa17bc019802900560c1c0e9800701f61654426897912c625b45ee80eb054e130409888b900860784290821683fb020c2f7801d00660802014cc6b0be10076007809d02c1006600c801d09e200a20f7c0071281020e0f7820280f7020c082807a83df07bc10681ff07aa2d4c0d98061040a06cc030820d06b2123c28982a303f907fe1ac81b303fd08be20582b7025105d6003897680a305d4028400980120142116c62700a1027e04f805081130224028405f80be0142115ca5d00a103be0778050844f2ba4028414982920142046c08d00a1080e1018050844b22f4028421d9236014210dc3ab00a1085e184805084273074028420f9a3e0142100c20100a10836201805084172de402842078e5201420ffc2d900a107f668080508327064c02841f598da0142090c12100a106ae0d58050826304c40284139827201420d3c1a700a104be097805083df12c402841eb89660142099c13300a106b60d68050810302040284085810a01420f4ca8700a1076e25b805082eb16442d5817483ab231c35a41d3800e072e0338972839310ec2384087810e05aa09dcb750391027e04f813a8113027c0444175813e05d20e3c09f1891052604f814882c3027c0b041b7813e1a6a0dac09f10fd06ce04f8b668363027c54541af813e309a0d4c09f0d95068604f8552832f027c16d4193813e3322038c09f00e1064604f851a82d7027c5c5415d813e2cda0abc09f08a9050e04f8b86826b027c29f412b813e2272093c09f0a75049604f8b4e8243027c252411d813e) (ReplayFast.packedGroup 6 0x17400280590bae07a44a785630dd21bac328868504c209244e68239142607941e8812f00c6028c1928a5103460b44105406389a6135410181a102190176033800500b2175c0f4894f0ac600441cf802d03a6111c00f8257048e2dfc374865104750166033802d0b1e015c00880590bf60f5c4e7805d142605bc033894f03a607a40f3844715a10166033802d00ca07a402c8063011a006a031c06701f20b8414f836500c62c4a032c02d0ad201742c7801103a6111c1098067053e2c54031c0070a6501762c784190c2d0166033858f005a07a40e985cf097e023402c84d309aa049c0d8810d00ba01340f9405d80ce00f400f8d6d04ae075c531405b810a003a02cc067001a074c008829f00360d743a480d712e100b60338059005a07a202cc00700ce015c2ec893b035225c410f8925095207d42a184d10da50036033800c80af019c003894c80932a742e58aa2808f131457c404580ce01ca01ec06703c100ee03381748023019c008403980ce054412b8a5e806f019c01e40098bba26ec2658bb70afa11a42808008805b03dc154822c8057291c26684cb02550096249810a803f019c11f401b80ce089200bc06712dd005603380fa802707a42238011800e258a006c00712d90016003894f121609c44a6400380ce004c54f801500062c0c00b8b070a16001418d8c1306c60b84157801b149e038c085800d00ca029417d815f0021006e00b8a9f00062c0c00d80a513c2023c390401b802e000c581875500c1005e0658a9e802b02dc50c40118e2a2bca006c43d0eaa14d402b400380062bdc00689ff0186019c009400d801a2a7c0478a89037a000c57b84ed003612fc00889e1002e2bf4289801502fa2b5c00f8a74802f00340c180168023003454f808f151206f40018af701920042001c00300ce278454f80c70025000e0338002803f04ec31e88d88007007c0308069003e2a240068025153e006c0028a1900c600ac53a817d00b2000c15782c115fa2bcc2058c9d0bce1afa015ca191512120c00d8433115d007e015801f14e900ae00680050465007e006808f13fe2a7c0e1800501821e5a00dca9f02b22b5c0bc816315fa2e0453a4017801a00143be400d82162a7c006800500ce01a44f080c703f9004e00281fc8023019c0028796801b286454f800d13c202cc0028119045d0036008800d09c2042c071806d14322a7c0e28a4f000a011457e81710aea005c57940118216038c54f8a19097e001457b80b90622004419080670f49004603680051821003608580e300da2a7c50c84bf000a003457b80b9062213b43d583211821003654f84bf001a00440c081cb00ce004a00bc75b023d004e50c8005016e1ea2008c00d02b2042c071806d153e2864527800514ea00ec008400d8216038c0368a9f1432293c002800d14ea00ec0ad80118eba18a430f811f0aea2bca006c10b153e286452784bf000a08d457e81cb02e21d1a002c005002600340c2800d00360012006c00502b2003450c80111606004c53a81cd0c522d7400b83ed1511004e0068a190026278454f80111606071456b806701fa1fc2009c00502fa006a002c00d14322a7c0088b03038a001400f8afd0396004c453401f953e2e0453a8047003e27840068a19153e004458181c5000a229c2768af701a6042c00b8060803f003450c8a9f00222c0c0e2816500f5006e071810b00da06ba00bc00d14322a7c0088b03038a07345ba863d011e1e544ff401580ce22ea008c01114ea080c0a98afd0406004453a843d12022a7c1018005002229d400a8a8913c2003406e801700c200ac26d815d160d005e0bd800d143200dc03181bb014e0c3c1a8834f01362d5c3068af30c06005c3c64015887a2e740cf890119dd004654f800d1432004400d8a4f021606cc2008015003e27844ec8af28037003450c8a9f0382029c00d89e101aa059404781951511006e008800d0aae064c06d401195fa2a7c0068a190f722dd431e81670382326a006c005014e2a7c00d80d1019e27840308b07001a14d4032890f06362e742158afd15da29d40bd8039037e0532006c01b01a2278406789ff0022042c54f80a7160600340e5815314ea04640b280390386140a00dc01b15ee00340588afd153e13b45818b0700ce00140168b55014205ac05f86fa805b2a7c2368c8f15ae29d40b1823e80372bdc0338005014203ea006c1d3000b006c0028af300922784006835b008a2bf415b8a9f02f6019c45b400580ba016c002800d010600b464781550a260fc41ad82a080bb00140068b8080b70014006805d00b62e0457e405d81060d6c5ab810a80b71104002800d191e144a024c01b001a0d6c069805b0215006e00d8005001a2e04289401b800a0034647401382f22b5a002c08309c2029c53a801313c2001457989d915fa2a7c00d80cd0121006e0418a75002627840028af313b2006c2898afd153e059c21884e1014e01840f88b7b1431006e0698c850215001653a800515fa004c4f0800d01062a7c0b3801b1432033406889ff15ee0ba423e401b82ce102c218801313c21384053803b03821ee4316862f0c1e19ac22782b315ee034c02e89fe800b29d400989e109c2029c0028a4f153e042c0ad80cd14320704651811e800b011453a801313c213840538a9f000a27fc066808f1432226c5448ad702c6)))) (q (q (ReplayFast.packedGroup 6 0x194029846d09c20b841e8832d05a60b2c1468b3105de01f4249800b004e042a011c2170136008c00c80250bf6022401d800700ca006c145805c804b001c031809b0046019400c842100520c9c1ab801b0066014c23682cb05a60f3414683b10ea21a5c3438b3105de01f40124033800e019400d80a30136018c0428245006601741458d2b007500a60038063084203ac1e6809b003200a404280a3048a00e4019cb81006500e616682c7007e0a34036403394da175c0218a66805300640298c4e8047006400380a106a2235c37a8cf5076602140518c8f01c200a40318023084209140758a1e805f1484295803b07b2076c033402787622d5c0198429137a00e401388a10a8e155422e802f085206440378033001d00be1d880270a8e2d5c01c88a1085211742aa81910a82048401989bd00c201e40074027804e00cc21483b1137a30ca013c3b1006610a44de837d0072159c01380510b6e06ac0178055024901460288b57007210a42c9858f0b22050c0cb845900b101460978b57003e00e42b38033085226f4028818d03ea07240f681d3063a01a45588ae102c629fa01cc3b1006610a44de8027012e00e402f83b501ee01ac09781d304d6007c2248ae700ae2ada035cc330761017e21483b10072027c04b8027114215540c5843d011a08dc07b8aeb03a500e65ab8027059a009c01c88a103160ec42aa8429006626f45ab809700d6023402f406b8b5a10f408e848f09160184035800e80bf16b4038805f03a501c654b80b509ce13c45724039804e00cc1d88b57085226f403885a9007100be01780d904cd00e61d880330072015400740398356009c01c4071812e16dc2c782cd00b2017e1ad821680ab01c403a402780be01540408027001d015602a80730215017e0398055004e017a039c2a51aca01cc16089d9012e09ac5ac80f7042e014c0e9801f00fe0494224845700d22b7a039c02703d626f41528055186616b409b8547011a2b745258a29043202a202ac9d9004e10a41d88c85137a01cc03b80550122023404bc5470afd024607b8c330b5a00ac5704055825e015203bc073034e06ac5ab83b1004e10a44de8c8500a6228409e837d024a027406d407380e6064c10b4073804e32140308217017a036a00ac0150001005e0088017067a01ca036c3970c260dca02dc10b01c601b402d4069812201cc196806480cf163c2db405782ee03ca01cc0d50156099a015c09700e601a41a580768013006402b81d30e3e074c003835b01460024015807f0072010c17540398bb212a401c4009803e02a400480ed04ca0baa015c4670bba291c0a8802b0a9a090c1fc81b68073176407b80390a29001603380048027019c00940a380ce095a04dc067129d01fe033807e8133019c0f7409780ce04e2048c0670209010e0338042811f019c07c408d80ce0672045c06702d9021e0338b54810b019c45c408380ce1d3a03dc0670e9901de033896a80e7019c4b4406980ce1e8a032c06712d9018e033884c80bb019c4a6405980ce17c2027c0671275013612f8189003d012607b85e3012e0ed42a380f5015207dc087404780ce001c4bc403991b608aa01ac04f16a100a601180348033019c00a801900ae00440148a13001209ac1cf81ff0076253c2b181408053019c00c8029007200540898049143a011c50a4049807a0054024813504d600b454981c515b1012613785cb029601240e08a78808f1774016826a8073019c00a815704d600b40028ad4805b019c0314029800e010a00ac03d00ba074c00a801f03ae00e200ac06700ba006401d81d3002a284c0168493093a006c02381d909ce07f40d9810b04c200a456c8241129d011e00a805d00ae019c509894f03ce07cc547402d80ce017402b8003142600b400c803b129e00140f38047031e1d1412e81070cba14840d240478116052c44d401580ce01740168057003200ec2c381d3002200540fe80f903b2011c1e985a50df21c0434486db0bb613ec00684bf00d1011e09784930406005402e802d00d2019c07c81d3001a0d8c023401580ba006401d81d3002a0164001401580ce00b400c805d00ca013400281d300e601ec3188015001a13145778af90b920bf403b808a80f72b8c66f812f19c215dc2114073809a074c1628b09090e1314318800c80cb019c2f981e915ba018e032894e80bb006401d826900ad0166249849d044e06cc00d402d80ce00b40508a40805b019c0498057003200ec2c381d30022005400681610d161a244f286690d56319c02183d302020a2c2d2801b0926290403381b300c2063c00282628033019c00c802d03a600f402c85d703d2004403181fd04b2003402e811500d334cc1b2832280bb019c00c802d03a600f402c85d703d2004403181fd04b200340ec80f9129e158c1cf844700ba124c1d380658492098202ec3bb00220e7c22383bd0a4215b437886db09fa12fc192401980ce163c01680590bae074c0f48011088e001402e8063007a07f40ec8259001a03e403286f10db613f425f84ff092601a4102819900320264088825480d3038c09881c680cb019c0e98011129e111c0324063807a01642eb802d00c60034033801103a607a44a784c50b4e0982031c06700b2175c0f4894f002200b40e9844700c601961b4826080c7019c01681d300ae083c00d81ad0142) (ReplayFast.packedGroup 5 0x18c39d80170842115c1a88035001d002e0018013002a026c270800b036a005e03480030dd21a2400d800700ca0c5c328809b002a09ac2b18249002e001411d4017802600640a280a30382014c27e84410315002e3748651003209ac00380a1180e33d40da8a7d04de021c096800b00a6028a001c0130032026c00a826b0ac61384001802b00d206d41b481090882007c0298b988017063402180448007005413580070136009400b800300420ed2001c4e10016010c0014017802a09ac00b8449003e11040098019000e026c24984fb03b2099c0298063165209ac5a1814b0315009600a826b002e112400f84410026026c2708025092613ec0ec826704a216bc2d6858f04d6001c031802d0052108410a837d0062009c07880c5049d00a600c805300360f44135800716be03ac05d821d028a09ac1d180190ac6001411d865308a60dcc14682ca804b004c270801504a2163c13580170892007c220801b0032026c2b18007004a2d2c210802909f6000c0ec826700a60874031802d028a2ca429085b70766175446b826f010e04fc032823b00ba26ac56982d30ca6040412d804a8053001c009858f1696108400a826b0892007c09781fb088a110c220801b0032020c03d809b09c2125c27880631652148429285b707de0ecc30e8d25042e014c10e88d701c62e7451d402584a2163c135800701522d7c21083d70b6e00862908b290369005e00a826b01360da40da4013813600541358563000e13840238059075e130c386870f0d4a1b6c01080250022005c009839f1a7615b4249800b0a420ed2012c09b008e0ebc38686550d4a00541358147003e09dc1358563000e018c016812d16520da411c81450882009405482090081009610b802380a60872010c09b008e0ebc38686a50e16114c00a826b000e00840318b290a42234c2cb86930ea200ec10b828d0401008604d8047075e1c34352801504d6158c008802d13710056003809b0046011c1d7870d0caa0054042891d0369005604d8023008e0ebc38686550e16114c13b84c3004a00540108017003600440238007013200a42cb86fd04a60842014c5650a9e018c11481e5047a045c0a28267030e110402d84930495008600d8011000e2d5c0108c6b025e165c07480a8804300ec057812f017500560118015025e026200ac09b0046011c1d782770e161c3c31d86db004a005413384e1011e130c0ec84fb09262f7c220810b01c6063c0e881cf012605140c48021029100560088047000e138400a8063005200ec2c282bd0bfe0032014c1db0366042a012c4530d0a001c10b805300c6009400d81f906ae07542cb40258dea)) (q (ReplayFast.packedGroup 4 0x159413b85c30e1a1c3c35286550d1a247400f8001007603dc024826b022e2ca41b4812d04ce14842208145076a007400d8bbd0022300c02980270099000600185bb03a609dc26385650b861c3c346800500222ef418c801b04ce000410340058006074c0028277098e15942e1870d0caa247400f800b0036025438f8266801730dc10b4005800e161413b84c70aca170c3868655123a007c3858453000a11a42108367072e03ac3a88ba7051a002c153801b07420042005c4c70d2202540088c0304cd001613585970492040a001c09b000e005413580130032000c10b80050a4200bc4698420800b001c031826b074600b400c835716521bac3798453093e1cec210859d052e039407f803f0591000e10b80030db21a9436b86510026006400a826b000e026c007800514fa09bc0da832f025a01741b4801f028a273422080230175001625f86d90d4a1b5c344801b04d6001c03280690d8e0e0c696801f036a006402986d90d4a1b5c32883690882001c02e8005139a04b400580ba801f000c36c86a50dae1a24328801b0026006400a826b000e026c440806500d2131436383831a5a0174002801f139a014c05d806306d204b4220800b828a0872001c0130032000c25f84c5001a220410b4003842e000c375845300260064003800b0a42) (q (ReplayFast.packedGroup 2 0x99c05080050076001c38685c3097e240a003c00303a603dc1a980a10caa247400f80bf01c10016000800d006e099c05080030b76074c54d809b04ee15940da8007015e2ecc07380a90e1a007c35286150caa086c135808b02360e8c59483690472051429084410a5100060da8007009e131c00185bb03a6) (ReplayFast.packedGroup 0 0xf40008003008e002410b40018006074c000809b036a00342b28277006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19855 : (runProg 6 (evenMask 217) (s19855,get4 s19855 0) p19855).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2220 := (m.upC 42 0 [46, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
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
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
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
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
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
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6573 := (m.poolC false [29, 33] [40] 0 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [53, 54] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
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
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h32 h64 h75 h78 h79 h81 h87 h88 h92 h93 h94 h112
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u15 := (R u79 Z724 79)
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u107 (R u75 Z2230 75) 107)
  have u105 := (R u107 (R u75 Z2234 75) 107)
  have u111 := (R u107 (R u75 Z2237 75) 107)
  have u99 := (R u107 (R u75 Z2239 75) 107)
  have u123 := (R u107 (R u75 Z2240 75) 107)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u76 := (R u107 (R u79 (R u75 Z545 75) 79) 107)
  have u73 := (R u107 (R u79 (R u75 Z551 75) 79) 107)
  have u67 := (R u107 (R u79 (R u75 Z556 75) 79) 107)
  have u91 := (R u107 (R u79 (R u75 Z557 75) 79) 107)
  have good : Claims4 f s19855 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4978 u76 76) u87 87),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1310,(R (R Z7008 u64 64) u94 94),Z1310,Z1310⟩,(R u113 Z2516 113),Z3351⟩,⟨⟨Z276,(R Z5044 u76 76),Z276,Z276⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R Z7569 u88 88) u94 94),(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,(R u49 Z2688 49),Z3661⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R Z5516 u87 87) u112 112),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,⟨Z1988,(R (R Z7790 u64 64) u94 94),Z1988,Z1988⟩,Z2867,Z3877⟩,⟨⟨Z1025,(R Z5823 u112 112),Z1025,Z1025⟩,(R u43 Z2210 43),(R (R (R Z3103 u92 92) u108 108) u123 123),(R Z4747 u76 76)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4994 u76 76) u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1341,Z7246,Z1341,Z1341⟩,(R u113 Z2554 113),Z3491⟩,⟨⟨(R u79 Z335 79),(R Z5325 u22 22),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1780,(R (R Z7657 u88 88) u94 94),Z1780,Z1780⟩,(R Z2757 u22 22),Z3733⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5597 u91 91),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z2046 u111 111),(R Z7847 u64 64),(R Z2046 u111 111),(R Z2046 u111 111)⟩,Z2946,(R (R Z4080 u76 76) u93 93)⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R Z6569 u94 94),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,(R u43 Z2251 43),(R Z3180 u64 64),(R Z4859 u32 32)⟩⟩,⟨⟨⟨Z150,(R (R Z5010 u76 76) u93 93),Z150,Z150⟩,⟨Z1416,(R Z7435 u94 94),Z1416,Z1416⟩,Z2628,Z3547⟩,⟨⟨(R u16 Z367 16),Z5386,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1876,(R (R Z7688 u92 92) u94 94),Z1876,Z1876⟩,Z2795,Z3794⟩,⟨⟨(R Z932 u81 81),(R (R Z5682 u91 91) u112 112),(R Z932 u81 81),(R Z932 u81 81)⟩,Z2064,Z2978,(R (R Z4401 u87 87) u112 112)⟩,⟨⟨Z1154,Z6788,Z1154,Z1154⟩,(R u45 Z2330 45),(R Z3235 u64 64),(R Z4944 u76 76)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5028 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1489,(R Z7509 u88 88),Z1489,Z1489⟩,Z2666,Z3593⟩,⟨⟨(R u1 Z414 1),(R (R (R Z5459 u22 22) u93 93) u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1943,(R (R Z7758 u64 64) u92 92),Z1943,Z1943⟩,Z2840,Z3842⟩,⟨⟨Z993,(R Z5754 u32 32),Z993,Z993⟩,(R Z2099 u112 112),(R u43 Z3005 43),(R Z4704 u112 112)⟩,⟨⟨(R Z1226 u32 32),(R Z6852 u94 94),(R Z1226 u32 32),(R Z1226 u32 32)⟩,(R u16 Z2453 16),Z3299,(R (R (R Z4961 u22 22) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4982 u76 76),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1314,Z7092,Z1314,Z1314⟩,(R u49 Z2524 49),Z3373⟩,⟨⟨Z289,(R (R Z5048 u76 76) u112 112),Z289,Z289⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z7601 u94 94),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u113 Z2714 113),Z3680⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R (R (R Z5537 u87 87) u93 93) u112 112),(R u16 (R u14 Z683 14) 16),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1993,(R (R Z7795 u64 64) u94 94),Z1993,Z1993⟩,Z2872,Z3881⟩,⟨⟨(R Z1038 u88 88),(R Z5846 u112 112),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u43 Z2217 43),(R u45 Z3121 45),(R Z4789 u32 32)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4998 u76 76) u91 91),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z7256 u64 64) u92 92),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,(R u113 Z2558 113),Z3500⟩,⟨⟨Z354,(R Z5342 u32 32),Z354,Z354⟩,⟨(R u43 Z1792 43),(R Z7664 u88 88),(R u43 Z1792 43),(R u43 Z1792 43)⟩,Z2771,Z3756⟩,⟨⟨(R Z905 u22 22),(R Z5614 u32 32),(R Z905 u22 22),(R Z905 u22 22)⟩,Z2050,Z2957,(R Z4092 u76 76)⟩,⟨⟨Z1131,(R (R Z6599 u64 64) u94 94),Z1131,Z1131⟩,(R u45 Z2306 45),Z3186,(R Z4864 u32 32)⟩⟩,⟨⟨⟨Z166,(R (R Z5014 u32 32) u76 76),Z166,Z166⟩,⟨Z1423,(R Z7451 u92 92),Z1423,Z1423⟩,Z2646,Z3555⟩,⟨⟨Z372,(R Z5408 u112 112),Z372,Z372⟩,⟨(R (R Z1885 u99 99) u108 108),(R Z7701 u94 94),(R (R Z1885 u99 99) u108 108),(R (R Z1885 u99 99) u108 108)⟩,Z2810,Z3810⟩,⟨⟨Z957,(R (R Z5700 u91 91) u112 112),Z957,Z957⟩,Z2068,Z2985,(R (R Z4496 u91 91) u112 112)⟩,⟨⟨Z1161,Z6800,Z1161,Z1161⟩,(R u45 Z2334 45),Z3241,(R Z4948 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5032 u76 76),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u14 Z1529 14),(R Z7523 u92 92),(R u14 Z1529 14),(R u14 Z1529 14)⟩,Z2672,Z3604⟩,⟨⟨(R u14 Z471 14),(R (R Z5476 u22 22) u112 112),(R u14 Z471 14),(R u14 Z471 14)⟩,⟨Z1956,(R Z7763 u92 92),Z1956,Z1956⟩,Z2846,Z3858⟩,⟨⟨Z997,(R (R Z5763 u32 32) u112 112),Z997,Z997⟩,(R u45 (R u43 Z2115 43) 45),Z3052,(R Z4735 u76 76)⟩,⟨⟨Z1266,Z6869,Z1266,Z1266⟩,(R u49 Z2495 49),Z3308,(R (R Z4965 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4986 u76 76) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1320,(R (R Z7117 u64 64) u88 88),Z1320,Z1320⟩,(R u49 Z2529 49),Z3405⟩,⟨⟨(R Z298 u78 78),(R Z5052 u76 76),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1749,(R Z7640 u88 88),Z1749,Z1749⟩,(R u113 Z2726 113),Z3707⟩,⟨⟨(R u79 Z764 79),(R (R Z5561 u87 87) u112 112),(R u79 Z764 79),(R u79 Z764 79)⟩,⟨Z2006,Z7812,Z2006,Z2006⟩,(R Z2888 u88 88),Z3885⟩,⟨⟨Z1056,(R Z5856 u112 112),Z1056,Z1056⟩,(R u43 Z2243 43),(R u109 Z3137 109),(R (R Z4799 u22 22) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5002 u32 32) u76 76) u93 93),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1362,(R Z7399 u88 88),Z1362,Z1362⟩,(R u49 Z2579 49),Z3517⟩,⟨⟨(R u16 Z358 16),(R (R Z5353 u32 32) u91 91),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1847,(R (R Z7677 u64 64) u88 88),Z1847,Z1847⟩,Z2776,Z3761⟩,⟨⟨Z921,(R Z5644 u112 112),Z921,Z921⟩,Z2054,Z2963,(R Z4108 u76 76)⟩,⟨⟨(R Z1144 u88 88),Z6725,(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R u45 Z2312 45),(R Z3206 u94 94),(R Z4895 u112 112)⟩⟩,⟨⟨⟨Z183,(R (R Z5018 u32 32) u76 76),Z183,Z183⟩,⟨(R Z1434 u32 32),(R Z7459 u94 94),(R Z1434 u32 32),(R Z1434 u32 32)⟩,Z2653,Z3572⟩,⟨⟨Z386,(R (R Z5418 u22 22) u87 87),Z386,Z386⟩,⟨Z1890,(R Z7726 u64 64),Z1890,Z1890⟩,Z2821,Z3817⟩,⟨⟨(R (R (R (R Z983 u67 67) u81 81) u87 87) u91 91),(R (R Z5727 u93 93) u112 112),(R (R (R (R Z983 u67 67) u81 81) u87 87) u91 91),(R (R (R (R Z983 u67 67) u81 81) u87 87) u91 91)⟩,Z2082,Z2989,(R (R Z4572 u32 32) u112 112)⟩,⟨⟨Z1172,(R (R Z6828 u64 64) u88 88),Z1172,Z1172⟩,(R u45 (R u14 Z2338 14) 45),(R (R Z3260 u111 111) u123 123),(R (R (R Z4952 u22 22) u76 76) u87 87)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z5036 u76 76),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1583,(R Z7532 u94 94),Z1583,Z1583⟩,Z2676,Z3633⟩,⟨⟨(R (R (R Z506 u73 73) u76 76) u78 78),(R (R Z5499 u22 22) u112 112),(R (R (R Z506 u73 73) u76 76) u78 78),(R (R (R Z506 u73 73) u76 76) u78 78)⟩,⟨Z1965,(R (R Z7775 u64 64) u94 94),Z1965,Z1965⟩,Z2853,Z3862⟩,⟨⟨Z1002,(R (R Z5774 u32 32) u112 112),Z1002,Z1002⟩,Z2176,(R Z3075 u64 64),(R (R Z4739 u76 76) u91 91)⟩,⟨⟨Z1278,(R Z6873 u64 64),Z1278,Z1278⟩,(R u113 Z2506 113),(R Z3315 u112 112),(R (R (R Z4969 u32 32) u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z4990 u76 76),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1324,(R Z7141 u94 94),Z1324,Z1324⟩,(R u113 Z2550 113),Z3452⟩,⟨⟨(R Z321 u15 15),(R Z5056 u76 76),(R Z321 u15 15),(R Z321 u15 15)⟩,⟨Z1769,(R (R Z7649 u88 88) u92 92),Z1769,Z1769⟩,Z2745,Z3713⟩,⟨⟨(R u16 (R u14 Z790 14) 16),(R (R Z5580 u87 87) u112 112),(R u16 (R u14 Z790 14) 16),(R u16 (R u14 Z790 14) 16)⟩,⟨Z2021,Z7834,Z2021,Z2021⟩,(R Z2892 u88 88),(R (R Z4064 u22 22) u76 76)⟩,⟨⟨(R Z1065 u22 22),(R Z5866 u112 112),(R Z1065 u22 22),(R Z1065 u22 22)⟩,(R u43 Z2247 43),Z3158,(R (R Z4821 u87 87) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5006 u76 76) u93 93),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1383 u11 11),(R (R Z7425 u88 88) u94 94),(R Z1383 u11 11),(R Z1383 u11 11)⟩,(R u113 Z2602 113),Z3525⟩,⟨⟨Z363,(R (R Z5377 u32 32) u112 112),Z363,Z363⟩,⟨Z1856,(R Z7682 u88 88),Z1856,Z1856⟩,Z2781,Z3769⟩,⟨⟨Z926,(R (R Z5661 u91 91) u93 93),Z926,Z926⟩,Z2059,Z2970,(R Z4119 u76 76)⟩,⟨⟨Z1149,Z6758,Z1149,Z1149⟩,(R u109 Z2325 109),(R Z3210 u94 94),(R (R Z4938 u76 76) u87 87)⟩⟩,⟨⟨⟨(R Z190 u67 67),(R Z5023 u76 76),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨Z1471,Z7498,Z1471,Z1471⟩,Z2662,Z3581⟩,⟨⟨(R Z402 u88 88),(R (R (R Z5426 u22 22) u87 87) u112 112),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u109 Z1924 109),(R (R Z7738 u92 92) u94 94),(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2836 u87 87),Z3828⟩,⟨⟨Z989,(R (R Z5745 u93 93) u112 112),Z989,Z989⟩,Z2091,Z2995,(R Z4656 u112 112)⟩,⟨⟨Z1211,(R Z6843 u92 92),Z1211,Z1211⟩,(R u109 Z2363 109),Z3292,(R (R (R Z4956 u22 22) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5040 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u79 Z1608 79),(R (R Z7538 u64 64) u94 94),(R u79 Z1608 79),(R u79 Z1608 79)⟩,Z2680,Z3641⟩,⟨⟨(R u16 Z577 16),(R (R Z5509 u87 87) u91 91),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1981,(R Z7784 u94 94),Z1981,Z1981⟩,(R Z2862 u64 64),Z3873⟩,⟨⟨Z1007,(R (R Z5782 u32 32) u112 112),Z1007,Z1007⟩,(R (R Z2202 u105 105) u108 108),(R (R Z3099 u108 108) u123 123),(R Z4743 u76 76)⟩,⟨⟨(R (R (R (R Z1306 u73 73) u81 81) u91 91) u93 93),Z6895,(R (R (R (R Z1306 u73 73) u81 81) u91 91) u93 93),(R (R (R (R Z1306 u73 73) u81 81) u91 91) u93 93)⟩,(R u113 Z2511 113),Z3322,(R (R (R Z4974 u76 76) u87 87) u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4979 u76 76) u91 91),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1311,(R Z7035 u64 64),Z1311,Z1311⟩,(R u113 Z2518 113),Z3353⟩,⟨⟨Z277,(R Z5045 u76 76),Z277,Z277⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),Z7585,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u94 94)⟩,(R u49 Z2694 49),Z3665⟩,⟨⟨(R u45 Z637 45),(R Z5517 u87 87),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1990,(R Z7791 u94 94),Z1990,Z1990⟩,Z2868,Z3878⟩,⟨⟨Z1031,(R Z5830 u112 112),Z1031,Z1031⟩,(R u43 Z2212 43),Z3105,(R Z4748 u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4995 u76 76) u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1342,(R Z7247 u64 64),Z1342,Z1342⟩,(R u113 Z2555 113),Z3495⟩,⟨⟨(R u79 Z341 79),(R (R Z5330 u32 32) u87 87),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1781,(R (R (R Z7659 u64 64) u88 88) u94 94),Z1781,Z1781⟩,(R Z2759 u22 22),Z3735⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z5603 u93 93) u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z2047 u99 99) u111 111),(R Z7850 u64 64),(R (R Z2047 u99 99) u111 111),(R (R Z2047 u99 99) u111 111)⟩,Z2947,(R (R Z4081 u32 32) u76 76)⟩,⟨⟨(R (R (R Z1094 u81 81) u87 87) u93 93),(R Z6573 u94 94),(R (R (R Z1094 u81 81) u87 87) u93 93),(R (R (R Z1094 u81 81) u87 87) u93 93)⟩,(R u43 Z2252 43),(R Z3181 u64 64),(R Z4860 u32 32)⟩⟩,⟨⟨⟨Z161,(R (R Z5011 u76 76) u93 93),Z161,Z161⟩,⟨Z1417,Z7442,Z1417,Z1417⟩,Z2633,Z3550⟩,⟨⟨(R u16 Z368 16),(R Z5392 u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1879,(R Z7695 u92 92),Z1879,Z1879⟩,Z2796,Z3795⟩,⟨⟨(R Z933 u81 81),(R (R Z5693 u91 91) u112 112),(R Z933 u81 81),(R Z933 u81 81)⟩,Z2065,Z2979,(R (R Z4403 u87 87) u112 112)⟩,⟨⟨Z1155,(R Z6792 u64 64),Z1155,Z1155⟩,(R u45 Z2331 45),(R Z3236 u64 64),(R Z4945 u76 76)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5029 u76 76),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1490,(R (R Z7511 u64 64) u88 88),Z1490,Z1490⟩,Z2667,Z3595⟩,⟨⟨(R Z429 u11 11),(R (R Z5460 u22 22) u93 93),(R Z429 u11 11),(R Z429 u11 11)⟩,⟨Z1944,(R Z7759 u92 92),Z1944,Z1944⟩,Z2841,Z3847⟩,⟨⟨Z994,(R (R Z5756 u32 32) u112 112),Z994,Z994⟩,(R Z2100 u112 112),(R u43 Z3009 43),(R Z4705 u112 112)⟩,⟨⟨(R (R Z1227 u22 22) u32 32),(R (R Z6855 u64 64) u94 94),(R (R Z1227 u22 22) u32 32),(R (R Z1227 u22 22) u32 32)⟩,(R Z2456 u64 64),Z3301,(R (R Z4962 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4983 u76 76),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1316,(R Z7098 u94 94),Z1316,Z1316⟩,(R u49 Z2525 49),Z3382⟩,⟨⟨(R Z294 u78 78),(R (R Z5049 u76 76) u112 112),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z7602 u94 94),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R u113 Z2718 113),Z3682⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R (R (R Z5546 u32 32) u87 87) u112 112),(R u16 (R u14 Z685 14) 16),(R u16 (R u14 Z685 14) 16)⟩,⟨Z1994,(R (R Z7796 u64 64) u94 94),Z1994,Z1994⟩,Z2874,Z3882⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5853 u112 112),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u43 Z2220 43),(R u45 Z3124 45),(R Z4794 u112 112)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4999 u76 76) u91 91),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z7261 u94 94),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,Z2575,Z3501⟩,⟨⟨(R u16 Z355 16),(R Z5347 u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u43 Z1801 43),(R Z7673 u88 88),(R u43 Z1801 43),(R u43 Z1801 43)⟩,Z2773,Z3758⟩,⟨⟨(R Z906 u22 22),(R Z5620 u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,Z2051,Z2958,(R Z4096 u76 76)⟩,⟨⟨Z1140,Z6691,Z1140,Z1140⟩,(R u45 Z2307 45),Z3189,Z4885⟩⟩,⟨⟨⟨Z167,(R (R Z5015 u32 32) u76 76),Z167,Z167⟩,⟨Z1428,(R (R Z7452 u64 64) u92 92),Z1428,Z1428⟩,Z2647,Z3557⟩,⟨⟨(R u16 Z373 16),(R Z5409 u112 112),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨(R (R Z1887 u99 99) u108 108),(R Z7702 u94 94),(R (R Z1887 u99 99) u108 108),(R (R Z1887 u99 99) u108 108)⟩,Z2815,Z3811⟩,⟨⟨Z958,(R (R Z5701 u91 91) u112 112),Z958,Z958⟩,Z2069,Z2986,(R (R Z4536 u93 93) u112 112)⟩,⟨⟨Z1164,Z6801,Z1164,Z1164⟩,(R u45 Z2335 45),Z3246,(R Z4949 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5033 u76 76),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u14 Z1538 14),(R Z7526 u92 92),(R u14 Z1538 14),(R u14 Z1538 14)⟩,Z2673,Z3613⟩,⟨⟨(R u14 Z472 14),(R (R Z5483 u22 22) u112 112),(R u14 Z472 14),(R u14 Z472 14)⟩,⟨Z1959,(R (R Z7767 u64 64) u92 92),Z1959,Z1959⟩,Z2847,Z3859⟩,⟨⟨Z999,(R Z5764 u32 32),Z999,Z999⟩,Z2155,Z3067,(R (R Z4736 u22 22) u76 76)⟩,⟨⟨Z1267,Z6870,Z1267,Z1267⟩,(R u49 Z2496 49),(R Z3311 u112 112),(R (R Z4966 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z4987 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1321,Z7125,Z1321,Z1321⟩,(R u49 Z2531 49),Z3433⟩,⟨⟨Z300,(R Z5053 u76 76),Z300,Z300⟩,⟨Z1754,(R (R (R Z7643 u88 88) u92 92) u94 94),Z1754,Z1754⟩,Z2734,Z3708⟩,⟨⟨(R u79 (R u75 Z767 75) 79),(R (R Z5577 u87 87) u112 112),(R u79 (R u75 Z767 75) 79),(R u79 (R u75 Z767 75) 79)⟩,⟨Z2017,(R Z7822 u64 64),Z2017,Z2017⟩,(R Z2889 u88 88),Z3886⟩,⟨⟨Z1057,Z5862,Z1057,Z1057⟩,(R u43 Z2244 43),(R u109 Z3139 109),(R (R Z4808 u22 22) u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5003 u76 76) u93 93),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1365,(R Z7402 u94 94),Z1365,Z1365⟩,(R u49 Z2588 49),Z3519⟩,⟨⟨Z359,(R (R Z5358 u91 91) u112 112),Z359,Z359⟩,⟨Z1849,(R Z7678 u88 88),Z1849,Z1849⟩,Z2778,Z3762⟩,⟨⟨Z922,(R Z5645 u112 112),Z922,Z922⟩,Z2055,Z2964,(R Z4112 u76 76)⟩,⟨⟨(R (R Z1145 u88 88) u94 94),(R Z6736 u88 88),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u109 Z2315 109),(R Z3207 u94 94),(R Z4896 u112 112)⟩⟩,⟨⟨⟨Z186,(R (R Z5019 u32 32) u76 76),Z186,Z186⟩,⟨(R Z1436 u32 32),(R (R Z7460 u64 64) u94 94),(R Z1436 u32 32),(R Z1436 u32 32)⟩,Z2654,Z3574⟩,⟨⟨Z392,(R (R (R Z5419 u22 22) u87 87) u91 91),Z392,Z392⟩,⟨(R u45 Z1892 45),Z7727,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2827,Z3818⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u87 87),(R (R Z5738 u93 93) u112 112),(R (R (R Z985 u67 67) u81 81) u87 87),(R (R (R Z985 u67 67) u81 81) u87 87)⟩,Z2085,Z2990,(R Z4576 u32 32)⟩,⟨⟨Z1173,Z6833,Z1173,Z1173⟩,(R u45 (R u14 Z2339 14) 45),(R (R Z3262 u111 111) u123 123),(R (R Z4953 u22 22) u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5037 u76 76) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1585,(R Z7534 u94 94),Z1585,Z1585⟩,Z2677,Z3635⟩,⟨⟨(R (R (R Z507 u73 73) u76 76) u78 78),(R (R Z5500 u22 22) u112 112),(R (R (R Z507 u73 73) u76 76) u78 78),(R (R (R Z507 u73 73) u76 76) u78 78)⟩,⟨Z1966,(R Z7778 u94 94),Z1966,Z1966⟩,Z2856,Z3863⟩,⟨⟨Z1003,(R (R Z5779 u32 32) u112 112),Z1003,Z1003⟩,Z2177,(R Z3077 u64 64),(R (R Z4740 u76 76) u93 93)⟩,⟨⟨(R (R (R (R Z1301 u73 73) u81 81) u91 91) u93 93),(R Z6877 u64 64),(R (R (R (R Z1301 u73 73) u81 81) u91 91) u93 93),(R (R (R (R Z1301 u73 73) u81 81) u91 91) u93 93)⟩,(R u113 Z2507 113),(R Z3316 u112 112),(R (R Z4970 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R (R (R Z4991 u76 76) u91 91) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1325,(R Z7142 u94 94),Z1325,Z1325⟩,(R u113 Z2551 113),Z3456⟩,⟨⟨Z323,(R (R Z5317 u22 22) u32 32),Z323,Z323⟩,⟨Z1772,(R (R (R Z7651 u64 64) u88 88) u92 92),Z1772,Z1772⟩,Z2746,Z3716⟩,⟨⟨(R u16 (R u14 Z792 14) 16),(R (R Z5587 u91 91) u93 93),(R u16 (R u14 Z792 14) 16),(R u16 (R u14 Z792 14) 16)⟩,⟨Z2032,Z7837,Z2032,Z2032⟩,(R u113 Z2924 113),(R (R Z4068 u76 76) u87 87)⟩,⟨⟨(R (R (R Z1089 u81 81) u87 87) u93 93),(R Z5867 u112 112),(R (R (R Z1089 u81 81) u87 87) u93 93),(R (R (R Z1089 u81 81) u87 87) u93 93)⟩,(R u43 Z2248 43),Z3163,(R Z4833 u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z5007 u76 76) u93 93) u112 112),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1385 u11 11),(R Z7431 u88 88),(R Z1385 u11 11),(R Z1385 u11 11)⟩,(R u113 Z2605 113),Z3540⟩,⟨⟨(R u16 Z364 16),(R Z5378 u32 32),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1858,(R (R Z7684 u64 64) u88 88),Z1858,Z1858⟩,Z2782,Z3773⟩,⟨⟨Z927,(R (R (R Z5667 u32 32) u91 91) u112 112),Z927,Z927⟩,Z2060,Z2973,(R Z4120 u76 76)⟩,⟨⟨Z1151,Z6779,Z1151,Z1151⟩,(R u109 Z2326 109),Z3211,(R Z4939 u76 76)⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u76 76),(R (R Z5024 u76 76) u112 112),(R (R Z191 u67 67) u76 76),(R (R Z191 u67 67) u76 76)⟩,⟨Z1473,(R Z7501 u88 88),Z1473,Z1473⟩,Z2663,Z3582⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R (R Z5427 u22 22) u87 87),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨(R u109 Z1925 109),(R (R Z7739 u92 92) u94 94),(R u109 Z1925 109),(R u109 Z1925 109)⟩,(R Z2837 u87 87),Z3829⟩,⟨⟨Z990,(R (R Z5746 u93 93) u112 112),Z990,Z990⟩,Z2094,Z2996,(R Z4676 u112 112)⟩,⟨⟨(R (R Z1222 u22 22) u32 32),(R (R Z6847 u64 64) u92 92),(R (R Z1222 u22 22) u32 32),(R (R Z1222 u22 22) u32 32)⟩,(R u45 (R u43 Z2383 43) 45),Z3294,(R (R Z4957 u22 22) u76 76)⟩⟩,⟨⟨⟨Z244,(R Z5041 u76 76),Z244,Z244⟩,⟨(R (R (R Z1620 u87 87) u91 91) u93 93),Z7543,(R (R (R Z1620 u87 87) u91 91) u93 93),(R (R (R Z1620 u87 87) u91 91) u93 93)⟩,Z2681,Z3652⟩,⟨⟨Z579,(R (R Z5510 u87 87) u93 93),Z579,Z579⟩,⟨Z1982,(R (R Z7786 u64 64) u94 94),Z1982,Z1982⟩,(R Z2864 u64 64),Z3874⟩,⟨⟨Z1008,(R Z5783 u32 32),Z1008,Z1008⟩,(R (R Z2203 u105 105) u108 108),(R (R Z3100 u92 92) u123 123),(R Z4744 u76 76)⟩,⟨⟨Z1307,Z6951,Z1307,Z1307⟩,(R u113 Z2512 113),Z3325,(R (R Z4975 u76 76) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4980 u76 76) u93 93),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1312,(R Z7085 u92 92),Z1312,Z1312⟩,(R u113 (R Z2521 u81 81) 113),Z3357⟩,⟨⟨Z285,(R Z5046 u76 76),Z285,Z285⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z7588 u92 92) u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u113 Z2708 113),Z3672⟩,⟨⟨(R u109 (R u79 Z659 79) 109),(R Z5519 u87 87),(R u109 (R u79 Z659 79) 109),(R u109 (R u79 Z659 79) 109)⟩,⟨Z1991,(R Z7792 u94 94),Z1991,Z1991⟩,Z2869,Z3879⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5831 u112 112),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u43 Z2213 43),(R u45 Z3108 45),(R Z4749 u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4996 u76 76) u91 91),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1353,(R (R Z7248 u92 92) u94 94),Z1353,Z1353⟩,(R u113 Z2556 113),Z3496⟩,⟨⟨(R (R Z349 u67 67) u87 87),(R (R Z5335 u87 87) u112 112),(R (R Z349 u67 67) u87 87),(R (R Z349 u67 67) u87 87)⟩,⟨Z1782,(R Z7662 u88 88),Z1782,Z1782⟩,Z2769,Z3737⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5612 u32 32) u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R (R Z2048 u99 99) u111 111),Z2949,(R (R Z4083 u32 32) u76 76)⟩,⟨⟨Z1127,(R Z6585 u94 94),Z1127,Z1127⟩,(R u45 Z2299 45),(R Z3182 u64 64),(R Z4861 u32 32)⟩⟩,⟨⟨⟨Z162,(R (R Z5012 u32 32) u76 76),Z162,Z162⟩,⟨Z1421,(R (R Z7444 u92 92) u94 94),Z1421,Z1421⟩,Z2639,Z3551⟩,⟨⟨Z369,(R Z5398 u112 112),Z369,Z369⟩,⟨Z1882,(R (R Z7696 u64 64) u92 92),Z1882,Z1882⟩,Z2797,Z3799⟩,⟨⟨Z936,(R (R Z5698 u91 91) u112 112),Z936,Z936⟩,Z2066,Z2983,(R (R Z4404 u87 87) u112 112)⟩,⟨⟨Z1158,(R Z6794 u88 88),Z1158,Z1158⟩,(R u45 Z2332 45),Z3237,(R Z4946 u76 76)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5030 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u14 Z1525 14),Z7519,(R u14 Z1525 14),(R u14 Z1525 14)⟩,Z2669,Z3596⟩,⟨⟨Z459,(R (R Z5463 u22 22) u93 93),Z459,Z459⟩,⟨Z1946,(R Z7760 u92 92),Z1946,Z1946⟩,Z2843,Z3849⟩,⟨⟨Z995,(R Z5757 u32 32),Z995,Z995⟩,(R Z2101 u112 112),(R u43 Z3018 43),(R Z4707 u112 112)⟩,⟨⟨Z1254,Z6857,Z1254,Z1254⟩,(R u49 Z2490 49),Z3303,(R (R Z4963 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4984 u76 76),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1318,(R (R Z7109 u88 88) u94 94),Z1318,Z1318⟩,(R u49 Z2526 49),Z3385⟩,⟨⟨(R Z295 u78 78),(R (R Z5050 u76 76) u112 112),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1731,(R (R Z7604 u64 64) u94 94),Z1731,Z1731⟩,(R u113 Z2719 113),Z3684⟩,⟨⟨(R u14 Z688 14),(R (R Z5547 u32 32) u87 87),(R u14 Z688 14),(R u14 Z688 14)⟩,⟨Z1995,Z7808,Z1995,Z1995⟩,Z2877,Z3883⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5854 u112 112),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u43 Z2222 43),(R u45 Z3125 45),Z4795⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5000 u76 76) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R Z7264 u64 64) u94 94),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,(R u49 Z2576 49),Z3505⟩,⟨⟨Z356,Z5348,Z356,Z356⟩,⟨(R u43 Z1802 43),(R Z7674 u88 88),(R u43 Z1802 43),(R u43 Z1802 43)⟩,Z2774,Z3759⟩,⟨⟨Z907,(R Z5638 u112 112),Z907,Z907⟩,Z2052,Z2959,(R Z4100 u76 76)⟩,⟨⟨(R (R Z1142 u88 88) u94 94),Z6713,(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u45 Z2309 45),Z3195,(R Z4889 u112 112)⟩⟩,⟨⟨⟨Z179,(R (R (R Z5016 u32 32) u76 76) u112 112),Z179,Z179⟩,⟨Z1429,(R Z7456 u94 94),Z1429,Z1429⟩,Z2650,Z3566⟩,⟨⟨Z380,(R Z5410 u112 112),Z380,Z380⟩,⟨(R (R Z1888 u99 99) u108 108),(R Z7703 u94 94),(R (R Z1888 u99 99) u108 108),(R (R Z1888 u99 99) u108 108)⟩,Z2818,Z3813⟩,⟨⟨Z959,(R (R (R Z5712 u32 32) u93 93) u112 112),Z959,Z959⟩,Z2076,Z2987,(R (R Z4569 u32 32) u112 112)⟩,⟨⟨Z1167,Z6812,Z1167,Z1167⟩,(R u45 (R u14 Z2336 14) 45),Z3252,(R Z4950 u76 76)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5034 u76 76),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1541 u22 22) u32 32),(R (R Z7530 u64 64) u92 92),(R (R Z1541 u22 22) u32 32),(R (R Z1541 u22 22) u32 32)⟩,Z2674,Z3620⟩,⟨⟨(R u14 Z478 14),(R (R Z5489 u22 22) u112 112),(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1962,(R Z7772 u94 94),Z1962,Z1962⟩,Z2850,Z3860⟩,⟨⟨Z1000,(R (R Z5769 u32 32) u112 112),Z1000,Z1000⟩,Z2169,(R Z3073 u64 64),(R (R Z4737 u76 76) u87 87)⟩,⟨⟨Z1275,Z6871,Z1275,Z1275⟩,(R u49 Z2499 49),(R Z3313 u112 112),(R (R (R Z4967 u76 76) u87 87) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z4988 u76 76),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1322,(R (R Z7128 u92 92) u94 94),Z1322,Z1322⟩,(R u49 Z2532 49),Z3434⟩,⟨⟨Z310,(R Z5054 u76 76),Z310,Z310⟩,⟨Z1756,(R (R Z7647 u88 88) u92 92),Z1756,Z1756⟩,Z2736,Z3710⟩,⟨⟨(R (R (R u79 Z774 79) u80 80) u111 111),(R (R Z5578 u87 87) u112 112),(R (R (R u79 Z774 79) u80 80) u111 111),(R (R (R u79 Z774 79) u80 80) u111 111)⟩,⟨Z2018,(R Z7826 u64 64),Z2018,Z2018⟩,(R Z2890 u88 88),(R Z3976 u76 76)⟩,⟨⟨(R Z1063 u22 22),(R Z5864 u112 112),(R Z1063 u22 22),(R Z1063 u22 22)⟩,(R u43 Z2245 43),(R u109 Z3143 109),(R Z4813 u87 87)⟩⟩,⟨⟨⟨Z87,(R (R Z5004 u76 76) u93 93),Z87,Z87⟩,⟨Z1369,Z7406,Z1369,Z1369⟩,(R u49 Z2590 49),Z3521⟩,⟨⟨Z360,(R (R Z5368 u93 93) u112 112),Z360,Z360⟩,⟨Z1850,(R Z7679 u88 88),Z1850,Z1850⟩,Z2779,Z3763⟩,⟨⟨Z923,(R Z5646 u112 112),Z923,Z923⟩,Z2056,Z2965,(R Z4116 u76 76)⟩,⟨⟨(R Z1146 u94 94),Z6742,(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u109 Z2316 109),(R Z3208 u94 94),(R Z4897 u112 112)⟩⟩,⟨⟨⟨(R (R Z188 u67 67) u76 76),(R (R Z5020 u32 32) u76 76),(R (R Z188 u67 67) u76 76),(R (R Z188 u67 67) u76 76)⟩,⟨(R Z1439 u32 32),(R Z7489 u88 88),(R Z1439 u32 32),(R Z1439 u32 32)⟩,Z2659,Z3575⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R (R Z5420 u22 22) u87 87) u93 93),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1913,(R (R Z7733 u92 92) u94 94),Z1913,Z1913⟩,Z2830,Z3823⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u91 91),(R (R Z5743 u93 93) u112 112),(R (R (R Z986 u67 67) u81 81) u91 91),(R (R (R Z986 u67 67) u81 81) u91 91)⟩,Z2087,Z2991,(R Z4604 u112 112)⟩,⟨⟨Z1174,(R (R Z6839 u92 92) u94 94),Z1174,Z1174⟩,(R u109 Z2360 109),(R (R Z3263 u111 111) u123 123),(R (R (R Z4954 u22 22) u76 76) u91 91)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z5038 u76 76),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1587,(R Z7535 u94 94),Z1587,Z1587⟩,Z2678,Z3637⟩,⟨⟨(R (R (R Z508 u73 73) u76 76) u78 78),(R (R Z5501 u22 22) u112 112),(R (R (R Z508 u73 73) u76 76) u78 78),(R (R (R Z508 u73 73) u76 76) u78 78)⟩,⟨Z1967,(R (R Z7781 u64 64) u94 94),Z1967,Z1967⟩,Z2859,Z3866⟩,⟨⟨Z1005,(R (R Z5780 u32 32) u112 112),Z1005,Z1005⟩,Z2178,(R Z3078 u64 64),(R (R Z4741 u32 32) u76 76)⟩,⟨⟨(R (R (R Z1302 u81 81) u91 91) u93 93),(R Z6889 u88 88),(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,(R u113 Z2508 113),Z3318,(R (R Z4972 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R (R (R Z4992 u32 32) u76 76) u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1328,(R (R Z7144 u64 64) u94 94),Z1328,Z1328⟩,(R u113 Z2552 113),Z3488⟩,⟨⟨(R u79 Z328 79),(R (R Z5322 u22 22) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1775,(R (R Z7652 u88 88) u94 94),Z1775,Z1775⟩,Z2748,Z3719⟩,⟨⟨(R u16 Z795 16),(R (R Z5588 u32 32) u91 91),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R (R Z2043 u99 99) u111 111),Z7843,(R (R Z2043 u99 99) u111 111),(R (R Z2043 u99 99) u111 111)⟩,(R u113 Z2928 113),(R Z4072 u76 76)⟩,⟨⟨(R (R (R Z1090 u81 81) u87 87) u93 93),(R Z5868 u112 112),(R (R (R Z1090 u81 81) u87 87) u93 93),(R (R (R Z1090 u81 81) u87 87) u93 93)⟩,(R u43 Z2249 43),Z3176,(R (R Z4844 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5008 u76 76) u93 93),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1386 u11 11),(R (R Z7433 u64 64) u88 88),(R Z1386 u11 11),(R Z1386 u11 11)⟩,(R u113 Z2614 113),Z3545⟩,⟨⟨Z365,(R Z5379 u32 32),Z365,Z365⟩,⟨Z1862,(R Z7685 u88 88),Z1862,Z1862⟩,Z2783,Z3774⟩,⟨⟨(R Z930 u81 81),(R (R Z5669 u32 32) u91 91),(R Z930 u81 81),(R Z930 u81 81)⟩,Z2061,Z2975,(R (R Z4349 u22 22) u112 112)⟩,⟨⟨Z1152,(R Z6781 u88 88),Z1152,Z1152⟩,(R u109 Z2327 109),(R Z3232 u64 64),(R (R Z4941 u76 76) u93 93)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5026 u76 76),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1487,(R (R Z7502 u88 88) u92 92),Z1487,Z1487⟩,Z2664,Z3589⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (R Z5438 u22 22) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R u109 Z1930 109),(R (R (R Z7740 u64 64) u92 92) u94 94),(R u109 Z1930 109),(R u109 Z1930 109)⟩,(R Z2838 u87 87),Z3830⟩,⟨⟨Z991,(R Z5751 u93 93),Z991,Z991⟩,(R Z2096 u112 112),Z2997,(R Z4696 u112 112)⟩,⟨⟨(R (R Z1223 u22 22) u32 32),(R Z6850 u94 94),(R (R Z1223 u22 22) u32 32),(R (R Z1223 u22 22) u32 32)⟩,(R u45 (R u43 Z2393 43) 45),Z3295,(R (R Z4959 u22 22) u76 76)⟩⟩,⟨⟨⟨Z247,(R (R Z5042 u76 76) u112 112),Z247,Z247⟩,⟨(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R Z7545 u64 64),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94),(R (R (R (R Z1672 u80 80) u88 88) u92 92) u94 94)⟩,(R u49 Z2682 49),Z3653⟩,⟨⟨(R u16 Z582 16),(R (R Z5511 u32 32) u87 87),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1983,(R Z7787 u94 94),Z1983,Z1983⟩,(R Z2865 u64 64),Z3875⟩,⟨⟨Z1018,(R Z5802 u112 112),Z1018,Z1018⟩,(R (R Z2204 u105 105) u108 108),(R (R (R Z3101 u92 92) u108 108) u123 123),(R Z4745 u76 76)⟩,⟨⟨Z1308,(R Z6976 u88 88),Z1308,Z1308⟩,(R u113 Z2513 113),Z3328,(R (R Z4976 u76 76) u87 87)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4981 u32 32) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1313,(R Z7086 u94 94),Z1313,Z1313⟩,(R u49 Z2523 49),Z3359⟩,⟨⟨Z286,(R (R Z5047 u76 76) u112 112),Z286,Z286⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z7594 u92 92),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,(R u113 Z2712 113),Z3675⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R (R (R Z5527 u87 87) u91 91) u112 112),(R u16 (R u14 Z682 14) 16),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1992,(R (R Z7793 u64 64) u94 94),Z1992,Z1992⟩,Z2871,Z3880⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5845 u112 112),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u43 Z2216 43),(R u45 Z3115 45),(R Z4750 u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4997 u76 76) u91 91) u112 112),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1354 u92 92) u94 94),(R Z7255 u92 92),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,(R u113 Z2557 113),Z3498⟩,⟨⟨Z353,(R Z5336 u87 87),Z353,Z353⟩,⟨(R u43 Z1789 43),(R Z7663 u88 88),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2770,Z3739⟩,⟨⟨(R Z904 u22 22),(R Z5613 u32 32),(R Z904 u22 22),(R Z904 u22 22)⟩,Z2049,Z2953,(R (R Z4084 u32 32) u76 76)⟩,⟨⟨Z1128,(R (R Z6597 u64 64) u94 94),Z1128,Z1128⟩,(R u45 Z2300 45),(R Z3184 u64 64),(R (R Z4863 u32 32) u112 112)⟩⟩,⟨⟨⟨Z164,(R (R Z5013 u32 32) u76 76),Z164,Z164⟩,⟨Z1422,(R Z7448 u92 92),Z1422,Z1422⟩,Z2645,Z3553⟩,⟨⟨(R u16 Z370 16),(R Z5403 u112 112),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R (R Z1884 u99 99) u108 108),(R Z7697 u94 94),(R (R Z1884 u99 99) u108 108),(R (R Z1884 u99 99) u108 108)⟩,Z2807,Z3800⟩,⟨⟨Z941,(R (R Z5699 u91 91) u112 112),Z941,Z941⟩,Z2067,Z2984,(R Z4452 u112 112)⟩,⟨⟨Z1160,(R Z6797 u94 94),Z1160,Z1160⟩,(R u45 (R u14 Z2333 14) 45),Z3239,(R (R Z4947 u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5031 u76 76) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1526,(R (R Z7522 u92 92) u94 94),Z1526,Z1526⟩,Z2671,Z3598⟩,⟨⟨(R u14 Z466 14),(R (R (R Z5468 u22 22) u32 32) u112 112),(R u14 Z466 14),(R u14 Z466 14)⟩,⟨Z1955,(R (R Z7762 u64 64) u92 92),Z1955,Z1955⟩,Z2844,Z3854⟩,⟨⟨Z996,(R Z5761 u32 32),Z996,Z996⟩,(R u45 (R u43 Z2103 43) 45),(R u43 Z3019 43),(R Z4708 u112 112)⟩,⟨⟨Z1255,Z6863,Z1255,Z1255⟩,(R u49 Z2491 49),Z3305,(R (R Z4964 u22 22) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R Z4985 u76 76),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1319,(R Z7112 u88 88),Z1319,Z1319⟩,(R u49 Z2528 49),Z3388⟩,⟨⟨Z296,(R Z5051 u76 76),Z296,Z296⟩,⟨Z1742,(R (R Z7634 u88 88) u94 94),Z1742,Z1742⟩,(R u113 Z2720 113),Z3686⟩,⟨⟨(R u14 Z696 14),(R (R Z5554 u87 87) u112 112),(R u14 Z696 14),(R u14 Z696 14)⟩,⟨Z1996,Z7809,Z1996,Z1996⟩,Z2883,Z3884⟩,⟨⟨Z1042,(R Z5855 u112 112),Z1042,Z1042⟩,(R u43 (R Z2225 u11 11) 43),(R u109 Z3134 109),Z4796⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5001 u76 76) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1361,Z7270,Z1361,Z1361⟩,(R u49 Z2578 49),Z3506⟩,⟨⟨Z357,Z5350,Z357,Z357⟩,⟨Z1837,(R Z7675 u88 88),Z1837,Z1837⟩,Z2775,Z3760⟩,⟨⟨Z920,(R Z5643 u112 112),Z920,Z920⟩,Z2053,Z2962,(R (R Z4104 u76 76) u112 112)⟩,⟨⟨(R (R Z1143 u88 88) u94 94),(R Z6719 u88 88),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u45 Z2311 45),Z3198,(R Z4894 u112 112)⟩⟩,⟨⟨⟨Z180,(R (R Z5017 u32 32) u76 76),Z180,Z180⟩,⟨Z1433,(R Z7457 u94 94),Z1433,Z1433⟩,Z2651,Z3569⟩,⟨⟨Z383,(R Z5411 u112 112),Z383,Z383⟩,⟨(R Z1889 u108 108),(R (R Z7704 u64 64) u94 94),(R Z1889 u108 108),(R Z1889 u108 108)⟩,Z2819,Z3816⟩,⟨⟨Z960,(R (R Z5715 u32 32) u93 93),Z960,Z960⟩,Z2079,Z2988,(R (R Z4571 u32 32) u112 112)⟩,⟨⟨Z1170,(R Z6823 u88 88),Z1170,Z1170⟩,(R u45 Z2337 45),(R (R Z3258 u111 111) u123 123),(R Z4951 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5035 u76 76),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1572,(R Z7531 u94 94),Z1572,Z1572⟩,Z2675,Z3632⟩,⟨⟨Z505,(R (R Z5494 u22 22) u112 112),Z505,Z505⟩,⟨Z1964,(R Z7773 u94 94),Z1964,Z1964⟩,Z2852,Z3861⟩,⟨⟨Z1001,(R Z5770 u32 32),Z1001,Z1001⟩,Z2175,(R Z3074 u64 64),(R Z4738 u76 76)⟩,⟨⟨Z1276,Z6872,Z1276,Z1276⟩,(R u49 Z2505 49),(R Z3314 u112 112),(R (R (R Z4968 u76 76) u87 87) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R Z4989 u76 76),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1323,(R Z7134 u92 92),Z1323,Z1323⟩,(R u113 Z2549 113),Z3437⟩,⟨⟨Z316,(R Z5055 u76 76),Z316,Z316⟩,⟨Z1768,(R (R Z7648 u88 88) u92 92),Z1768,Z1768⟩,Z2737,Z3712⟩,⟨⟨(R u16 (R u14 Z788 14) 16),(R (R Z5579 u87 87) u112 112),(R u16 (R u14 Z788 14) 16),(R u16 (R u14 Z788 14) 16)⟩,⟨Z2020,Z7833,Z2020,Z2020⟩,(R Z2891 u88 88),(R Z4032 u112 112)⟩,⟨⟨(R Z1064 u22 22),(R Z5865 u112 112),(R Z1064 u22 22),(R Z1064 u22 22)⟩,(R u43 Z2246 43),(R u109 Z3145 109),(R (R Z4816 u32 32) u87 87)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5005 u76 76) u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1381 u11 11),(R Z7410 u64 64),(R Z1381 u11 11),(R Z1381 u11 11)⟩,(R u49 Z2591 49),Z3524⟩,⟨⟨(R u16 Z361 16),(R Z5373 u32 32),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1853,(R (R Z7681 u64 64) u88 88),Z1853,Z1853⟩,Z2780,Z3765⟩,⟨⟨Z924,(R (R (R Z5658 u91 91) u93 93) u112 112),Z924,Z924⟩,Z2057,Z2968,(R Z4117 u76 76)⟩,⟨⟨(R (R Z1147 u88 88) u94 94),(R Z6755 u94 94),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u109 Z2317 109),(R Z3209 u94 94),(R (R Z4937 u22 22) u76 76)⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z5021 u76 76),(R (R Z189 u67 67) u76 76),(R (R Z189 u67 67) u76 76)⟩,⟨Z1468,(R Z7492 u94 94),Z1468,Z1468⟩,Z2660,Z3579⟩,⟨⟨(R Z401 u80 80),(R (R (R Z5421 u22 22) u32 32) u87 87),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u109 Z1918 109),(R (R Z7737 u92 92) u94 94),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2835 u87 87),Z3826⟩,⟨⟨(R (R (R (R Z988 u67 67) u81 81) u87 87) u91 91),(R (R Z5744 u93 93) u112 112),(R (R (R (R Z988 u67 67) u81 81) u87 87) u91 91),(R (R (R (R Z988 u67 67) u81 81) u87 87) u91 91)⟩,Z2088,Z2994,(R Z4632 u112 112)⟩,⟨⟨Z1208,(R Z6842 u92 92),Z1208,Z1208⟩,(R u109 Z2361 109),Z3291,(R (R (R Z4955 u22 22) u76 76) u93 93)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5039 u76 76),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1590,(R Z7536 u94 94),Z1590,Z1590⟩,Z2679,Z3639⟩,⟨⟨(R u16 Z576 16),(R (R Z5502 u22 22) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1969,(R Z7783 u94 94),Z1969,Z1969⟩,(R Z2861 u64 64),Z3868⟩,⟨⟨Z1006,(R (R Z5781 u32 32) u112 112),Z1006,Z1006⟩,Z2201,Z3089,(R Z4742 u76 76)⟩,⟨⟨(R (R (R Z1305 u73 73) u81 81) u93 93),(R Z6892 u94 94),(R (R (R Z1305 u73 73) u81 81) u93 93),(R (R (R Z1305 u73 73) u81 81) u93 93)⟩,(R u113 Z2509 113),Z3320,(R (R Z4973 u76 76) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z4993 u76 76) u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1330,(R Z7205 u92 92),Z1330,Z1330⟩,(R u113 Z2553 113),Z3489⟩,⟨⟨Z330,(R Z5323 u22 22),Z330,Z330⟩,⟨Z1778,(R (R Z7656 u88 88) u94 94),Z1778,Z1778⟩,(R Z2756 u22 22),Z3722⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z5593 u91 91) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z2044 u99 99) u111 111),(R Z7845 u64 64),(R (R Z2044 u99 99) u111 111),(R (R Z2044 u99 99) u111 111)⟩,(R (R Z2942 u105 105) u123 123),(R (R Z4076 u76 76) u91 91)⟩,⟨⟨(R (R Z1091 u81 81) u87 87),(R (R Z6457 u88 88) u94 94),(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,(R u43 Z2250 43),(R Z3179 u64 64),(R (R Z4854 u93 93) u112 112)⟩⟩,⟨⟨⟨Z141,(R (R Z5009 u76 76) u93 93),Z141,Z141⟩,⟨Z1415,(R Z7434 u92 92),Z1415,Z1415⟩,(R (R Z2626 u99 99) u123 123),Z3546⟩,⟨⟨Z366,(R Z5385 u112 112),Z366,Z366⟩,⟨Z1875,(R (R Z7686 u64 64) u88 88),Z1875,Z1875⟩,Z2787,Z3793⟩,⟨⟨(R Z931 u81 81),(R (R Z5670 u32 32) u91 91),(R Z931 u81 81),(R Z931 u81 81)⟩,Z2063,Z2976,(R (R Z4352 u22 22) u112 112)⟩,⟨⟨Z1153,(R Z6784 u94 94),Z1153,Z1153⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R Z3234 u64 64),(R (R Z4942 u32 32) u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5027 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1488,(R (R Z7503 u88 88) u94 94),Z1488,Z1488⟩,Z2665,Z3591⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z5449 u22 22) u91 91) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨(R u109 Z1931 109),(R Z7754 u92 92),(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2839 u87 87),Z3831⟩,⟨⟨Z992,(R Z5753 u32 32),Z992,Z992⟩,(R Z2097 u112 112),Z2998,(R Z4700 u112 112)⟩,⟨⟨(R Z1224 u22 22),(R Z6851 u94 94),(R Z1224 u22 22),(R Z1224 u22 22)⟩,(R u45 (R u43 Z2394 43) 45),Z3297,(R (R Z4960 u22 22) u76 76)⟩⟩,⟨⟨⟨(R Z270 u22 22),(R Z5043 u76 76),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(R Z7556 u64 64),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,(R u49 Z2687 49),Z3654⟩,⟨⟨(R Z589 u11 11),(R Z5513 u87 87),(R Z589 u11 11),(R Z589 u11 11)⟩,⟨Z1985,(R Z7788 u94 94),Z1985,Z1985⟩,(R Z2866 u64 64),Z3876⟩,⟨⟨Z1019,(R Z5810 u112 112),Z1019,Z1019⟩,(R (R Z2205 u105 105) u108 108),(R (R (R Z3102 u92 92) u108 108) u123 123),(R (R Z4746 u76 76) u112 112)⟩,⟨⟨Z1309,(R Z7005 u94 94),Z1309,Z1309⟩,(R u113 Z2515 113),Z3337,(R (R Z4977 u76 76) u87 87)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19855 ok19855)
