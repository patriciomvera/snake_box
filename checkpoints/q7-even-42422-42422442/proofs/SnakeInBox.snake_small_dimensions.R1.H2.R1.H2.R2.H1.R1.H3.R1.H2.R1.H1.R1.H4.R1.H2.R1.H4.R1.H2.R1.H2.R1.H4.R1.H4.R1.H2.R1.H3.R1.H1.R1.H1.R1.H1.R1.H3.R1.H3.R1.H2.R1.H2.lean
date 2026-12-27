import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s20504 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1143997876691763224) (lf 90117) (lf 90117)) (node (lf 57728186064937) (lf 123158993305676) (lf 57728186064937) (lf 57728186064937)) (node (lf 62127843434573) (lf 134151156957264) (lf 62127843434573) (lf 62127843434573)) (lf 16712106216)) (node (node (lf 2885787659) (lf 1116979577059786780) (lf 2885787659) (lf 2885787659)) (node (lf 12148170899) (lf 9150593979034708475980) (lf 12148170899) (lf 12148170899)) (node (lf 6510321693) (lf 11409162282) (lf 6510321693) (lf 6510321693)) (lf 3326259)) (node (node (lf 97316511015049) (lf 1144046255204073500) (lf 97316511015049) (lf 97316511015049)) (node (lf 12013887643) (lf 6272532573176966791180) (lf 12013887643) (lf 12013887643)) (lf 66527500754985) (lf 3424633)) (node (node (lf 10551960982613777367054) (lf 1080969471201902632) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 57729259987013) (lf 792711603501269006) (lf 57729259987013) (lf 57729259987013)) (lf 1080995317913796814) (lf 684626310076760080))) (node (node (node (lf 1409359877) (lf 1008889885857480728) (lf 1409359877) (lf 1409359877)) (node (lf 3288703013) (lf 8264961099116549947444) (lf 3288703013) (lf 3288703013)) (node (lf 62127843385361) (lf 8707628904894762926116) (lf 62127843385361) (lf 62127843385361)) (lf 17114808558)) (node (node (lf 80999653353768227677749252) (lf 12080021532) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 7852171301) (lf 6493893499862860808200) (lf 7852171301) (lf 7852171301)) (node (lf 1585320401457348688) (lf 11811815472) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3375433)) (node (node (lf 46730922074131) (lf 112160789856286) (lf 46730922074131) (lf 46730922074131)) (node (lf 35738356211743) (lf 10738565132) (lf 35738356211743) (lf 35738356211743)) (lf 1117020816129425608) (lf 900827137522073616)) (node (node (lf 123705863905425) (lf 116559775957036) (lf 123705863905425) (lf 123705863905425)) (node (lf 7181279307) (lf 9002812830075578630164) (lf 7181279307) (lf 7181279307)) (lf 13577312605488510992432) (lf 86871082516496))) (node (node (node (lf 13221666949) (lf 139648178307096) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577741) (lf 7527136373262611120182) (lf 130304007577741) (lf 130304007577741)) (node (lf 974871) (lf 8560172045895129923620) (lf 974871) (lf 974871)) (lf 3178765)) (node (node (lf 1171471) (lf 864791188308672540) (lf 1171471) (lf 1171471)) (node (lf 93696104703966975552176150) (lf 8781388844198808289288) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1990887) (lf 15570108472) (lf 1990887) (lf 1990887)) (lf 3539285)) (node (node (lf 954846693886673028) (lf 7822284265248361283614) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 4362592305) (lf 8707628891700623392780) (lf 4362592305) (lf 4362592305)) (lf 15772246187) (lf 105564055535656)) (node (node (lf 1351717) (lf 8855392013067104190508) (lf 1351717) (lf 1351717)) (node (lf 100344827939109294114947140) (lf 1044925284241702948) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 16846332147) (lf 116557896908816))) (node (node (node (lf 40134926016521) (lf 7822320290746845429784) (lf 40134926016521) (lf 40134926016521)) (node (lf 11216124835161333661712) (lf 7600977398250670227520) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 679963) (lf 11140530214) (lf 679963) (lf 679963)) (lf 3359007)) (node (node (lf 44531361898509) (lf 1144024264971190300) (lf 44531361898509) (lf 44531361898509)) (node (lf 66524279136281) (lf 96766150443016) (lf 66524279136281) (lf 66524279136281)) (node (lf 15638241477) (lf 1071986461069115472) (lf 15638241477) (lf 15638241477)) (lf 3309923)) (node (node (lf 10805780617) (lf 16107044904) (lf 10805780617) (lf 10805780617)) (node (lf 46734412161093) (lf 107761535320076) (lf 46734412161093) (lf 46734412161093)) (lf 1080994218402152652) (lf 13826023502)) (node (node (lf 31338833174565) (lf 116560447045686) (lf 31338833174565) (lf 31338833174565)) (node (lf 1062970472097415308) (lf 96767761317936) (lf 1062970472097415308) (lf 1062970472097415308)) (lf 136905641074869) (lf 8265060158517142978576)))) (node (node (node (node (lf 1138821) (lf 6641539518842936737816) (lf 1138821) (lf 1138821)) (node (lf 11611234443) (lf 136353267253326) (lf 11611234443) (lf 11611234443)) (node (lf 44535523123217) (lf 15839002732) (lf 44535523123217) (lf 44535523123217)) (lf 8523833451)) (node (node (lf 11476770955) (lf 100059182333980) (lf 11476770955) (lf 11476770955)) (node (lf 16308920467) (lf 9372063005305799114848) (lf 16308920467) (lf 16308920467)) (node (lf 761933) (lf 134151828045866) (lf 761933) (lf 761933)) (lf 3162431)) (node (node (lf 97317584773261) (lf 1008893184392364062) (lf 97317584773261) (lf 97317584773261)) (node (lf 137451705614490) (lf 78074720927756) (lf 137451705614490) (lf 137451705614490)) (lf 66527500509225) (lf 3219847)) (node (node (lf 87971601793166) (lf 1117002666804314152) (lf 87971601793166) (lf 87971601793166)) (node (lf 57729259970569) (lf 765699907515662356) (lf 57729259970569) (lf 57729259970569)) (lf 1974385) (lf 7822104113566684741648))) (node (node (node (lf 4630618117) (lf 6715389545532692463640) (lf 4630618117) (lf 4630618117)) (node (lf 3020201997) (lf 7822284277342989189172) (lf 3020201997) (lf 3020201997)) (node (lf 942163) (lf 792723699739787300) (lf 942163) (lf 942163)) (lf 3162371)) (node (node (lf 81000834017453136398098436) (lf 13690830876) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 134702322458773) (lf 792721504474628104) (lf 134702322458773) (lf 134702322458773)) (node (lf 15101304993) (lf 8781713125362212110384) (lf 15101304993) (lf 15101304993)) (lf 3162443)) (node (node (lf 46732801155093) (lf 131951999451166) (lf 46732801155093) (lf 46732801155093)) (node (lf 1432179870104207390) (lf 738667308461096972) (lf 1432179870104207390) (lf 1432179870104207390)) (lf 7315742795) (lf 918841536568459288)) (node (node (lf 1008894837821472912) (lf 7379508371979579588652) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 15772262603) (lf 9932570644) (lf 15772262603) (lf 15772262603)) (lf 132507192107241) (lf 954842291477217296))) (node (node (node (lf 2617319431) (lf 9371756720948718764056) (lf 2617319431) (lf 2617319431)) (node (lf 1062946280693907596) (lf 9150449851752004452406) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 2040021) (lf 8707908128071660404772) (lf 2040021) (lf 2040021)) (lf 3522833)) (node (node (lf 87420906365063) (lf 1144014369366392860) (lf 87420906365063) (lf 87420906365063)) (node (lf 12752183474) (lf 8560036922513145774088) (lf 12752183474) (lf 12752183474)) (node (lf 1990851) (lf 107764890763326) (lf 1990851) (lf 1990851)) (lf 3391835)) (node (node (lf 1677910035) (lf 9371864810638310735902) (lf 1677910035) (lf 1677910035)) (node (lf 106115624206496) (lf 8560081960708442816524) (lf 106115624206496) (lf 106115624206496)) (lf 7584194661) (lf 12080930868)) (node (node (lf 810742502000967812) (lf 100067638165556) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130305886871749) (lf 91270202982438) (lf 130305886871749) (lf 130305886871749)) (lf 2007157) (lf 139647641436176))) (node (node (node (lf 84122371432583) (lf 9371864807339775852568) (lf 84122371432583) (lf 84122371432583)) (node (lf 132504104607889) (lf 7822347334334842257472) (lf 132504104607889) (lf 132504104607889)) (node (lf 104576584825608356753915930) (lf 130853024677926) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3490079)) (node (node (lf 26939175837705) (lf 1117004865827602460) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638497305) (lf 1098953083654176776) (lf 31339638497305) (lf 31339638497305)) (node (lf 15906676901) (lf 8781713156148537688168) (lf 15906676901) (lf 15906676901)) (lf 3342697)) (node (node (lf 2080595979) (lf 900818886352863272) (lf 2080595979) (lf 2080595979)) (node (lf 125907840344261) (lf 8707908114877520871436) (lf 125907840344261) (lf 125907840344261)) (lf 1080994217999302828) (lf 16644595832)) (node (node (lf 26940786663433) (lf 139650191573046) (lf 26940786663433) (lf 26940786663433)) (node (lf 61028197556239) (lf 11812470832) (lf 61028197556239) (lf 61028197556239)) (lf 1103514964915290292) (lf 711652306021744664)))) (node (node (node (node (lf 1138823) (lf 8855148807692109463576) (lf 1138823) (lf 1138823)) (node (lf 3288703019) (lf 136353669906516) (lf 3288703019) (lf 3288703019)) (node (lf 53331750395977) (lf 747687701855387684) (lf 53331750395977) (lf 53331750395977)) (lf 1007733)) (node (node (lf 13624270987) (lf 113254932480028) (lf 13624270987) (lf 13624270987)) (node (lf 31339638579221) (lf 6124949611188743929864) (lf 31339638579221) (lf 31339638579221)) (node (lf 15101305037) (lf 1098975073886732336) (lf 15101305037) (lf 15101305037)) (lf 3375425)) (node (node (lf 792721505079378060) (lf 6641602572536254922782) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 532533) (lf 81373255860236) (lf 532533) (lf 532533)) (lf 132506789404873) (lf 3359103)) (node (node (lf 104464276209806) (lf 1117015860944044072) (lf 104464276209806) (lf 104464276209806)) (node (lf 12101532530700077023240) (lf 10738630676) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 62129856913489) (lf 9663905808))) (node (node (node (lf 9463472261) (lf 105563317338136) (lf 9463472261) (lf 9463472261)) (node (lf 97318390292645) (lf 8855337974269622157364) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262509879364) (lf 9002812838871671652388) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 3293443)) (node (node (lf 112711552868493) (lf 16107044892) (lf 112711552868493) (lf 112711552868493)) (node (lf 1098977826827436180) (lf 1062937482117349384) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 942187) (lf 134152230699056) (lf 942187) (lf 942187)) (lf 3440975)) (node (node (lf 83418980840616371656237074) (lf 9150395795362336374814) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 17114341567) (lf 8560027917512914272268) (lf 17114341567) (lf 17114341567)) (lf 16040960235) (lf 1335324)) (node (node (lf 303139) (lf 7379517379178834346028) (lf 303139) (lf 303139)) (node (lf 8634004080183119200394) (lf 127553281785876) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 132507124990184) (lf 94567664025616))) (node (node (node (lf 4765048839) (lf 9150404799263056248856) (lf 4765048839) (lf 4765048839)) (node (lf 26941055115281) (lf 9371846809433940754486) (lf 26941055115281) (lf 26941055115281)) (node (lf 1843353) (lf 93469628776486) (lf 1843353) (lf 1843353)) (lf 3293461)) (node (node (lf 113810124955783) (lf 954868679756480540) (lf 113810124955783) (lf 113810124955783)) (node (lf 35737953558581) (lf 6494019600652427411464) (lf 35737953558581) (lf 35737953558581)) (node (lf 7852597349) (lf 1062957271447371844) (lf 7852597349) (lf 7852597349)) (lf 3440993)) (node (node (lf 3691241495) (lf 9372062969021915398174) (lf 3691241495) (lf 3691241495)) (node (lf 106115624206496) (lf 882782497342423052) (lf 106115624206496) (lf 106115624206496)) (lf 7315497005) (lf 12214362166)) (node (node (lf 8412526040113556504708) (lf 116560312827956) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 121509793800333) (lf 792727003643379754) (lf 121509793800333) (lf 121509793800333)) (lf 8121131093) (lf 9150404794865009737744))) (node (node (node (lf 110511187435657) (lf 86864103194652) (lf 110511187435657) (lf 110511187435657)) (node (lf 131954281685136) (lf 9150539929242110165056) (lf 131954281685136) (lf 131954281685136)) (node (lf 2056395) (lf 8707655929791062081578) (lf 2056395) (lf 2056395)) (lf 3211559)) (node (node (lf 10035389073414974177288) (lf 1117005965339246620) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 66524816023593) (lf 107761266884616) (lf 66524816023593) (lf 66524816023593)) (node (lf 7449944167) (lf 130857722298476) (lf 7449944167) (lf 7449944167)) (lf 3162479)) (node (node (lf 1269907) (lf 918834384642424872) (lf 1269907) (lf 1269907)) (node (lf 8412670172896167502018) (lf 130851279847436) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 69826572574799) (lf 1116991671687872547)) (node (node (lf 57727112241161) (lf 116561118134336) (lf 57727112241161) (lf 57727112241161)) (node (lf 131405532717199) (lf 129753110380600) (lf 131405532717199) (lf 131405532717199)) (lf 8523800679) (lf 819738698689249304)))) (node (node (node (node (lf 1597579) (lf 819738698689347608) (lf 1597579) (lf 1597579)) (node (lf 59926403964965) (lf 139653010145376) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750395921) (lf 91270471270436) (lf 53331750395921) (lf 53331750395921)) (lf 14093884496544902529118)) (node (node (lf 24740957921293) (lf 139646432772124) (lf 24740957921293) (lf 24740957921293)) (node (lf 3825639461) (lf 8559919828922833928200) (lf 3825639461) (lf 3825639461)) (node (lf 778319) (lf 107763951239216) (lf 778319) (lf 778319)) (lf 3178821)) (node (node (lf 82814444134824463330082835) (lf 98966650126366) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 434221) (lf 87970325921804) (lf 434221) (lf 434221)) (lf 136905372803273) (lf 3506559)) (node (node (lf 106113677910161) (lf 100067101294636) (lf 106113677910161) (lf 106113677910161)) (node (lf 128106595131529) (lf 90169885884436) (lf 128106595131529) (lf 128106595131529)) (lf 62129722695729) (lf 900799095143366672))) (node (node (node (lf 10000375941) (lf 116558433779736) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125925) (lf 9371954894725486215220) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704470204565) (lf 1071946878650089508) (lf 134704470204565) (lf 134704470204565)) (lf 3211529)) (node (node (lf 7527046280383705464964) (lf 864790088797028380) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34638441930791) (lf 6493992579054663139336) (lf 34638441930791) (lf 34638441930791)) (node (lf 1990885) (lf 1062957271447273528) (lf 1990885) (lf 1990885)) (lf 3391829)) (node (node (lf 99516071190661) (lf 8264961087021922041886) (lf 99516071190661) (lf 99516071190661)) (node (lf 17114325175) (lf 6494019602851450667020) (lf 17114325175) (lf 17114325175)) (lf 16846282987) (lf 116561319460892)) (node (node (lf 1351843) (lf 9371765739143089799212) (lf 1351843) (lf 1351843)) (node (lf 59928820162629) (lf 747687708834709540) (lf 59928820162629) (lf 59928820162629)) (lf 132507124957360) (lf 98965710602256))) (node (node (node (lf 1122313) (lf 7822284261949826400280) (lf 1122313) (lf 1122313)) (node (lf 62126769446953) (lf 7600959383852160712768) (lf 62126769446953) (lf 62126769446953)) (node (lf 1007709) (lf 1044926379994841126) (lf 1007709) (lf 1007709)) (lf 3490073)) (node (node (lf 927828394321764486) (lf 927851479636181020) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 35737953558553) (lf 8707628889501600137224) (lf 35737953558553) (lf 35737953558553)) (node (lf 7852564549) (lf 134153572876356) (lf 7852564549) (lf 7852564549)) (lf 3539297)) (node (node (lf 1261038683667218452) (lf 12885426216) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 614467) (lf 9395699724) (lf 614467) (lf 614467)) (lf 132507057823949) (lf 12885450816)) (node (node (lf 126456052375714) (lf 139650057355316) (lf 126456052375714) (lf 126456052375714)) (node (lf 990904631520952460) (lf 1098971778305130538) (lf 990904631520952460) (lf 990904631520952460)) (lf 7852433461) (lf 9371810759746200797200))) (node (node (node (lf 900803497552822404) (lf 918821190502694940) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 92487031301390908245950482) (lf 9372062987713613070400) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1810525) (lf 8560172049193664806954) (lf 1810525) (lf 1810525)) (lf 3162419)) (node (node (lf 79724190736521) (lf 1144030862041055260) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819259547) (lf 127552476479496) (lf 12819259547) (lf 12819259547)) (lf 15638257831) (lf 3391859)) (node (node (lf 10478164980977407000588) (lf 900825483422728232) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670172895966150788) (lf 10738581518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 132507192090831) (lf 1144019869408149568)) (node (node (lf 31338833158153) (lf 139650862661696) (lf 31338833158153) (lf 31338833158153)) (node (lf 15973605518) (lf 107762877595716) (lf 15973605518) (lf 15973605518)) (lf 66528306077753) (lf 927825091356753944))))) (node (node (node (node (node (lf 155659) (lf 711652306692849688) (lf 155659) (lf 155659)) (node (lf 57727649128457) (lf 139651667968076) (lf 57727649128457) (lf 57727649128457)) (node (lf 44535523155985) (lf 1310800) (lf 44535523155985) (lf 44535523155985)) (lf 2056315)) (node (node (lf 5033271307) (lf 1144001175226662940) (lf 5033271307) (lf 5033271307)) (node (lf 16308936883) (lf 9371954907919625748556) (lf 16308936883) (lf 16308936883)) (node (lf 6241820749) (lf 8707908131370195288106) (lf 6241820749) (lf 6241820749)) (lf 3359031)) (node (node (lf 97317584773263) (lf 1144050653250650140) (lf 97317584773263) (lf 97317584773263)) (node (lf 16845791403) (lf 6493893502061884063756) (lf 16845791403) (lf 16845791403)) (lf 66528037642313) (lf 3449251)) (node (node (lf 88521357615247) (lf 1116998268757737512) (lf 88521357615247) (lf 88521357615247)) (node (lf 57729259986953) (lf 792711605111881742) (lf 57729259986953) (lf 57729259986953)) (lf 1144046262788374734) (lf 83572547584016))) (node (node (node (lf 4630585349) (lf 1080947480969150488) (lf 4630585349) (lf 4630585349)) (node (lf 3288702989) (lf 9150404814656219037748) (lf 3288702989) (lf 3288702989)) (node (lf 62128917192721) (lf 93469494558756) (lf 62128917192721) (lf 62128917192721)) (lf 17114808510)) (node (node (lf 81000834017446539126980612) (lf 12214255644) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7852171285) (lf 81372987424776) (lf 7852171285) (lf 7852171285)) (node (lf 1585320401457348688) (lf 8707908134668730171440) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3408201)) (node (node (lf 46731190509587) (lf 113260301500446) (lf 46731190509587) (lf 46731190509587)) (node (lf 69823350956087) (lf 6125057699778824273932) (lf 69823350956087) (lf 69823350956087)) (lf 1117024664621465800) (lf 918841536031588368)) (node (node (lf 123708011454617) (lf 123156845821996) (lf 123708011454617) (lf 123708011454617)) (node (lf 7181295691) (lf 97866467393556) (lf 7181295691) (lf 7181295691)) (lf 13577312605488510795824) (lf 9664004112))) (node (node (node (lf 13221798021) (lf 6715425574329711493144) (lf 13221798021) (lf 13221798021)) (node (lf 130303739076749) (lf 7822284278442500816950) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422855913029654) (lf 1044925280483409956) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 3244301)) (node (node (lf 43432789811215) (lf 918834384642424860) (lf 43432789811215) (lf 43432789811215)) (node (lf 93696104730989123407757334) (lf 90169080578056) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1892547) (lf 1099008059235991608) (lf 1892547) (lf 1892547)) (lf 3359063)) (node (node (lf 954862087250813074) (lf 9371810767442782191646) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 4362543153) (lf 93467883945996) (lf 4362543153) (lf 4362543153)) (lf 9224444023324234301610) (lf 107215269134376)) (node (node (lf 88255274414894044026257412) (lf 8855446056262632734764) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 100344237589254090412032012) (lf 1062939682751217700) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 16443662515) (lf 123154966773776))) (node (node (node (lf 40134926082057) (lf 9150485864056349065240) (lf 40134926082057) (lf 40134926082057)) (node (lf 106114751766673) (lf 7822338327135587500096) (lf 106114751766673) (lf 106114751766673)) (node (lf 1007691) (lf 11140726822) (lf 1007691) (lf 1007691)) (lf 3408159)) (node (node (lf 26939175854089) (lf 927853678659469340) (lf 26939175854089) (lf 26939175854089)) (node (lf 35737953542185) (lf 1044909887320424456) (lf 35737953542185) (lf 35737953542185)) (node (lf 15638241445) (lf 15838576720) (lf 15638241445) (lf 15638241445)) (lf 3342691)) (node (node (lf 87971199090824) (lf 16643981352) (lf 87971199090824) (lf 87971199090824)) (node (lf 97926681079912863791333380) (lf 1044912086343876620) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1080994218402152620) (lf 14228676692)) (node (node (lf 22542605918217) (lf 123157516910646) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 1044931881311469616) (lf 1695823) (lf 1695823)) (lf 1117027414004498644) (lf 9150503874056812068880)))) (node (node (node (node (lf 1204357) (lf 6715326495137909162008) (lf 1204357) (lf 1204357)) (node (lf 15772000427) (lf 139651802185806) (lf 15772000427) (lf 15772000427)) (node (lf 62128917192783) (lf 15973220462) (lf 62128917192783) (lf 62128917192783)) (lf 2089211)) (node (node (lf 13624254603) (lf 105557411561500) (lf 13624254603) (lf 13624254603)) (node (lf 8929043885775664726162) (lf 5239505895649074839560) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 6241755165) (lf 97868346441776) (lf 6241755165) (lf 6241755165)) (lf 3211583)) (node (node (lf 97317584773257) (lf 1116979577059868702) (lf 97317584773257) (lf 97317584773257)) (node (lf 137451705548954) (lf 720657313635139596) (lf 137451705548954) (lf 137451705548954)) (lf 108807456308923179341512744) (lf 3391869)) (node (node (lf 104464343359642) (lf 1008918473160097832) (lf 104464343359642) (lf 104464343359642)) (node (lf 57729796874249) (lf 792721505279934484) (lf 57729796874249) (lf 57729796874249)) (lf 62129856946281) (lf 9150269686876188377104))) (node (node (node (lf 2483200005) (lf 9371720692151699734552) (lf 2483200005) (lf 2483200005)) (node (lf 7315234853) (lf 8265006135112823734324) (lf 7315234853) (lf 7315234853)) (node (lf 679955) (lf 8560081973902582349860) (lf 679955) (lf 679955)) (lf 3195139)) (node (node (lf 112709673787531) (lf 13825064988) (lf 112709673787531) (lf 112709673787531)) (node (lf 99517749035156) (lf 87970057486344) (lf 99517749035156) (lf 99517749035156)) (node (lf 15101296800) (lf 9003074054247129382960) (lf 15101296800) (lf 15101296800)) (lf 3391821)) (node (node (lf 46731190509573) (lf 136350046027806) (lf 46731190509573) (lf 46731190509573)) (node (lf 1432213955031851062) (lf 7010501415318493364236) (lf 1432213955031851062) (lf 1432213955031851062)) (lf 7315742763) (lf 954870333587488792)) (node (node (lf 1008911880453079192) (lf 8264952087519248678956) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 13758980235) (lf 9002893894868871446548) (lf 13758980235) (lf 13758980235)) (lf 132507192107185) (lf 1008885487810969616))) (node (node (node (lf 2617368583) (lf 7084369463003828371480) (lf 2617368583) (lf 2617368583)) (node (lf 1062944631225090188) (lf 9371810780636921724982) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1745049) (lf 127554355527716) (lf 1745049) (lf 1745049)) (lf 3391763)) (node (node (lf 113809185431687) (lf 900825483422728220) (lf 113809185431687) (lf 113809185431687)) (node (lf 12282380454) (lf 8707610875103090622472) (lf 12282380454) (lf 12282380454)) (node (lf 1990819) (lf 12751339582) (lf 1990819) (lf 1990819)) (lf 3318163)) (node (node (lf 2080579607) (lf 9150593953745941037086) (lf 2080579607) (lf 2080579607)) (node (lf 12953567408) (lf 8707655913298387664908) (lf 12953567408) (lf 12953567408)) (lf 7584194637) (lf 12080144436)) (node (node (lf 1026919682631049378) (lf 105565196386356) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 112713566560397) (lf 1044926383753330726) (lf 112713566560397) (lf 112713566560397)) (lf 8121131123) (lf 6715425569931664982032))) (node (node (node (lf 110510650499207) (lf 9150593950447406153752) (lf 110510650499207) (lf 110510650499207)) (node (lf 105564995944592) (lf 8265069192104676802624) (lf 105564995944592) (lf 105564995944592)) (node (lf 1810635) (lf 134151559610406) (lf 1810635) (lf 1810635)) (lf 3522847)) (node (node (lf 44531361882121) (lf 1144026463994478620) (lf 44531361882121) (lf 44531361882121)) (node (lf 66524279119913) (lf 9127264264) (lf 66524279119913) (lf 66524279119913)) (node (lf 16443547845) (lf 129757942218856) (lf 16443547845) (lf 16443547845)) (lf 3178861)) (node (node (lf 10671579283) (lf 1080962874132037672) (lf 10671579283) (lf 10671579283)) (node (lf 112713432342661) (lf 127552744914956) (lf 112713432342661) (lf 112713432342661)) (lf 1957999) (lf 17047249022)) (node (node (lf 57727649128487) (lf 109964048269376) (lf 57727649128487) (lf 57727649128487)) (node (lf 100948774286038799349235726) (lf 97867272749106) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 1117027413064843444) (lf 83565568294936)))) (node (node (node (node (lf 1204359) (lf 9150296712871999160344) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 139652204838996) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843418185) (lf 8560036937906308562980) (lf 62127843418185) (lf 62127843418185)) (lf 958573)) (node (node (lf 13624500363) (lf 123151745089564) (lf 13624500363) (lf 13624500363)) (node (lf 3557187621) (lf 6493884492663606050824) (lf 3557187621) (lf 3557187621)) (node (lf 14832804045) (lf 11811618864) (lf 14832804045) (lf 14832804045)) (lf 3440961)) (node (node (lf 792721505079378056) (lf 6715389548831227346974) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 532525) (lf 738678309214519308) (lf 532525) (lf 532525)) (lf 136904835915977) (lf 3383707)) (node (node (lf 88521357598865) (lf 1144037459110920232) (lf 88521357598865) (lf 88521357598865)) (node (lf 12101532530700077006856) (lf 6567779561946705330196) (lf 12101532530700077006856) (lf 12101532530700077006856)) (lf 62129856913457) (lf 810727101253779472))) (node (node (node (lf 10000343173) (lf 109961363914776) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292621) (lf 9150485879449511854132) (lf 97318390292621) (lf 97318390292621)) (node (lf 12544200348022960848916) (lf 97867541135396) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 3318163)) (node (node (lf 112711552835717) (lf 16643981340) (lf 112711552835717) (lf 112711552835717)) (node (lf 134152566636692) (lf 10738532360) (lf 134152566636692) (lf 134152566636692)) (node (lf 106994141370981130044981282) (lf 127555295051826) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3457359)) (node (node (lf 83418980840616371454885892) (lf 9371756724247253647390) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 106115691372703) (lf 8707601870102859120652) (lf 106115691372703) (lf 106115691372703)) (lf 16846266603) (lf 548892)) (node (node (lf 319523) (lf 8264961094718503436332) (lf 319523) (lf 319523)) (node (lf 1679437) (lf 129752305074196) (lf 1679437) (lf 1679437)) (lf 1085498367919587504) (lf 6641602564839673528336))) (node (node (node (lf 9597689991) (lf 9371765728147973521432) (lf 9597689991) (lf 9597689991)) (node (lf 62125695672361) (lf 9150512902146787754038) (lf 62125695672361) (lf 62125695672361)) (node (lf 2040009) (lf 792724797640802342) (lf 2040009) (lf 2040009)) (lf 3375385)) (node (node (lf 711647915559436422) (lf 1008911876090232860) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 31339772813337) (lf 765686707202113544) (lf 31339772813337) (lf 31339772813337)) (node (lf 7047258181) (lf 13153992772) (lf 7047258181) (lf 7047258181)) (lf 3473761)) (node (node (lf 1253401) (lf 11543085096) (lf 1253401) (lf 1253401)) (node (lf 12953452704) (lf 76971183112204) (lf 12953452704) (lf 12953452704)) (lf 110016382146554406048989228) (lf 13087719478)) (node (node (lf 10847144904496058220550) (lf 123157382692916) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130305886822541) (lf 93469226237994) (lf 130305886822541) (lf 130305886822541)) (lf 8121131061) (lf 7379562399781945344016))) (node (node (node (lf 684626317392527492) (lf 10603446300) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1466419) (lf 9371900858127027437632) (lf 1466419) (lf 1466419)) (node (lf 1663131) (lf 96768432144426) (lf 1663131) (lf 1663131)) (lf 3326247)) (node (node (lf 10035389090457605750796) (lf 1144027563506122780) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 66524816023577) (lf 1062924286098538504) (lf 66524816023577) (lf 66524816023577)) (node (lf 7047274535) (lf 134156257230956) (lf 7047274535) (lf 7047274535)) (lf 3457393)) (node (node (lf 1269899) (lf 1008906378532012072) (lf 1269899) (lf 1269899)) (node (lf 7822338331541218279556) (lf 134149814779916) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 69826438324303) (lf 1008913531129298998)) (node (node (lf 31339370061861) (lf 123158187999296) (lf 31339370061861) (lf 31339370061861)) (node (lf 15973605578) (lf 130852622024760) (lf 15973605578) (lf 15973605578)) (lf 8523800631) (lf 864774695634042904)))) (node (node (node (node (lf 1597587) (lf 864774695634141208) (lf 1597587) (lf 1597587)) (node (lf 3020251149) (lf 139654083887216) (lf 3020251149) (lf 3020251149)) (node (lf 62127843418129) (lf 6494019616045590200356) (lf 62127843418129) (lf 62127843418129)) (lf 14093884496544902398014)) (node (node (lf 42333143965709) (lf 11543085084) (lf 42333143965709) (lf 42333143965709)) (node (lf 3825639445) (lf 8707493781512778776584) (lf 3825639445) (lf 3825639445)) (node (lf 1040479) (lf 1044931877553176624) (lf 1040479) (lf 1040479)) (lf 3195205)) (node (node (lf 12013707411) (lf 100066161770526) (lf 12013707411) (lf 12013707411)) (node (lf 434205) (lf 882793497290637324) (lf 434205) (lf 434205)) (lf 9150666052579048063176) (lf 878285499884830736)) (node (node (lf 123705863954577) (lf 105564659515436) (lf 123705863954577) (lf 123705863954577)) (node (lf 127556839309448) (lf 93468420816916) (lf 127556839309448) (lf 127556839309448)) (lf 62129722499121) (lf 1008885487810871312))) (node (node (node (lf 11074117765) (lf 123155503644696) (lf 11074117765) (lf 11074117765)) (node (lf 130303739125901) (lf 9150666023434607001652) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098999269653250196) (lf 1098968476816965668) (lf 1098999269653250196) (lf 1098999269653250196)) (lf 3227913)) (node (node (lf 918828891648401546) (lf 1008905279020367900) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 93694038668630720082395158) (lf 738665109437841416) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1876163) (lf 13153894456) (lf 1876163) (lf 1876163)) (lf 3424597)) (node (node (lf 117110136316053) (lf 9150404802561591132190) (lf 117110136316053) (lf 117110136316053)) (node (lf 17114325151) (lf 7010528436916257636364) (lf 17114325151) (lf 17114325151)) (lf 16040943819) (lf 139648916504604)) (node (node (lf 1368227) (lf 8855355984270085161004) (lf 1368227) (lf 1368227)) (node (lf 44535388872717) (lf 765702107344224292) (lf 44535388872717) (lf 44535388872717)) (lf 132506990739632) (lf 100065222246416))) (node (node (node (lf 40134925950981) (lf 8855301930079440338968) (lf 40134925950981) (lf 40134925950981)) (node (lf 62125695639569) (lf 7822320312737077985344) (lf 62125695639569) (lf 62125695639569)) (node (lf 761883) (lf 1062940778772758566) (lf 761883) (lf 761883)) (lf 3391773)) (node (node (lf 927828394254614662) (lf 954873077803057180) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 66524816023607) (lf 93467615510536) (lf 66524816023607) (lf 66524816023607)) (node (lf 6778560549) (lf 1062977062656868432) (lf 6778560549) (lf 6778560549)) (lf 3162467)) (node (node (lf 1261038683667218440) (lf 13422362664) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1614019) (lf 8707718963693170966540) (lf 1614019) (lf 1614019)) (lf 132507057823917) (lf 13087801408)) (node (node (lf 126455045701766) (lf 105565330604086) (lf 126455045701766) (lf 126455045701766)) (node (lf 1062962225558880396) (lf 11409817642) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 136905641320629) (lf 7527172381168909221904))) (node (node (node (lf 900803498022609030) (lf 954849988058529820) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11289920812058490978322) (lf 9371900862525073948744) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 6510321749) (lf 107763548586026) (lf 6510321749) (lf 6510321749)) (lf 3195187)) (node (node (lf 88520417992845) (lf 1117015860944044060) (lf 88520417992845) (lf 88520417992845)) (node (lf 16845889715) (lf 129751499767816) (lf 16845889715) (lf 16845889715)) (lf 16040911015) (lf 3252619)) (node (node (lf 1302559) (lf 918839882200645672) (lf 1302559) (lf 1302559)) (node (lf 5302198343) (lf 90169483231246) (lf 5302198343) (lf 5302198343)) (lf 132507192058063) (lf 954873085252239432)) (node (node (lf 57728185999397) (lf 116561655005256) (lf 57728185999397) (lf 57728185999397)) (node (lf 130855776895118) (lf 1098986071956291652) (lf 130855776895118) (lf 130855776895118)) (lf 1693419988264583272) (lf 954846689523630104))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 6346391613663047041048) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57728185999369) (lf 116562057658446) (lf 57728185999369) (lf 57728185999369)) (node (lf 53331750412361) (lf 1062977066146562152) (lf 53331750412361) (lf 53331750412361)) (lf 1040507)) (node (node (lf 9597722763) (lf 327708) (lf 9597722763) (lf 9597722763)) (node (lf 12282388627) (lf 9372062994310682837068) (lf 12282388627) (lf 12282388627)) (node (lf 761941) (lf 127554758180906) (lf 761941) (lf 761941)) (lf 3424567)) (node (node (lf 88520417976457) (lf 10603528222) (lf 88520417976457) (lf 88520417976457)) (node (lf 104465551409306) (lf 639588116658765836) (lf 104465551409306) (lf 104465551409306)) (lf 66528037642281) (lf 3506553)) (node (node (lf 105014166282395) (lf 1144019866924613672) (lf 105014166282395) (lf 105014166282395)) (node (lf 57729796874309) (lf 9529917454) (lf 57729796874309) (lf 57729796874309)) (lf 1144046262788341966) (lf 7084234350616960499728))) (node (node (node (lf 1409392645) (lf 1116976278524985368) (lf 1409392645) (lf 1409392645)) (node (lf 7315267629) (lf 9371765743541136310324) (lf 7315267629) (lf 7315267629)) (node (lf 101553901283135817486237712) (lf 792723698129174564) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 140204511707326)) (node (node (lf 81000834017453136398098442) (lf 12885426204) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 99517816152213) (lf 738678308946083848) (lf 99517816152213) (lf 99517816152213)) (node (lf 193520556818524) (lf 8781695110963702595632) (lf 193520556818524) (lf 193520556818524)) (lf 3424585)) (node (node (lf 29139004497941) (lf 116558836432926) (lf 29139004497941) (lf 29139004497941)) (node (lf 69823350956063) (lf 6272631652368769122316) (lf 69823350956063) (lf 69823350956063)) (lf 1117024664621449416) (lf 13087473688)) (node (node (lf 123708011454609) (lf 136350985551916) (lf 123708011454609) (lf 123708011454609)) (node (lf 99740291179273090748661770) (lf 1062930883168108564) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 13577312605488242360368) (lf 864770297587630096))) (node (node (node (lf 7231862348606289805445) (lf 7084360455804573614104) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 792728653582860428) (lf 8265006136212335362102) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1843413) (lf 1062939679261327396) (lf 1843413) (lf 1843413)) (lf 3375377)) (node (node (lf 87420906365067) (lf 1008906378532012060) (lf 87420906365067) (lf 87420906365067)) (node (lf 105015642841255) (lf 6494001586253917896712) (lf 105015642841255) (lf 105015642841255)) (node (lf 1990891) (lf 15838576696) (lf 1990891) (lf 1990891)) (lf 3424599)) (node (node (lf 954862087049461892) (lf 7822320294045380313118) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1441187619047669808) (lf 7231916387398939181068) (lf 1441187619047669808) (lf 1441187619047669808)) (lf 1941613) (lf 819749693805658147)) (node (node (lf 99517413499013) (lf 9371954890327439704108) (lf 99517413499013) (lf 99517413499013)) (node (lf 100344827939109294114947084) (lf 11007164452) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 16846315699) (lf 131951059927056))) (node (node (node (lf 79791760605864921497911300) (lf 8265060162915189489688) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 132504104607917) (lf 8855355995265201438784) (lf 132504104607917) (lf 132504104607917)) (node (lf 614427) (lf 127554489745446) (lf 614427) (lf 614427)) (lf 3440927)) (node (node (lf 44531361898505) (lf 1008918473160097820) (lf 44531361898505) (lf 44531361898505)) (node (lf 35737953542169) (lf 1062924286098341896) (lf 35737953542169) (lf 35737953542169)) (node (lf 16443613413) (lf 15972810832) (lf 16443613413) (lf 16443613413)) (lf 3211625)) (node (node (lf 2080612379) (lf 17046683688) (lf 2080612379) (lf 2080612379)) (node (lf 97926681115941660810297348) (lf 1062926485121794060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 1080994218401956012) (lf 15033983072)) (node (node (lf 57727112241189) (lf 131953610063926) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028331806735) (lf 1062946279820984368) (lf 61028331806735) (lf 61028331806735)) (lf 1117027414004498612) (lf 9150539902853831098384)))) (node (node (node (node (lf 1335429) (lf 7526983234382605828120) (lf 1335429) (lf 1335429)) (node (lf 1053936882281627786) (lf 123159530176596) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 53331750412305) (lf 16375873652) (lf 53331750412305) (lf 53331750412305)) (lf 2056435)) (node (node (lf 10403045515) (lf 109955994943516) (lf 10403045515) (lf 10403045515)) (node (lf 1482805) (lf 720652915320127496) (lf 1482805) (lf 1482805)) (node (lf 761885) (lf 96762392412208) (lf 761885) (lf 761885)) (lf 3326271)) (node (node (lf 720655664502898824) (lf 1144001175226744862) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 137450900242586) (lf 6493920523659648335884) (lf 137450900242586) (lf 137450900242586)) (lf 108807751456828358694338600) (lf 3416479)) (node (node (lf 855771900802187406) (lf 1080976068271767592) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12101532530700077023300) (lf 87970862792724) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 62129856946257) (lf 711647907975233552))) (node (node (node (lf 4630683653) (lf 98966247473176) (lf 4630683653) (lf 4630683653)) (node (lf 59926403915789) (lf 9150449850652492824628) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 8707655926492527198244) (lf 1744981) (lf 1744981)) (lf 3227907)) (node (node (lf 112711552835723) (lf 14227767324) (lf 112711552835723) (lf 112711552835723)) (node (lf 134152566751396) (lf 87970057682952) (lf 134152566751396) (lf 134152566751396)) (node (lf 876645) (lf 129754184122416) (lf 876645) (lf 876645)) (lf 3457357)) (node (node (lf 46732801187861) (lf 139648580960286) (lf 46732801187861) (lf 46732801187861)) (node (lf 12953575607) (lf 7231862344203410636812) (lf 12953575607) (lf 12953575607)) (lf 7449960523) (lf 1080971123154092056)) (node (node (lf 1008911880453079184) (lf 8855247897879028072492) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15772278987) (lf 9932767252) (lf 15772278987) (lf 15772278987)) (lf 132507192074417) (lf 1080943082922639376))) (node (node (node (lf 4764852231) (lf 7527091320773662916632) (lf 4764852231) (lf 4764852231)) (node (lf 1062946280693858444) (lf 7822320307239519846454) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1843401) (lf 129753378816036) (lf 1843401) (lf 1843401)) (lf 3178773)) (node (node (lf 113810124972175) (lf 918839882200645660) (lf 113810124972175) (lf 113810124972175)) (node (lf 12752183462) (lf 8781397851398063046664) (lf 12752183462) (lf 12752183462)) (node (lf 8929278100447367282850) (lf 129755123646526) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375457)) (node (node (lf 1677910023) (lf 9150666011339979096094) (lf 1677910023) (lf 1677910023)) (node (lf 12953567392) (lf 9002803818478277361676) (lf 12953567392) (lf 12953567392)) (lf 7584194605) (lf 13087703092)) (node (node (lf 1026915284114751620) (lf 112162266251316) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 130305886871693) (lf 1062940782262845478) (lf 130305886871693) (lf 130305886871693)) (lf 7852679253) (lf 9150395787665754980368))) (node (node (node (lf 84122371432581) (lf 9371954879332323426328) (lf 84122371432581) (lf 84122371432581)) (node (lf 131954281685164) (lf 8265096213702441074752) (lf 131954281685164) (lf 131954281685164)) (node (lf 2056413) (lf 792726998274670634) (lf 2056413) (lf 2056413)) (lf 3227941)) (node (node (lf 44533509398541) (lf 954876376337989660) (lf 44533509398541) (lf 44533509398541)) (node (lf 66524279119897) (lf 104462731952136) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443547813) (lf 130857453863016) (lf 16443547813) (lf 16443547813)) (lf 3195245)) (node (node (lf 10671579275) (lf 1116991671687872552) (lf 10671579275) (lf 10671579275)) (node (lf 125908377247941) (lf 9003074034455920082956) (lf 125908377247941) (lf 125908377247941)) (lf 69826572574827) (lf 819754091852234787)) (node (node (lf 31338833174537) (lf 112163071557696) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929465358) (lf 11946688562) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 8523817079) (lf 10200776728)))) (node (node (node (node (lf 1597575) (lf 9371657641756916432920) (lf 1597575) (lf 1597575)) (node (lf 3020251173) (lf 131956428636256) (lf 3020251173) (lf 3020251173)) (node (lf 44535388905489) (lf 8707610890496253411364) (lf 44535388905489) (lf 44535388905489)) (lf 1711434936395595868)) (node (node (lf 7453250302387237781643) (lf 131948911853596) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 3557187605) (lf 630578718380752904) (lf 3557187605) (lf 3557187605)) (node (lf 123160135106764) (lf 104465416306736) (lf 123160135106764) (lf 123160135106764)) (lf 3522881)) (node (node (lf 792721505079361672) (lf 8264916051025648255006) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 532509) (lf 765699906978791436) (lf 532509) (lf 532509)) (lf 136905372803301) (lf 3408255)) (node (node (lf 106113677910169) (lf 1117024657037197352) (lf 106113677910169) (lf 106113677910169)) (node (lf 15638012101) (lf 738671706507608084) (lf 15638012101) (lf 15638012101)) (lf 62129856716849) (lf 819734300642738192))) (node (node (node (lf 11074084997) (lf 112160387203096) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 9371864822732938641460) (lf 130304007577771) (lf 130304007577771)) (node (lf 12544308438262509879316) (lf 1044925280483213348) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 3350935)) (node (node (lf 774698310208405636) (lf 17046683676) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1499191) (lf 6125057697579801018376) (lf 1499191) (lf 1499191)) (node (lf 1892581) (lf 129754318340146) (lf 1892581) (lf 1892581)) (lf 3244369)) (node (node (lf 99516071190675) (lf 7379517371482252951582) (lf 99516071190675) (lf 99516071190675)) (node (lf 140200686117023) (lf 90169349013516) (lf 140200686117023) (lf 140200686117023)) (lf 15906726091) (lf 1597468)) (node (node (lf 352291) (lf 8855256905078282829868) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 130851816718356) (lf 59928551710789) (lf 59928551710789)) (lf 1085498367919587504) (lf 6715389541134645952528))) (node (node (node (lf 11208302727) (lf 7379562404179991855128) (lf 11208302727) (lf 11208302727)) (node (lf 35737416605713) (lf 9150593966940080570422) (lf 35737416605713) (lf 35737416605713)) (node (lf 1646745) (lf 8560081975002093977638) (lf 1646745) (lf 1646745)) (lf 3408153)) (node (node (lf 927820697673220230) (lf 1080969471201902620) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 66524279136309) (lf 7231889363602151653384) (lf 66524279136309) (lf 66524279136309)) (node (lf 7315693637) (lf 8707908145663846449220) (lf 7315693637) (lf 7315693637)) (lf 3490145)) (node (node (lf 31337759285257) (lf 12080021544) (lf 31337759285257) (lf 31337759285257)) (node (lf 565315) (lf 1062926485121597452) (lf 565315) (lf 565315)) (lf 132507057873101) (lf 12885426211)) (node (node (lf 88859811120682653817520134) (lf 131953475846196) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 130306960629901) (lf 882798996190953514) (lf 130306960629901) (lf 130306960629901)) (lf 66528305913909) (lf 7600923328666862616592))) (node (node (node (lf 7379382255801213173892) (lf 810734797835190300) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11289650596080848748562) (lf 8855446067257749012544) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 2056347) (lf 11408965674) (lf 2056347) (lf 2056347)) (lf 3162411)) (node (node (lf 10035389090457605750792) (lf 1008922871206674460) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 66524279021593) (lf 9127460872) (lf 66524279021593) (lf 66524279021593)) (node (lf 7449927719) (lf 134156391448686) (lf 7449927719) (lf 7449927719)) (lf 3482023)) (node (node (lf 1946378261) (lf 1116992771199516712) (lf 1946378261) (lf 1946378261)) (node (lf 8412634141899923931268) (lf 792721504877281294) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 69826438291535) (lf 918841539252813888)) (node (node (lf 26940786647049) (lf 131954281152576) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893189774) (lf 1310776) (lf 13893189774) (lf 13893189774)) (lf 2039929) (lf 900803493189877784)))) (node (node (node (node (lf 7158066364012550996100) (lf 918817891967893528) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7315234859) (lf 139654620758136) (lf 7315234859) (lf 7315234859)) (node (lf 62128917192777) (lf 765702101975515172) (lf 62128917192777) (lf 62128917192777)) (lf 14093884496544365527102)) (node (node (lf 42334217707533) (lf 918828887084204060) (lf 42334217707533) (lf 42334217707533)) (node (lf 7852204085) (lf 76974940848136) (lf 7852204085) (lf 7852204085)) (node (lf 778271) (lf 1062946276331094064) (lf 778271) (lf 778271)) (lf 3227973)) (node (node (lf 97866870849683) (lf 105563719991326) (lf 97866870849683) (lf 97866870849683)) (node (lf 368669) (lf 87970326118412) (lf 368669) (lf 368669)) (lf 1117024664621465828) (lf 13087408144)) (node (node (lf 123708011454623) (lf 109962706092076) (lf 123708011454623) (lf 123708011454623)) (node (lf 1663051) (lf 8707655917696434176020) (lf 1663051) (lf 1663051)) (lf 62129454063665) (lf 1116971880478375952))) (node (node (node (lf 13221601413) (lf 131951596797976) (lf 13221601413) (lf 13221601413)) (node (lf 97318390243469) (lf 9372062981116543303732) (lf 97318390243469) (lf 97318390243469)) (node (lf 974919) (lf 11006312484) (lf 974919) (lf 974919)) (lf 3293449)) (node (node (lf 918828891447050372) (lf 1116991671687872540) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 93696104730989123407855654) (lf 8560027915313891016712) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1876131) (lf 655416) (lf 1876131) (lf 1876131)) (lf 3473749)) (node (node (lf 117110136283269) (lf 9371765731446508404766) (lf 117110136283269) (lf 117110136283269)) (node (lf 1144019871287656606) (lf 765688907835981836) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16040943787) (lf 13087522846)) (node (node (lf 1400995) (lf 9150503889449974857772) (lf 1400995) (lf 1400995)) (node (lf 59928820162573) (lf 792723705108496420) (lf 59928820162573) (lf 59928820162573)) (lf 7852679219) (lf 105562780467216))) (node (node (node (lf 22541666230281) (lf 9150449835259330035736) (lf 22541666230281) (lf 22541666230281)) (node (lf 62126769446929) (lf 8265042170506912530496) (lf 62126769446929) (lf 62126769446929)) (node (lf 680011) (lf 1071947978161717286) (lf 680011) (lf 680011)) (lf 3440925)) (node (node (lf 1187857) (lf 1080973869248479260) (lf 1187857) (lf 1187857)) (node (lf 31339772715033) (lf 792708304966385672) (lf 31339772715033) (lf 31339772715033)) (node (lf 15906709733) (lf 1071984262045827152) (lf 15906709733) (lf 15906709733)) (lf 3195235)) (node (node (lf 88520954912905) (lf 14227767336) (lf 88520954912905) (lf 88520954912905)) (node (lf 1663171) (lf 104463000387596) (lf 1663171) (lf 1663171)) (lf 132507057627309) (lf 13423370312)) (node (node (lf 1035927981061849222) (lf 112162400469046) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1062970472097464460) (lf 801737501433020464) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 134706483601589) (lf 7822320286348798918672))) (node (node (node (lf 900803498022609028) (lf 1008893184392282140) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 12282405043) (lf 8855446071655795523656) (lf 12282405043) (lf 12282405043)) (node (lf 6510321741) (lf 1044928579018293290) (lf 6510321741) (lf 6510321741)) (lf 3227955)) (node (node (lf 97316511015053) (lf 1144037459110920220) (lf 97316511015053) (lf 97316511015053)) (node (lf 12819194011) (lf 130851011411976) (lf 12819194011) (lf 12819194011)) (lf 130857454854310) (lf 3375481)) (node (node (lf 10551960965571011592206) (lf 927847081589604392) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1646665) (lf 91268994875406) (lf 1646665) (lf 1646665)) (lf 140203907735759) (lf 954875284275494988)) (node (node (lf 57727112224777) (lf 113263388508236) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535523156041) (lf 13154648132) (lf 44535523156041) (lf 44535523156041)) (lf 1693419988264583224) (lf 1008889885857382424))))) (node (node (node (node (node (lf 1106053) (lf 86871619387416) (lf 1106053) (lf 1106053)) (node (lf 10994736873683535806474) (lf 123159127523406) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434569) (lf 15570567272) (lf 62127843434569) (lf 62127843434569)) (lf 8523833459)) (node (node (lf 10403029131) (lf 98959536488476) (lf 10403029131) (lf 10403029131)) (node (lf 16308953267) (lf 9150666047623862812768) (lf 16308953267) (lf 16308953267)) (node (lf 6241820701) (lf 129753781469226) (lf 6241820701) (lf 6241820701)) (lf 3506487)) (node (node (lf 97316510998665) (lf 819741997224230942) (lf 97316510998665) (lf 97316510998665)) (node (lf 137451705614506) (lf 639588118269378572) (lf 137451705614506) (lf 137451705614506)) (lf 62129453998121) (lf 3187075)) (node (node (lf 105014166282383) (lf 954873077803057192) (lf 105014166282383) (lf 105014166282383)) (node (lf 44535120437257) (lf 9530114062) (lf 44535120437257) (lf 44535120437257)) (lf 1144045712696983758) (lf 7526956208386795044880))) (node (node (node (lf 2483134469) (lf 94568200896536) (lf 2483134469) (lf 2483134469)) (node (lf 59926672416781) (lf 7527136372163099492404) (lf 59926672416781) (lf 59926672416781)) (node (lf 696403) (lf 7231916400593078714404) (lf 696403) (lf 696403)) (lf 17114710206)) (node (node (lf 81000834017453136196747268) (lf 13422362652) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 134702322573477) (lf 747685508200841224) (lf 134702322573477) (lf 134702322573477)) (node (lf 193520556818512) (lf 127555160834096) (lf 193520556818512) (lf 193520556818512)) (lf 3457353)) (node (node (lf 46731190542357) (lf 123155906297886) (lf 46731190542357) (lf 46731190542357)) (node (lf 69823216672799) (lf 6493992581253686394892) (lf 69823216672799) (lf 69823216672799)) (lf 7449976939) (lf 900827138058944536)) (node (node (lf 864779649745617040) (lf 139649520484396) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13893214411) (lf 1098959680723943444) (lf 13893214411) (lf 13893214411)) (lf 13577312604388730732592) (lf 918813493921382416))) (node (node (node (lf 1006706695) (lf 9150395792063801491480) (lf 1006706695) (lf 1006706695)) (node (lf 1062946280693907620) (lf 8855301946572114755638) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1745097) (lf 11006509092) (lf 1745097) (lf 1745097)) (lf 3440913)) (node (node (lf 113809185431691) (lf 1116992771199516700) (lf 113809185431691) (lf 113809185431691)) (node (lf 104465887019174) (lf 747672308692598792) (lf 104465887019174) (lf 104465887019174)) (node (lf 1925315) (lf 16375513144) (lf 1925315) (lf 1925315)) (lf 3359067)) (node (node (lf 954862087250813060) (lf 9150503881753393463326) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 106115691323553) (lf 792710505600253964) (lf 106115691323553) (lf 106115691323553)) (lf 7315742797) (lf 12080021539)) (node (node (lf 125906229502117) (lf 9372062976718496792620) (lf 125906229502117) (lf 125906229502117)) (node (lf 100344827939109294114897932) (lf 792724804620124198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 137455330025650) (lf 136349106503696))) (node (node (node (lf 79791760605869319544422404) (lf 9150503878454858579992) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 132503030833297) (lf 9371864829330008408128) (lf 132503030833297) (lf 132503030833297)) (node (lf 1007643) (lf 129753513033766) (lf 1007643) (lf 1007643)) (lf 3473695)) (node (node (lf 44533509398543) (lf 1080976068271767580) (lf 44533509398543) (lf 44533509398543)) (node (lf 66524816023605) (lf 1071931485487300616) (lf 66524816023605) (lf 66524816023605)) (node (lf 15906676933) (lf 16375513168) (lf 15906676933) (lf 15906676933)) (lf 3309929)) (node (node (lf 2080595987) (lf 864790088797028392) (lf 2080595987) (lf 2080595987)) (node (lf 117111747322053) (lf 9395896332) (lf 117111747322053) (lf 117111747322053)) (lf 1067481769849749676) (lf 16107724912)) (node (node (lf 31339370061863) (lf 136351656640566) (lf 31339370061863) (lf 31339370061863)) (node (lf 43435743043599) (lf 1098975076840013872) (lf 43435743043599) (lf 43435743043599)) (lf 1117027414004367540) (lf 9150593946049359642640)))) (node (node (node (node (lf 1597573) (lf 8264852997332330070040) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 131955623329876) (lf 1417261) (lf 1417261)) (node (lf 62127843434513) (lf 6494001601647080685604) (lf 62127843434513) (lf 62127843434513)) (lf 2056427)) (node (node (lf 11476787339) (lf 112155286634524) (lf 11476787339) (lf 11476787339)) (node (lf 3825639475) (lf 6051162634893771505672) (lf 3825639475) (lf 3825639475)) (node (lf 15101305045) (lf 1044931877552980016) (lf 15101305045) (lf 15101305045)) (lf 3350935)) (node (node (lf 792713258540826760) (lf 94568603549726) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 1126004372394033306) (lf 8707529812508821061644) (lf 1126004372394033306) (lf 1126004372394033306)) (lf 136905372803303) (lf 3506557)) (node (node (lf 104464343359630) (lf 1117004865827602472) (lf 104464343359630) (lf 104464343359630)) (node (lf 12101424440460528091144) (lf 1098966279941685268) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 62129856946225) (lf 79167521783824))) (node (node (node (lf 4630814725) (lf 100065759117336) (lf 4630814725) (lf 4630814725)) (node (lf 7315234829) (lf 9371810779537410097204) (lf 7315234829) (lf 7315234829)) (node (lf 64327135043605) (lf 96768029491236) (lf 64327135043605) (lf 64327135043605)) (lf 3252619)) (node (node (lf 112709673787525) (lf 15033171996) (lf 112709673787525) (lf 112709673787525)) (node (lf 134152566751380) (lf 1044923083607834632) (lf 134152566751380) (lf 134152566751380)) (node (lf 942183) (lf 130853695766576) (lf 942183) (lf 942183)) (lf 3359055)) (node (node (lf 83417800140907063963435012) (lf 8264952079822667284510) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12953575583) (lf 738667310071709708) (lf 12953575583) (lf 12953575583)) (lf 7449960491) (lf 286748)) (node (node (lf 1008911880453030032) (lf 9150395803058917769260) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13893197963) (lf 9003056024455457079316) (lf 13893197963) (lf 13893197963)) (lf 132507057856689) (lf 1116971880478474256))) (node (node (node (lf 2617434119) (lf 8264961083723387158552) (lf 2617434119) (lf 2617434119)) (node (lf 1450033) (lf 8265042165009354391606) (lf 1450033) (lf 1450033)) (node (lf 2040033) (lf 134151425392676) (lf 2040033) (lf 2040033)) (lf 3227925)) (node (node (lf 113810124955787) (lf 927847081589604380) (lf 113810124955787) (lf 113810124955787)) (node (lf 104465887019174) (lf 91268592222216) (lf 104465887019174) (lf 104465887019174)) (node (lf 7315726437) (lf 130854635290686) (lf 7315726437) (lf 7315726437)) (lf 3408225)) (node (node (lf 3691192343) (lf 9372026940224896368670) (lf 3691192343) (lf 3691192343)) (node (lf 106115624206496) (lf 96766418878476) (lf 106115624206496) (lf 106115624206496)) (lf 62129722466349) (lf 12214255651)) (node (node (lf 1026919682161262724) (lf 113261777895476) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629957) (lf 11141382182) (lf 130306960629957) (lf 130306960629957)) (lf 8121131109) (lf 9371756716550672252944))) (node (node (node (lf 110510650499205) (lf 9150666008041444212760) (lf 110510650499205) (lf 110510650499205)) (node (lf 131953275011216) (lf 8855392024062220468288) (lf 131953275011216) (lf 131953275011216)) (node (lf 1810587) (lf 8560081977201117233194) (lf 1810587) (lf 1810587)) (lf 3162407)) (node (node (lf 44533509398537) (lf 1008919572671741980) (lf 44533509398537) (lf 44533509398537)) (node (lf 35737953443865) (lf 8707745983091911983112) (lf 35737953443865) (lf 35737953443865)) (node (lf 15369543845) (lf 134155988795496) (lf 15369543845) (lf 15369543845)) (lf 3244397)) (node (node (lf 1302683) (lf 864791188308672552) (lf 1302683) (lf 1302683)) (node (lf 117111747289221) (lf 129751768203276) (lf 117111747289221) (lf 117111747289221)) (lf 69826572574823) (lf 819754092724666420)) (node (node (lf 57728185999399) (lf 113262583201856) (lf 57728185999399) (lf 57728185999399)) (node (lf 100949364644900102929432590) (lf 127554087092280) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 8121147447) (lf 810731499300290584)))) (node (node (node (node (lf 1204363) (lf 10200875032) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 136354475212896) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192781) (lf 8781397866791225835556) (lf 62128917192781) (lf 62128917192781)) (lf 2089087)) (node (node (lf 1155085) (lf 136347495235612) (lf 1155085) (lf 1155085)) (node (lf 7852171315) (lf 7231754255613330292744) (lf 7852171315) (lf 7852171315)) (node (lf 794719) (lf 8707746005082144538672) (lf 794719) (lf 794719)) (lf 3547567)) (node (node (lf 3422724115) (lf 9150359766565317345310) (lf 3422724115) (lf 3422724115)) (node (lf 3557138461) (lf 792721504743063564) (lf 3557138461) (lf 3557138461)) (lf 132506789388489) (lf 3441023)) (node (node (lf 123705863954585) (lf 98967589650476) (lf 123705863954585) (lf 123705863954585)) (node (lf 13490495625) (lf 9002749779680795328532) (lf 13490495625) (lf 13490495625)) (lf 62129722695761) (lf 864770297587531792))) (node (node (node (lf 13221568645) (lf 113259898847256) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 9150593965840568942644) (lf 95119232770189) (lf 95119232770189)) (node (lf 16443416773) (lf 1062939679261130788) (lf 16443416773) (lf 16443416773)) (lf 3178761)) (node (node (lf 918813498284261508) (lf 819754091852234780) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 31339772796967) (lf 6272631650169745866760) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925349) (lf 134152364916786) (lf 1925349) (lf 1925349)) (lf 3375445)) (node (node (lf 117110136283283) (lf 7822239229252087496734) (lf 117110136283283) (lf 117110136283283)) (node (lf 12819292319) (lf 91268860657676) (lf 12819292319) (lf 12819292319)) (lf 15906726059) (lf 109955994902556)) (node (node (lf 417827) (lf 9150404810258172526636) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 134150351650836) (lf 42336231399437) (lf 42336231399437)) (lf 132507124990128) (lf 9150359758868735950864))) (node (node (node (lf 11208351879) (lf 7527136356769936703512) (lf 11208351879) (lf 11208351879)) (node (lf 35737416572945) (lf 7527172407557188288576) (lf 35737416572945) (lf 35737416572945)) (node (lf 2039961) (lf 96768163708966) (lf 2039961) (lf 2039961)) (lf 3424537)) (node (node (lf 927828394321764490) (lf 1144019866924613660) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 35737953558569) (lf 8560054936911655288840) (lf 35737953558569) (lf 35737953558569)) (node (lf 7315693605) (lf 129755526299716) (lf 7315693605) (lf 7315693605)) (lf 3514795)) (node (node (lf 1261021641035644936) (lf 12214255656) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 581699) (lf 1071933684510556172) (lf 581699) (lf 581699)) (lf 132507057873069) (lf 12886237248)) (node (node (lf 100066766635142) (lf 136351522422836) (lf 100066766635142) (lf 100066766635142)) (node (lf 1062970472097464516) (lf 1062942981286101034) (lf 1062970472097464516) (lf 1062970472097464516)) (lf 7852564565) (lf 9150449830861283524624))) (node (node (node (lf 900799099506311300) (lf 819741997224149020) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11289920813158069854242) (lf 9371954901322555981888) (lf 11289920813158069854242) (lf 11289920813158069854242)) (node (lf 137453719077018) (lf 8707718980185845383210) (lf 137453719077018) (lf 137453719077018)) (lf 3178801)) (node (node (lf 10035389090457605734408) (lf 1117009263874179100) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12819259563) (lf 8707908112678497615880) (lf 12819259563) (lf 12819259563)) (lf 16040927463) (lf 3506545)) (node (node (lf 1946329101) (lf 1144014369366392872) (lf 1946329101) (lf 1946329101)) (node (lf 8412670170696942895236) (lf 87970460336142) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13503521126143666995278) (lf 1008913531800387648)) (node (node (lf 57727649128485) (lf 136352327729216) (lf 57727649128485) (lf 57727649128485)) (node (lf 130855776895118) (lf 12751994942) (lf 130855776895118) (lf 130855776895118)) (lf 66528440295481) (lf 918817891967795224)))) (node (node (node (node (lf 872488965) (lf 954846689523728408) (lf 872488965) (lf 872488965)) (node (lf 59926403964941) (lf 7527091336166825705524) (lf 59926403964941) (lf 59926403964941)) (node (lf 53331750363153) (lf 8560054952304818077732) (lf 53331750363153) (lf 53331750363153)) (lf 14093884494345342271550)) (node (node (lf 42334217805837) (lf 1080958476085461020) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557072917) (lf 720654014831771656) (lf 3557072917) (lf 3557072917)) (node (lf 1843297) (lf 1071953475720052784) (lf 1843297) (lf 1843297)) (lf 3293509)) (node (node (lf 1220629) (lf 109961766567966) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 1098966279404814348) (lf 1564735) (lf 1564735)) (lf 1080992019110461640) (lf 878307490117713936)) (node (node (lf 106113677861009) (lf 112161729380396) (lf 106113677861009) (lf 106113677861009)) (node (lf 5302231115) (lf 96766955749396) (lf 5302231115) (lf 5302231115)) (lf 13577312605488510992464) (lf 1143993478645252112))) (node (node (node (lf 11074183301) (lf 136349643374616) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577765) (lf 7379562420672666271798) (lf 130304007577765) (lf 130304007577765)) (node (lf 581655) (lf 8707718976887310499876) (lf 581655) (lf 581655)) (lf 3326217)) (node (node (lf 918828891648401540) (lf 1144013269854748700) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 93696104730989123407855638) (lf 8707601867903835865096) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925351) (lf 1099005860212703288) (lf 1925351) (lf 1925351)) (lf 3490133)) (node (node (lf 810731505810817156) (lf 7527136360068471586846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1581121) (lf 8560054939110678544396) (lf 1581121) (lf 1581121)) (lf 16846250155) (lf 1597480)) (node (node (lf 1466531) (lf 9371864818334892130348) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 90170691354660) (lf 59928551661581) (lf 59928551661581)) (lf 111830139851395719213236274) (lf 109960827043856))) (node (node (node (lf 40133852274697) (lf 9371810764144247308312) (lf 40133852274697) (lf 40133852274697)) (node (lf 11216124835161333661736) (lf 9371846814931498893376) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 1007699) (lf 1098969576328593446) (lf 1007699) (lf 1007699)) (lf 3522845)) (node (node (lf 9346855575561) (lf 1117002666804314140) (lf 9346855575561) (lf 9346855575561)) (node (lf 66524279136297) (lf 8560081958509419560968) (lf 66524279136297) (lf 66524279136297)) (node (lf 16443580645) (lf 15570108496) (lf 16443580645) (lf 16443580645)) (lf 3228003)) (node (node (lf 10805780629) (lf 15033172008) (lf 10805780629) (lf 10805780629)) (node (lf 1613893) (lf 8707745985290935238668) (lf 1613893) (lf 1613893)) (lf 130307497500845) (lf 13691805772)) (node (node (lf 26940786663461) (lf 113261912113206) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854107422429315212) (lf 96767761121328) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 136905641205941) (lf 9150485859658302554128))) (node (node (node (lf 1006739467) (lf 1080950779503951900) (lf 1006739467) (lf 1006739467)) (node (lf 100617462112403) (lf 9150593976835685220424) (lf 100617462112403) (lf 100617462112403)) (node (lf 794717) (lf 1062942977796210730) (lf 794717) (lf 794717)) (lf 3309875)) (node (node (lf 88520417992841) (lf 1117024657037197340) (lf 88520417992841) (lf 88520417992841)) (node (lf 16845889707) (lf 134149546344456) (lf 16845889707) (lf 16845889707)) (lf 1908841) (lf 3408249)) (node (node (lf 10551960982613777399830) (lf 954868679756480552) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 44535120453701) (lf 765690007347609614) (lf 44535120453701) (lf 44535120453701)) (lf 1144046262788374758) (lf 1080980471888609364)) (node (node (lf 31339370061833) (lf 116561923440716) (lf 31339370061833) (lf 31339370061833)) (node (lf 53331750412365) (lf 129753110380624) (lf 53331750412365) (lf 53331750412365)) (lf 1693419988264484920) (lf 1116976278524887064))))))
set_option maxRecDepth 524288 in
private def p20504 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x38560d284aa9a9306ec6a44d55837a355269dc1bb1a75358e0de8d628a7f06f429f41d1837207420e7c1b9039d0dc61ad837086ef0d6c1bb41cb8372072a0e6c1b9039907260dc81c883bb06ec0ee41db8376076a0ecc1bb03b1075e0dd81d687630d741d8437386b60dca1bac35b06e908360de820c851706fc1454e13866e375a6acc1bb1ab10f8611883e09c2305f423283ea8943053c24b815b1b3212826fec3a707b9378e6dd85fc9a87137c2f184c10a391b5e19b82c88dab125c16e8de28d3b350c34e465782ca340a252c497094a1b5436886d70e061c1432b8dfc9b3f125c6cf4e0f818a032400e4dc7891a371a6fec2f500c614246fe4e0d892e1292705c2df0bde17f2704c15b0cb217fa703c49107ad368e24e814b02fd1a960dc8da28d2f1c0c352465f8d2e197a6fecdfd02b51c46389849b0e22186a33ec6fb0cf938166b485fe9c070b7c700c5ef0bfd1a8635786a09bff02bc00e4433884e10ca6b3c49d1acd37f622085fe9bf714146534df98a0e329a6f4c1b90559377e1568de9055d198619285ed05e212740a58ddf0cc118c600286cb0c6137de24081650cd71274335484b837a212a6fac14b02b135ae24e84411ad60b226f9c2f117e937c602e815a9bdf09f41564cf7893a0c9c67b4ded840a2b0a6f5c427023e10d26f4c03f0399192634b86488d5f1c4c3574de7806202d269ac1bd1a693796213812d0baa121c21a46f38dea1bca6f1c14f1b3537860f18adc8b0b315410285849bbf1c4c34886fd0ca60d142ff820302b50b060a782c103e2056a682c49b1a0937762468427024e174421a8ddb9b8617f26e3c427024e371a6ecc13d026e00726ebc16f0321375628183909ba70e9c23b4dd18bfa0a8c0ac4dad892e11fc3028dac8cc31984388817f08ce186a35cc4850d71373e1968d608d7318142f684270ba21ae26e6c14b1ae136a66d485fa9a0b34140bf4dcb88da11bc1844dc9884e371e2e884349b8b0ce46b04d6782fe359c1a246bf867235fa35cc4350d721afc38686d70dfe1c5438785fb0c32162c30a4dc39a261bfa6e0c06d00d200726dfc26906a51a0e38986829b7b1bfc2fe4dbb9b061bf2361c7130d86110a6dcc4671af51a5634b86948d671bd43594db7824e17446b84db58a96026c1e24db380be056a6d8c12702b1340e24e83271a0536be198834e9b5b186c6c284a49b5710742504da9887a0e426d3c6051af5369621f81569b47138c0e54d038c0a340c67b4da1865e34026cfc481094919ae252814b0db205fc34b866a9b3b0a8461946858e061a126cdc481094a05646ccc6d11b2f1c0c32b4d039a0635ea6cac335031611d43114d899b1219826c9c4dd0a3d364626e856280fb1b5c36a407b80f6001c03e4d8f8bb6177c2664d8d84fa0c126c5c27d061135be24d8d6e9b131c4c3664d6f894a1b3438986610e2235ba0b6c16d018a06226b8c4271ae135ce6b986b89b0f181467c8d7b1b0b1b346c1c7130e21360606f81789aff09f41644d7d893617cc191861a9af7126c2f983270c3535e619b8d008e171c3438546a38d721c343514d77884e10d46bacd1519f135ce38687149ae310d40ac86558d721c3432a4d6f82fe110430d4d6d8c160cc431146638d721c3433146698dae19a26b5c31f02fd196e386865a9ad31b5436b87049acf198438986909acb0bcc0ad4d638112212a6b0c60b0c45196638286d70cb1357e04480b49abb137428e4d4989f2352205fc4fb0afd02ee05d8009017d356e2d784dd09f214726acc4f91a75355e27b857e9aab023c1064d53800e034a34fc6cb0d3d35461e683d508ed353e04080a69a9b14c42b14d4b82e605c400e4d4980ae0772314c6290009351e0b883088c5718ac0024d4589d2158a6a1c6fb0ddd0f261e783c908ed350632686798e0e19e269fc47107b90de61ad83789a7b13dc28e456984b62562295c52b036a15a269dc05703b534e625986710e121b72337c7070cdd15a604083bf0ad2081a371c1b9008613bc0e74635896618d43714d378a6614d423b43e1837234dc0e684b5096e0f8269bc0070012076c25f820c9a6b14dc1064d33822e09d2698c6750c8119461ad804309de0dda319c6330ca119d638386748cf719c4384867a87c3076c008820c87b70f8423583da9a5f0eac1ee4d2d8df61a72695c1b9008613bc0e646df8dde19b637d866c8057135c01581c28c5f18bc36f84b2909714f410645698aa619d438386ea8acb159425b856881b31c4c33040d781ae004406c481985e20b6c17988188fcb0b7c17a884a8f9b1f342ec87e49a53104c2818cda9a4f012427981d29a4b170c26f85e29a472bac2fc8afe9a4314c42c346938bda17fc1a287010e061a4a353c62108e20fca292c6f50d4d148e29284b50a45347e0f581df1579347604482330169346e29e85808a7f14fc1064d19861a345e307860d099914ee29d853908ed34563678d138e1a1ae235dc487086619760bc86bb0e061972688c48102f2128c687c65b0e1a1b3a686c39f0785342e1d383f49a13182c3124d07874e0f5a2c2cac515ba07bc56f45838b0a12fc2c14d058c36340e33486d70e310c1e2a08476860b0c1c23a83049a0305bc0c54cff86aa107420b836299fb0b842fe4cfb864233da67cc49708f6129267bc15102fd022e24b8423094d021e043808b08ed) (ReplayFast.packedGroup 6 0x2c0a1482b84d224423dac2f512a51b86197834a8d53106404d86e0850b049c3744149913605244cd8285104d192e2e885fc850b26b4142882b0d52192a142c7b5050a192e325831b1355192e196864b0f6706a42b7c26906950a163da8453024e33e4489831b0d9e15bc689819906660b2403d8e7b050a26a43d9814300be2a8a3dac9a3024e121c67c89130d9e1b4448a8d130d2e365c21a85c90c0213fc28c89530daa1ed44d8841f00ba0e4a4d6c9c3063626b47488e7b13691aa667c86a9122705ec4898269035124560cc8e951229244e7438df68d531aa4367482b934a18c44d9880599f234546e341498292268232ec28704fa17a20a4c99b1136052432e81a50b122012414c14b02ca049c2438655086a1adc36080d90cbe36040be4805865a09bc1a5465d833a1974414880502ca340c6b6882a8cbb049c0ce81a5136e26bc32e8e93122519760a581650cba371c37c80df1a4d26be2fa89af0e1126de0ce89c7089e245c32b89b68f6739143d949c7889e35b44e349c5807602d24dcc08f003926be3da82e10f6d2446196834a8e8b137430046a99a26371c7228917135e192e1998e308c63049c74941499342209c4e2889b0292268c4cd8d9f0d9e15bc6898e4506660b2413e89968adf344c7228e7b122105264e2889b1346266c74a899b1ada121c0938d9f0d9e344c21a85cd086613641aa865b0d9a360c24b84270c9605e4014861108d2020c74887450f6a26e474b84410292053430c86310ade15b4354464b890e049c6cf86cf1a2610d42e6843309b20d543668d8308ce3a443a287b513723a5c2208dad0c3215bc2b6864b0d160ca274bc1271b3e1b446cb815700ba254a748c1271d213a5609381991d22244a6a2c5371a893a4e1708708938b268444d88271336271418d8e7b132d27164cd8d6d138a195c4cc49c5824e27144dc8e918daa254a747c2d302b137c617a8df09d1b02241064e8b9b721b32744c5af0c013a1e18f834a9d0b01f467c47018e023a0e6b48cf881eb1b6432480f49d0311ec2514e7f8afa0fca6c4cd8919f139f602f85030cb115062a08093041939ee1968d7e9cf317b42fe4e7784fa39d630583089ce718142f686150bf6162c30c4e478186391c1f64e71818603c2737c0c302f922762a5889c9cdb073400381da9cd707d464944a180ba12825cfcc99085e2e7a67bc16519ed39a60b2817e9a3f120c6868d1f0861399e2188dc39b8617ea725ce4b02f9343e6878e0c9ccb17042f24e63810a02d2730c2d50bf9118e23183c49cbf00f41b94e5d88e60f7272dc4eb06ed3966065801c9caf0ddc27383dc9cab015c0ee4e538a12380a728c2870b8d393e2f987e49b531a5c3638da89c9b13bc1bc4e4b887e0faa724c57107de0fb421f8e4788ca05f26d8c14f05c236c26d2cd970d6102e604280b887230dec06183910d61195632a843487231a5c1c8439387260e442178da49c8b121409485d90869390e19d8d609c831acc3334deb8b9237aa71fc6050c3138f61768159088217f271dc03700620f6a71cc3d7007a0dda71bc039016917566f285d51bb538d623186189c67119c30d4db981b2360c6dc8cf6875b0eb42bc83f29c6305bc13e8e1306120c143078d549c5f18142f6861887030e042fd4e2d860611da6bdcd7b1b7633f232cce210cb23802715c4c10bc538a61c986a38d4610c2376c08f10951ac633286b10dd9389e710865919f938962a486148b4715142d143f18bda186a1d8c53b07e20ec2700c2e11c01388e1b08d9a9c43053c170815a9c3f17b46d64e1d86f60faa6d4c5d10a0636a270dc4e50ac538461d484769a4f349c35b465d891a049c32e8dc69b7b052c0b2817c9b3711ec2e88cf91aef34542184d33890238340b286cd1a4f03640be4d1f8d5a1af2688c5ed0fcb181430d471382de0622386c54b0b4509fe13f811c8bd70e9c1f945e78bd612e42f347098ba2121421a8d711a2611046de470788f617442518d1508691c0e27d81dc8df3049c6e386558caa055a326c6f90bf518a6314864c8e03174467e46fb808613bc0e846f9887a0e3237ac27d058d18ae18f8dac8243008409080650c5618e2378c05307e9128616e84a085830b7416046ed89323842374c4971b351aee21386ba8dc3125c68846dd88f635da295c21f0a551b6e17887e48d9707a468f44a7836e34ca0d8c1f11a4d00ae0d8802a84f7125c2534279836e09e213bc1b704ed09d60db827a840f06dc13a41d38366074a0dac1b5040d0d8e1aa836286cb0d541b241c38362070a1f5c49907d510d621384348863109c218461b8936186a0bec49d02f9060624e81808c3b126c30e4619893618621f7c49907dd0fb624c83ec800b1bec002464f8df6193a31dc6fb0c75192e384864a8c571c24315469b8e121a6a364c7090dd91ab637a86ac88871c0c22146c78e061c022dfc70d0b7d18b6386862c82331c3408c46ab8e1a1aaa234c71308d11a3e34786e88c7b1b2c31e44b38e0e12ca1d2c707074918a638386288d8b1c1c37846898e0e1a222dfc6f90b7d12ce36d84b28d531b84259464b8dba12ca234c6c708d118b6364846888871b1422143a58d520e9208cc64b0231001631680049c3313cc0eac1b303a936ae24b8daa9c2f05440bfc49d02fd128e24b84a28c3f126c30f4cfd8bde33f267dc49d19f5)) (q (ReplayFast.packedGroup 6 0x1ca7a3c6051e8d3d2e25b84c50bc53d26276823d1e313d167a28f3e9e8f337468847118b861c427a2c4b9098a158273bce771b8135de2e98d769d630ffc75849c785aa271a0e8c4e903a139660638e5886a309a41a84f4384120c2a7a0c4ed039d271e2f689c69e7f13942f14f3d85c217bc363868519fa0afc2e48273055d3cee6398221184534261988d089e7309941a545578aae1332730c331069938f6198834a9aef383436886c71b2e38f2351c5ef1cc10ed63858d130912174421883b50d45359e20883611aee128a388c4ed0bc90ed61da86148d2706e41554691800e00240694463864a1a4a22cc45908c5119e2f68325068a359c34884670e213cde1f884671b453bde17985fe969b30b410a8c7091bb174c2e88a28912b23742848894823b0a0408e4b0d969a10bc5864ebf896e12fc2904e77837e06ec1654cbb998e2ea42178cba8d47109c241862c871b1a8c1c64ddb89120d846ed445f8936360c361845f07e136ee1fa84730311349e2418d268f6f06ec77b45bf890204ca275c5ef1d7d10ae2f68dba8853053c3db409188d602420aec03302b90ce619c8e76823310ac08c43a5885216fa1acc359074910e627584389afb18146be4f35806a072235cc49b0d7136560ce8d949d0f0aa47434db7891a36da795cdab083a1b4c37985a69e5306546d043b188ee024604883b09c0f0acc15585c30bc50f1e20c83c71e563a0266ec7150e161852562c35b06ba381a2c7ccdb1936163c66e46cb958a3ca43658c1303ea2b220bfc44102fd3cce13183529e6307041158b329e5f0bf423b4f2d82522e9a795c6ad0da539fe1ae8e7e9e532b1456f8c2b03c63152793c2f302b10ebe06383af07e91c3620d870c887310e41bb453989ee14e42664f2588b2119c3354f23800e002406d4e6d89f2138c7364f21837e06f4186423b811208ea0d9c5c7099906c60d981b09e3f12fc1064ec380763b0a78ec4b703993c6e2718f198076073278bc4f903b13c56008820c9e27138c788c03503993c3e13e833c83bb13e40ee452b89aa14aa786c4f900aa0772704c14b1c113c2e27d81d89e1315c44554f0780ae075a782c5270aa53bde27c8ef69e0701540ed4f0180aa075a77fc0551dfb13e40ed4efb920a255c32b88849df303740d44ef783b600542664ef58c0a35ba779c0551de313ec0ed41d580920752777c0dd01ad3bb629781b49dd7255c482832712c93ba627a81d29dcf059424081789dcb142c3478672857b13ec69d42bb857a110415d4ee388a6115c03c4ee1855a10e41554edf8a6e08d46aa4edd8dbe154a76dc5c305153b6629885609daf15ec1f9436d89260e9c2ac836d07ad3b561cc84e1006e0dda738c4031ce13b4e09386d4957b3b4c61a8c1303da2af2769ced303c207e45644ed395c6078c62c4eb78de61b4a4b5c1bd037e0c1246ec8dd0a0a223244ac8950a0622324b4c96b0a0625a2562cac503ee07ac1018ab4958b3adc0fe81e51589354e6a98ed29d6f3adc55c4ed3985e08a45a74d538442088c59a4c6f9aa602da5a4cb490422088460f4b49985608546374b319da62d241108b309da708a41118c2a9da32abc5e581e317813b3e7668c2304522d0a766c21b042a2cd2765cb2104522f12599cb33043608a46104b33968208545994ec9867e098c0cf81489d8f087459e4ec58012005c0a04013800e004c0a04c77990a0854625408d830602340694b3b967631dc10d8b5a967708741178b3a82bb05740394ec389d20732760c6490db13afe16f8e04962b13b40e54b13962a08545894ebd8076072275dcc2f166a089c6264eb99642302410f8bda936b26d42ff4eb783e2303a702c5051c0a383275ac4e903953ace01c81449cab13ec72a4eb188fa128a745c0d1019e0072710c085016d366604480b6935f107c02f827b1b323882359c4c3098e1602333c4b70b0118a60a885ef064e26bc099ce8b1c1900860108da3030211840b2816902ce011c221813306ae18a222ec6670d66199424e80c306f6110c22e83ea9d5f360c30c4ead8b8613942f24eab82de06a2707c46d08de0c2a6ddc6050bfa36ec30c418f832211cc1fa416b82d6383c0c74d71807635c2754cca101d22d9a753c199065e0d3a752c47107ad3a8e197816f061106360b7818c9b13362470b4d6999fa35a46cf4ea181960fd26e8ce0d0da21b1c6cb8dd09d3f17cc6d6416b82d6062a74ec5d90db93a6e0b5811c9d330cbc0c64917829e245a74bc14f0dd121de0a7814b10ed3a562f785ed1191376e2e88dda9d2712442554e9182ca368a6eec5ed1bb9376e6ed84309b9b12146e64e8f8cda190a593cb27044208541148b38964f3a3c593821b18353a3e108822316493a1e01f84ed03a137966c284a29b3b08541108c72935b26b414b8d9c935b26b46274de38be6244e48984a29ae313a412181d09a4f0d842194d15864e278265bc6050ba635ea4e3c5d3138718146f1861a936f17f44dacd69094526ce004820c93630d8468f423b847634d24d7c45b08b234124d6c293196d26ae10584cc9353108c25141498292268248bc1250dd11ede0928e8e8293052441347b58a122be20a4c99b029206740d2889b024e113c3db89170f6a1c223dbc127090e052c4d488291ae21ed43db49a98ba2269248ac44f1349244e38886cc828f34546f24143828e) (q (ReplayFast.packedGroup 6 0x206c175884488c70bb417a896688732f6c10e8c088823046c01f814484eb09d45f44041808210e21d7c6290fe10dfe17882f3102d0b9e1738686826b2acc5e281e3179d047609a811c86bf0964282846286433adc2d242bf85ce0c847c08297057d0086010849d08222fdc228835f0e8229d41d78a4502a217bc22885d1090a109c22a8a5d0a0617ec73386fd0d860dfc60143af97ee1144010874111ea0c6c51583af17ee1144010835f0e8229d420885d111ea115452e85030c9a1bfc2fd85ed0d7e29da3a0c3af11ea104424280210e810d7e01083af082223d41af8bf708a227ca326c4510eee12146898dc9023e047432680ab0c551d067bd86cf1a261d046e4862b82ee2c821afcd9b06be1d041ed855d11f110460108bf708a2112c536841114de115452d841d1805104601083af17ee114422588d114da3dec3a086d10d8e207c52d84111486394c4bf441197ee112c01088d108222fdc225802108a229b44688f7b02ca1b3406c86bf04fa29cc1648d6b0c55207e40f88f88e871574383c2670499104618d8a28875f0ebc2288bf6871f0dec1fe838e875f1d0c5f6802108fe10441d788cd14ca298c2e8831b1ef6289c36686cf0da2360c38586c71ce6299c35f897b09d629021d7c3af17da104442d85f50042127438381651ef61b4436388cb11aa30347a28c090a96291c705898091ab00842e889f0919711547bd86cf08fe371446585d11ace0ed43028a5e919729bc67e8a5a8e0f234446588d500e2105c383811f02c5216e2fa802110ae216c7c8885888232fb4010849d17ee104451f8a4114c605442f784270ba2366c7bd86cd0da2115436186c70702295a51fc4551ef61b44363847f13e217446b38a3f1c1625e2208cbf717da008420888cd14c605942e8831b1ef6289c36686d101b21b1c13e84551ad6295c2fd850912f5104601085f50822179c46e8c0c8823008422a8f7b0da233ec363841099f725fc71189788823008422a88cb1ef61b3406c816508222fd413e8d6b181a17ec0fd8201040a2f145f48ab309da00d413381cc882300842e8841114b52fde1d78cfa97db0ebc010844b106125f601c81408e8700844f943af91ea00841d784450e86052c6db89f0875f00844f9802111ea05946cf83af0e82052c36680d902fa03043688d97021a01640ad874385ea25623a0c0b111f10ebe01089ed00420ebc5fa82e113b50ebe47a80211cae0ebc5fa82f51302105c60143af82ca3dec36680d9029605f4060831b0da2365c0108bf717da0bd402c806f00d6055c4b387410e86352c08f827f180600741ff83af12f933f62a58cfd1ea6302267ec5f50a96140c6048cfd180d395e01089eb082310446014d4198123d546034cfb804220c25fbc165029605f4060815b00b22fb6089826711f30c744cd48f580422292465c8d11c46232a35dc4bf0ac519ee31987048cd71b1c2fd464d9cee058a319c07d1ef5129e23f866a868b098c1a443438ba21932161c09b06c21aea0b8c1650d7504760b8811c84eb0d0c5fa41d39cae0f620b3c13902c504c67b88c08805b00ec04482371e3a0832010cf79067e05ec7ca802d0c2e0c945fb8315067a0ad4793871900fa3dec38a8d13051a00840a9844b02622e4413e88f517da12142e88d41086104c608f8f8311e90086793871900fa3dec146827d17da06dc01087fc805b0c547cc802d062a04c2025cf7b0db21a5436886c70d9a1a0c06c85ef05b6012a098c13105b6228a098cf79051a3dec36c86950da21b1c366868301b2228c2f7804b8642054415f8f8119f60b0c2ff83450302172c0b3804b09e607ac13a867b03a500b67c68f79056a112c35f827d17da0c547bd86cf1a2611fc0a9828d005a372447c402d894e045c33f8633026204bc0168d9a9f333e544574d658ca635926a0c02d1a813e5e6068c070bf22fd27cac4511f19350608b82071a8204ba7c9c31511593e462a585d118123d146064f8f862a22a27c6cf8905e62fd27c5c05701a53e2618a87ec9f0f11ac1f94f858d9a3df46824f83890a37227bfc6e307b51a1e179882c857f17bc0a882bf0d0e01f43348f7e9f0317f437e870501b201f47bfccfb1efb116c7064f7b88fe3832384c1290e113de6188831511411936209864c9eef049c4164f7585e2095c1a24f7386c23dca326c48306c2140c3264f73890610c2720c0c3073e39027b8c4e706e1207e133881e9e1f030c41b4e4183023904787464d88621af468985250dfe1932686c4031a193dbe68b84769e4f0c946884f0f88060faa719c2f30bda0c9471946a78afa1a9a2fec5ef05b617f267ec4dd0a351a1617986c71b2e1a147008cfd1e4e359415f82c30b7a045c7874f6d942a09644af4f0f84ea19ec0d84e0785661394703461b861a3c3c185402185e6052c24e85ed064a181430d8f370e2e1c6437e86530cd217f46b281590ba2008279bc0d91b063cda7b5c29f18753d4e25a8f529ed312ec261851a9ecf014c069481f80e204523c4c81f00c21e22726c0431c993d9625b84bf0a393d8e01f81ce9c6717f437e80d91b0638cc6d14e0980ba38227b0c08501a53d7e1108c4c9ebb153c6044f5b80ba141432c4f598b1214144b44a259eb221241708a249eb30bb416a88529eaf13a40e74f5589ba146c7a9c4bf0ac13d4613283529e9f184c6754f4d80a6) (ReplayFast.packedGroup 6 0x5bc5d1443f8902103421f89868dd30bd43744f2587ae0f6478ec0b10ac51ce639c87c10ef6017c2304ee98ba21dfa636cc6d04423072723c19b1d252e4e0588b92964b0d6c007835d00321244226844503a60f5c2ae80b48d6715bc35947759e622c92391c775034a1c8a1c7c525071d39067208e4680df01bc08a455b82960e322abc55b0aad1ba62408e0508821ba2520c4ed14813b9e0c38f66948b229c454836111591a860038a4487d70dec1b0839f071e1a841f543c38d5a0f0a419c833102e017c4ad483380ba01844194ee597ee24526f4c2dd17e9377e6f48dde9d8315742db4ebb8eba10143b04eb78332368274cc5051d31315e0f98c569d33102c4da4e859d0a1c6273bc323029e36cc22f86529ce3050c5d44e5783c2323a35cc2f515d5191623983d688c3100c322445d824e1ae2221c45d088611847374da788c2110a6d2c37b1b4d0e46061840906f6052c6d28db2871b017c1c8430f86c20ff41bd838c860f0c1c1874e53979607ec5dc4e4b95ba2b1c0ef8aba9c0709a47014dbf833e36fa52bc02314ad07de62c81f718a5056e0a7815a86db124c1b64e1b89be178c5dec4c10a412eee0308bba894310642504bbb89062ef2532c5310b56386a362c3f301ad15de36285769413282449541b183e213cc1c4802309aa29940d8854f1dc918fe10e863e83ab083c6954117822e075231fc63f1776392c2a28eb91e92184c5ec4e4b844a2f42724c011016918fe10c8bda8c73019c31c863f0d361a3c1b1854f0a15391e5dd821d17853906115821517ad1f6e1dd80eb0fb538d610d822917751e1e3c3809d013e1e023c3c78701321fda474c21b17b51f8e3f18099013a23a23f1c7e3013e1e72719c4c50acd38a610780ba9c47375c0d649c38ba217b44e1414d824e10ca023c047029a055a708c5d10db938261318e0383320d226bbc48d024a35da6f2c16f08ed1bfe1318ea68c8b026c37f86451ce1372601880751b87004405b4179890e049c0bc4dbb82de064c0c549b18ba226c2233c14b05e6119a050c4ed060a0a9c2e180a094df13b45374a5789a6295a6d3c325029639026b5c5ed0c3d359e26e85609a1f0f841a44d0581be055a538c6130b4d1aee25a86ba93473d2c70d47cd8f9a17443e048dd91ba29c42ec8a2c922b268c6828827122a226c0d18d0e9a0b34144d14d5d8a0a0bd47044d059a0a226a69cc3371afd34166828d0f862a266a682c153122a0cfc2228148933b0cec0b7860b06152456749891508a226744134395872a33f61bb84490a4533ee28f84530a3925fe198897e98633d3c677497f943222bc302831f065e0cb449389e302a205944bf499f933e0a8c7b54bf7863a22ba5f6c01d1a963d0a5dec41506c238a25d3c4cd0a3a345c2ed82830b8d2e8e0ce8e98938315442a589c090c306a41a6435f85e20d7a3eece1109991ea60a782e102b115662ac84cc8f131e243d4806300ba1f723c4c78910c12e862708376884b0ee41c3836287cb16341f28424972715741ed46df8b5e357214fc6df03850a56008800900ed0a4e14a829f05420a4c5d0429597260a541518c3097272e4c14b8b96966700440048072964b2ccc117821d16490ade2c68f0483ab0adc0ea4b9989c2148237fc6af01b2059437f4b95832603240c4412f822e04ba0fac1e303ea315a5c1cb8317320a546194b83853e0a4c5d14b07833e0d4a533c31b13a5298e0cf8f328cdf297c257cec101e509e65318a6683ab19bc33c81d5095e09e2518c035039f138c0e749699eb225a42848a3094eb29d46538591194129d62ca859319bd29be1548f6294cb134c0d883630d3619c2522c00901a926965328eba932f0c6c4cb45e9934626644d28a45121d0fb63578d8307d917962e88e328a6714dc299830a814317a422485e4804b00940bb80a080ff01fc0514a6d984a30d40f58c1094cf2ef45df820117812996110822b04522d2a531ca6303ee07cc5f74a6397c607ec5ef4a5f88fa106425143ef832e1c4a1f6c3ef07da10f471a4a43819a290a52ec46b07e91a1636885ed029e0c8c3424a5b881a10fc366827a94b3182c3104a5787120d8a4cfcba705422e524cec99f088a26842e8844d181a226c4ce812706c22e440208bfc948f14dc6aa4a458c5235b44d34913865a0d32335c47f0bda34444898f470e2e165c335443f8d5e036421f4a43833636ea048c47301211176204845c8a870ea42a14a41854e28fe2e185e89413030c5044a2b811e3e2a514c41f04f5289e2838f2a930f1b3425147a98f52017c4c34989960e03a45c147af8f5e017c4c4415b80ba056a4c0c4230941116e0a583270be604cc792845b1a0925fe2f98d0492e311fc6d384231bc9056e16e815a81a7005400c80d307e906060a5818092cf3c940a585ed1e6e3e1204ac3ab012923d62ae83dc8fab1f4c2068a588d27107c20287d488f706fc34942bf88f610c2025c2bf0095095612a825712a5235617685ed08fe3742465c3a707ed0db61d38ed706d9216e0618e48903f184c671443f818610fa3bbc2f51c09168e2b585a2887f391c21f83ee8e833b5c7b7436d86da3dba37fc39f0186392a343c2f505c225c2326c4811a1e3b9a2d2cdc30869051e0a38cf889eb3ba427a8d38893b14147014087810e02f2195c68906550dbe1b7843a86f3139c1bc446388c6)))) (q (q (ReplayFast.packedGroup 6 0x2a9a07ac34d06620d341968965069a0cbc77d408b884603d404544af884612bc04547ad88ae1e9e22a852282c704ec0b1477f8e5a1c5a3bec77d0f5a105c3d3477d884610644c6476b833e01b40b14435825a10d23b4c32d033e0d323b3c26902291d961918de28ec73d14740475f885e1852396cd970e5a047c3d44173841a15040b9847685af1cfc40c82ef05ae214203ac33b00e91d761538f408eb7162c78247538ea62bd45bb80e317c11d4e3a980e701de2a7a3a9caa901ca2dd23a6cbe1155a03a458e473f8e7e206c40c88248e7f1cfc4b782e113051cfe16c881912e91cf611f8d2a8777300c5fe83bb16411ce62248376836706f417b81b28a3b138c28e473593e60c54457451b889e113428d4227844e2c72351c55d01620f72092c12d024a216233dc5d30cf61a8a392c12911a11c7627484e507c91c561d38e391bf905fe0bf87e48aa70a7414d86dc853f135c14f85528057135c76e802a8d6b0ae4444457f830e06aa2b0c0ff1e99131e01b8378898714c42c040f381ca0ee407944bb897608bc10e8b3889772d2c10d8c70895b0bbc4b644318206061c1a381a7030e0d1c081845103590efe1df8b6119a60ef466b4425870e1f6a1dfc3bf19c60eec5b743bf87720efc5b343e5933e0a6c14c829d172d0d7625681b486730bfc79740f3884a0e1c69686b507c9034e5868b4480eb05bc73a400f86721d9400780750ed2114c3ae841f01a61c72007c0f30e721dac19c8765001e1d6c00c835d07e615ac302827b0d9a360c6be861d0ea60c7c6bf83110e99003e00780d380320d741fa80cd0e7a03cc39c876b07e615ac06083390eca181439a8d9f1a661b342208eae80eb0ce43b280f30e721dac00c835d07e615ac717871900fa367c39a400f81e61ce43b5801906ba0fcc2b583390eca003c3ae84530ed200567bd8d851c5d003e38e83390eca003c20f8c02801f034c0ca873506721d9407987390ed600641ae83f30ad6367c3668d83001e1d742298e2f0ed1003e19c87650e4a1c74007801506fa107c02f807515e90d6e2e88f72867300641ae80f307e615ac353876b089e11143b487630c0a38bc2e884850e2a344c38584310c2a1514562844d1e8503ce07984bb0ebe1244255801901e612ec3af835b06ba12441ec8d0b067203ec0698d951e8d12ee25d87670a960ecc3be80f28977113c079433980320d7426384c30afd03ce079801906ba0ce439e80cd07e90ce607984bb06721d7a25dc4bb098e1d9c3b280f30e7e1d7420e827b0da61bcc1d9854b0ac200641ad835d07ea0fcc5ff8cd10ad603fc2cf838915e51cfe00c835d07ea11540608725029634cc39a457f8afe0fca386c32d069d168e00c835d07e903ce3b3871d0e7e1d943b3871d084600641ad827b0db21b4c32486f30e6a1c3406080f3012e026c3af85eb0b460f6a386c01906ba0fec685856b0e1a1d7a19cc01906ba0fd4066873d098612ec263876507e615fc060835b1e4a1cd4237831b1a661d340a883390ea51df63b4876700320d741f984c309763b643af844d0a3634a43ae473f84b61cfa335c6050cd51dee0478ee6861f120c18744a188fa1282212c4d508491dce11c8d4481a70d740694761847a3c6a3a1c2431d851ce673f80188e5b053c79e472b85da3742394c40f10b5117e2f6845e878f11f41e3446381621d0a069c0d300310b9e17384628e4f2fa45fa81e7179d19be20c866e8e47212409388be8e43183472846998d3219d40da471b986a07c460846b383d2079c7254585973e32c2264c4c90d66161410081ff15911ace2648ac718a6080c62c44c989921acc0f481eb15c51ace2648add03e2323a264c1e703de07b456f41f783ee132453681e703de30aa0fbc6b303ee07cc0fd8c548d6730446078201182513260ef81e51cad0e3657581e31879089e5ff83bf17f105066508b67044e338a00dcc0b1806163460440199e561d6c39a838d0036132400c873502ca340c3b5401b8282006c3b98ebb09923d4c00c44c9899200643b08d090ad6296c38e8d0906621aca264c01b0ec90e3618d874c82830cb4261801504fa076c163401b899212ec75d85f5003611142f1401b889a006439a8ebb0ec21144222800f003605041c687271e3a1dec0938829171e0694390438d888a1c6c391838d164a3d3a1c6cee90a06101c2e8877d0e56052c394838d0f811ca626384bb17451c8e19f877f0e462c943964723801e111400d81410e52049c4148723171d1cb6007835b088a006c0a085f51ed21ce4396814b024e1be45d58389175d1dfe22285f50efa2c943bf8f690e73140c677471b888a0ff47ac871b0e561ce40d28c008e370ff4007835b088a006c0a083611a3e2fec5d5809b034a049c38d4f598ba20ff43958739034a300a7aac451034d3d4e3a986290ed510ae2e8842a80331cf47a38da103320cbc00c801501aa375a21dc2a5054e10ea753c2691d4d3d3e2e8877c962310bc5884149863a05227a4c1270db93d1e795875a9e3b17443bd4e239c460632592c4911c2a2c925d1cac51e3a2e8a5f2c63f17c93aee75d8769089e1d927a2c6d90c9203c27a1c75f06c21d7275dcebb0ed13cc62b885f30c313aee22b8735001e006c22481411e62114c75d4f318ec61c940938bac9e570c5439a4f278d9a360c6be4ba386b60d7424883d8930f) (q (ReplayFast.packedGroup 6 0x11242298650981f11b469f4845824a2112419c46f1cb91efe41987bf0f05300617382e305d221725d5c1d903ae12d400381cc9747075c0ec80111e3d22767a5885b0b0d177e2488d0684ab3c6c0e481cd0bbe1802128c25504a22562054c4f709c61482052c89d10e5000605280010151019600f806497431114726437586fa0dd2546c1bd1a2d085e10b8a8c972f08c41374b8f846214f45624a8d804e353a15bc2331d1900be15b802f0d3b1a741b140a781022a340534b1f846e358a447c78f0832223a58dc4e9047e3c42585c2310dd922363c787eb00be2232473c2b91c31227e7b689f290ab227c3fd403180623d3240dcf0911691e163c2885500c2206a3dfc7bf00c61e8a44fc7ff1386200244ec791018622aa2a8c89d113e1544473489d8a9a2272546cd311dd929f65858b1b085e2c7a52ac1e91831293625c8e32947328e43d280630fa528e602f805d12f128864fa857113dd1d6e68b875a9423049c22480ba8daf0a1c36b4a0f862a27d2506c3151395175618a89f685ab0b542ea45a3862a27e222fc315106101460d78d78809f0144027845e8033006406685a2813f142453e40998132027a502c4810f8a13ac3d143ed8ae20fb21b7c2670162045209ec13d09260dba4d8c487091627fa1ebc55907ad1d6e4d5830a815702ac69742e3867e0b8a16bc4cf0eb50a4619f82d681e7008c07941178522045a388c2a70e211dee07f877a829b121c0a64395896a0e5208bc1ed022d0ff61fe89b08ab710242ad49fb860211da4e0c2811d350e7e1cf89c093c3295432b894a93a303341fc49c187fa38724d0c31b1442195c51c495d863624624a2cf2714bd1f7668b87dc924b34dc2b143eb87fa0faa47acb93089a2eaa421c49111e91c8e39182ac9073195c4f147e18cae20ba04fc09f0fc115d6007801c8ae715cc2ba86348f1301744ab476b8b7e210a38ac4910e291c8e6f582aa8e1b03046eb40f782ee03da260c12d0e450a7e017829e894313042504581825a3a72250c4c50b010ef606688ca86a30334685434f862a09064f880bb915a2e5c5d180ba829330241208b2082733664123413182721daa05dc8ad107212840a48131094228144ff83bd089a0d443e0809b069e099405d434f86a212841de844d140a36bc1a7832d13421c321a8c131077a0d4419682691b5e2e84492435182620ef41a8470d949a25121dec4a1034a1134502878900f61f044ff8af5082a27ea05dc0bb0f1227021ddc0071b8504c62508131029306746d04131907204c4250844d13f504c60988a0506fa2684250844f140a27fc0988a0f02921f0402f837d0136152c1dd832d069601ec57d824115390eee3e08a111cfa2782098c4a1140a04c46b681a5089a25144ae8a4d04c61c32098c4a1140a0df40d289ff02622c8472f8bfd089e300c1c283b91a8104c61be81a513fe025c60183bb077a04c24e0c07b151926864ff87c10136017c5908dc9156525764ff8565138230220a4c33f029124de5b7821d1685128625088ac8cdf026c33744a1907228144ff8a0d063a274449b832f134238243e089e1094225724e8c93713a2284e1978d7e926f20e45c78d6d141a24dc5094bf988e211cc1844b8f863a0cb41a58b8f069929ee18f8f38940b28147498c011159234655685b711a20e9c5fc4a4d94f6195c5264c01940a06744928b97972e35b45d0c1651742284a5cbcb97115925fe4bf834c91a316ec1eb88d107b928161d98a0514192ffe0d28e92935312044d44bfb88da11c41ec4bf98752161a5f0c55d17263b542dd40e981d22f7a5ebc5ed0eed281650288ac9783064c6bc45598aaa1562502ca0516e92ef65c986e308c52ebe6a98b4d84762c92502ca05172e2d325d5c65108c52e8e79489249743340c4f04b4d969a3ca4492848102ca345477a4a05915a28145ba4b9f9be211043bb43ed88160fb2502ca05172f0cb46bf89d08cbb12d432e8600971f3b240d449d1863627423d9c7b3069928164ff8a0516ea22b25bbc0ab1bfd2dd618a89f0940b2784456883916ea2d346cf86cd1b0617cc30286190ad62ddc5078f310bd628125bbcd9f0da2365c1978e030f82056c4ae4b7590722dd45a6cd6d142524de5ba8b4d126d2dd622d8924969b34546fb4ac783ca2b1a392c4911ba50a2e14585c51bc9073e01d81ce824b049439287f285c70b8c2564a2d843e2b920f9c1f303ed0b8e17382e505c62092256c2e7108e12b45164b3998da085459c4b4b89722ef2568cc0916422f6c2958bfc954f08545684aa5954a2a9c63941f3969607cc7868b4d1926077c6304b4d83c2315a5a5cc3d185e07fc0f38ac31e1a30625a0c1f3187a30bc0ff8ac283e72d0457581f315c12d060fc8e6a967331b41088c28964b3cec6ce8211185d2c7658e8b25042208946104b25985a087460d4b1d844208ac5a646b38d663182586c2811a8d2bce29e858695bf0fcc564c6ed0a820fd2562c20d00120732556c5b709ee16ea553c21b169d2a961088223168512ee25d8211044a088c5a045c789c613a42dd42c5858a171c3db4a9f8c7e2f5a536c3a71dad296e4b387ee933f14c42d48d56802f005c00580b4931b3aa457a48d1807a2e82071c24f01de038c4c4485b896a38aa3f2c7e51ca62f2242cc2dd13cd1f963f28bef03c22f023f2c1e503de2efa3edcaa503ca) (ReplayFast.packedGroup 6 0x175c71240198256056c18a8e430ef200620b3c15b062a1d5c00c412b82b60c543ab86170033056c2d1812b08960062095c33502ce0df40ad8481092e181419085ed1ef61b343678d830e1638bc5ba8d9b1c22174409581750c2a1f4c1da84d50d39059e19a81670902127c0ad8e0d0da21b1c367870b0d9a360c06e84970c0a0c842f68e1f1c5e0c7c71180c105aa0f8c5ba84271c2217443e981750c2a17ec73986eb08d214a4278857685ab120418a8e0d0d9a360c71785ed0c0a1b4436386cf01ba125c4f883291b3638442e887d302ee05d42fd86ef0ec60ed462b41678032112c0ad833500320c5438f842914f21f64539816f032605b45e08b9514960b54517811d1b82059c00e44298852056c00c83151d0a1ef46dd8bc1063e2882214c15b16e90cd622b801886531a4c3ea432182b6175209cc13904990b5e6d5841d0a0e0c8213fc9d90cf627a2139c58b193d097e3158b9082b73ca400c4051953a2d641028b6a80330c5400c815b04fe367c139849f086a0064028415b8852006619a801881e3015c69d8efd0cb9006618d80f100322762078c31b08ca117c2e7827f1b3e1b446cb86cf1a2600644eb8dc70176056c6cf86cd1b0638bc70f85ed0e921d1c007874b0b1218140b786d10d8e1b3c385817b09020c5415a8e1306520304345868d0d121b2433b831d01e227341b682d7139d03c66cf86d90c920c5404d84190cde03c402e825e8b9f119422f827f1b3e1b446cb80190902275c4ea8b9f12a9117e18d827f1b3e1b446cb801908be056e4e4815b12a9117e1978e1308920b3405d805708be3d22232c43500320c6c3dc445f8b92117a13fc31b04fd117e77e860084e71b446cb8272886b3adc00c831b141910a600c8a0c8583120405d85d9086909fe00c882c84e710a44ed408b863620b200cce4301160c544fc808b093e00640d78d7908ca3a7c18f8d0080331f14045883508be367c3688d970d8e1b3434185cf062a006413f8a4b14f217bc6b48e010f52172408f82af04e60b044c2427f84ce367c36886c70d9a360c18a89db13ee380471784ff0ad616e200cc019106a117c0b785cf01160cdc7098d7904fa25ac06280c901fe03ec41b834f1bb209fc00e81c5056210dc02248379b3e1b3c68983151b8e27da41acd3908be022c2248465062a27c409386d512b11f1669c8d9f0d9a022c2328d83062a27e44fa86050be63cc471f89ef0ad6274238fc0190e3d1ec619b8e3088bf022c22f45cf81160c5447c45cb9b2e056a2b9cb6b16b217e45b942d78ae6185416b85fa8ae7173c2e5857281171f1404586e104ca20d438482651b3e1b446cb826902b60c743d8483581161b841328a13063a26623e2c08b0dc209943e248278ac206423e9c31d1ef61b4436386cf0e16120424b85d11c2218542fd8175076a0b5a3e2c31d104d1e8e1978f388e130c744a9408b81160cd619a8d608933037424c43ab8b120eaa176c2ed0e11095601d8254814f084c053478984ce3b02168c31505a11b6e17786da84a3083c128477781761f4a018c0f9006106ce29e81b28c1f0b6c73b42c5858a3c5a183c60f060d1c3622288f4895f099c5f0408b8116093c370408b81163adc41e8d9f0da2365c50989e50f8a056c4b0408b94263adc386808b090212bc3bb84810f1226044b1845d135e02ec223895a8f13279c5eb89568eef1f1c2f687770f45022e42284811a72022c257c9e90f9226044b2408b8c020cbc6eb8d490182367c36986f30d9a360c41b8423011612bc727878902ee0ae474b470d9d6e1c323c4c60118d613fc538470d9a7220d2045c789065e1c3404548378f761e8c50886d4906b12043c1882f1082108c4d485f30c0a1b343678d830d563cc430c88370ad620d41fd80c1128520d61ce83a71b6a20d24a1c66f0bd620d247bcf071bad21162e485e11e9202ea387c883062a250a319c6330e1d1ac65ce8c97085e32aa1c9c063083a141c1c945f78402301a2adc20103ce2f2a09ec5c90ba204f405d42d58bde0b52232c31513b50f0e22280ba85cb1af423283c285b3126444680610fe90b4616c87ef05a21fc216cc2d905ca22da24cc15300ba2232221c42d062a049c4224391869e23da061c37b081212640a580c30722156c35885f7088528866888e4f149125062428b0290f7049c0ab47d392820c5443d47998fa60c543cc484397ce17e45f1472596ee0f6a36dc1530db60b7452443ab944227e2074caab01d22c6206dc72501b502b61d580ad1085271e19389c698830c544394b03891227fa545c315116903b607380ed15152b4e0758b02945b1b6c39f47df8fbe2a52431c3151165209619288728fbf28b4569478b8f16017403088628f171f7c031878a84333354620821918f11ebe3d7882496ff0c544424b3d862a229a580cb7f167a03945804b7f81be03ac5bf4cfd8a6e08d462c8562817f14c405f44bf896a12fa67dc4e90486159a25fc4bf0acd33be29b823909d22b12668c45300f532c61cc803719f91d162728744991f03ec02b81871ec131c615e810e98db13e467d4c59896a12dc78a81da98af34b452b4c55800e392261ac20f041908de0448237138930b611e89c498571ef4610c3150f21283e50788b09837083c05a464588de1912032c04900c9304e7888f13136713b430041cb8396072425b89b29823))) (q (ReplayFast.packedGroup 6 0x4cc6c48a7b134d04b66c180d913323ce418f817f13d1028e0958e7b00320f8c0518f39063e3a7c496412b9ada04ac0968a1b090202ec0028e0d0d9e344c0ba86ab0d9a03640b2842313d205446998e6f0182282c6858a030136152c22c8156825b04ac05d800502ca18142408e0d0d9e344c0ba813313ca055c36680d90d5e1ca46c189df13ba17ac685856b018204b430c415789023834367870b0136152c1e3875f0d5104ae24080bb1c1a1b3c6898175000a120470686cf0d561b346c18019123624b449486050be6108c7988619124615ac09585eb07f62484060866f04b62412095c01909020e741d38db51241046605d8005023233e4095882d090202ec002849f003203740d48cf902561b3c68981571ada2104099882e825b1104699412b8da2365c367865b0d9a03640b28127029636f468281788233006421489188147006421a40058176001408c80a3028e1f1a08cc12b000a046405d80190902127c14b812d08ae0e9214bcd6d093e1f3c09987cb1226053622b81a88147001408c87b8800b02ec2c0800480ff0cb479c400582560464002807e810733e436886c70d9e1b340b285bf0eda1dbc091407f829a35b44ec4005865a15bc00285810175001603f8119000a02ec67c86d10d8e27544e4849d12a901fe08c80a313ad011e51e85bf144500163b480bb19f21b3c68982c1056a028c05d812b19f21b446cb86cf0d9a036408c82970c9a1b742408d13086600a41aa8165084e125c2e885cd0c220c743b888470c5a052c6de83b70106011c03f80050c850a5e08c8f770175028e08c80bb014604b436e855305420a5c738819f17d62efc2088b8c8147028c6b6812b02320b564ec814d8b7e2722051c2b51ada02ec0958cf90d9e344c36680d902ca04642138481092e0c5422b80a30982212432686dd086637dc6de831d0c2200a431683b700fe0cac32040a399f21b446cb86970d9e3ddc32686dd0902344c219802909b2059421384970c0a0c7431683b70106028c3218d2d06c62754416839312a904ae05d81190032160448c41199ada02ec08c8481025633e43678d1302ea05343e4412b86520466095811904d238f405d82d519f21b4436386cd01b205941348321068a067c3b48349063e385c734844108aa0e8c4bb8a510ba214242fd43a381b2360c0bf434586420b5405d8cf90d9e344c73d83451b8e21021a2ccf90d9e344c2df83a286430b5473d8a1d0b7e279a16ac2691c7a09a405d832105aa067c3b48349063e387c00c893d0ba224347418e0a85ab0c8405d80190ba23d24403412b868a04ac502812b01760b543dd4345823204ac3e3417584fa0cb40ba415784fa0cb437a8d8d1a1e1c8a095c12b0232055c0cf80bb068a33e436680d902ca0ed40cf835913d20cc41a482630032127c14243b5876a385a142c31d0bd1055e08c812b06b202ec1a28cf90da2365c363815713ca054414285ef1b62208c16f864a850b2654142886e82af02ec67c86d11b2e12040ab83e909d636c440b43e982ae0d6405d8cf90d9e344c1d1cdc7105d055e1a280bb06b2055c0a8883f12c60a1616e828482af33e436986f30da2365c36680d902ca109c240849710a225d4093814b1e9236f46fa861102ae184c060846903fe08142d0839d07d20fd452941758dea05d46c64345803224a41a2846500320c8448d819f09020d4c13184eb0e110d1623280bb00320e8c1a2894d0e0220421a2c34501750e8e00c893b100a202a1a2c45f068a006424085d11e920e8a1a2c0190689117e00c893b1016117c4834465817600643b484650d7e253a232c0190d7e24344a8881508bf049c37443e7806a00cc15943a389d6200a1acc0bb05ab120413e832d0dea363467c86cf1a2605d639183e1069504ae08c80bb02ea0b542df89e5090218140b28d6f063e0d340cf812a85ab006416a819f069a0c7c74f89e512761744335434592163b4c40942d580320b54403870112550b564f2893b08ba202a0bac32d069a0d641a5411982ea04646b680bb04d236fc1a5831f065a120470686cd01b2360c16a81651bee36240bf885285ab006416a8815127a049c36a890c85ab120470686d11b2e1b346c18019100e393c6d681270882055c483845300c624d208cc11902eb35b43e483291cf605362df87ba8233117c0a680bb19f21b340cf8e7b023205940ba83b51b1105d673d8d6d13d104666c180d902ca16fc0bf831d063e0d144cc40058cfa0464002414d88be35b42408e7b029a27940998a1a829b02ec0b28d6d003204ac4f48d891082049c36a8eea825733e4367870b1a26196c36680d902ca109c24084970b7e181418e87510e9e20bc095846902963d246de8179029a17343098029076e05d403f83e70746190c16a86c288bf115c2144435863a243a214c0bb1cf635b400c8807024e10a436a890d00323bac74f44299cf60f8e00c891a874b050c0d48b90824717b46c184270902125c2e88e111c5e366c30285fb024613c426984690fa614b437586790966081c1d243b5863e0d321acc31d1d910cd600c8918823309dc08c432980321e82190c01912550b562f8862e82eb3d242eb8cf90d9e344c0a681270c0a1b4c37986d11b2e196c3668d83084e120424b846902f200a404180a30c861904696835919fe0d8c2b68e3f0b3e11041c481568257) (q (ReplayFast.packedGroup 6 0x1f221dac05d0d710c9e43583271025056e436815b10010cd63ce80190fcd0c9e0ad87fe85d717b42f789e885bb2fd40f78bce859b318456781f9183101fe370807e85370a6c5db4265916e0c9c43a401d9a2e352c00e830905121d6a0bcc45f0f4104ce4988e1f126504ae159811b0559022e3678d13114239143f6407f83520d4a018c07f0062022c1968d7f066903c63bf83f0806301fc4ab80f1006201fc0458d6d033a241432b896481e301fc0788153006206a4045815b12bd03c603f803101e2068c40b40f180fe00c4045812b00fe03c4482412b832a056c41040f1891a01fc0bd81651ada0c847758ef512c9022e442807f81e2113c132808b01e204ac1968f39026600c40ce807f02f235fc4ae4179865a35fc18d817884cb04ac6e7807f065a0c6c6bf89d8811703c4095807f0062068c1968d7f011504ce03f812b065a0c6c6bf87b8825703c4227803101e206740d1807f026609946b6812b059a0b744f289e913ce11741e142dd80ba068c16e82ea86670ccc0f681f918ca147460c4333959e2be40f0851d158504ce0ce81a31c7a04ac1da833300ba04cc5758b331ece2e140738cbc876b1e841da83c707850ed617a82dd0fa10cce19989e705ea324a199c2dd19250b363dd87a10cae1f22095c4d9105d03c61da812b08d20ccc22482cd059203c47094469806204ac03f815b076a1f0c4f181951076017416e8cd115d50f9e4f18657124d0ed603f812b076a056c50b43b580fe04ac25983b50256099403f815b006206541978eab11ee20ec23487c300ba278c32c8e2709fe172426483e7104d0ed603f812b02b600c40ca83b500fe12ce0ad8a1314cd0ed61da883a88d3056c533412b88d204ac03f8e7b14cd0a5e14b895c88d335b403f832b025701fc018812b03511196495832708d110ce0f08ac2868b1fb417a88b280ff00c403f844f03461fb43c888b300ba068c17a82eb95d60b1e226807a80ff00c4163807f03520d141998f39115e1e4417587ed11620174211845300f62bd2175c8af08fe1fb44588bd7116501fe163807f058e0d1422b88af08fe22c445985ed1c0a0bac73d88a0868b35b445a42c79ada0b1c018819d0346228c3c888b50fda0b7443b88731b72194c6d9844d114d0b1e01882c7115e0d143d181a8858f00c40ca8d6d058e1e4443988a3115e22d46dc86cd08a628a445342c791661194439417f989633040fc8af88067052c019866482f3275421989d68063244c0184177943203d60bf892c8067365c43d403181ea12cc73081791ea20b1c27889e509d61eec02e844f0a52261c01882f513cd00c65558f4d006200cc58c8177171914a64f4891b0866279a278c2c71cc212cc6f484eb905e0d3418f832f1082393c38c866919ee201a26cc8410cae201a259c2c70966228a260ce9f120d05e607a82c702f2278c4518019050a246a0bcc179058e37a441d43a594320c9c49341799ada0b1c7a883a5003213046cf81790da2172c3d044c180320a1440343a5874a1fb2259cbf505ba1fb2253c8391271127640980a310d50b1e163844f122612742538d6d1e520caa253c12b093b3d446b68f29116a1e4443988af114625c445844699512046451e4465915e228c31488b4858f112c489846508a20b1a232c0f51cc21194002845112fd119622888af069a0c7c70f8bf505be232222fc3270f7511665c28b7d03c22dea21fc1e117e90b1e163897e886b07bc5e344338bda35721fdcb7102ee2ed21f4c349112507d61fd83e903ea29521e3c127078d10a657f8af1085e2a8a1fdc3e91586077c56743e995c207d461743e3889a157424888d0878f37d432980d90f9233dc3dd43b796de184c5b943b593c6285c50a8f5b0f850e9623f8791130222c21d1c8c9117e19ec481439d90e622d4451845b0fd90e4e40a893d122e24ca1acc447123d0d5619388a2869322643f5887108b622221a2c47f0f22228c45889810fd90cd618d89548657249c41c8a18865318a44514321932624244b9865711250b564c88019112d0b1e00288b285830c6c45742a185820a840a5867b11aa2322160c8fd118a32dc3fe42a19002271c3f84297800a112c142cd6d02fd09fe4b4896d1476141c519417f82f2127c00c817f0352244a0bfc17502f30c6c08c82d482eb098c488412b8896001208cc0050896028e051812b1ada0462095c49f003204ac0d48165069a0c7c25341578d0e263a096c96b17d904ae0518165025a0c7c198812a825b048c0518019093e04b41a5413385ea2162096c263050904ae25381188247112400241198fc22102051c019093e0cb4430882b0032127c48981a9014637147bd86d10d8e1b3c38586cd1b060014489832d04fa0b1c6c6848106960f84084826319fa0ab477083db077e0c742e489bb1ce626fa051c00508920cb413e82c71b1a0d341a583e1021233f41318ee107b60c741df89bc8107006449040478aba2e4c22485bb155a0d9c5cc400581761604002812d014604ac02383310c1618942b5857d087e273a023c0bb0256028c08c84570246011c041827e82470ad44ec81650902383436886c70d9e1b343a587470246275a096cd6d017612040518e0d0d9e1b44363870b0d9a360c4ea812d13ae174473989d8825b115c08c412b866a028e6b68481017604ac0518165063a0d6470686cd025a) (ReplayFast.packedGroup 6 0x1cec23f816b06a2226409e80af11e626dc74c840512022384134806e869301b4116803107e228941a48319117d0d2600c8392823308b42fa803107e2046418e83a2823311fc0bd806d045a046446487010176111c47084a50691020e28f806d010621a454188eb1aee006451a81191291020e041851f1401020e2a8803107e20c64036845b010615dc43c408380da00c41f883190106116e116845b1186028c50f4577803222a22a8c51f00da21943fb822d0032213432b880c8a3f00c428f857704d200c42268bff089e148c2a88565114e22cc4548d29116115de0d28352862f0c5c47d406d80da00c41f884b5863a2212199c031175e0fc2036c45700d909fe1178c37182a07b455f41c18456070457281e1159507060fc81e318b5067e0cf822b153607e45aa419f951e2c8c0f68b2882c72a3c0f08a9082632bdc117821d15320adc56b409f813e312410a8c82813f08ac10e8c1e80db0704098806d160e36fc01883f10b16073425a84e909c6027c6758cc1043a0ccc1f08c84813f067c6df81c100da11540b18451013d070622a8577038236fc018827f07e115de6df87a683832c1c01883f10aee070475e8c4a838307041158c7719d614dc15b457780620fc45b5822f045233ac75a8c4a813f15dc002809f0a0e141453f406d960e01b40348107033e00c41f8834d08a216340788d2b0b0a112c24a8eb9001e00c40de85411a960bfc23b409f813e2a1a2c6cdbf00e2115c2918b07033e00c458d86bb1e061f922c5c7ad02ff05fc2c581fb03fa2baa2c5cded1879161608383da8afb1384253427f84fe0c5c2bbc89511fe141c46f456d84222ada2a9c0311d1914b600787248a5300c428fc31d07e114760188d5307e108361258707041913c649f831510f10b9e1be851e85c70b9c1718982842716141c6821308672dcc5888b60871b32245cd842f18f50b36166838d03da10ca26cc03109820fc225dc4bb166a08bc62644bb845612ea260cbc5042a2f6a25dc22916dd0a3e147845f862a1cc2147c28f0ead091e1238b1d07e10a3e3a481bd037206fc22f8299051e30ca259c4b50ccd129e2368ea4893b003c0de89b888d328344504465959a31740fc8c1688bf00c41f88c3d042a31d222ece2f1ae60d6a205c22b185d092625d824907e10f1e1e38c73043a32b2125c24b0eea0fc648a889b0032243c44d8315133608b44cc889b02ca0c544cd8d6d1a06269a1f3c2ef19790b0612782c105d10f1e1088225190d0ebe1d78c4d043a308a1d7c2150456321a1d2c31511c50e76205841713f90d660de89aa865329d46578ced0b3a3392190cb7f12b109ce1398c9b19461634652427384e6165c2c88ca884e709cc64e42e98b1e16542cd8ce88583164c2ce8ce0852f08a410d8c22850b2f941088a9e84c708bc656422d9cf6022e01980310116226a101cbdf04062aaa0bbca090f8d05d6180854108ed04ce4d28d5f1639048e018826e81eb38d45894033863a00ca078cbc5181208b4590408b863a00c44cb403386322282018c03102ea05dc0188263011638f41a5831f1d4e36fc07880f509b204cc1908123124e195c2298a4f0892018c01980ba824700c41318e3d01ea048a0bbc0f101ea136401882631c7a0ebc1428a1913c205dc1d284a682ef18140bb83f0850b0ebc01882631c7a03c407a84d9078e04ca091c4d9143103c607880f5875e00c4131834b065a03d4091839c81eb00c413189110062098c71e83c701ea0b041748285052e0a3426c893b08ca3a7a174c285000a201c174847f094a0d62160c0f5058222ca07ac0f511690b061948872852f0a5c26c89d3052e1364160429787ce006414b43e78062022c75383e6873b0f1c22e839c83bf317c64881df03d207ac61d8ae9146232fa216ca3d1262288c22d884684cb099423443af8dfe00c2195c3af0fd107ce0f98f011681022e01886ff011503c601884f1034a22ba045c03104c624446b684f101e2022c01881a5065504ce407884f0cae21b2078c08b024603c2045c03109e20694457803109e235b4045819f0fda39ec09943e79ada00c4278819f0fda00c41318911026721cc09988b485d33bac260408b81e21124045412988fe22d430286330c29022e01884f1034a067c045800514cd022e05d808b19f222ec44987fd10fa176417481291b99022e04580ba82ef1c643348e91124d04ce22d88a2806700cc74840f1878e05dc0788d6d026600c4131842d0176111424e83e7069624444f3831f1d3e37dc4a8442d82ee03c46b6842d000a13641f3c03104c6252c5448911107105de26c803104c60d2c196803104c635b41a5831f01e200c453181771c3e0f9a078c8b3006212cc22f8d6d026600c413188fd14c60d2c30287fd063e03c419688c488bf35b4099803104c60d2c18f803114c60cb44398e1f1192117c40044f19e6600c2275c0a3100d136601884b3834a3cca22fc72d0cca1b447be8e16878f298c01841338062098c1a5831f06a606940cf845f08ba04cc23488bc82670c7c099892f065a2682099c3c71bee04ca234c8751176296c45f445f8062098c1a981a5033e117c22e831b0062098c47d890311021ffc22d8911118d117e22e831b0062098c1a5831f06a606940cf85d308be2444150445f90fe220c335887c88bb00c41318e3c878f0a14404417982f2))))) (q (q (q (ReplayFast.packedGroup 6 0x16ea1b9c6e307e216441ed422785c6179c03d88dd15d204e651c8784824b2bfc3098afa81df113c0778445031211440a182410bce237409c8125176d04e645c8443176d039e0738491080a0e9c30c803081cf11440778189089e27dc1fd818901de039c1ee81a7088a09043de808f0d2228ac6378f67089a0dcc2e88139046a089c49f88cd1052215a113c3bd044d04e63a684c907d9039e07380ef87f600c2073c0e70b5a10ac1fc40e78d4e039c07783dd0d2204e44cf842a87bb10941fa43bd882a27aa077c3bd07b9039e1fd84ac81c703bc57a80e301cd12b611c84e3037a113425683a90b6d12b62278b4a88571b14212c46b080b3d5425543fb8a8218621bfc14b1b4e368a073c0e715410b3e18a88251169062622781890d4e111422883150fda0c5445988b5115a17944394189889e114418a88b30d4e062440c8445062a22b445a88a30646270a0c4c6a7088a0cdc19f8f9306fe0624188842b08d215ac13e8bf907e506267098337062a200417688bf04fa2fe476b8d3b059d03be0c480ee85c70b8c25643ed92f210544bd43dd934a04cc714803d0bbd0ef629b84dd0acd081e6658cc915da10945ae41b5888a050a001c6750cf2081c13b8003096206d2076c16b0619038e07680e315e903b607180ec875313dc27542e3851a300417143518a820f72174c4e119610b4e4fc89db0cae2472168cc99070a3282073c0e701c22a4a0c4c0e5031103be4c480ef15a50b0626784f303e2142a0c4c0e31312037c5a3416785a21fcc45c82d31181002e1a881670016160a0b3ceb71c8e002c1078189062a059c53b82c1063a02c41fd8a6f19ea184c678889f047e32ba160c56b0ae20ef453541898016083c0c4856b077a206a139c4e90d15062645a800b02de062410782730d9a3dea139c6051b06187418f8191018203341f688aa8313391c457413787b60f6427483a90ac5011e13982c10b320ba2005c13704ce17c400580470ca1002e09b80b104ce17c4005810f06ce12ba09bc13704d20a1209bc2850332002c09b818903aa1a743224285863a0c4c4524137807600d4087400b818a04dc2ae862d00160a140818692850b002c09b83d50aba13a434e85e9007e1d9c3514137826e0a1407d836f83aa0f6a142c13703aa04dc1ed80fd0b6e168414241378162099c06682491c86099c3378aad15e5002e202800b0cfa17c423886e3161a27040c38137095e0dba005c40500161a740ea81cd07b6138c07e85ba8d3b13a40e6855c880b031406481b90aea101401f80430be21a7413481030d470c4c12f88a48d3b06e40648405018a15d402185f107b603143168aa48d2f35c455242a98552290474d469387aa2a92346c4bf1a4119560a58654857f35d415f420f8aee283a05ac20f0169155e10785568d17083c6a64689841e29321f8c20f1d7905d61078174801f003c1f84133841e04ca00ec01d07e10f8e1f183f08cfb1a8c1f84047808e0fc209cc13907e104b609683f0806300c41f8467b841e1ec225fc20f097d02e610780b88cdf1e241f8466b841e1aea333c20f1bcd02b605683f08397083c0e54665841e316232ec20f1825196e1078c548cb3083c78c464d841e2eaa325c20f1745095610782548c93083c71b436f86de0fc2319c20f124918be38683f0829305241f8462d841e34d2315c20f1589021e10780868c532ef41f844af895e0fc2312c20f159118661078ade8c23083c4e24173841e05ca00bc20f002d17ee1078d9087270e4c1f845f3841e291a2f8cb9307e117a61078f108bb3083c53245d7841e1bea2eac20f0d49173e1078b148b9b083c4d14541841e1502231c46307e1074610781d08b97083c73645bf841e3c4a2d1c20f1e35168610786ec8b3f083c425459b841e398a2cbc20f1e6916461078eb48b1f083c743458d841e377a2c5c20f1aa916161078d628a7f083c29f424384860fc211fc23f07e107160e283f0847b08f41f840b381660fc211cc23907e108c611883f0846b08d41f8423384660fc2105c20b07e1073610781cc8393083c0e4426b841e09aa136c20f04d909be107826e84cf099c1f8455d8aba0fc22b2c20f0ac9159e1078566817b083c05e424d849a0fc22afc55f07e1071e0e383f0848b09141f84563841e158a104c20907e102c605883f08aef14a44584559865a363205acc55016a05ac044830a8aaf041c6f3415782ae20722a8c78b0f5d034e0698223044a2d7c5b6842f161d14e653e821b17aa2e242178bd881a71ac411780d289d714f4051406f80de0d6628f80311dc9003e0078358803b003c00e44cd801e3a2a096c00f025912960078a8c88ff003c3ee43d7801e0f5a202c00f16ed0e8e00785588367003c0d94393801e155a1b6c00f1cb10d560078ba68693003c7b7432b801e1d02150c00f06d90996007853882d7003c6a5415b801e363a09ec00f1a2d04660078d188147003c266406f9d6e020c037851f00da028c116813d023213ac036808300de028c116832a827b0c6c15087e8823320243b587ee8147020c057806f0a3e01b401883f1045a028c18e82648147028c29488728147020c037806d045a259c0518354815f00c418c83f080df147c50c851f00da01bc400815b045a205442980a30cf62122037c03107e2046418e8349045a220c46482e1065e003c0cc822d1d2a) (ReplayFast.packedGroup 6 0x16fc5e142978efa28544c5841b0f550a4e29c80ba851f0a3c5f8429197e22f340f68ab0851f2f340f78c04843b0a3c10e822b18390a3e63f8215188909fe55b821d157d09565b2821b18fd081e274803f0399072e0e58b3f045e320a0e5c21d04362da20d8c565006105e612a803081e703cc1a98269001a00c4714817903623e5c2d780f0836305e40798353036216bc7cb41b181e60d4c0bc8269001a00c4714844d0bea3e5c75f84e30c563ae20bcc0f306a609a400680311c5211142fa81b104fe05e475c41b181e60d4c134800d006238a422285f5097605e63448f3e82af14dc098c4e90acd03ce00980f3033a069400680310262039c29b8e3d0ace1a3426e85b88263069400680311c52004c55240f3834a00340188e29033a092407385b7155a14f471e85868027004c2d781a5001a00c471484bb0346004c22283c30b5e16b41a381a5001a00c4714819d1742172c2df84e30baa35840e6869102ae1bd459d817902621f7c079821b1601055e0e6803f0bea18ac37a8f4b026203cc1178cc3197210bc5d240f396aa2d5c5828b51152a03cc5a941318bea0efc0ab868705be2132009c347034a00c40d1833f040e06f414781cb088a090409880131d8a0a9401f816b0a7e0c22098ccef02622e3c2d8413183aa0f8467784b709da30d459981b102620e6c3df41b19a4632ec2fc8c6b19b206c4679428f840e069400680311c52068c2fa8445097614dc31685671d8a1c74703820c84ff13b42228f4b0c55081e1a381a5001a00c4714819d034617d413f81d5088a081c49b868916363cfc1cd87bf1a462a62142c21d16dd081e714822f04361e1c64381d5097e16ac2c88b1b09d20e6c31381cd040e31d400382f503b61bd4775427f834a00340188e2904ab0954131cecd1685095614b803084a314dc0b4424d849a2c920e0c263169d067e0cf81c104fd093634b83c6848b30241158bc4841b11a4018831d1141029606e80a483a70b3c45241cf83de239a0c0c255006105b60de83a882d330d4018415988f60a3a090c1bf0b86028a072c48f0eed035e40d820e80bf113c0c4805e815b2a94122405f889a013418a800d01ca035c4548315114e185c02f8da5188204841c883eb018202b2090c3150bda0bcc6ed88ac81af1fec3fb87f50ffe0d8406b835a81cb113418a800d11b223b447187f911e217b41798dda81bf0d0465040d78d7a0e3c35e86ad0d6e1abc1b084831a1a037c1cf404d889e0c54006804d18421114620819b089a05b40728a4501ad03967b88e4d1cbe0dc425b820c81af066c5fe404d90c60134192844508a20c5430b885505e21faa026c5ed064a3cdc37e8ef709fe0bcc0a5865302b2035c233824f088a198424d83150b7215ac6b587170e3219a41bf81811b460d5c026838302d2113439b812111b5035e0a583251e6e3592061c9a504990036072800d089e0c6406187d70a521e72061c319039e0394061800d0c0a074c3cb83c301ae1744176878d1af61e4c73d879483a7003418c80c301ca073c0e983c30f79074e6ee82f5063a00c43d241cf81ca00341da81cf006218bc3ec41cf81ca0ed424881cf001a0ed418e879e839f385418e88d681cb0c4c006862f1841030e07283dd01850396006803117fe114418e878081871144418400d801a3a4a056c31511560394459400d801a030c06b8284801b0034222844d0186113c06b845101ba15742d8807b02ea0ac2006c445001a02b4685844d0186113c1da80d708a203742d5889d00f605d409240e5914e22d43f68e1306f617b430788a2815b02b422780c301ae1144006844d1c2603920d3caa71571039606e825100f60394067ca2d0522033c39f40e597022b740728c8c815b0ed40e9400d8186037422783b501ae1144006855d034e02b405982931a3a073c0c3818309221114226817505b216c429d836b0e2a12f4182828109990dae2c3885b02490b6606180d7089e11442268175088a0ac670d812485270ed400681d3888a0f8a0d3ce3b0ac102b6226800d015a15741ed84450ca102b62ae83db092237f422881cf015a037406a8007089a11140098e5b056505d606e8139062a0b62006c0dd018600342cd8183030e1114248844d03a611c45fc8175061500360618183001a037435040cf8db62172006c4450186033c1d38ed701ae037424881a7001a0dac3088649007a0f5c6e985c50b820ac4149846886d70e9c2488dfd07b218b41b58651164e16ac2f541a7874e12442cd844d03a5035e0ce8e928187037424880c3074e11340d38031088a342c34880d6834f03741b940d78b36074a061c0dd089e069c061831d1165030e06e81a708a2113406b80c3077a2e1c1f68409063a1fd21f6c31d0ff1069e2288e930062069a061c44d063a21cc45380c311550ed6749845106320ed419f8e43034d0f762288f88877b3c3c40343b5863212441da80311c8610121dac31d1ada22921b9c451034e3a4a18cc4911c2a0dcc4528445089a0c7418c4373889a111418983198be219442314227821601ea0e7c1cf044e0c641b9831311710dce1138319089e22f43f78bff089a0f0c222879300f617442f3849915fd0c6618c81ce844f0c740e7c44f039e00c42318445089a050c2f3822700f60f9418a87930fde22f41da8886839f1b8c1b9855d015a18a41ed8c2d039e)) (q (ReplayFast.packedGroup 6 0x30d4008815d004503ce10d803103aa022c22281a3001a03cc05d87e3058e004c7148285034a10cc1e182a507c20a3e0468022850b00340098031088a022c27682a71e9607340048169068e30d4182416982d2092210dc28504360d4a142c0310cb212dc2a980310cb213b42d181810e860d34196864d00620a3c7cb8962845f0d1c10dc031164208bc10d8c0904be2f6a126c157154907765528541092611da0d2c2e5169d06760d282b907b90266126804904fa0a9c04c825f07c2077409b8031050a16fc0d2831d05820edc1178c67033a0ae44634285806204940d2831d05820edc1178c6703da1ad212fc4e90a6e0fb2126c1dd0062383c1e1824d08e6097c0ea803084bf0f64009424d8026383c018830b08e207541ec41dd80920a9c04c82a500620d1c17b82f905f60f0c00983c906b60a4a09bcd6d00920a9c152827d0062180427185bf0892115c0ea81cd000e077404c81d1017632ec214813704be0d346d083e905ee07b41c6821b166d04de018826f03aa012414081b9068e093400987731c1e04da126c52d0786125418085411c59074630085af07690266018834b05ee2a92024c1d10132074401885970baa175c142804883a300c41c481d100120944126428f8c7e0a3a1d4c3c300610e260e08030844b0f1c01841cf844a102a0d2cccd045e2d720aac2ab060a0d1c19a411782123b3a04ec34f090e1692033c543014501465d7855c809300c401183e10779008e01882c10046014411783a915f5008e0188155034a08bc57d8cd719d6319c04e8023071201242e78a6f00ce0a9c5d98637022e32d20d2cb6116de2dac54e8b3709aa0e24011804909e618e20aac03102aa08bc5b08b6b153a2cdc02481a51642073c1a38b5c82ab2bec04e81550b1e2eca108c401081a0e1c56d821115c1103664c821118f510066508211190104c62008131089e1e72098c4010a52113c0984401984203cc3de43f183822c7c1e3433b867606421ddc3bb0e050fb6315823080830df402043eb940e1004500415782ae00343b943358b1e0fac6a94221866a08841118b2e87d7163c5a643e5875e161425d425388a200c4129844d063a2232129c0311c5200c4006857704a6113422783e50a4614141378ca687cb1144226855084c70ebc13184ba856326b415843b5876a18021f1c10904890ed622483b50b460b3c08d845712f90f7659b822f18cd0ed625d8515039a00fc1da850f0a2a12940ea85d50a820abc180847707b611242278494876b0ed412543d782320c140b7833c87870a141decc87045e2d0a1dac1d508920f6c14283bf071a27fa142c21b05090de65998666836306c455e8379158e2aea1bcc1fd0e3505161e48378813b2bec66b8ceb16de319c0ce809c80bb0174442413f827e112c0a243a9840a33aa023c047041d002e0d5800b035d0e4674781c2825704ac124438f89ca0e0e29b856286ff12ec01841c185ca0702151ccc705462ea212ac255045e3b1a16fc88b05be23021bdc2670b750dce140857486e30cbc182436b854a104218bc317146d0d6e249843a843f103444840e981d20d6a0fdcad5043e2a5a04ec4d3013906c655e81fb03610d6e2f387830f9a3cb43e04357821210e21a0c9f3003222920f1c1e315cd0b96111822516dd02761c484f3013a1432161c01b041d026e04d848b0586349c1b082e4867f06e40de8246866b0cfc5a343278b7602a42db413982ea04e43c18799062a018c44640b9807602e213fcb830556083210ac27f0456085456c432596f2038459042ed96d62cd40f28b3685b3311c1148b6685ab083476d8b82858333141178b5883e307c45dc4291852208bc1158b2a84c7022432482ce84b300240e641b183de081455a41a58ce61a3c338869b0712295c2a782c0813b0e2437286e70d3618f452b809d00c9067667985f919d506566128de118a505de520830c82c70c6c10641318fae0c543ce412b8a7a16ca04cc591047d0236271858c80bb22c412c88a4802700c42b2808d05da01740d2803102c6004c22787e280bb14a40b1808d00ba00c410d812b013208b425f85650b5e076463a8c85190231440f7888e8257058c01882690ac9026604c88e5013a1e6a046c05d05b200c40d8808d0b562a92046c16300620b6402e813103620bb41a382690256159c0e68007032a14d42d783050e2215cc299816f011a0fcc0bb8b08832b0284744417b868e2a920b1c03105b20174552413180ba0b641318030825700c4274805d05b2098a02ec2ed05b200c429b813102f606740cc8195064a0d042b2856709d213740958e890ae60b543168665064e0cd402e8b3302c62a521a0c537006213942b343258a6e00c42b384e509ba13a4176813103320b643a283410fc504c61928537026200c2192c1b1064a14dc01883570b563b7c2d7854107ee0b64018856709ca1d141a081770fc62c221abc2d90a390d062b98229187a313c2fc8c4a864b14dc192856700610cfe1148c28864b0b64018856504d204ae274851c82370b3c095811b135a0832176c2ed006214dc2b384e905b23b2a18cc22116590bb601882d911d22c8216cc743047600c459280311c52042426c41a7834e08842b68ab8810701b40418a81150a251c22d8866859f0acc1f2820c85630ab41064291987e08a45ad428f97e22f34147829103c2) (q (ReplayFast.packedGroup 6 0xeba0a0c3cb07a211da038c071013104de264807e82570014135823080db01b4094c39b0131048e55281c10ee6354a090c00505a5045e6038c03070a2ff207ac863016903ce226809881e305bc19b8d8a81bf07dc03f40d39bf201fa010c005004102ee13385b6816b00144fb40af80c201fa02ec00500b9026e0028c2a81332cf400289ea811b3a840b5408b81be332a044c005035d020e093809a80ff0014190406f800a0d02036cb3916920e2c0d340498242046201fc2a3053a0a6a019c00513b500c6002826c805b0014444831512dd008e0028734802f00141078a8b06be0c82009c0051149001e68d824a800b00fc0038031002e00b4024828d00460cc41978005002607041348347041e00cc7ae80828067001401f8017005a00c40098023038201b40198049067212540ea83e1013219742f0828e80db00140098023005a00c412483471d7100ce01f8017005a0264018847108e6150418640058046005c0168031006600143b9822f154900160198545004600fc00b802d000e0264024806d006209a455282fd05fe09440ee8ec5055e17241ac8023066200140944033802e00b41b780308047008c01f8017005a02645fc83051b9600c4019877303aa0f7a011c023006715bc0034023869a00c401f8017005a0264003834b060a0f840ea80130092042c37a803309da0fb401185e105820efc5fb819d000a230a011c017006207540168f65004500ce01f8017005a02640248031011a034a016c017005a001c018803306ae0894019c743002f35b40038017006200cc1978199031a03f406280f50c5a03c2019c007002e00c403f80890066091408484ba8067001c00b803104d200cc0374089800e00c408b84c080df001c00983b300de00fc018806d062e08b4057842c80ff001c00b8269006201fc084810b06fe004c1d9806f1d9e14dc1c180bb0bf619940d8896280ff001c00b8269006201fc72080f10b0a0b0a03fc34d000e005c1348031098200c417b838f055900fe28f8006802f0ccc095803080232ebc0954007807e00c400b83af007e00c4003834b05ee0042003c03100fe150400b803f04c6001c25d80891c520adc324853f1e9609fc24989fa80ff005c01f8031075e005c03f808b007e00c424880b50112150429f864913f60aaa05ac0b5002f00fc0188013002e048c0458451001a03cc29b838f186a0acc2228ec48247005c0a08123002e050409b8edf0a6e004c01f80310b5616bc4658c35028605fc16c831d0f1e087c44941439666115414a4141807e147209bc0f3002f053401f823b0062005c0a18304802f05340a08137000e004c01f83cd07aa00c4756822d002e0a2c0d4844b1d660b3a0a6c031007e08ec2604141807e08ec26c81370476156401f800700260f341ea80310282056415982ab1c0e13942ee844b1d5611dc319847f05f60d2c2ec85af09fa196c0eb4141826e00c4324808502be05020a1c347164905060d4832f1bad04de01f80310116114422784451c0e005c4be412b8256073c7af412b839e32b2079c03f02f101fe0188e290169001e22b807f000e048a05dc7450ac500ce3a28382800f00fc01880070696004417b82f905f6091c0568d510025004613f82b1066a030c01c8132800f00fc01881d100661d14003820d08ae112451f81431705001e01881d10bb600cc2d785ab002615543a2803f017639ec05184fd0c96075c003801118363b3a05dc0330062074401f81bf037a055426c40b5806200fc25d4033811600c401f84bb006200fc019832f08ae39ec47b8379059a12d2019c03f06fe00cc01f80310aae02241d74033806207446b6803f016a196c11681d70066178416680bb00620c7444c888910e2361c44940b59ada02d419684570f6502d612580310c96067c77580f1068e0a4201fc031043600fc05a80f3068e0604095813704be372c0a083b509da18ac18384571d55050605a803f03020a12095c44f007d03ce01880f309c6073405a800904a2168c0e040f3816a00fc0798141029a04ac34e800904a105363b980310c0213b40e6800902d214f40234141922200c405a814d007e03cc009812b0282192c264412b806204ac300816909da09620a0c01301e600fc018844f052e05020a6c03f006226cc2f440f3805a02d601f821b0062060405a80f3001a004c12481a5076903ce01f8181043604dc1b8814c816b00c401f8181043602d40bd80f2816b02d401f80310cd6060410d844d1b2618040508347049903ce09b8304816b00fc0c083a8807f086c018815d034600fc3a1865906f213b41298124807f05740188445017602d401f80f303aa092410385cd042500fe10d815d034600c422280b502ae09bc01f40d380620754011403f817600c40ea823701a600fc76281cd096e05a211bc03109da3d2c0e6800902d1057605a821b02ba026411b82858ee600c45cb81c0846f00c40bd830482bb00c43a18237078e03ce018826f016b03cc01880b509d216443a180990b1a02d43a18031043633bc0bd80a0816b086c01880b509da19640ae8249034b0d1c050415d806202d427681cd001203cc388821b0c5614fc7a58ea3089606a205ac031016a0f1c11b81c0816b03cc10d803103aa06e41a3815d007638a425380b482bb086c1a3803103aa012404c858d055e023418284b707c2) (ReplayFast.packedGroup 6 0x8600480450496091c131821d01fa0e2c1c383f90b5a0862004c045089a026401d806d026201fc03081250012123c010846f08da05da010c02100da04aa010c06d026200ec010800908d63b5c247846d0372011407182490b6e171c04780ef01ce16840e280d1099a007415481b280db1134022806d089e0c9a036c00900fe1144235803b089a0264010800d091e3934022826700da040c1fb85ad039606245c784ed024a0c74031815e80db099c01d844d013200840068009091e393402280e9021a16b458581ca8077002423583f500a600d4226845100f1008622680990012003423c86a70076290c03680fb089e03d401081ad035203941b085ed0ba2399c284807e8077003401d80b7010a01b652e8009801a00240df811700da01142d881bf001201140d780d101220924255844d08a210c411380a1026d02460068009012215ec05c80c701dd06fe05c806d008a0dea063c1b9038e07140b58348817b290c222844d004202640d681a908ba1dda05cc009001a02e406380bd017200240368045037e04040ea844d0132072c1d6858a817301140368009001a02e40e485b0839709540e58385071607ec57741c9837e2c2c1e141bf8b6a16841244005800a0f5a005c005001506ee00282de836b00142b440cf800a033a0d7c005080906b600284f0835700140e941a9800a1c3a0d3c00507550696002857e8347001430d419f800a06b20cec0050eb106660028754832b00143ab418d800a09aa0c5c00504e1061600281aa830700145304181800a233a0bdc00514d105e60028a6a82eb001442b4173800a217a0b4c00511a5059e00288cc82bf00143f9415d800a235a0acc0051395055e00289ec82ab00144f94139800a20c2099c00512390236002833c810f00144fc400980da01142dd800500da113c22680990012099c09880f500fe14240308405000a0fbc709807b019e2b8a004c00504d6021c3538133089a0264036844f008a290c046800901ea01fc28481cb0b3e15041fb408d800a06e40e681c9096e05cc30d84730119021e099800d0076021c11e413388e20fd2054c0450b7501b6227844d00da02a41fc406d889a113c05484ab026601b4226844f01ce03bc0688187027211c42a081c5161a04b209cc4e31dae1482099c13300da11342278045049211142558451044e386c09bc005008a04e4092413380da003408bc03b1c4101b6022806d0b6d02f601d80bc80db040c255404588a2001403685a901d2011435383f9030e113c08b84450bce0cf4390820d089a13742d78ebf05c61edc07a807f0ba6077a08bc005089e011403685a901d20fe40c386a7067a113422284dd0b5e09f41d683f308e211cc186877b0266386c16281f500fd011603685a91f0e01b42d480e9089a0fe4228804501fe01ea022c00500da16a41f9847308e20eb4228844f001a11342228f7107f213742d7896b06160c2411d81331a4a046c09b8405022e0db402281b504fa352403f80cf032904de002806d09ba0eb4099844f08a216a41f98471089a0fe42d78a43026203bc0788d4900fe05d40678e4a822f00140368451089e00342d4844d088a3dc41fc85af080a0db402281b504fa352403f80cf0d6501b6002806d0b560fe476f80e9020610c4707840503060fcc238830a81d33e1c255406d822e16e4036846b01d2057c0a140e980da11bc236811702ae04dc2dc857b0a620034274813319f6028c00284450d4e055408c845114860cdc141836b0262083418d80e302ce061c22780e880db001408b8157026e16e4298844d001a11147b886a700da12e40ae813302d20cf40ac8287059505a60ae84ab026e045c0068a43030e04c40718e29048505662dc84ab0d4e18340ac815508e6057e15e83f482b31834353800d1486061c0c2813102b2038a0aec117001a11342228f710b72055c03684ab026e050c0ae823b05fa0bfc1d8810f01ce0cdc785415d8d4e00340568c8f07ea11c4239815982aa384c52183ba82af06ec0dc814280db15ec298806c826f16e42bd8531001a045c22684451ee204dc4b5806d8726028c31284e900d904de08b85b90a6212e409b81571c1e372c11d80e702660a1c0878e550285055e23784a9031504de2dc84ab026e063c26584b9001a02440c1832a810710540414137800a12ac26584b9001a045c2dc857b080a04f40ab847307ea03ec0ac8305050e395409b4159897214c40998c710285055e1d8830b0476043a0aac005061a0c2c143833c82871b2c03f4141850603b207cc0f907f1045e08b8451058d04ce00685670471045e222800d089a290c22884c700b21514353811701fe0fe42b58189089e001412080f5026605043874133826605062f685d1090a181466e8e3e8267001446b885f02961be208bc1170131042676881fd03e102ae40f8ce6807b042401e81c1007a02ac12385850b6d02ae01e83f10b6d00f60ea80ab007a04241f181428157042441980aa821302ac1e9855503aa11d423781731d9d02ae08481d501560f2425d410983aa02ac76780ab181e139c0de862d00120c0c0848c0f09ce04f40ea813310b60ac2099cc0f09ce075415881d51dc23992084c4530e7102ae1e883d3028204cc05581d502aa042429f8e4082ab14fc123413383aa04ca0a6c00513dd04ce1e9803d02660f4c01e81439a3a)))) (q (q (ReplayFast.packedGroup 6 0x83c07a810f862a0064222824102ae0d0c07941078012083a07ec0b700321114006844f069e03d410780f308a20c5409981391806101c04f8d0b018236f43318dc681f705dc74940b7816e114400c40b7803202d422280f51a720c541a781390c6200ca05ac44f0031021e2c4817880df111400cc31502aa02dc18a806f0266055424b80190272109c67c86cd0da21b1c2c0820d015e115c04380b50ba20afc07d86bf006503ee0a885ef07021b0a043c31502aa01bc09980190272115c05a8147041a33e436680871b7200cc13e80fc8033054c011801901af061400d40b7820e0902042c20f07f2103c04f4037883e020a017c4f705cd006e00d812b0036113c601802f041e1074011403585ce13dc2f5402f8036113c601805500ca107c011401b80aa006c1078035016e300c2d785ad00fe30246058037178a02140178bfd02822acc0fc8bf4805f135c1dc802e810b006c1078035180602dc01b8bc500fe01940308ab31dfe10fc5e74037841e16bc6048065047a08c4590832517b603ac2958ab317fa00dc0298077028100d600d820f006a021405bc0b700a902161078c07180615742d885bb00ca01fc0428ab31de60b72042c1fd01d62f1411e8b20806b015400d820f00ca300c0108419080600d418a81550012027a01ac01b041e00d40b48009030100d603f8df301e9006e2c480f501ae00d40428d3d0035021607a80d7006a162407d8ed91ace14d404240fb81ea035c01a8055076615142c48d5b021e03ec5fe8f651a7a17ec605823f046a05245e28bdb0052136c29780810d320d8a087c58902bd03ee0a0873d026a01fa06bc0fb180d021607a80d718060fcc042403589ba137c01a40d798061114255846b092203cc28184070826301c06b89ff07e6174427b8c0d09be043a02ac07f004b009439340359812184c606402580063bfc0128d59000500963a98112800709e40d0819d17c62f7c1028aa9006a067c02a819b0e8613a47ab8b170bd20a3411c8f0117a2020401a82b5034e1d745378bdd1716000c3208024834f2f7c4218ee301e906762fb8279033a06845f78203033e1d0c58c822304722f4c040805517de3bc45f985931dda19d433b827504c106860d0855b17de07ac5e441a197c610d45ef419f84f2015401a807300ee02ba0cdc19d17c62f7c1028aa903de066c5e3419d833a08040f5820303362f220cecbef03fe079c5578bcb033701540ed84fb008d06660588065030a026a0aec15d041d028660780a10ab903762a2854d01b9065602a807683270034107418d8162026a0c5c55d041d0626284844f01e90316062857481bb02c41ed407781ba01da039c0dd00e5035606e80d4830703740cf417981ba062a044c0dd0111045606e818c8137045404d410d821a026a088c1110135044e089809a80d701ac04d407180e2026a058c0b10135040e081809a8217042c04d41778336026a064c0c90135032e065809a819b033404d40c5818a026a034c069013505d60c9809a81ff03fc04d41018202026a032c0650135042602c810882e705bc19d417185aa0b3a083c019020d01de1be807682cf0df41bb415f86fa148a04cc3670131057628c809882b7144404c415986d202620a6c51701310516289809882830e6404c4137872e0262035c06b013104c622380988257114c04c412783320c54397412188be065208bc19d062a1cca087c0090a35041e2258107062a04cc090860b062a04e46fb831f0c45041e18a831b02b204140b28481062a1afc0438d7f063e3bd2082c315026503f670f831f059103ee282807e81f3119407c8ac103da30e207cc1e103c503be2268ce5080e0262003c4c3000d011e2da804681c7038c074c10f01350246048820e81cf010c0b58144815305ac69b80a8817302e418c8b4481cb115432840d7874a060a068c407013d031e2dd820e817b13a42f4408d84fa023205dc1a1013502e61118229184d02de032818c815f115404c40a9814604f40a040a797d2300c2ce8c06814300f45fd40658142019413340a18626099a032c31d0025007e00f80010c8618ec0328c51014e31a2032c1e900c9027e45583150299024606b8315034d02161ce83ea810705e418a88ee80f709740da406d824e1952022c23f07b500b617882db005900760298037003900867c7815680130034353804500120084036813100f6099c06180f9020a15ac22780bd01e901ee0368131008a002401083fb048e041c125406d81e60084228803b86fa037403d4021889a0264222818900120114353800d089e114401080f50482030c04b808509fe020c0988a43007601b2041c24101ea00ec0414085804202a201dc941007501b60ae8173140606a4093836102e100ee2e885ed0121008604280210c4a15ec2268579088a06f4022826701de01b4092815b007502160798445089e06240428451048203d409880450d4e003404185ed1282174404884ff0b61020e0ae81730106280a048ce670b4a0d840ba812702cd0216022802107e6150405d4021888a0024022824b001a00842268e5e80f3149c14f406d826202bc04c40218042113404c8009008a01b410e82150716113c70d809e80db00842268099001201141238267026201fc030844f007701fc04c80f51c361ed2010c44d013200240228247024a008413380af0261) (q (ReplayFast.packedGroup 6 0x83c048806f19c9017604d83db00e2024c0508007011a267c02e8caf0bd60242038c09b07b6024c03880068143024c0504071954a14dc3b985fb016e01c2049c09b014e004455281c1012617cc07440938b7e024a053c55d00d10286003809b041e048c050805d01a5028604d80690abe001c0178a58811b000c042c05d01090116124835100d1002e79180e8800f001c305800700161882003c0950136001c034855d00ba002c2f580950136001c034855d012232ba005c0f3012a026c00380690aba011468580cd015e002c03f404581360254046820f000e017403f812b1bf603d2003c0070216006a01dc0030089001e04a807f000e04a4001817e800f001c2f5809500ca026c01d800302b201ae03f806514b2024463680f8807717ac03f83db17f608fc03584f9007501ae09586de8077188401d4007812a01fc032809b00d602340948003000e13ec0d8408d8966128427b816d098602341ed406b80d6342a04dc0b1012b0c4c00940938b7602f4008406980d20f6a046c003049501be203806e810b0b446534075838209cc6a940738aba16da038c22101720e14598406d81960fd2034c0030185018e6238c6303ca337a030c15b041d007e2dc801e80b7333c64a85951995015617b8246808f3b4408487da8077024407c40198bde0412006c08f00a60352001c6e300063934277804306ea04c2005c18500490026032820e8007010c27780190012002c03f8003001a011a001c00b0006002403f803b01e6011e04480248077083c03f842100c22bd2005c00b0011000e0048003001705e400680588007002401d804300e6014c68581410016083c03f825b000605cc0488583010a327a001c0f31df2000c03f400b801a002c77c80548017022438940098016011c032800901fe0152004c06d0162010c00580470d3a01941248209001a00240dc809b00b615d40d28b0c80b701b40058047001a03240cc400b8162010c031811101d2016c34e800d106601a40c281730015018e058800900ca08fc118805b00c501b602184ef0031018e02184ef003220cc0868063001605dc0d14063808613bc4ce8070808f010c277801900b602c402184ef008e05bc419823f00e9011e02d8009008606e41e48063008e01b418580ed05020314046406d816208c4104849d01362c34005818701b5011e02184ef0372032406581a30462082c023839506a9018e02d80b10012010c2778063019201b41188075813601c604e818480db0f24036406380120f2402d80b10086018c036c24900d7040c00d4063816208c4104849d01360a04586807501b6069202dc07f00b6040407f802480b7018c02d80698162002402184ef037201c408e806902ce04b42ba806d0926024c19c405b80d6016a036c0ed012a0dca035c04309de05cc04e80d680c702c402184ef037205bc0b5883300d601a411f8167022211140c2405b80c6010c0dc805b02d6014c03480a080b70ba40dc80430012018c249806d0792016c02340a1816220cc11f8111088a002a036cdd3074e1bc40b540638012010c27781b902ce3b54035816b01ce016c0238d0b01fe006a02dc10b020208c438981a28013016c079805b00c602c4607823f02ae1dcc27781b9027a18343058471076601b413284f902820fcc0488caf15fa00245b8406d8c16018c0ab805b0162303c11f820f01320284072806c814301c400580a680c713bc0dc813d00b6010c031869d02b6028411e85ba80c7016c079820f00b6026430684ef019e01fc09b8c1104b6178c05a8062819f083c27781b9027a016c04c860d08e209940a0814507e6350c03f825b016a02ac211840f010502d6121823f016a2632031c07f01ea1414618405b808613bc0b3807f02a2016c34e815700c210dc092405b82a213bc021816700b611240af405b80fe083c28380cf00fe0ecc1468af91966018402d806301622dac00086430c9e043c5d8813b1982112409a40cf84fa112c22480cf02be33020a8c4ef0086059c0a8815502af02c4050415189de010c0b3815102ab112c01d4151816201fc1078507181e0ba411f805d194d052e32186410cda19d41ae81c28293095c009414780f602c200fc329041d0026004801e826b00241a24133801206ea02ec00900b9029600480a4825f00240d541138012085a087c009025d00060048000820b002445140fd80121fb207bc009116903ae00488ac81b3002443940b789ce158a05acb4f01d62b8204ec0f3088a059a04bc23d1efd00de204803680df1074041406d8016063202cc08900350066057844b02cd004e009800982c600640798019088a02dc18a813300b202d407a807f00c20024107834f00da108412d8da90c8e03da004c0b501ea01fc284805900c2006418a800d001217445dd8156801300640068009062a27fc230817a80db03d41a785d1041e140c210848d02ca3e0c04e86b70d7a1b04220843d01b2149432f817d1b023752023c583008d016600c805901760c5409c8019089e03d4036814b00de0d3c6db82f500fd01b605b810480b302dc00c8315088a03f44d8813302ae090404b8059041e04d4079405980b2006418a8009089e027c07a85d100da04e4038807f03120c3a04bc31501fa055c00c8445048202d407a8113012e043c1078009013e0ff407941358826300a089c09b00ca) (ReplayFast.packedGroup 6 0x174c08b85ff04ee134433f868100fe1a7c28485010c6a151c1d085d107820f140148364802b003c00280150032003452f86d90d2a0c4c2e9820d04fa01fc12b8f75063e36341188c8a8033003c00482eb0bfe134400482eb0032002a00ac00f000a002400a800d083211f400582eb136a134400cc005001a297c36c86950d9a360c341847d0832041408b812706461d9415d8f75009e187c304860709e900562e485d31bde0832007c0091cf203da005c0f70013390c004807100090026083809f000a041c77780a5000200145c38403004100160098005001209d2002c013001e05d400a812f0032002c07a8e1f0009006607b8015801e05d4002800b01ea036402580119b8a0412007c005093e003c0c28e4301ed003e0078005001603d42f68011001a11f475880fd020a053c39586848023003c002849f030a002419b800101160ffc010400f813e001424f8185001603d40668e4307f215ac00a80f68017002c22b80fc801b0004010400b80020084002849f02a60614721800d0016001424f8153030a384c066809e80173dec3668d8300150036002849f1ef61b346c186af02a60614721812b073e0304709800b820a35f407b40058046113c07a80130046011c07b80230176371400284450002008407580f30032376a003c1770045001640c813905c200ca000c00b000e0254035805f0076062c002800100fe05fc71d8077032a014c007400b800e0254035818b07b6056402f800b0076001403f801b001a003c779817e801f001c04a806b00be00ec002800100c60bb40708458801b0254035818b000e017c01d824b001606f41ed800500020af404784310362007402d800c80170254035818b000a002a003c005001e0254003818b018d001e0078011000e3282008c095028d003e00780690325003e0008059012a08f403f801b000a05840bf400780e60002002c00500d6064c0388000800b01ac0028007006217aa003c06b000a001c01785ea800f01ac00f816f000a001c0dc806b00b6138c09e8035004e028c0078b1f061a01241b58283007e0832007c1c100bd001e0358005009a091c061800707ca02cc00784df02da1b5c0f9807e801f0cfc158811b00aa13340c7400780d6013400f4005801e00140358007005600b400f80110b7e08443a185f301c500b6035800f000a001c02e402b807a0172003c19300020ecc003802d007a000c01b8ce3188e339403680ab0a4e01040158bac805b064c0008037000e0f6c3b083b319c6311c6728cd300da08ac03c400f80d600c427b802f067e003c2be813c801f01ac018802f000a05bc00784e309be030c00882470562046c16780b305ee04b409f807f032207cc02b86f4801f00c401784f703260cfc721816f00022bcc2c38119048e131423f803709262904055400582de01ac000806102ba003c23680f500fe00140188e4315e605241858c93066e00b4099400582de11b4790806b00a201840028000801f01ac03a806b00a2018400781210279003e035805100c205bc0008f21000b001408a8007001e1b5c0ec8039046208cc1ed80991daa01ba01cc6d700d6001c000811500a201840b7811905060a2404b8171049600e409f400f801e019a002c01f00ba390c02680430b2219ec6778283000901d6030816f1c8614ec2c3406b800201ac039c421084603cc01140718306006a037c2cd00fd01ae034806a80db32f414c8c4680d7000403d8ca080d3021c000406581e2041202fc0a7041d0176039820e80b729b41074051829a083a00bc589002d00f601e820e809b01441074047809a083a022c05f041d010e1d1820e806b0a8410740318b5a083a017c5a9041d009e2bc820e803f16dc107400b8b62083a003c5af041d0006003800b00ca083c00f8001083a101c01780828003002c032820f0002009c27f8545049e169c37b807d04f6008c017c0270016001c227806502bd009e009801f00160194107800701a200040058065000e026c10783b3006201fc01d82350a0e310c63e8b63004e044c040831102950006003800b00ca007c017809b0026083c03f8507006200ec1d980d119b62d8c621854900020c440138390805f026c1ed84e100160194174800b00ca001c04d8031007600bc035801f803e002c03280070136010c1ed84e10069010e00f800b00ca001c26e8034803f0e9c0058065041e093c003809b0086007c06e83d908f201fc5138022803f0e9c005801f02020fd200fc3a700da002c032804500b60f3c02381b9000619ac00f4047874e01b42f5807f1de2011a02dc5eb013637f423c804300160194107824f000e15ac03f82d70045011600581031a15010e1d3800b1d26040c1fa400b81360284049805b00ba1244255804509ce002c2c1868b017e267c685800301fe050a00fc4e700061dcc02180a90bad002e02d809b00ba124402284e701f611142f5801f013a3b54005405d8142024c003806f0126028402d809b00ea01a4001808c80b7028404d8093000e0f6c02d899f0109016e04980a1012201741078071025e016a048c05d0142026c049849101f60f6409783a70b060244667405d81360284049820f00ba02b4057849106720e9c2c1809101de027a057c09b00ba0f6c0508093000e0234037c5eb00dd023605f899f01bd01c604980a1000e01bc06688ca80df))) (q (ReplayFast.packedGroup 3 0x200ac009002a00060008c92802b0054044807f05e2115c07a401580fe0094000c0870001003e00b800080170d0c000400984ba0002002c54b0001000e20b80018026000c011800901ee006c0008197088a0112000c001004200140018023020e027c20180a51dde2e1a001c001000600140048021128a03da001c1051ef2002c07a849f062609f40018def055617242f0811f0dba03aa001c0051a72060c001807f004a08c411e823f15a1002e00582f100fd002e002800b0e0a01f452f800c8017003c002800d14be1b346c1800b1afa0412007c015036e001415a800d083211f452f86cf0d56003c2de800b0bda) (q (ReplayFast.packedGroup 2 0x115c0c280010006001c00d4003801a127c0028457001a004c00180fd07ce01fa002c023002603d4002804b0022003a002c0030912001407a84a30d9e1b4438586c701b2002430a860300260c442fe80650419002607a85d10006004c00480fd05e632f2004c44b01d50006009801508a203f403f82ef0012) (ReplayFast.packedGroup 0 0x2111407580f3001a0004227800b01e9000600d800d000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20504 : (runProg 6 (evenMask 217) (s20504,get4 s20504 0) p20504).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1308 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4133 := (m.poolC true [13, 22] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4369 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4373 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4381 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4383 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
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
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h30 h62 h64 h78 h84 h87 h92 h93 h104 h108 h126 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u29 := (R u93 Z1466 93)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u111 := (R u108 (R u107 Z2227 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u44 := (R u108 Z2242 108)
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s20504 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4920 u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1007,(R (R Z5561 u23 23) u87 87),Z1007,Z1007⟩,⟨Z2052,(R (R Z7386 u16 16) u104 104),Z2052,Z2052⟩,(R (R (R Z3100 u92 92) u123 123) u128 128)⟩,⟨⟨(R u1 Z200 1),(R Z5070 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u93 Z1286 93),Z5829,(R u93 Z1286 93),(R u93 Z1286 93)⟩,⟨(R u45 Z2333 45),(R (R (R Z7622 u64 64) u104 104) u128 128),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3561⟩,⟨⟨Z385,(R Z5189 u78 78),Z385,Z385⟩,⟨(R u93 Z1509 93),Z6888,(R u93 Z1509 93),(R u93 Z1509 93)⟩,Z2637,Z3860⟩,⟨⟨(R Z749 u16 16),(R Z5378 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1840,(R Z7108 u92 92),Z1840,Z1840⟩,(R Z2836 u87 87),(R Z4733 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4947 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u30 Z1106 30),Z5593,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z2068,Z7419,Z2068,Z2068⟩,(R (R (R Z3258 u111 111) u123 123) u128 128)⟩,⟨⟨Z268,(R (R (R Z5102 u23 23) u78 78) u87 87),Z268,Z268⟩,⟨(R u30 Z1325 30),Z6736,(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R (R Z2456 u44 44) u64 64),(R (R (R Z7677 u64 64) u104 104) u128 128),(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,Z3652⟩,⟨⟨Z463,(R (R Z5227 u23 23) u87 87),Z463,Z463⟩,⟨Z1578,(R (R (R Z6931 u16 16) u64 64) u128 128),Z1578,Z1578⟩,(R Z2678 u84 84),Z4016⟩,⟨⟨Z821,(R (R Z5425 u23 23) u87 87),Z821,Z821⟩,⟨(R u45 Z1898 45),Z7246,(R u45 Z1898 45),(R u45 Z1898 45)⟩,(R Z2862 u64 64),(R (R Z4770 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4978 u23 23) u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1137,Z5664,Z1137,Z1137⟩,⟨(R u43 Z2224 43),Z7469,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3372⟩,⟨⟨Z300,(R Z5128 u78 78),Z300,Z300⟩,⟨Z1384,Z6790,Z1384,Z1384⟩,⟨(R u113 Z2512 113),(R (R (R Z7762 u64 64) u92 92) u128 128),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3715⟩,⟨⟨(R Z507 u78 78),Z5271,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u30 Z1627 30),Z6967,(R u30 Z1627 30),(R u30 Z1627 30)⟩,(R u113 Z2726 113),(R Z4274 u84 84)⟩,⟨⟨Z883,Z5495,Z883,Z883⟩,⟨Z1964,(R Z7302 u16 16),Z1964,Z1964⟩,(R u113 Z2924 113),(R (R Z4820 u23 23) u87 87)⟩⟩,⟨⟨⟨Z160,Z5023,Z160,Z160⟩,⟨(R Z1225 u23 23),Z5761,(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨(R u45 Z2308 45),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3460⟩,⟨⟨Z357,(R Z5164 u78 78),Z357,Z357⟩,⟨Z1423,(R (R Z6828 u64 64) u128 128),Z1423,Z1423⟩,⟨(R u113 Z2551 113),(R Z7837 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3773⟩,⟨⟨(R u108 Z609 108),(R (R (R Z5336 u23 23) u84 84) u87 87),(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1742,(R (R Z7021 u64 64) u128 128),Z1742,Z1742⟩,(R Z2781 u126 126),(R (R Z4396 u23 23) u87 87)⟩,⟨⟨Z991,(R (R Z5526 u23 23) u87 87),Z991,Z991⟩,⟨(R Z1995 u104 104),(R (R Z7337 u16 16) u104 104),(R Z1995 u104 104),(R Z1995 u104 104)⟩,Z2988,Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4924,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u93 Z1076 93),(R (R Z5569 u23 23) u87 87),(R u93 Z1076 93),(R u93 Z1076 93)⟩,⟨Z2056,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2056,Z2056⟩,(R u45 Z3119 45)⟩,⟨⟨(R u65 Z226 65),(R (R Z5076 u78 78) u84 84),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u93 Z1299 93),Z5867,(R u93 Z1299 93),(R u93 Z1299 93)⟩,⟨(R u62 (R u45 Z2337 45) 62),(R (R Z7632 u64 64) u128 128),(R u62 (R u45 Z2337 45) 62),(R u62 (R u45 Z2337 45) 62)⟩,Z3606⟩,⟨⟨Z393,(R Z5203 u84 84),Z393,Z393⟩,⟨(R (R u93 Z1515 93) u94 94),(R (R Z6900 u64 64) u128 128),(R (R u93 Z1515 93) u94 94),(R (R u93 Z1515 93) u94 94)⟩,Z2648,Z3868⟩,⟨⟨(R (R Z772 u75 75) u111 111),(R Z5387 u84 84),(R (R Z772 u75 75) u111 111),(R (R Z772 u75 75) u111 111)⟩,⟨Z1853,(R Z7175 u16 16),Z1853,Z1853⟩,Z2840,Z4745⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4954,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1112 30),Z5611,(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z7428 u104 104),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3317⟩,⟨⟨Z273,(R (R (R Z5107 u23 23) u78 78) u87 87),Z273,Z273⟩,⟨Z1353,(R Z6767 u16 16),Z1353,Z1353⟩,⟨(R u108 Z2474 108),Z7682,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3661⟩,⟨⟨Z475,(R (R Z5231 u23 23) u87 87),Z475,Z475⟩,⟨(R (R Z1593 u23 23) u29 29),(R Z6936 u92 92),(R (R Z1593 u23 23) u29 29),(R (R Z1593 u23 23) u29 29)⟩,(R u49 Z2687 49),Z4092⟩,⟨⟨(R Z825 u78 78),Z5434,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u109 Z1924 109),(R (R (R Z7256 u64 64) u92 92) u128 128),(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2867,(R Z4793 u84 84)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4990,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1145 u94 94),Z5669,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R u108 (R u107 Z2271 107) 108),Z7479,(R u108 (R u107 Z2271 107) 108),(R u108 (R u107 Z2271 107) 108)⟩,Z3399⟩,⟨⟨Z331,(R Z5137 u78 78),Z331,Z331⟩,⟨(R (R (R Z1409 u75 75) u92 92) u123 123),Z6801,(R (R (R Z1409 u75 75) u92 92) u123 123),(R (R (R Z1409 u75 75) u92 92) u123 123)⟩,⟨(R u113 Z2518 113),(R (R Z7802 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3735⟩,⟨⟨(R u43 Z516 43),Z5291,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R (R Z1672 u92 92) u94 94),Z6977,(R (R Z1672 u92 92) u94 94),(R (R Z1672 u92 92) u94 94)⟩,(R u62 Z2745 62),(R (R Z4370 u23 23) u87 87)⟩,⟨⟨(R Z930 u84 84),(R (R Z5509 u23 23) u87 87),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1975,(R (R Z7310 u16 16) u92 92),Z1975,Z1975⟩,Z2946,(R (R Z4825 u23 23) u87 87)⟩⟩,⟨⟨⟨Z172,Z5035,Z172,Z172⟩,⟨Z1247,Z5768,Z1247,Z1247⟩,⟨(R u45 Z2312 45),(R (R Z7565 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3465⟩,⟨⟨Z365,(R Z5169 u78 78),Z365,Z365⟩,⟨Z1427,(R Z6846 u92 92),Z1427,Z1427⟩,⟨(R u113 Z2555 113),Z7843,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3800⟩,⟨⟨(R u45 Z633 45),(R Z5343 u84 84),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1769,Z7027,Z1769,Z1769⟩,(R Z2786 u126 126),(R (R Z4412 u23 23) u87 87)⟩,⟨⟨Z995,(R (R Z5531 u23 23) u87 87),Z995,Z995⟩,⟨Z2012,(R (R (R Z7342 u16 16) u64 64) u128 128),Z2012,Z2012⟩,(R Z2997 u126 126),(R Z4904 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4933,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u30 Z1097 30),(R (R Z5574 u23 23) u87 87),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨Z2060,(R Z7401 u92 92),Z2060,Z2060⟩,(R u62 (R u30 Z3165 30) 62)⟩,⟨⟨(R u65 Z233 65),(R (R Z5081 u78 78) u84 84),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1310,Z6717,Z1310,Z1310⟩,⟨(R u109 Z2357 109),(R Z7650 u92 92),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3614⟩,⟨⟨(R Z403 u104 104),Z5209,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u62 (R u30 Z1532 30) 62),(R (R Z6916 u64 64) u128 128),(R u62 (R u30 Z1532 30) 62),(R u62 (R u30 Z1532 30) 62)⟩,Z2660,Z3880⟩,⟨⟨(R (R Z776 u75 75) u111 111),(R Z5409 u84 84),(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,⟨(R Z1862 u44 44),(R (R (R Z7187 u16 16) u64 64) u128 128),(R Z1862 u44 44),(R Z1862 u44 44)⟩,Z2846,(R (R (R Z4754 u23 23) u78 78) u87 87)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4969 u23 23) u87 87),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1122,Z5621,Z1122,Z1122⟩,⟨(R Z2176 u44 44),Z7442,(R Z2176 u44 44),(R Z2176 u44 44)⟩,Z3325⟩,⟨⟨Z289,(R (R (R Z5111 u23 23) u78 78) u87 87),Z289,Z289⟩,⟨(R Z1358 u94 94),(R Z6775 u16 16),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u49 Z2499 49),(R (R Z7687 u64 64) u128 128),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3683⟩,⟨⟨Z482,Z5244,Z482,Z482⟩,⟨(R u93 Z1602 93),Z6941,(R u93 Z1602 93),(R u93 Z1602 93)⟩,(R u113 Z2708 113),(R (R (R Z4134 u23 23) u78 78) u87 87)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5445,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1939,(R (R Z7286 u64 64) u128 128),Z1939,Z1939⟩,(R (R Z2887 u104 104) u128 128),(R (R Z4799 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4999,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1213,Z5679,Z1213,Z1213⟩,⟨(R u108 (R u107 Z2275 107) 108),(R (R Z7500 u64 64) u128 128),(R u108 (R u107 Z2275 107) 108),(R u108 (R u107 Z2275 107) 108)⟩,Z3418⟩,⟨⟨Z344,(R Z5151 u78 78),Z344,Z344⟩,⟨Z1414,Z6806,Z1414,Z1414⟩,⟨(R u49 Z2524 49),(R Z7819 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3760⟩,⟨⟨(R u43 Z531 43),Z5311,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R (R Z1676 u92 92) u128 128),(R Z6994 u92 92),(R (R Z1676 u92 92) u128 128),(R (R Z1676 u92 92) u128 128)⟩,(R u62 Z2754 62),(R (R Z4375 u23 23) u87 87)⟩,⟨⟨Z934,(R (R Z5515 u23 23) u87 87),Z934,Z934⟩,⟨Z1987,(R Z7320 u16 16),Z1987,Z1987⟩,(R u62 Z2958 62),Z4846⟩⟩,⟨⟨⟨Z185,(R (R Z5057 u78 78) u84 84),Z185,Z185⟩,⟨(R (R Z1252 u84 84) u87 87),Z5776,(R (R Z1252 u84 84) u87 87),(R (R Z1252 u84 84) u87 87)⟩,⟨(R u109 Z2325 109),Z7574,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3500⟩,⟨⟨(R Z375 u16 16),(R Z5175 u78 78),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1431,(R (R Z6868 u64 64) u128 128),Z1431,Z1431⟩,⟨(R u49 Z2576 49),(R (R Z7850 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3818⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R Z5355 u84 84),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,⟨Z1778,(R (R Z7035 u64 64) u128 128),Z1778,Z1778⟩,Z2795,Z4457⟩,⟨⟨Z999,(R (R Z5545 u23 23) u87 87),Z999,Z999⟩,⟨Z2038,(R (R Z7358 u16 16) u92 92),Z2038,Z2038⟩,(R u43 Z3016 43),(R Z4909 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z4940 u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1102,(R (R Z5580 u23 23) u87 87),Z1102,Z1102⟩,⟨Z2064,(R (R Z7410 u64 64) u128 128),Z2064,Z2064⟩,(R Z3232 u64 64)⟩,⟨⟨Z261,(R (R Z5087 u78 78) u84 84),Z261,Z261⟩,⟨(R u30 Z1318 30),Z6726,(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z7672 u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3632⟩,⟨⟨Z429,(R (R Z5222 u23 23) u87 87),Z429,Z429⟩,⟨(R u62 (R u30 Z1537 30) 62),(R (R Z6922 u16 16) u92 92),(R u62 (R u30 Z1537 30) 62),(R u62 (R u30 Z1537 30) 62)⟩,Z2671,Z3885⟩,⟨⟨Z811,(R (R Z5419 u23 23) u87 87),Z811,Z811⟩,⟨Z1879,(R (R Z7201 u64 64) u128 128),Z1879,Z1879⟩,Z2853,(R Z4759 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4973 u23 23) u87 87),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1128,Z5646,Z1128,Z1128⟩,⟨Z2201,(R Z7450 u92 92),Z2201,Z2201⟩,Z3352⟩,⟨⟨Z296,(R Z5117 u78 78),Z296,Z296⟩,⟨Z1365,Z6781,Z1365,Z1365⟩,⟨(R u113 Z2508 113),(R Z7750 u92 92),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3708⟩,⟨⟨Z499,Z5253,Z499,Z499⟩,⟨(R u93 Z1611 93),Z6959,(R u93 Z1611 93),(R u93 Z1611 93)⟩,(R u113 Z2718 113),(R Z4168 u78 78)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5453,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1955,(R Z7293 u16 16),Z1955,Z1955⟩,(R (R Z2891 u104 104) u128 128),(R (R Z4813 u23 23) u87 87)⟩⟩,⟨⟨⟨Z141,Z5015,Z141,Z141⟩,⟨Z1219,Z5754,Z1219,Z1219⟩,⟨(R u45 Z2300 45),(R Z7526 u92 92),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3437⟩,⟨⟨(R Z351 u87 87),(R Z5158 u78 78),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨Z1419,Z6814,Z1419,Z1419⟩,⟨(R u49 Z2530 49),(R (R Z7832 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3764⟩,⟨⟨(R (R Z588 u16 16) u44 44),(R (R (R Z5330 u23 23) u84 84) u87 87),(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,Z2772,(R (R Z4383 u23 23) u87 87)⟩,⟨⟨(R (R Z984 u84 84) u87 87),(R (R Z5520 u23 23) u87 87),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R Z1991 u104 104),(R Z7330 u16 16),(R Z1991 u104 104),(R Z1991 u104 104)⟩,(R u62 Z2965 62),Z4867⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z5065 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1278,Z5787,Z1278,Z1278⟩,⟨Z2329,Z7613,Z2329,Z2329⟩,Z3553⟩,⟨⟨Z380,(R Z5182 u78 78),Z380,Z380⟩,⟨(R u93 Z1504 93),(R (R Z6877 u64 64) u128 128),(R u93 Z1504 93),(R u93 Z1504 93)⟩,(R u113 Z2605 113),Z3835⟩,⟨⟨(R Z693 u16 16),(R Z5373 u84 84),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1782,(R (R (R Z7067 u16 16) u64 64) u128 128),Z1782,Z1782⟩,Z2816,Z4586⟩,⟨⟨Z1003,(R (R Z5550 u23 23) u87 87),Z1003,Z1003⟩,⟨(R (R (R Z2047 u99 99) u104 104) u111 111),(R (R Z7377 u16 16) u104 104),(R (R (R Z2047 u99 99) u104 104) u111 111),(R (R (R Z2047 u99 99) u104 104) u111 111)⟩,Z3067,(R Z4914 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4921 u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1008,(R (R Z5565 u23 23) u87 87),Z1008,Z1008⟩,⟨Z2053,(R (R (R (R Z7387 u16 16) u64 64) u104 104) u128 128),Z2053,Z2053⟩,Z3105⟩,⟨⟨(R u1 Z201 1),(R Z5072 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u93 Z1287 93),Z5831,(R u93 Z1287 93),(R u93 Z1287 93)⟩,⟨(R u45 Z2334 45),Z7623,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3572⟩,⟨⟨Z387,(R Z5191 u78 78),Z387,Z387⟩,⟨(R u93 Z1510 93),Z6889,(R u93 Z1510 93),(R u93 Z1510 93)⟩,Z2645,Z3861⟩,⟨⟨Z752,(R Z5379 u84 84),Z752,Z752⟩,⟨Z1847,(R Z7112 u104 104),Z1847,Z1847⟩,(R Z2837 u87 87),(R (R Z4737 u23 23) u87 87)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4948 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u30 Z1109 30),Z5595,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z2069,(R (R Z7422 u64 64) u128 128),Z2069,Z2069⟩,(R (R (R Z3260 u111 111) u123 123) u128 128)⟩,⟨⟨Z270,(R (R (R Z5103 u23 23) u78 78) u87 87),Z270,Z270⟩,⟨(R u30 Z1326 30),(R (R Z6763 u64 64) u128 128),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7678,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3653⟩,⟨⟨Z466,(R (R Z5228 u23 23) u87 87),Z466,Z466⟩,⟨Z1579,Z6932,Z1579,Z1579⟩,(R Z2679 u84 84),Z4020⟩,⟨⟨Z822,(R (R Z5426 u23 23) u87 87),Z822,Z822⟩,⟨(R u45 Z1904 45),(R (R Z7247 u64 64) u128 128),(R u45 Z1904 45),(R u45 Z1904 45)⟩,(R Z2864 u64 64),(R (R (R Z4785 u23 23) u84 84) u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4979,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1140,Z5666,Z1140,Z1140⟩,⟨(R (R u43 Z2225 43) u44 44),(R Z7474 u104 104),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,Z3375⟩,⟨⟨Z309,(R Z5130 u78 78),Z309,Z309⟩,⟨Z1385,(R (R Z6792 u64 64) u128 128),Z1385,Z1385⟩,⟨(R u113 Z2513 113),(R Z7764 u92 92),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3716⟩,⟨⟨(R Z508 u78 78),Z5276,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u30 Z1636 30),(R (R Z6970 u64 64) u128 128),(R u30 Z1636 30),(R u30 Z1636 30)⟩,Z2731,(R Z4276 u84 84)⟩,⟨⟨Z908,Z5499,Z908,Z908⟩,⟨Z1965,(R Z7303 u16 16),Z1965,Z1965⟩,(R u113 Z2928 113),(R (R Z4821 u23 23) u87 87)⟩⟩,⟨⟨⟨Z161,Z5026,Z161,Z161⟩,⟨Z1241,Z5762,Z1241,Z1241⟩,⟨(R u45 Z2309 45),(R (R (R Z7556 u64 64) u104 104) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3462⟩,⟨⟨Z359,(R Z5165 u78 78),Z359,Z359⟩,⟨Z1424,(R Z6843 u92 92),Z1424,Z1424⟩,⟨(R u113 Z2552 113),(R (R (R Z7839 u64 64) u104 104) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3774⟩,⟨⟨(R (R Z612 u75 75) u92 92),(R (R (R Z5337 u23 23) u84 84) u87 87),(R (R Z612 u75 75) u92 92),(R (R Z612 u75 75) u92 92)⟩,⟨Z1754,(R Z7022 u104 104),Z1754,Z1754⟩,(R Z2782 u126 126),(R (R Z4400 u23 23) u87 87)⟩,⟨⟨Z992,(R (R Z5527 u23 23) u87 87),Z992,Z992⟩,⟨Z1996,(R Z7338 u16 16),Z1996,Z1996⟩,(R Z2993 u126 126),Z4880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4925,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u93 Z1077 93),(R (R Z5571 u23 23) u87 87),(R u93 Z1077 93),(R u93 Z1077 93)⟩,⟨Z2057,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2057,Z2057⟩,(R u109 (R u93 Z3147 93) 109)⟩,⟨⟨(R u65 Z227 65),(R (R Z5078 u78 78) u84 84),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1304,Z6713,Z1304,Z1304⟩,⟨(R u45 Z2338 45),(R (R Z7642 u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3608⟩,⟨⟨Z396,(R Z5205 u84 84),Z396,Z396⟩,⟨(R (R u93 Z1516 93) u94 94),(R Z6901 u16 16),(R (R u93 Z1516 93) u94 94),(R (R u93 Z1516 93) u94 94)⟩,Z2651,Z3874⟩,⟨⟨(R (R Z773 u75 75) u111 111),(R Z5392 u84 84),(R (R Z773 u75 75) u111 111),(R (R Z773 u75 75) u111 111)⟩,⟨Z1856,(R Z7176 u16 16),Z1856,Z1856⟩,Z2841,Z4748⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4965,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u30 Z1113 30),Z5612,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7429,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3319⟩,⟨⟨Z277,(R (R (R Z5108 u23 23) u78 78) u87 87),Z277,Z277⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R Z6769 u16 16) u92 92),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨(R (R (R Z2485 u104 104) u111 111) u128 128),Z7683,(R (R (R Z2485 u104 104) u111 111) u128 128),(R (R (R Z2485 u104 104) u111 111) u128 128)⟩,Z3672⟩,⟨⟨Z477,(R (R Z5232 u23 23) u87 87),Z477,Z477⟩,⟨(R (R Z1594 u23 23) u29 29),Z6938,(R (R Z1594 u23 23) u29 29),(R (R Z1594 u23 23) u29 29)⟩,(R u49 Z2688 49),Z4100⟩,⟨⟨(R Z826 u78 78),Z5438,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u109 Z1925 109),Z7276,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2870,(R Z4794 u84 84)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4992,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1146 u94 94),Z5671,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨(R u108 (R u107 Z2272 107) 108),(R (R Z7482 u64 64) u128 128),(R u108 (R u107 Z2272 107) 108),(R u108 (R u107 Z2272 107) 108)⟩,Z3403⟩,⟨⟨Z333,(R Z5148 u78 78),Z333,Z333⟩,⟨(R (R (R Z1410 u75 75) u92 92) u123 123),Z6802,(R (R (R Z1410 u75 75) u92 92) u123 123),(R (R (R Z1410 u75 75) u92 92) u123 123)⟩,⟨(R u113 Z2519 113),(R (R (R Z7807 u64 64) u104 104) u128 128),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3756⟩,⟨⟨(R u43 Z519 43),Z5304,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1673 u92 92) u94 94) u128 128),Z6978,(R (R (R Z1673 u92 92) u94 94) u128 128),(R (R (R Z1673 u92 92) u94 94) u128 128)⟩,(R u62 Z2748 62),(R (R Z4371 u23 23) u87 87)⟩,⟨⟨(R Z931 u84 84),(R (R Z5511 u23 23) u87 87),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1976,(R Z7315 u16 16),Z1976,Z1976⟩,(R u62 Z2947 62),Z4826⟩⟩,⟨⟨⟨Z174,Z5048,Z174,Z174⟩,⟨(R (R Z1248 u84 84) u87 87),Z5769,(R (R Z1248 u84 84) u87 87),(R (R Z1248 u84 84) u87 87)⟩,⟨(R u109 Z2315 109),(R (R Z7566 u64 64) u128 128),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3467⟩,⟨⟨Z366,(R Z5171 u78 78),Z366,Z366⟩,⟨Z1428,(R (R (R Z6847 u64 64) u92 92) u128 128),Z1428,Z1428⟩,⟨(R u113 Z2556 113),(R (R Z7845 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3810⟩,⟨⟨(R u109 Z657 109),(R Z5348 u84 84),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1770,(R (R Z7030 u64 64) u128 128),Z1770,Z1770⟩,Z2787,(R (R Z4420 u23 23) u87 87)⟩,⟨⟨Z996,(R (R Z5542 u23 23) u87 87),Z996,Z996⟩,⟨Z2018,(R (R Z7343 u16 16) u92 92),Z2018,Z2018⟩,(R Z2998 u126 126),(R (R Z4905 u78 78) u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4934,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,(R (R Z5576 u23 23) u87 87),Z1098,Z1098⟩,⟨Z2061,Z7406,Z2061,Z2061⟩,(R u62 (R u30 Z3176 30) 62)⟩,⟨⟨(R u65 Z239 65),(R (R Z5083 u78 78) u84 84),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1312 30),Z6719,(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u109 Z2360 109),(R (R (R Z7651 u64 64) u92 92) u128 128),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3616⟩,⟨⟨(R Z404 u104 104),Z5210,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u62 (R u30 Z1534 30) 62),(R Z6917 u16 16),(R u62 (R u30 Z1534 30) 62),(R u62 (R u30 Z1534 30) 62)⟩,Z2662,Z3881⟩,⟨⟨Z808,(R Z5411 u84 84),Z808,Z808⟩,⟨(R Z1863 u44 44),Z7191,(R Z1863 u44 44),(R Z1863 u44 44)⟩,Z2847,(R Z4755 u78 78)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4970 u23 23) u87 87),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1124,Z5622,Z1124,Z1124⟩,⟨(R Z2177 u44 44),(R (R Z7443 u64 64) u128 128),(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z3326⟩,⟨⟨Z292,(R (R (R Z5112 u23 23) u78 78) u87 87),Z292,Z292⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (R Z6778 u16 16) u64 64) u128 128),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨(R u49 Z2505 49),(R (R Z7726 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3684⟩,⟨⟨Z484,Z5246,Z484,Z484⟩,⟨Z1604,Z6942,Z1604,Z1604⟩,(R u113 Z2712 113),(R (R (R Z4135 u23 23) u78 78) u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5449,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1943,(R (R Z7289 u64 64) u128 128),Z1943,Z1943⟩,(R Z2888 u128 128),Z4800⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5001,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1214,Z5690,Z1214,Z1214⟩,⟨(R u108 (R u107 Z2276 107) 108),(R Z7502 u92 92),(R u108 (R u107 Z2276 107) 108),(R u108 (R u107 Z2276 107) 108)⟩,Z3432⟩,⟨⟨(R Z347 u87 87),(R Z5152 u78 78),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨Z1416,(R Z6808 u92 92),Z1416,Z1416⟩,⟨(R u49 Z2525 49),(R (R (R Z7822 u64 64) u104 104) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3761⟩,⟨⟨Z565,(R (R (R Z5313 u23 23) u84 84) u87 87),Z565,Z565⟩,⟨(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R Z6995 u92 92) u104 104),(R (R (R Z1677 u92 92) u94 94) u128 128),(R (R (R Z1677 u92 92) u94 94) u128 128)⟩,Z2757,(R (R Z4376 u23 23) u87 87)⟩,⟨⟨(R Z959 u23 23),(R (R Z5516 u23 23) u87 87),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1988,(R (R Z7322 u16 16) u92 92),Z1988,Z1988⟩,(R u62 Z2959 62),Z4859⟩⟩,⟨⟨⟨(R Z188 u84 84),(R (R (R Z5059 u23 23) u78 78) u87 87),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1254,Z5778,Z1254,Z1254⟩,⟨(R u109 Z2326 109),(R (R Z7577 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3506⟩,⟨⟨(R Z377 u16 16),(R Z5177 u78 78),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1432,(R Z6870 u104 104),Z1432,Z1432⟩,⟨(R u49 Z2579 49),(R (R Z7851 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3829⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R Z5358 u84 84),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,⟨Z1779,(R (R Z7036 u64 64) u128 128),Z1779,Z1779⟩,Z2801,Z4496⟩,⟨⟨Z1000,(R (R Z5546 u23 23) u87 87),Z1000,Z1000⟩,⟨(R (R (R Z2043 u99 99) u104 104) u111 111),(R (R Z7359 u16 16) u92 92),(R (R (R Z2043 u99 99) u104 104) u111 111),(R (R (R Z2043 u99 99) u104 104) u111 111)⟩,(R u43 Z3018 43),(R Z4911 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4942 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u30 Z1103 30),(R (R Z5583 u23 23) u87 87),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z2065,Z7411,Z2065,Z2065⟩,(R Z3234 u64 64)⟩,⟨⟨Z262,(R (R (R Z5088 u23 23) u78 78) u87 87),Z262,Z262⟩,⟨(R u30 Z1319 30),Z6727,(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z7673 u104 104),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3633⟩,⟨⟨(R u65 Z440 65),(R (R Z5223 u23 23) u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u62 (R u30 Z1538 30) 62),(R Z6925 u16 16),(R u62 (R u30 Z1538 30) 62),(R u62 (R u30 Z1538 30) 62)⟩,Z2675,Z3976⟩,⟨⟨Z812,(R (R Z5421 u23 23) u87 87),Z812,Z812⟩,⟨(R (R Z1886 u99 99) u104 104),(R (R Z7226 u64 64) u128 128),(R (R Z1886 u99 99) u104 104),(R (R Z1886 u99 99) u104 104)⟩,Z2856,(R Z4763 u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4974 u23 23) u87 87),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1131,Z5647,Z1131,Z1131⟩,⟨(R Z2206 u105 105),(R Z7451 u92 92),(R Z2206 u105 105),(R Z2206 u105 105)⟩,Z3353⟩,⟨⟨(R Z297 u78 78),(R Z5122 u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1381,(R Z6783 u92 92),Z1381,Z1381⟩,⟨(R u113 Z2509 113),(R (R (R Z7753 u64 64) u92 92) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3710⟩,⟨⟨Z501,Z5255,Z501,Z501⟩,⟨(R u93 Z1614 93),Z6963,(R u93 Z1614 93),(R u93 Z1614 93)⟩,(R u113 Z2719 113),(R Z4186 u78 78)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5484,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1956,(R Z7294 u16 16),Z1956,Z1956⟩,(R (R Z2892 u104 104) u128 128),(R (R Z4814 u23 23) u87 87)⟩⟩,⟨⟨⟨Z157,Z5017,Z157,Z157⟩,⟨Z1220,Z5755,Z1220,Z1220⟩,⟨(R u45 Z2301 45),(R Z7527 u92 92),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3452⟩,⟨⟨(R Z352 u87 87),(R Z5159 u78 78),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1420,(R (R Z6817 u64 64) u128 128),Z1420,Z1420⟩,⟨(R u49 Z2532 49),(R Z7833 u104 104),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3765⟩,⟨⟨(R (R Z590 u16 16) u44 44),(R (R (R Z5331 u23 23) u84 84) u87 87),(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7012,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,Z2773,(R (R Z4384 u23 23) u87 87)⟩,⟨⟨(R (R Z985 u84 84) u87 87),(R (R Z5522 u23 23) u87 87),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R Z1992 u104 104),(R (R (R Z7331 u16 16) u64 64) u128 128),(R Z1992 u104 104),(R Z1992 u104 104)⟩,Z2976,Z4868⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z5067 u78 78),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R Z1279 u29 29),Z5806,(R Z1279 u29 29),(R Z1279 u29 29)⟩,⟨(R u45 Z2330 45),(R (R Z7617 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3555⟩,⟨⟨Z381,(R Z5184 u78 78),Z381,Z381⟩,⟨(R u93 Z1505 93),(R (R Z6880 u64 64) u128 128),(R u93 Z1505 93),(R u93 Z1505 93)⟩,(R u113 Z2614 113),Z3854⟩,⟨⟨Z724,(R Z5374 u84 84),Z724,Z724⟩,⟨(R u43 Z1789 43),(R (R Z7081 u64 64) u128 128),(R u43 Z1789 43),(R u43 Z1789 43)⟩,Z2819,Z4600⟩,⟨⟨Z1004,(R (R Z5553 u23 23) u87 87),Z1004,Z1004⟩,⟨(R (R Z2048 u99 99) u111 111),(R Z7381 u16 16),(R (R Z2048 u99 99) u111 111),(R (R Z2048 u99 99) u111 111)⟩,(R (R Z3073 u44 44) u64 64),(R Z4915 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4922,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1009,(R (R Z5566 u23 23) u87 87),Z1009,Z1009⟩,⟨Z2054,(R Z7388 u16 16),Z2054,Z2054⟩,(R u62 (R u45 Z3108 45) 62)⟩,⟨⟨(R u65 Z221 65),(R (R (R (R Z5074 u23 23) u78 78) u84 84) u87 87),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u93 Z1292 93),Z5836,(R u93 Z1292 93),(R u93 Z1292 93)⟩,⟨(R u62 (R u45 Z2335 45) 62),(R (R Z7626 u64 64) u128 128),(R u62 (R u45 Z2335 45) 62),(R u62 (R u45 Z2335 45) 62)⟩,Z3575⟩,⟨⟨Z390,(R (R (R Z5194 u23 23) u84 84) u87 87),Z390,Z390⟩,⟨(R (R u93 Z1513 93) u94 94),(R Z6891 u92 92),(R (R u93 Z1513 93) u94 94),(R (R u93 Z1513 93) u94 94)⟩,Z2646,Z3863⟩,⟨⟨Z753,(R Z5381 u84 84),Z753,Z753⟩,⟨Z1849,(R (R (R Z7136 u64 64) u92 92) u128 128),Z1849,Z1849⟩,(R Z2838 u87 87),Z4741⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4949 u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u30 Z1110 30),Z5597,(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z2072,(R Z7424 u92 92),Z2072,Z2072⟩,(R (R Z3261 u111 111) u128 128)⟩,⟨⟨Z271,(R (R (R Z5105 u23 23) u78 78) u87 87),Z271,Z271⟩,⟨Z1341,(R Z6764 u16 16),Z1341,Z1341⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7679,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3654⟩,⟨⟨Z471,(R (R Z5229 u23 23) u87 87),Z471,Z471⟩,⟨Z1582,Z6933,Z1582,Z1582⟩,(R Z2680 u84 84),(R (R Z4068 u23 23) u87 87)⟩,⟨⟨Z823,(R (R Z5428 u23 23) u87 87),Z823,Z823⟩,⟨Z1913,(R Z7253 u92 92),Z1913,Z1913⟩,(R Z2865 u64 64),(R Z4789 u84 84)⟩⟩,⟨⟨⟨Z87,Z4981,Z87,Z87⟩,⟨(R Z1142 u94 94),Z5667,(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R u108 (R u107 Z2269 107) 108),(R Z7475 u104 104),(R u108 (R u107 Z2269 107) 108),(R u108 (R u107 Z2269 107) 108)⟩,Z3392⟩,⟨⟨Z328,(R Z5133 u78 78),Z328,Z328⟩,⟨Z1397,Z6794,Z1397,Z1397⟩,⟨(R u113 Z2515 113),(R (R (R Z7765 u64 64) u92 92) u128 128),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3719⟩,⟨⟨(R Z510 u78 78),Z5279,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6975,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,Z2734,Z4321⟩,⟨⟨Z926,Z5502,Z926,Z926⟩,⟨Z1967,(R (R (R Z7306 u16 16) u64 64) u128 128),Z1967,Z1967⟩,(R u113 Z2937 113),(R (R Z4822 u23 23) u87 87)⟩⟩,⟨⟨⟨Z164,Z5031,Z164,Z164⟩,⟨Z1242,Z5764,Z1242,Z1242⟩,⟨(R u45 Z2310 45),(R (R Z7560 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3463⟩,⟨⟨Z360,(R Z5167 u78 78),Z360,Z360⟩,⟨Z1425,(R Z6844 u92 92),Z1425,Z1425⟩,⟨(R u113 Z2553 113),(R (R (R Z7841 u64 64) u104 104) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3794⟩,⟨⟨(R u45 Z622 45),(R (R (R Z5339 u23 23) u84 84) u87 87),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1755,(R Z7023 u104 104),Z1755,Z1755⟩,(R Z2784 u126 126),(R (R Z4404 u23 23) u87 87)⟩,⟨⟨Z993,(R (R Z5528 u23 23) u87 87),Z993,Z993⟩,⟨Z2006,(R Z7339 u16 16),Z2006,Z2006⟩,(R Z2994 u126 126),Z4891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4929,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1091 u87 87),(R (R Z5572 u23 23) u87 87),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z2058,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2058,Z2058⟩,(R u109 (R u93 Z3150 93) 109)⟩,⟨⟨(R u65 Z231 65),(R (R Z5079 u78 78) u84 84),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1307,(R Z6715 u16 16),Z1307,Z1307⟩,⟨(R u62 (R u45 Z2339 45) 62),(R (R Z7646 u92 92) u104 104),(R u62 (R u45 Z2339 45) 62),(R u62 (R u45 Z2339 45) 62)⟩,Z3612⟩,⟨⟨(R Z401 u104 104),(R Z5207 u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R u93 Z1517 93) u94 94),Z6905,(R (R u93 Z1517 93) u94 94),(R (R u93 Z1517 93) u94 94)⟩,Z2652,Z3875⟩,⟨⟨(R Z774 u111 111),(R Z5393 u84 84),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R Z1858 u44 44),(R (R Z7178 u16 16) u92 92),(R Z1858 u44 44),(R Z1858 u44 44)⟩,Z2843,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4966 u23 23) u87 87),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5614,Z1114,Z1114⟩,⟨Z2155,Z7430,Z2155,Z2155⟩,Z3321⟩,⟨⟨Z283,(R (R (R Z5109 u23 23) u78 78) u87 87),Z283,Z283⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R Z6773 u16 16) u104 104),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨(R u49 Z2491 49),(R (R Z7684 u64 64) u128 128),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3675⟩,⟨⟨Z478,(R (R Z5234 u23 23) u87 87),Z478,Z478⟩,⟨(R u93 Z1599 93),Z6939,(R u93 Z1599 93),(R u93 Z1599 93)⟩,(R u49 Z2693 49),Z4108⟩,⟨⟨(R Z827 u78 78),Z5439,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u109 Z1930 109),(R (R (R Z7282 u64 64) u104 104) u128 128),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2873,(R Z4795 u84 84)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4994,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1147 u94 94),Z5674,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 (R u107 Z2273 107) 108),(R (R Z7485 u64 64) u128 128),(R u108 (R u107 Z2273 107) 108),(R u108 (R u107 Z2273 107) 108)⟩,Z3412⟩,⟨⟨Z335,(R Z5149 u78 78),Z335,Z335⟩,⟨(R (R (R Z1411 u75 75) u92 92) u123 123),Z6803,(R (R (R Z1411 u75 75) u92 92) u123 123),(R (R (R Z1411 u75 75) u92 92) u123 123)⟩,⟨(R u113 Z2521 113),(R (R Z7814 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3758⟩,⟨⟨(R u43 Z521 43),Z5307,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨(R (R (R Z1674 u92 92) u94 94) u128 128),Z6980,(R (R (R Z1674 u92 92) u94 94) u128 128),(R (R (R Z1674 u92 92) u94 94) u128 128)⟩,(R u62 Z2749 62),(R (R Z4372 u23 23) u87 87)⟩,⟨⟨(R Z932 u84 84),(R (R Z5513 u23 23) u87 87),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1979,(R Z7316 u16 16),Z1979,Z1979⟩,(R u62 Z2952 62),Z4835⟩⟩,⟨⟨⟨Z178,Z5050,Z178,Z178⟩,⟨(R (R Z1249 u84 84) u87 87),Z5774,(R (R Z1249 u84 84) u87 87),(R (R Z1249 u84 84) u87 87)⟩,⟨(R u109 Z2316 109),(R Z7572 u104 104),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3491⟩,⟨⟨Z369,(R Z5172 u78 78),Z369,Z369⟩,⟨Z1429,(R (R Z6862 u64 64) u128 128),Z1429,Z1429⟩,⟨(R u113 Z2557 113),(R (R Z7847 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3811⟩,⟨⟨(R u109 Z659 109),(R Z5349 u84 84),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1774,Z7032,Z1774,Z1774⟩,Z2789,Z4421⟩,⟨⟨Z997,(R (R Z5543 u23 23) u87 87),Z997,Z997⟩,⟨Z2020,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2020,Z2020⟩,(R u43 Z3005 43),(R (R (R Z4907 u23 23) u78 78) u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4936,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u30 Z1100 30),(R (R Z5577 u23 23) u87 87),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z2062,Z7407,Z2062,Z2062⟩,(R (R u62 Z3179 62) u64 64)⟩,⟨⟨Z244,(R (R Z5084 u78 78) u84 84),Z244,Z244⟩,⟨(R u30 Z1313 30),(R Z6721 u92 92),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R (R Z2381 u78 78) u126 126),(R (R Z7666 u64 64) u128 128),(R (R Z2381 u78 78) u126 126),(R (R Z2381 u78 78) u126 126)⟩,Z3619⟩,⟨⟨(R Z405 u104 104),Z5217,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u62 (R u30 Z1535 30) 62),(R Z6919 u16 16),(R u62 (R u30 Z1535 30) 62),(R u62 (R u30 Z1535 30) 62)⟩,Z2665,Z3882⟩,⟨⟨Z809,(R Z5412 u84 84),Z809,Z809⟩,⟨(R u108 Z1877 108),(R Z7192 u92 92),(R u108 Z1877 108),(R u108 Z1877 108)⟩,Z2850,(R Z4756 u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4971 u23 23) u87 87),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1125,Z5631,Z1125,Z1125⟩,⟨(R Z2178 u44 44),(R Z7448 u92 92),(R Z2178 u44 44),(R Z2178 u44 44)⟩,Z3328⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5114 u23 23) u78 78) u87 87),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1360,Z6779,Z1360,Z1360⟩,⟨(R u113 Z2506 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3691⟩,⟨⟨Z488,Z5249,Z488,Z488⟩,⟨Z1608,(R (R Z6945 u64 64) u128 128),Z1608,Z1608⟩,(R u113 Z2713 113),(R (R (R Z4136 u23 23) u78 78) u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5450,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1949,(R (R Z7291 u64 64) u128 128),Z1949,Z1949⟩,(R Z2889 u104 104),Z4801⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5012,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1215,Z5699,Z1215,Z1215⟩,⟨(R u108 (R u107 Z2277 107) 108),Z7507,(R u108 (R u107 Z2277 107) 108),(R u108 (R u107 Z2277 107) 108)⟩,Z3433⟩,⟨⟨(R Z349 u87 87),(R Z5153 u78 78),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨Z1417,Z6811,Z1417,Z1417⟩,⟨(R u49 Z2528 49),Z7823,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3762⟩,⟨⟨Z579,(R (R (R Z5327 u23 23) u84 84) u87 87),Z579,Z579⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6997 u92 92),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,Z2763,(R (R Z4381 u23 23) u87 87)⟩,⟨⟨Z960,(R (R Z5517 u23 23) u87 87),Z960,Z960⟩,⟨Z1989,(R Z7325 u16 16),Z1989,Z1989⟩,Z2962,Z4861⟩⟩,⟨⟨⟨Z189,(R Z5060 u78 78),Z189,Z189⟩,⟨(R Z1275 u29 29),Z5779,(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨(R u109 Z2327 109),(R (R (R Z7596 u64 64) u92 92) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3517⟩,⟨⟨(R Z378 u16 16),(R Z5178 u78 78),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1433,(R (R (R Z6873 u64 64) u104 104) u128 128),Z1433,Z1433⟩,⟨(R u49 Z2588 49),(R (R Z7852 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3830⟩,⟨⟨(R u30 Z677 30),(R Z5360 u84 84),(R u30 Z677 30),(R u30 Z677 30)⟩,⟨Z1780,(R Z7056 u16 16),Z1780,Z1780⟩,Z2804,Z4560⟩,⟨⟨Z1001,(R (R Z5547 u23 23) u87 87),Z1001,Z1001⟩,⟨(R (R (R Z2044 u99 99) u104 104) u111 111),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R (R (R Z2044 u99 99) u104 104) u111 111),(R (R (R Z2044 u99 99) u104 104) u111 111)⟩,Z3052,(R Z4912 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R Z4944 u84 84),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u30 Z1104 30),(R (R Z5585 u23 23) u87 87),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z2066,(R Z7417 u104 104),Z2066,Z2066⟩,(R Z3235 u64 64)⟩,⟨⟨Z263,(R Z5094 u78 78),Z263,Z263⟩,⟨(R u30 Z1320 30),(R (R Z6730 u64 64) u128 128),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z7674 u104 104),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3635⟩,⟨⟨(R (R Z455 u75 75) u105 105),(R (R Z5225 u23 23) u87 87),(R (R Z455 u75 75) u105 105),(R (R Z455 u75 75) u105 105)⟩,⟨(R u62 (R u30 Z1539 30) 62),(R (R Z6926 u16 16) u104 104),(R u62 (R u30 Z1539 30) 62),(R u62 (R u30 Z1539 30) 62)⟩,(R Z2676 u84 84),(R (R Z3996 u23 23) u87 87)⟩,⟨⟨Z813,(R (R Z5422 u23 23) u87 87),Z813,Z813⟩,⟨Z1890,Z7234,Z1890,Z1890⟩,Z2859,(R Z4765 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4975 u23 23) u87 87),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1133,Z5651,Z1133,Z1133⟩,⟨(R u43 Z2222 43),(R (R (R Z7452 u64 64) u92 92) u128 128),(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3357⟩,⟨⟨(R Z298 u78 78),(R Z5124 u78 78),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1382,Z6788,Z1382,Z1382⟩,⟨(R u113 Z2510 113),(R (R (R (R Z7758 u64 64) u92 92) u104 104) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3712⟩,⟨⟨Z505,Z5257,Z505,Z505⟩,⟨(R Z1623 u87 87),(R Z6965 u104 104),(R Z1623 u87 87),(R Z1623 u87 87)⟩,(R u113 Z2720 113),(R (R Z4200 u23 23) u87 87)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5485,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1959,(R Z7295 u16 16),Z1959,Z1959⟩,(R u49 Z2902 49),(R (R Z4816 u23 23) u87 87)⟩⟩,⟨⟨⟨Z158,Z5018,Z158,Z158⟩,⟨Z1221,Z5756,Z1221,Z1221⟩,⟨(R u45 Z2306 45),(R Z7528 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3454⟩,⟨⟨Z353,(R Z5161 u78 78),Z353,Z353⟩,⟨Z1421,(R Z6819 u92 92),Z1421,Z1421⟩,⟨(R u113 Z2549 113),(R Z7834 u104 104),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3767⟩,⟨⟨Z602,(R (R (R Z5334 u23 23) u84 84) u87 87),Z602,Z602⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7015 u64 64) u128 128),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2776,(R (R Z4388 u23 23) u87 87)⟩,⟨⟨(R Z988 u87 87),(R (R Z5524 u23 23) u87 87),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R Z1993 u104 104),(R Z7332 u16 16),(R Z1993 u104 104),(R Z1993 u104 104)⟩,Z2982,Z4870⟩⟩,⟨⟨⟨(R Z193 u84 84),(R Z5068 u78 78),(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u93 Z1281 93),Z5807,(R u93 Z1281 93),(R u93 Z1281 93)⟩,⟨(R u45 Z2331 45),(R Z7618 u104 104),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3557⟩,⟨⟨Z382,(R Z5186 u78 78),Z382,Z382⟩,⟨(R u93 Z1506 93),(R (R Z6882 u64 64) u128 128),(R u93 Z1506 93),(R u93 Z1506 93)⟩,(R (R Z2626 u99 99) u123 123),Z3858⟩,⟨⟨(R Z746 u16 16),(R Z5375 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1837,(R (R Z7094 u64 64) u128 128),Z1837,Z1837⟩,Z2821,Z4628⟩,⟨⟨Z1005,(R (R Z5559 u23 23) u87 87),Z1005,Z1005⟩,⟨Z2050,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2050,Z2050⟩,(R (R Z3075 u44 44) u64 64),(R Z4916 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4923 u23 23) u87 87),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1067 u29 29),(R (R Z5567 u23 23) u87 87),(R Z1067 u29 29),(R Z1067 u29 29)⟩,⟨Z2055,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2055,Z2055⟩,(R u45 Z3117 45)⟩,⟨⟨(R u65 Z225 65),(R (R Z5075 u78 78) u84 84),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u93 Z1293 93),Z5863,(R u93 Z1293 93),(R u93 Z1293 93)⟩,⟨(R u45 Z2336 45),(R (R Z7629 u64 64) u128 128),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3578⟩,⟨⟨Z391,(R Z5196 u84 84),Z391,Z391⟩,⟨(R (R u93 Z1514 93) u94 94),(R Z6895 u104 104),(R (R u93 Z1514 93) u94 94),(R (R u93 Z1514 93) u94 94)⟩,Z2647,Z3866⟩,⟨⟨Z758,(R Z5384 u84 84),Z758,Z758⟩,⟨Z1850,(R (R (R Z7162 u64 64) u104 104) u128 128),Z1850,Z1850⟩,(R Z2839 u87 87),Z4743⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4952 u23 23) u87 87),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1111,Z5609,Z1111,Z1111⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7427,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R (R Z3262 u111 111) u123 123) u128 128)⟩,⟨⟨Z272,(R (R (R Z5106 u23 23) u78 78) u87 87),Z272,Z272⟩,⟨Z1342,(R Z6765 u16 16),Z1342,Z1342⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R Z7681 u64 64) u128 128),(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,Z3656⟩,⟨⟨Z472,(R (R Z5230 u23 23) u87 87),Z472,Z472⟩,⟨Z1591,Z6934,Z1591,Z1591⟩,(R u49 Z2682 49),Z4088⟩,⟨⟨(R Z824 u78 78),(R (R Z5430 u23 23) u87 87),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u109 Z1918 109),(R Z7255 u92 92),(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2866 u64 64),(R Z4791 u84 84)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4988,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1143 u94 94),Z5668,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R u108 (R u107 Z2270 107) 108),(R (R (R Z7478 u64 64) u104 104) u128 128),(R u108 (R u107 Z2270 107) 108),(R u108 (R u107 Z2270 107) 108)⟩,Z3394⟩,⟨⟨Z330,(R Z5135 u78 78),Z330,Z330⟩,⟨(R (R Z1407 u75 75) u92 92),(R Z6796 u92 92),(R (R Z1407 u75 75) u92 92),(R (R Z1407 u75 75) u92 92)⟩,⟨(R u113 Z2516 113),(R (R (R Z7768 u64 64) u92 92) u128 128),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3733⟩,⟨⟨(R Z511 u78 78),Z5289,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1659,(R Z6976 u104 104),Z1659,Z1659⟩,(R u62 Z2742 62),(R (R Z4369 u23 23) u87 87)⟩,⟨⟨Z927,Z5507,Z927,Z927⟩,⟨Z1969,(R Z7308 u16 16),Z1969,Z1969⟩,(R (R Z2942 u105 105) u123 123),(R (R Z4823 u23 23) u87 87)⟩⟩,⟨⟨⟨Z165,Z5033,Z165,Z165⟩,⟨Z1243,Z5767,Z1243,Z1243⟩,⟨(R u45 Z2311 45),(R (R Z7563 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3464⟩,⟨⟨Z363,(R Z5168 u78 78),Z363,Z363⟩,⟨Z1426,(R Z6845 u92 92),Z1426,Z1426⟩,⟨(R u113 Z2554 113),(R (R (R Z7842 u64 64) u104 104) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3799⟩,⟨⟨(R u45 Z631 45),(R Z5342 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1768,(R (R (R Z7026 u64 64) u104 104) u128 128),Z1768,Z1768⟩,(R Z2785 u126 126),(R (R Z4408 u23 23) u87 87)⟩,⟨⟨Z994,(R (R Z5529 u23 23) u87 87),Z994,Z994⟩,⟨Z2009,(R Z7341 u16 16),Z2009,Z2009⟩,(R Z2995 u126 126),Z4895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4932,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R Z5573 u23 23) u87 87),Z1095,Z1095⟩,⟨Z2059,Z7399,Z2059,Z2059⟩,(R u109 (R u93 Z3151 93) 109)⟩,⟨⟨(R u65 Z232 65),(R (R Z5080 u78 78) u84 84),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1308 30),Z6716,(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨(R u109 Z2356 109),(R Z7647 u92 92),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3613⟩,⟨⟨(R Z402 u104 104),(R (R Z5208 u23 23) u87 87),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u93 Z1518 93),Z6913,(R u93 Z1518 93),(R u93 Z1518 93)⟩,Z2659,Z3878⟩,⟨⟨(R (R Z775 u75 75) u111 111),(R Z5394 u84 84),(R (R Z775 u75 75) u111 111),(R (R Z775 u75 75) u111 111)⟩,⟨(R Z1859 u44 44),(R Z7186 u16 16),(R Z1859 u44 44),(R Z1859 u44 44)⟩,Z2844,(R (R Z4752 u78 78) u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4967 u23 23) u87 87),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u30 Z1115 30),Z5616,(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z2175,(R (R Z7433 u64 64) u128 128),Z2175,Z2175⟩,Z3322⟩,⟨⟨Z286,(R (R (R Z5110 u23 23) u78 78) u87 87),Z286,Z286⟩,⟨(R (R Z1356 u92 92) u94 94),(R Z6774 u16 16),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨(R u49 Z2496 49),(R (R Z7686 u64 64) u128 128),(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3680⟩,⟨⟨Z480,Z5242,Z480,Z480⟩,⟨(R u93 Z1601 93),(R Z6940 u104 104),(R u93 Z1601 93),(R u93 Z1601 93)⟩,(R u49 Z2694 49),(R (R (R Z4133 u23 23) u78 78) u87 87)⟩,⟨⟨(R Z829 u78 78),Z5440,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u109 Z1931 109),Z7285,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2879,(R Z4796 u84 84)⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4997,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1201,Z5675,Z1201,Z1201⟩,⟨(R u108 (R u107 Z2274 107) 108),(R (R Z7488 u64 64) u128 128),(R u108 (R u107 Z2274 107) 108),(R u108 (R u107 Z2274 107) 108)⟩,Z3415⟩,⟨⟨Z341,(R Z5150 u78 78),Z341,Z341⟩,⟨(R (R Z1412 u75 75) u123 123),(R (R Z6805 u64 64) u128 128),(R (R Z1412 u75 75) u123 123),(R (R Z1412 u75 75) u123 123)⟩,⟨(R u49 Z2523 49),(R (R Z7816 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3759⟩,⟨⟨(R u43 Z522 43),Z5309,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R (R Z1675 u94 94) u128 128),(R (R Z6981 u64 64) u128 128),(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,Z2750,(R (R Z4373 u23 23) u87 87)⟩,⟨⟨(R Z933 u84 84),(R (R Z5514 u23 23) u87 87),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1986,(R (R (R Z7319 u16 16) u64 64) u128 128),Z1986,Z1986⟩,(R u62 Z2957 62),Z4837⟩⟩,⟨⟨⟨Z180,Z5051,Z180,Z180⟩,⟨(R (R Z1250 u84 84) u87 87),Z5775,(R (R Z1250 u84 84) u87 87),(R (R Z1250 u84 84) u87 87)⟩,⟨(R u109 Z2317 109),Z7573,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3498⟩,⟨⟨Z372,(R Z5173 u78 78),Z372,Z372⟩,⟨Z1430,Z6865,Z1430,Z1430⟩,⟨(R u113 Z2558 113),(R (R Z7848 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3813⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R Z5353 u84 84),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,⟨Z1775,(R (R Z7033 u64 64) u128 128),Z1775,Z1775⟩,Z2792,Z4423⟩,⟨⟨Z998,(R (R Z5544 u23 23) u87 87),Z998,Z998⟩,⟨Z2021,(R (R Z7357 u16 16) u92 92),Z2021,Z2021⟩,(R u43 Z3009 43),(R Z4908 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4938 u23 23) u84 84) u87 87),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,(R (R Z5578 u23 23) u87 87),Z1101,Z1101⟩,⟨Z2063,Z7408,Z2063,Z2063⟩,Z3211⟩,⟨⟨Z247,(R (R Z5085 u78 78) u84 84),Z247,Z247⟩,⟨(R u30 Z1314 30),Z6724,(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7669,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3620⟩,⟨⟨(R u1 Z414 1),Z5219,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u30 Z1536 30),(R Z6920 u16 16),(R u30 Z1536 30),(R u30 Z1536 30)⟩,Z2666,Z3883⟩,⟨⟨Z810,(R (R Z5418 u23 23) u87 87),Z810,Z810⟩,⟨(R u108 Z1878 108),Z7200,(R u108 Z1878 108),(R u108 Z1878 108)⟩,Z2852,(R Z4758 u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4972 u23 23) u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1127,Z5644,Z1127,Z1127⟩,⟨(R u108 Z2195 108),(R Z7449 u92 92),(R u108 Z2195 108),(R u108 Z2195 108)⟩,Z3351⟩,⟨⟨(R Z295 u78 78),(R Z5115 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1362,Z6780,Z1362,Z1362⟩,⟨(R u113 Z2507 113),(R (R Z7732 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3707⟩,⟨⟨Z495,Z5252,Z495,Z495⟩,⟨(R u93 Z1610 93),(R (R Z6958 u64 64) u128 128),(R u93 Z1610 93),(R u93 Z1610 93)⟩,(R u113 Z2714 113),(R Z4153 u78 78)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5451,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1950,(R (R Z7292 u64 64) u128 128),Z1950,Z1950⟩,(R (R Z2890 u104 104) u128 128),Z4810⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5013,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1218,Z5753,Z1218,Z1218⟩,⟨(R u108 (R u107 Z2278 107) 108),(R (R Z7511 u64 64) u128 128),(R u108 (R u107 Z2278 107) 108),(R u108 (R u107 Z2278 107) 108)⟩,Z3434⟩,⟨⟨(R Z350 u87 87),(R Z5156 u78 78),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨Z1418,Z6813,Z1418,Z1418⟩,⟨(R u49 Z2529 49),(R (R Z7829 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3763⟩,⟨⟨(R (R Z587 u16 16) u44 44),(R (R (R Z5328 u23 23) u84 84) u87 87),(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z6998 u92 92),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,Z2764,(R (R Z4382 u23 23) u87 87)⟩,⟨⟨(R (R Z983 u84 84) u87 87),(R (R Z5518 u23 23) u87 87),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R Z1990 u104 104),(R Z7328 u16 16),(R Z1990 u104 104),(R Z1990 u104 104)⟩,(R u62 Z2963 62),Z4865⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z5061 u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1276 u29 29),Z5782,(R Z1276 u29 29),(R Z1276 u29 29)⟩,⟨(R (R u109 (R Z2328 u105 105) 109) u111 111),Z7608,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R (R u109 (R Z2328 u105 105) 109) u111 111)⟩,Z3545⟩,⟨⟨(R Z379 u16 16),(R Z5180 u78 78),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u93 Z1503 93),Z6874,(R u93 Z1503 93),(R u93 Z1503 93)⟩,(R u113 Z2602 113),Z3831⟩,⟨⟨(R u30 Z688 30),(R Z5362 u84 84),(R u30 Z688 30),(R u30 Z688 30)⟩,⟨Z1781,(R (R Z7062 u16 16) u104 104),Z1781,Z1781⟩,(R Z2810 u23 23),Z4572⟩,⟨⟨Z1002,(R (R Z5548 u23 23) u87 87),Z1002,Z1002⟩,⟨(R (R Z2046 u104 104) u111 111),(R (R (R Z7376 u16 16) u64 64) u128 128),(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,Z3061,(R Z4913 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z4946 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5590,Z1105,Z1105⟩,⟨Z2067,Z7418,Z2067,Z2067⟩,(R Z3236 u64 64)⟩,⟨⟨Z267,(R Z5098 u78 78),Z267,Z267⟩,⟨(R u30 Z1324 30),(R Z6732 u16 16),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2435,(R Z7675 u104 104),Z2435,Z2435⟩,Z3639⟩,⟨⟨Z459,(R (R Z5226 u23 23) u87 87),Z459,Z459⟩,⟨Z1572,(R Z6930 u16 16),Z1572,Z1572⟩,(R Z2677 u84 84),Z4012⟩,⟨⟨Z820,(R (R Z5423 u23 23) u87 87),Z820,Z820⟩,⟨(R u45 Z1892 45),(R (R Z7237 u64 64) u128 128),(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2861 u64 64),(R Z4767 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4976 u23 23) u87 87),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1134,Z5663,Z1134,Z1134⟩,⟨(R u43 Z2223 43),Z7464,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3359⟩,⟨⟨(R Z299 u78 78),(R Z5126 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1383,Z6789,Z1383,Z1383⟩,⟨(R u113 Z2511 113),(R Z7761 u92 92),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3713⟩,⟨⟨(R Z506 u78 78),Z5269,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1625,Z6966,Z1625,Z1625⟩,(R u113 Z2725 113),(R (R (R Z4260 u23 23) u84 84) u87 87)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5487,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1962,(R (R Z7297 u16 16) u92 92),Z1962,Z1962⟩,Z2916,(R (R Z4817 u23 23) u87 87)⟩⟩,⟨⟨⟨Z159,Z5020,Z159,Z159⟩,⟨(R Z1223 u23 23),Z5760,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨(R u45 Z2307 45),(R Z7529 u92 92),(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3458⟩,⟨⟨Z354,(R Z5162 u78 78),Z354,Z354⟩,⟨Z1422,Z6824,Z1422,Z1422⟩,⟨(R u113 Z2550 113),(R (R (R Z7836 u64 64) u104 104) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3769⟩,⟨⟨(R u108 Z604 108),(R (R (R Z5335 u23 23) u84 84) u87 87),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1731,Z7018,Z1731,Z1731⟩,Z2779,(R (R Z4392 u23 23) u87 87)⟩,⟨⟨Z990,(R (R Z5525 u23 23) u87 87),Z990,Z990⟩,⟨Z1994,(R (R Z7333 u16 16) u92 92),Z1994,Z1994⟩,Z2987,Z4873⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5069 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1283,Z5808,Z1283,Z1283⟩,⟨(R u62 (R u45 Z2332 45) 62),(R Z7619 u104 104),(R u62 (R u45 Z2332 45) 62),(R u62 (R u45 Z2332 45) 62)⟩,Z3560⟩,⟨⟨Z384,(R Z5187 u78 78),Z384,Z384⟩,⟨(R u93 Z1507 93),(R (R Z6883 u64 64) u128 128),(R u93 Z1507 93),(R u93 Z1507 93)⟩,Z2628,Z3859⟩,⟨⟨(R Z747 u16 16),(R Z5376 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1838,(R Z7101 u104 104),Z1838,Z1838⟩,(R Z2835 u87 87),Z4680⟩,⟨⟨Z1006,(R (R Z5560 u23 23) u87 87),Z1006,Z1006⟩,⟨Z2051,(R (R Z7384 u16 16) u104 104),Z2051,Z2051⟩,(R (R Z3077 u44 44) u64 64),(R Z4918 u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20504 ok20504)
