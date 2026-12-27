import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s18936 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 105563317338136) (lf 90117) (lf 90117)) (node (lf 1532075) (lf 129753110380592) (lf 1532075) (lf 1532075)) (lf 132505178579145) (lf 1085498367919587536)) (node (node (lf 110511187435657) (lf 113261777895476) (lf 110511187435657) (lf 110511187435657)) (lf 101716973740181) (lf 15101272217) (lf 1139548161054703836)) (node (node (lf 3422724115) (lf 14966439950) (lf 3422724115) (lf 3422724115)) (lf 175926223028272) (lf 876645) (lf 3211559)) (node (node (lf 102264984453258) (lf 140752455188542) (lf 102264984453258) (lf 102264984453258)) (lf 59928551710733) (lf 15906726091) (lf 3309923))) (node (node (node (lf 2483200005) (lf 1376296) (lf 2483200005) (lf 2483200005)) (node (lf 15839035532) (lf 8560036937906308562980) (lf 15839035532) (lf 15839035532)) (lf 679955) (lf 13724936101522781798452)) (node (node (lf 10403029131) (lf 8265069196502723313736) (lf 10403029131) (lf 10403029131)) (lf 11437512784544570687510) (lf 2056415) (lf 141304359002353)) (node (node (lf 117108257235091) (lf 122608701145156) (lf 117108257235091) (lf 117108257235091)) (lf 11953940561512800755716) (lf 6778560549) (lf 3350935)) (node (node (lf 1008911880453030032) (lf 6125057697579801018376) (lf 1008911880453030032) (lf 1008911880453030032)) (lf 8707854109071898132676) (lf 132507057823949) (lf 3391869))) (node (node (node (lf 2617319431) (lf 112163608428616) (lf 2617319431) (lf 2617319431)) (node (lf 62125695639569) (lf 12348489776) (lf 62125695639569) (lf 62125695639569)) (lf 729171) (lf 1040503)) (node (node (lf 918813498284261508) (lf 123159530176596) (lf 918813498284261508) (lf 918813498284261508)) (lf 105565532881048) (lf 761933) (lf 3227907)) (node (node (lf 10268893319) (lf 1004407181648838694) (lf 10268893319) (lf 10268893319)) (lf 4899528711) (lf 6912794663) (lf 3391821)) (node (node (lf 15503515783) (lf 134149546344456) (lf 15503515783) (lf 15503515783)) (lf 8781650092566125265038) (lf 13503584177088541573198) (lf 102264245534736))) (node (node (node (lf 40133852274697) (lf 98967321215016) (lf 40133852274697) (lf 40133852274697)) (node (lf 133052988022930) (lf 1153051259327840312) (lf 133052988022930) (lf 133052988022930)) (lf 1826967) (lf 17114816747)) (node (node (lf 44533509398541) (lf 14966390792) (lf 44533509398541) (lf 44533509398541)) (lf 9224227823600260169882) (lf 1843297) (lf 3408153)) (node (node (lf 101715094446217) (lf 130856849883184) (lf 101715094446217) (lf 101715094446217)) (lf 128107132035269) (lf 128108608430249) (lf 3539287)) (node (node (lf 31339370061833) (lf 101165002326036) (lf 31339370061833) (lf 31339370061833)) (lf 53331750395921) (lf 62129856913489) (lf 8855355968876922372112)))) (node (node (node (node (lf 1106053) (lf 116558433779736) (lf 1106053) (lf 1106053)) (node (lf 15772115115) (lf 12751994942) (lf 15772115115) (lf 15772115115)) (lf 132505178579089) (lf 7852679219)) (node (node (lf 7379382255801213173892) (lf 139650057355316) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 134702322573461) (lf 761883) (lf 14093884496544902398014)) (node (node (lf 10403094675) (lf 1062972117136277518) (lf 10403094675) (lf 10403094675)) (lf 141300197744825) (lf 1925349) (lf 3178801)) (node (node (lf 156136825372692) (lf 1062977070374420584) (lf 156136825372692) (lf 156136825372692)) (lf 100344237589254090412032012) (lf 16040943787) (lf 3162479))) (node (node (node (lf 10000343173) (lf 109963242962996) (lf 10000343173) (lf 10000343173)) (node (lf 12819193999) (lf 140748494602276) (lf 12819193999) (lf 12819193999)) (lf 1744981) (lf 134706483601589)) (node (node (lf 1155085) (lf 139651399532616) (lf 1155085) (lf 1155085)) (lf 3825639465) (lf 2056395) (lf 141304358904001)) (node (node (lf 117110136316053) (lf 130856850292846) (lf 117110136316053) (lf 117110136316053)) (lf 112713432342661) (lf 15638241445) (lf 3473729)) (node (node (lf 1315106069458231300) (lf 1153011673687425032) (lf 1315106069458231300) (lf 1315106069458231300)) (lf 8707854109071898083468) (lf 16175177933) (lf 3506557))) (node (node (node (lf 11208302727) (lf 138552156323916) (lf 11208302727) (lf 11208302727)) (node (lf 1369155862660448272) (lf 16375513136) (lf 1369155862660448272) (lf 1369155862660448272)) (lf 729111) (lf 139654554599654)) (node (node (lf 9731956875) (lf 138553498501216) (lf 9731956875) (lf 9731956875)) (lf 67624193450027) (lf 16980386013) (lf 3547567)) (node (node (lf 10330573011789929414664) (lf 140752454991910) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 13490512007) (lf 15638257831) (lf 3359055)) (node (node (lf 31338833174565) (lf 8560036924712169029644) (lf 31338833174565) (lf 31338833174565)) (lf 62127843434573) (lf 16175194343) (lf 139647641436176))) (node (node (node (lf 79791760605869319544422404) (lf 8265060171711282511912) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339638579221) (lf 114362363281476) (lf 31339638579221) (lf 31339638579221)) (lf 9076798002143725928598) (lf 2072701)) (node (node (lf 88520417992845) (lf 1062972116733624328) (lf 88520417992845) (lf 88520417992845)) (lf 8523358271) (lf 1585320401457348688) (lf 3391773)) (node (node (lf 6789122479188201341064) (lf 1044957721445335096) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 8560262142083443769540) (lf 132506789159081) (lf 3490139)) (node (node (lf 128104447402149) (lf 134150351650836) (lf 128104447402149) (lf 128104447402149)) (lf 62127843385361) (lf 62129454063665) (lf 92369177608216)))) (node (node (node (node (lf 1204359) (lf 139648178307096) (lf 1204359) (lf 1204359)) (node (lf 15906201765) (lf 15839002732) (lf 15906201765) (lf 15906201765)) (lf 132506252353681) (lf 16846315699)) (node (node (lf 7379454317793767399556) (lf 123157785346106) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 134702322458773) (lf 1007643) (lf 141304358985919)) (node (node (lf 1220629) (lf 14966489108) (lf 1220629) (lf 1220629)) (lf 140750441922744) (lf 1990891) (lf 3195187)) (node (node (lf 106113677861009) (lf 140753327874156) (lf 106113677861009) (lf 106113677861009)) (lf 100344827939109294114897932) (lf 68727060930637) (lf 3457393))) (node (node (node (lf 11074117765) (lf 1474612) (lf 11074117765) (lf 11074117765)) (node (lf 16040386703) (lf 134151425392676) (lf 16040386703) (lf 16040386703)) (lf 102762089264516544363790356) (lf 134705544077493)) (node (node (lf 9887797105876965343236) (lf 123158993305676) (lf 9887797105876965343236) (lf 9887797105876965343236)) (lf 3825541145) (lf 6510321749) (lf 141304224555201)) (node (node (lf 954862087250813074) (lf 1004403882979688484) (lf 954862087250813074) (lf 954862087250813074)) (lf 117111747289221) (lf 16443547845) (lf 3178821)) (node (node (lf 99517145063557) (lf 9127198728) (lf 99517145063557) (lf 99517145063557)) (lf 100949364644900102929465358) (lf 16980484301) (lf 3408255))) (node (node (node (lf 13355835527) (lf 1736788) (lf 13355835527) (lf 13355835527)) (node (lf 3959840787) (lf 134152364916786) (lf 3959840787) (lf 3959840787)) (lf 974871) (lf 8523833459)) (node (node (lf 13892706443) (lf 139654889193596) (lf 13892706443) (lf 13892706443)) (lf 11585104751532957843482) (lf 1135030266232471756) (lf 3293453)) (node (node (lf 10330573028832560971784) (lf 1044957720505810986) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 40136939708425) (lf 16577781927) (lf 3391829)) (node (node (lf 26940786663433) (lf 1098955282677366796) (lf 26940786663433) (lf 26940786663433)) (lf 44535523123217) (lf 17114718443) (lf 8855193839290336739344))) (node (node (node (lf 92919001325703) (lf 116559507521576) (lf 92919001325703) (lf 92919001325703)) (node (lf 64324987412501) (lf 17181573200) (lf 64324987412501) (lf 64324987412501)) (lf 5973385241) (lf 1711436586065690716)) (node (node (lf 114908697043081) (lf 1004380791624548364) (lf 114908697043081) (lf 114908697043081)) (lf 17114341567) (lf 141302345441441) (lf 3522845)) (node (node (lf 7969822190145161576584) (lf 15571083368) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 8560262142083443769480) (lf 1080992019110232232) (lf 3408225)) (node (node (lf 828755251310133384) (lf 882795697656070180) (lf 828755251310133384) (lf 828755251310133384)) (lf 132505178595533) (lf 132507192107241) (lf 109961363914776)))) (node (node (node (node (lf 1409359877) (lf 112161460944936) (lf 1409359877) (lf 1409359877)) (node (lf 15839084708) (lf 1062977066146562152) (lf 15839084708) (lf 15839084708)) (lf 8855446076609906966672) (lf 68727329415221)) (node (node (lf 2885804043) (lf 7600977402648716738632) (lf 2885804043) (lf 2885804043)) (lf 9002839869819446395028) (lf 1810635) (lf 9445881521099733975230)) (node (node (lf 5704458261) (lf 122606687879206) (lf 5704458261) (lf 5704458261)) (lf 1613893) (lf 7852630117) (lf 3408183)) (node (node (lf 105563922038928) (lf 8559919828922833928200) (lf 105563922038928) (lf 105563922038928)) (lf 130306155323589) (lf 16175177963) (lf 3449251))) (node (node (node (lf 13221798021) (lf 138550948364346) (lf 13221798021) (lf 13221798021)) (node (lf 130854635782286) (lf 101166210285606) (lf 130854635782286) (lf 130854635782286)) (lf 8117540287063797563540) (lf 1103514964915290292)) (node (node (lf 9731940485) (lf 8855446074954330406990) (lf 9731940485) (lf 9731940485)) (lf 106115288703145) (lf 6241820749) (lf 1157564759124213952)) (node (node (lf 1677910023) (lf 140752454975524) (lf 1677910023) (lf 1677910023)) (lf 1026937276696404100) (lf 7449944167) (lf 3424585)) (node (node (lf 1026919682362613892) (lf 101164197019656) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 131405532684431) (lf 69826572574799) (lf 3539327))) (node (node (node (lf 1122313) (lf 139654083887216) (lf 1122313) (lf 1122313)) (node (lf 133603213615283) (lf 127555697705016) (lf 133603213615283) (lf 133603213615283)) (lf 2023641) (lf 16980599027)) (node (node (lf 26939175854093) (lf 1004392885984198664) (lf 26939175854093) (lf 26939175854093)) (lf 1126004372998078634) (lf 1040479) (lf 3358995)) (node (node (lf 88520954929289) (lf 122608297689136) (lf 88520954929289) (lf 88520954929289)) (lf 99135754527527676485877828) (lf 62129453998121) (lf 3539285)) (node (node (lf 26940786647049) (lf 10738630676) (lf 26940786647049) (lf 26940786647049)) (lf 53331750395977) (lf 9372026984762366017742) (lf 7527172381168909221904))) (node (node (node (lf 92918464454789) (lf 102266661453876) (lf 92918464454789) (lf 92918464454789)) (node (lf 64324987297813) (lf 17181802604) (lf 64324987297813) (lf 64324987297813)) (lf 15101272277) (lf 9445872513900345131228)) (node (node (lf 936828446616682632) (lf 1071979316256817164) (lf 936828446616682632) (lf 936828446616682632)) (lf 35738356228145) (lf 9445746397716005191840) (lf 3260709)) (node (node (lf 221195) (lf 16376389748) (lf 221195) (lf 221195)) (lf 15772262603) (lf 7449960523) (lf 3514795)) (node (node (lf 1044936279962452104) (lf 936839992696242214) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 132506252353743) (lf 141303419347177) (lf 139648178307096))))) (node (node (node (node (node (lf 90119) (lf 109961363914776) (lf 90119) (lf 90119)) (node (lf 1400971) (lf 130852622024752) (lf 1400971) (lf 1400971)) (lf 114912724066449) (lf 1153054011731837136)) (node (node (lf 110512261177481) (lf 116560312827956) (lf 110512261177481) (lf 110512261177481)) (lf 134702591025331) (lf 14564270233) (lf 1153060609204256988)) (node (node (lf 3422773267) (lf 1004407180038225934) (lf 3422773267) (lf 3422773267)) (lf 1441187619047669808) (lf 876647) (lf 3162411)) (node (node (lf 1812111373) (lf 1062972120760156228) (lf 1812111373) (lf 1812111373)) (lf 59928820162629) (lf 15906726059) (lf 3342697))) (node (node (node (lf 4630683653) (lf 138549740404776) (lf 4630683653) (lf 4630683653)) (node (lf 12819194023) (lf 1153012775078117412) (lf 12819194023) (lf 12819194023)) (lf 1745107) (lf 13724904574675183108148)) (node (node (lf 11476770955) (lf 8855365006862502707272) (lf 11476770955) (lf 11476770955)) (lf 11437512784544570589206) (lf 1826971) (lf 141304359002337)) (node (node (lf 117110136283283) (lf 122609506451536) (lf 117110136283283) (lf 117110136283283)) (lf 11953940565910847266820) (lf 15906709733) (lf 3375425)) (node (node (lf 1351717) (lf 738665108900970504) (lf 1351717) (lf 1351717)) (lf 8117504253868195217548) (lf 16175177957) (lf 3416479))) (node (node (node (lf 2617368583) (lf 1638472) (lf 2617368583) (lf 2617368583)) (node (lf 62126769446929) (lf 140749836845104) (lf 62126769446929) (lf 62126769446929)) (lf 778329) (lf 974951)) (node (node (lf 1171471) (lf 131955623329876) (lf 1171471) (lf 1171471)) (lf 101716906541208) (lf 1024093) (lf 3252619)) (node (node (lf 83573018345606) (lf 1004417077253636134) (lf 83573018345606) (lf 83573018345606)) (lf 6912794631) (lf 16040927463) (lf 3457357)) (node (node (lf 126455112851590) (lf 17180983304) (lf 126455112851590) (lf 126455112851590)) (lf 1712209) (lf 140203907735787) (lf 109960827043856))) (node (node (node (lf 40134926016521) (lf 102265856147496) (lf 40134926016521) (lf 40134926016521)) (node (lf 133053390676114) (lf 114361960628286) (lf 133053390676114) (lf 133053390676114)) (lf 2023623) (lf 17114816699)) (node (node (lf 44533509398537) (lf 1004407179635572744) (lf 44533509398537) (lf 44533509398537)) (lf 1564735) (lf 12986944728738600517712) (lf 3424537)) (node (node (lf 101715631349897) (lf 17181696048) (lf 101715631349897) (lf 101715631349897)) (lf 114912455598217) (lf 132506789388489) (lf 3359067)) (node (node (lf 57728186064937) (lf 9002839851673342902292) (lf 57728186064937) (lf 57728186064937)) (lf 62127843418129) (lf 62129856913457) (lf 8855364976076177129488)))) (node (node (node (node (lf 1138821) (lf 123155503644696) (lf 1138821) (lf 1138821)) (node (lf 12550758539) (lf 13154648132) (lf 12550758539) (lf 12550758539)) (lf 132506252353737) (lf 16577896691)) (node (node (lf 7379454313395251101828) (lf 109963645616186) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 101716973625493) (lf 679963) (lf 14093884496544365527102)) (node (node (lf 12013707411) (lf 1071979316391034894) (lf 12013707411) (lf 12013707411)) (lf 141300197744801) (lf 1990885) (lf 3211569)) (node (node (lf 156136825372684) (lf 1099005867393450088) (lf 156136825372684) (lf 156136825372684)) (lf 100344827885064449117683724) (lf 9224444023324234301610) (lf 3285391))) (node (node (node (lf 11074084997) (lf 112162266251316) (lf 11074084997) (lf 11074084997)) (node (lf 16040583339) (lf 97867541135396) (lf 16040583339) (lf 16040583339)) (lf 64327403610133) (lf 139104664461525)) (node (node (lf 1140957195) (lf 8265069198701746569292) (lf 1140957195) (lf 1140957195)) (lf 3825639449) (lf 1663131) (lf 141304358772929)) (node (node (lf 117110136283269) (lf 17181696160) (lf 117110136283269) (lf 117110136283269)) (lf 125908377215173) (lf 16443613413) (lf 3506497)) (node (node (lf 12148088997) (lf 747672308155727880) (lf 12148088997) (lf 12148088997)) (lf 61028331806735) (lf 139104127590605) (lf 3539325))) (node (node (node (lf 13355786375) (lf 123159127523406) (lf 13355786375) (lf 13355786375)) (node (lf 11216124835161333628944) (lf 2097200) (lf 11216124835161333628944) (lf 11216124835161333628944)) (lf 680007) (lf 2056315)) (node (node (lf 9731956871) (lf 139653010145376) (lf 9731956871) (lf 9731956871)) (lf 11584834533905444192282) (lf 14832804045) (lf 3293449)) (node (node (lf 10330573028832560988180) (lf 14966669354) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 13893165191) (lf 16577847527) (lf 3408207)) (node (node (lf 22542605918217) (lf 855760899175481356) (lf 22542605918217) (lf 22542605918217)) (lf 44535523155985) (lf 140203907735759) (lf 7527028265980833103888))) (node (node (node (lf 84122371432583) (lf 112161460944936) (lf 84122371432583) (lf 84122371432583)) (node (lf 64325255864371) (lf 127556503011396) (lf 64325255864371) (lf 64325255864371)) (lf 1777753) (lf 14020088513050675347548)) (node (node (lf 114908697059469) (lf 1071979315988381704) (lf 114908697059469) (lf 114908697059469)) (lf 8523341883) (lf 1585320401457315920) (lf 3440925)) (node (node (lf 7969714099905612644488) (lf 14966833214) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7969930299079227113608) (lf 1080992019110461640) (lf 3539291)) (node (node (lf 128104447402121) (lf 17181081620) (lf 128104447402121) (lf 128104447402121)) (lf 62128917192721) (lf 13577312605488510992464) (lf 98966247473176)))) (node (node (node (node (lf 1204363) (lf 102265856147496) (lf 1204363) (lf 1204363)) (node (lf 15906201741) (lf 16375873652) (lf 15906201741) (lf 15906201741)) (lf 8855446076609906966728) (lf 9224480056519836713138)) (node (node (lf 1138699) (lf 131953878499386) (lf 1138699) (lf 1138699)) (lf 828761849185206420) (lf 104576584825608356753915930) (lf 141304358953199)) (node (node (lf 1677893651) (lf 1044957719029415956) (lf 1677893651) (lf 1677893651)) (lf 1153027620231119008) (lf 133056612319460) (lf 3424565)) (node (node (lf 123705863905425) (lf 140753462091886) (lf 123705863905425) (lf 123705863905425)) (lf 114912724082885) (lf 13429734148749317144652) (lf 3482023))) (node (node (node (lf 13221601413) (lf 138550545711156) (lf 13221601413) (lf 13221601413)) (node (lf 16040583311) (lf 17181212708) (lf 16040583311) (lf 16040583311)) (lf 102762974726248130400632852) (lf 1135041812513980628)) (node (node (lf 9731940491) (lf 131955086458956) (lf 9731940491) (lf 9731940491)) (lf 35737953542169) (lf 6510321741) (lf 141303419248833)) (node (node (lf 954862087049461892) (lf 14966620196) (lf 954862087049461892) (lf 954862087049461892)) (lf 1026937276964864197) (lf 16443547813) (lf 3293509)) (node (node (lf 125906229469349) (lf 855758700152225800) (lf 125906229469349) (lf 125906229469349)) (lf 100949364644900102929432590) (lf 9298240007368016167116) (lf 3441023))) (node (node (node (lf 11208417415) (lf 1835104) (lf 11208417415) (lf 11208417415)) (node (lf 7718002739) (lf 17181327410) (lf 7718002739) (lf 7718002739)) (lf 103367511432038938879508502) (lf 8523833451)) (node (node (lf 13892706439) (lf 1004380791356112904) (lf 13892706439) (lf 13892706439)) (lf 11585104749883086422042) (lf 1826911) (lf 3440913)) (node (node (lf 88520954929301) (lf 1099000916034355242) (lf 88520954929301) (lf 88520954929301)) (lf 57729796874309) (lf 15503777959) (lf 3424597)) (node (node (lf 57727649128487) (lf 17181016076) (lf 57727649128487) (lf 57727649128487)) (lf 62128917192783) (lf 140203773452495) (lf 92368640737296))) (node (node (node (lf 110511187370119) (lf 123156577386536) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339638464533) (lf 129757942218856) (lf 31339638464533) (lf 31339638464533)) (lf 6510288969) (lf 1711436585663037532)) (node (node (lf 114909770817677) (lf 1004393985764278284) (lf 114909770817677) (lf 114909770817677)) (lf 17114325179) (lf 141302345375905) (lf 3178789)) (node (node (lf 7969822190145161560200) (lf 15839518828) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 8560262142083443753096) (lf 1080992018976014504) (lf 3440993)) (node (node (lf 1044936279962468516) (lf 1098968479770247204) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 114912858316945) (lf 141303419363565) (lf 131951596797976)))) (node (node (node (node (lf 2483101701) (lf 113260972589096) (lf 2483101701) (lf 2483101701)) (node (lf 129753781928076) (lf 1071984265401319528) (lf 129753781928076) (lf 129753781928076)) (lf 8855446076609906933904) (lf 68727329300565)) (node (node (lf 2885902347) (lf 8265060189303468556360) (lf 2885902347) (lf 2885902347)) (lf 1098977826827436180) (lf 2056413) (lf 9445881521099197104318)) (node (node (lf 5704687637) (lf 14966587440) (lf 5704687637) (lf 5704687637)) (lf 46734412161093) (lf 7315693605) (lf 3359035)) (node (node (lf 123156108083344) (lf 87970057420808) (lf 123156108083344) (lf 123156108083344)) (lf 114912724033677) (lf 16980484331) (lf 3187075))) (node (node (node (lf 7231862348606289805445) (lf 139650460008506) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 130854635749518) (lf 1153022670817132582) (lf 130854635749518) (lf 130854635749518)) (lf 9003002018649834406036) (lf 1135041811574325428)) (node (node (lf 112709673787525) (lf 123159127523406) (lf 112709673787525) (lf 112709673787525)) (lf 106115288703129) (lf 8389369941) (lf 1157564758318907584)) (node (node (lf 204823) (lf 122606686961702) (lf 204823) (lf 204823)) (lf 1026937276964839556) (lf 7047274535) (lf 3457353)) (node (node (lf 1324114368224616454) (lf 8560117987306438590472) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 8781650092566125297862) (lf 69826438324303) (lf 83572547584016))) (node (node (node (lf 13745036271623) (lf 2064508) (lf 13745036271623) (lf 13745036271623)) (node (lf 133603213598867) (lf 134152767569976) (lf 133603213598867) (lf 133603213598867)) (lf 1777815) (lf 16980599019)) (node (node (lf 26939175854089) (lf 1004393985495842824) (lf 26939175854089) (lf 26939175854089)) (lf 1126004372998078618) (lf 1843423) (lf 3227925)) (node (node (lf 101715094462601) (lf 122608700391472) (lf 101715094462601) (lf 101715094462601)) (lf 99135164195684672269221896) (lf 108807456308923179341512744) (lf 3359063)) (node (node (lf 57727649128485) (lf 90169885884436) (lf 57727649128485) (lf 57727649128485)) (lf 62127843418185) (lf 1974385) (lf 7600959357463881646096))) (node (node (node (lf 92919001325701) (lf 105565196386356) (lf 92919001325701) (lf 92919001325701)) (node (lf 11363446580124630417428) (lf 17181868148) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 14564368585) (lf 1153060609606975724)) (node (node (lf 936836693155233932) (lf 122606285078542) (lf 936836693155233932) (lf 936836693155233932)) (lf 1441187619047669808) (lf 9445746397716005126304) (lf 3309861)) (node (node (lf 483355) (lf 2097363) (lf 483355) (lf 483355)) (lf 13758980235) (lf 7449960491) (lf 3539297)) (node (node (lf 1400875) (lf 1310768) (lf 1400875) (lf 1400875)) (lf 123709085573265) (lf 132507057856721) (lf 92369177608216))))) (node (node (node (node (node (lf 155659) (lf 112160387203096) (lf 155659) (lf 155659)) (node (lf 1925291) (lf 12349341752) (lf 1925291) (lf 1925291)) (lf 132506252353741) (lf 1153054011731804368)) (node (node (lf 110512261243017) (lf 123157382692916) (lf 110512261243017) (lf 110512261243017)) (lf 99517816152213) (lf 761931) (lf 2089087)) (node (node (lf 82814444134824463330082835) (lf 1004417075643023374) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 175926222979120) (lf 1594336947366314084) (lf 3195179)) (node (node (lf 156132396138508) (lf 1044957723055947856) (lf 156132396138508) (lf 156132396138508)) (lf 59928820162573) (lf 16846282987) (lf 3178861))) (node (node (node (lf 4630814725) (lf 139649252048936) (lf 4630814725) (lf 4630814725)) (node (lf 11476983951) (lf 11006246948) (lf 11476983951) (lf 11476983951)) (lf 1990867) (lf 139104664576213)) (node (node (lf 13624500363) (lf 123158724870216) (lf 13624500363) (lf 13624500363)) (lf 1515577) (lf 1728715) (lf 141304359002305)) (node (node (lf 99516071190661) (lf 127558315409512) (lf 99516071190661) (lf 99516071190661)) (lf 11953940565911115702276) (lf 16443580645) (lf 3408193)) (node (node (lf 1315079681179164676) (lf 90169080578056) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 8707800064226900869260) (lf 139104396091597) (lf 3441021))) (node (node (node (lf 9597689991) (lf 123158993305676) (lf 9597689991) (lf 9597689991)) (node (lf 1369129474381381648) (lf 12751192112) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 729159) (lf 17114783987)) (node (node (lf 43431850270731) (lf 138552693194836) (lf 43431850270731) (lf 43431850270731)) (lf 105565532782744) (lf 15101305045) (lf 3293443)) (node (node (lf 1253401) (lf 1044957720237375526) (lf 1253401) (lf 1253401)) (lf 13893181639) (lf 16577798375) (lf 3490125)) (node (node (lf 1384489) (lf 666609713886167052) (lf 1384489) (lf 1384489)) (lf 44535523156041) (lf 16175194347) (lf 123154966773776))) (node (node (node (lf 40134926082057) (lf 7527172394363048755240) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 134153170223166) (lf 1482805) (lf 1482805)) (lf 1630359) (lf 16846315707)) (node (node (lf 10035389090457605734408) (lf 1004417075240370184) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 4362592315) (lf 12986944728738600517712) (lf 3522841)) (node (node (lf 119307817394313) (lf 14966784056) (lf 119307817394313) (lf 119307817394313)) (lf 128106595131529) (lf 132506789388457) (lf 3391835)) (node (node (lf 57727649128457) (lf 1153022669609173012) (lf 57727649128457) (lf 57727649128457)) (lf 62128917192777) (lf 62129856716849) (lf 123154966773776)))) (node (node (node (node (lf 1204357) (lf 131951596797976) (lf 1204357) (lf 1204357)) (node (lf 15772115115) (lf 13959954512) (lf 15772115115) (lf 15772115115)) (lf 123709085524113) (lf 16443662515)) (node (node (lf 7379454317793297612932) (lf 112162668904506) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 134702591025317) (lf 1007691) (lf 14093884494345342271550)) (node (node (lf 12013723795) (lf 140752454795278) (lf 12013723795) (lf 12013723795)) (lf 141300197695649) (lf 1925351) (lf 3244337)) (node (node (lf 1279072873453092876) (lf 140753059438696) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 100344827939109294114947084) (lf 1941613) (lf 3375473))) (node (node (node (lf 13221568645) (lf 113261777895476) (lf 13221568645) (lf 13221568645)) (node (lf 16040419471) (lf 101166076067876) (lf 16040419471) (lf 16040419471)) (lf 64327135043605) (lf 139104664461493)) (node (node (lf 1140957189) (lf 8855365009061525962828) (lf 1140957189) (lf 1140957189)) (lf 4362543145) (lf 2056347) (lf 141304224686305)) (node (node (lf 810731505810817156) (lf 1004393987374891044) (lf 810731505810817156) (lf 810731505810817156)) (lf 117111478853765) (lf 15906676933) (lf 3522881)) (node (node (lf 11342749829) (lf 8560036922513145774088) (lf 11342749829) (lf 11342749829)) (lf 100949364644900102929465414) (lf 16980484325) (lf 3359103))) (node (node (node (lf 10134610055) (lf 1687630) (lf 10134610055) (lf 10134610055)) (node (lf 1466419) (lf 101167015591986) (lf 1466419) (lf 1466419)) (lf 974919) (lf 8523849851)) (node (node (lf 113809185431687) (lf 138554572243056) (lf 113809185431687) (lf 113809185431687)) (lf 11585104751532957909034) (lf 16980353237) (lf 3326217)) (node (node (lf 84628054252196339615170568) (lf 1004410480452206634) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 1035941177416278150) (lf 16040911047) (lf 3457359)) (node (node (lf 57727112241189) (lf 882782497342357516) (lf 57727112241189) (lf 57727112241189)) (lf 53331750412361) (lf 17114734831) (lf 7600815242275805528080))) (node (node (node (lf 92918464454791) (lf 8265069178910537269288) (lf 92918464454791) (lf 92918464454791)) (node (lf 29140480991253) (lf 17181474884) (lf 29140480991253) (lf 29140480991253)) (lf 6510288981) (lf 1711436586065756268)) (node (node (lf 88520417992841) (lf 1099000913752653832) (lf 88520417992841) (lf 88520417992841)) (lf 12953575611) (lf 141302345474209) (lf 3473693)) (node (node (lf 7969822190145161576596) (lf 14966882372) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 8560226109437932765320) (lf 1080992019110461608) (lf 3318163)) (node (node (lf 128105521160357) (lf 90170691289124) (lf 128105521160357) (lf 128105521160357)) (lf 114912858317001) (lf 13577312605488510795824) (lf 102264782405656)))) (node (node (node (node (lf 80273610948740) (lf 105564391079976) (lf 80273610948740) (lf 80273610948740)) (node (lf 15906152589) (lf 2097312) (lf 15906152589) (lf 15906152589)) (lf 8265082710607389065360) (lf 2007157)) (node (node (lf 1006739467) (lf 138550948364346) (lf 1006739467) (lf 1006739467)) (lf 1098979476296319140) (lf 1827037) (lf 140204310388927)) (node (node (lf 1677893637) (lf 1062972117538930708) (lf 1677893637) (lf 1677893637)) (lf 140750441922720) (lf 1876069) (lf 3522869)) (node (node (lf 123708011454617) (lf 6124949611188743929864) (lf 123708011454617) (lf 123708011454617)) (lf 130306155323595) (lf 139104396091627) (lf 3178869))) (node (node (node (lf 11074183301) (lf 105565599039546) (lf 11074183301) (lf 11074183301)) (node (lf 104465014505614) (lf 1044926379994775590) (lf 104465014505614) (lf 104465014505614)) (lf 134704470204565) (lf 1135041812513980596)) (node (node (lf 112709673787531) (lf 138552156323916) (lf 112709673787531) (lf 112709673787531)) (lf 31339638497305) (lf 8389402717) (lf 1157564759124345056)) (node (node (lf 954862087250813060) (lf 1004407181514620964) (lf 954862087250813060) (lf 954862087250813060)) (lf 954875284611965060) (lf 15369543845) (lf 3342661)) (node (node (lf 12148056197) (lf 1044909887320358920) (lf 12148056197) (lf 12148056197)) (lf 131405666967755) (lf 1957999) (lf 3473791))) (node (node (node (lf 13356032135) (lf 1966192) (lf 13356032135) (lf 13356032135)) (node (lf 11289920815357093109778) (lf 104465953177656) (lf 11289920815357093109778) (lf 11289920815357093109778)) (lf 1827033) (lf 8523833403)) (node (node (lf 927820697673220230) (lf 1004384089891045384) (lf 927820697673220230) (lf 927820697673220230)) (lf 138001260109995) (lf 794719) (lf 3457297)) (node (node (lf 84122774184073) (lf 122607894986800) (lf 84122774184073) (lf 84122774184073)) (lf 44535120437257) (lf 1908841) (lf 3473749)) (node (node (lf 57727112241161) (lf 1153022669206519822) (lf 57727112241161) (lf 57727112241161)) (lf 53331750412305) (lf 17114718439) (lf 98965710602256))) (node (node (node (lf 110512261111943) (lf 131952670539816) (lf 110512261111943) (lf 110512261111943)) (node (lf 64325255864357) (lf 134155988795496) (lf 64325255864357) (lf 64325255864357)) (lf 6510288921) (lf 141304224719085)) (node (node (lf 114909770817673) (lf 14966423564) (lf 114909770817673) (lf 114909770817673)) (lf 139650863194298) (lf 9445746397716005191888) (lf 3195173)) (node (node (lf 1269787) (lf 15973736558) (lf 1269787) (lf 1269787)) (lf 5302231115) (lf 7449976939) (lf 3473761)) (node (node (lf 1044928033423917192) (lf 91270202916902) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 123709085573321) (lf 132507192107217) (lf 1245208)))) (node (node (node (node (lf 1409392645) (lf 116559507521576) (lf 1409392645) (lf 1409392645)) (node (lf 15839084684) (lf 1071986464424575084) (lf 15839084684) (lf 15839084684)) (lf 696403) (lf 68727329300533)) (node (node (lf 5033517067) (lf 8855355999663247949896) (lf 5033517067) (lf 5033517067)) (lf 1098979476296204436) (lf 1810587) (lf 9445881518900173848766)) (node (node (lf 83418980840614172431630340) (lf 1826976) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 55530505183301) (lf 7852564549) (lf 3391803)) (node (node (lf 123158188531864) (lf 10738532360) (lf 123158188531864) (lf 123158188531864)) (lf 130306155323533) (lf 15906726093) (lf 3219847))) (node (node (node (lf 1105927) (lf 1572928) (lf 1105927) (lf 1105927)) (node (lf 35737416572945) (lf 134151559610406) (lf 35737416572945) (lf 35737416572945)) (lf 9002984002601856041108) (lf 8523800691)) (node (node (lf 13758505101) (lf 138552290541646) (lf 13758505101) (lf 13758505101)) (lf 101716973658265) (lf 761941) (lf 1157563658807279808)) (node (node (lf 188423) (lf 1004403883113906214) (lf 188423) (lf 188423)) (lf 1630279) (lf 7449927751) (lf 3539273)) (node (node (lf 11342766215) (lf 114358336749576) (lf 11342766215) (lf 11342766215)) (lf 8191291231262545068174) (lf 69826438291535) (lf 92368640737296))) (node (node (node (lf 13745036271621) (lf 2080894) (lf 13745036271621) (lf 13745036271621)) (node (lf 102266662445202) (lf 17181376568) (lf 102266662445202) (lf 102266662445202)) (lf 1827015) (lf 16980598971)) (node (node (lf 44533509398543) (lf 1004396184519131144) (lf 44533509398543) (lf 44533509398543)) (lf 1126004372998013082) (lf 1827023) (lf 3277077)) (node (node (lf 88520954912905) (lf 122609505796144) (lf 88520954912905) (lf 88520954912905)) (lf 99135754527527676485877768) (lf 132506789404873) (lf 3424599)) (node (node (lf 57728185999397) (lf 97866467393556) (lf 57728185999397) (lf 57728185999397)) (lf 44535388905489) (lf 62129856946281) (lf 8855337954478412857360))) (node (node (node (lf 110512261111941) (lf 109963242962996) (lf 110512261111941) (lf 110512261111941)) (lf 11363716797751741530132) (lf 14564368537) (lf 1153060609606975708)) (node (node (lf 936836693155233928) (lf 1004393985898496014) (lf 936836693155233928) (lf 936836693155233928)) (lf 1441187619047669808) (lf 9445746397715736690848) (lf 3326245)) (node (node (lf 12550627475) (lf 2097375) (lf 12550627475) (lf 12550627475)) (lf 1053955576194228362) (lf 16040960235) (lf 3162467)) (node (node (lf 163834346553387) (lf 114359947362352) (lf 163834346553387) (lf 163834346553387)) (lf 132505178595473) (lf 141303419347153) (lf 98966247473176))))) (node (node (node (node (node (lf 1161938600137375748) (lf 113259898847256) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 12550758539) (lf 1062950677867495480) (lf 12550758539) (lf 12550758539)) (lf 123709085556881) (lf 1153054011597586640)) (node (node (lf 6198790635083801870468) (lf 131953475846196) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 134702322573477) (lf 1007709) (lf 14093884496544902529118)) (node (node (lf 10134659219) (lf 1044957718626762766) (lf 10134659219) (lf 10134659219)) (lf 106115691389089) (lf 1892581) (lf 3244331)) (node (node (lf 1279072873453092876) (lf 1062972121565462608) (lf 1279072873453092876) (lf 1279072873453092876)) (lf 100344827939109294114947140) (lf 16040943819) (lf 3342701))) (node (node (node (lf 9463472261) (lf 102266661453876) (lf 9463472261) (lf 9463472261)) (node (lf 16040419495) (lf 1044925280483147812) (lf 16040419495) (lf 16040419495)) (lf 1728659) (lf 139104664576181)) (node (node (lf 7453250302387237781643) (lf 138551887888456) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 4362543157) (lf 2056403) (lf 141304358904033)) (node (node (lf 117108257235077) (lf 129757338665068) (lf 117108257235077) (lf 117108257235077)) (lf 117111747322053) (lf 15638241477) (lf 3440961)) (node (node (lf 1315106070263562277) (lf 8560027915313891016712) (lf 1315106070263562277) (lf 1315106070263562277)) (lf 8707854109071898132620) (lf 16980517101) (lf 3473789))) (node (node (node (lf 10134560903) (lf 1671244) (lf 10134560903) (lf 10134560903)) (node (lf 1369155863667154984) (lf 15570108464) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 974937) (lf 17114783975)) (node (node (lf 43431850270727) (lf 131956428636256) (lf 43431850270727) (lf 43431850270727)) (lf 1531963) (lf 15101305037) (lf 3350935)) (node (node (lf 10330428896601853558792) (lf 1062972118746890278) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 15503794375) (lf 15638257863) (lf 3539277)) (node (node (lf 26940786663461) (lf 747674507178983436) (lf 26940786663461) (lf 26940786663461)) (lf 53331750412365) (lf 140203907735783) (lf 1179664))) (node (node (node (lf 79791760605864921497911300) (lf 109962437656616) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339638579237) (lf 17181425726) (lf 31339638579237) (lf 31339638579237)) (lf 2023575) (lf 16846250171)) (node (node (lf 79724190736521) (lf 1044957718224109576) (lf 79724190736521) (lf 79724190736521)) (lf 69823350956091) (lf 1585320401457348696) (lf 3375389)) (node (node (lf 119309428007049) (lf 1004407182856798264) (lf 119309428007049) (lf 119309428007049)) (lf 128107132035209) (lf 128108474212521) (lf 3440987)) (node (node (lf 57728185999369) (lf 104463537258516) (lf 57728185999369) (lf 57728185999369)) (lf 53331750363153) (lf 62129722695729) (lf 139647641436176)))) (node (node (node (node (lf 1138823) (lf 138548666662936) (lf 1138823) (lf 1138823)) (node (lf 11476967565) (lf 15570567272) (lf 11476967565) (lf 11476967565)) (lf 132505178546321) (lf 16577880243)) (node (node (lf 7379454317793767399558) (lf 116560715481146) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 134702591025301) (lf 614427) (lf 115457101795695841518534718)) (node (node (lf 7748434236364146507923) (lf 1004396185324437524) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 106115624272032) (lf 1990887) (lf 3162419)) (node (node (lf 156136825323532) (lf 1099008066416705644) (lf 156136825323532) (lf 156136825323532)) (lf 100344827939107644646129676) (lf 68727060930667) (lf 3408241))) (node (node (node (lf 10000375941) (lf 131953475846196) (lf 10000375941) (lf 10000375941)) (node (lf 12819161231) (lf 127554355527716) (lf 12819161231) (lf 12819161231)) (lf 102762974726248130400632900) (lf 139104664330421)) (node (node (lf 5167521805) (lf 113263388508236) (lf 5167521805) (lf 5167521805)) (lf 4362543129) (lf 9224371956932425629850) (lf 141304224686273)) (node (node (lf 954846693886673028) (lf 122606552743972) (lf 954846693886673028) (lf 954846693886673028)) (lf 125908377247941) (lf 15906676901) (lf 3547567)) (node (node (lf 15369314469) (lf 1153012773199069192) (lf 15369314469) (lf 15369314469)) (lf 100948774286038799349235726) (lf 15906676941) (lf 3383707))) (node (node (node (lf 11208351879) (lf 138552290541646) (lf 11208351879) (lf 11208351879)) (node (lf 3959857203) (lf 104465550524466) (lf 3959857203) (lf 3959857203)) (lf 581655) (lf 8389615675)) (node (node (lf 13892722831) (lf 139654083887216) (lf 13892722831) (lf 13892722831)) (lf 11585104751532957909018) (lf 16980353229) (lf 3178765)) (node (node (lf 10330573028832560988168) (lf 1004417077522071594) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1646665) (lf 16040911015) (lf 3375445)) (node (node (lf 31339370061863) (lf 1044912086343614476) (lf 31339370061863) (lf 31339370061863)) (lf 62127843434569) (lf 16175194319) (lf 8264898028930557345808))) (node (node (node (lf 110510650499207) (lf 113260972589096) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987412517) (lf 127557308317776) (lf 64324987412517) (lf 64324987412517)) (lf 5973385289) (lf 1711436586065756252)) (node (node (lf 88520417976457) (lf 140752454746120) (lf 88520417976457) (lf 88520417976457)) (lf 140200686117051) (lf 123709622460577) (lf 3490077)) (node (node (lf 7969822186296669536392) (lf 14966980688) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 8560262138234951729288) (lf 1049465172316979368) (lf 3375457)) (node (node (lf 128104447385737) (lf 11007164452) (lf 128104447385737) (lf 128104447385737)) (lf 123709085573325) (lf 13577312604388730732592) (lf 105563317338136)))) (node (node (node (node (lf 1089541) (lf 109962437656616) (lf 1089541) (lf 1089541)) (node (lf 11409850508) (lf 1044949473497514064) (lf 11409850508) (lf 11409850508)) (lf 8855378520966094717072) (lf 68727329415253)) (node (node (lf 2885787659) (lf 139650460008506) (lf 2885787659) (lf 2885787659)) (lf 1098979476296319124) (lf 1810643) (lf 9445881521099734106334)) (node (node (lf 3556974613) (lf 122606553661476) (lf 3556974613) (lf 3556974613)) (lf 140750441873568) (lf 7047258149) (lf 3359031)) (node (node (lf 123708011454609) (lf 630578717843881992) (lf 123708011454609) (lf 123708011454609)) (lf 114912724082829) (lf 132507057873101) (lf 3252619))) (node (node (node (lf 13221666949) (lf 1523770) (lf 13221666949) (lf 13221666949)) (node (lf 130854635782310) (lf 140748628820006) (lf 130854635782310) (lf 130854635782310)) (lf 9003002018649834406084) (lf 1135041812513849524)) (node (node (lf 13758472331) (lf 139651667968076) (lf 13758472331) (lf 13758472331)) (lf 35737953443865) (lf 794717) (lf 1157564759124345024)) (node (node (lf 1677910035) (lf 1044957720103157796) (lf 1677910035) (lf 1677910035)) (lf 1026932878649892996) (lf 1892455) (lf 3408201)) (node (node (lf 15369412773) (lf 140746615554056) (lf 15369412773) (lf 15369412773)) (lf 131405666967695) (lf 69826572574827) (lf 3506559))) (node (node (node (lf 7305658333200028598407) (lf 138554572243056) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 102816485367955) (lf 114361557975096) (lf 102816485367955) (lf 102816485367955)) (lf 1777863) (lf 17114833147)) (node (node (lf 1187857) (lf 122606285029384) (lf 1187857) (lf 1187857)) (lf 855786745484361882) (lf 778319) (lf 3522833)) (node (node (lf 101715094462613) (lf 1826864) (lf 101715094462613) (lf 101715094462613)) (lf 57729259970569) (lf 62129454227529) (lf 3490133)) (node (node (lf 31339370061861) (lf 738678309751390228) (lf 31339370061861) (lf 31339370061861)) (lf 62127843434513) (lf 17114718415) (lf 102264245534736))) (node (node (node (lf 84122371432581) (lf 138549740404776) (lf 84122371432581) (lf 84122371432581)) (node (lf 64325255864341) (lf 17181769832) (lf 64325255864341) (lf 64325255864341)) (lf 5973286937) (lf 139104664527069)) (node (node (lf 720655664502898824) (lf 1044957718492545036) (lf 720655664502898824) (lf 720655664502898824)) (lf 1581121) (lf 8302034753247350751392) (lf 3227941)) (node (node (lf 221203) (lf 16376291444) (lf 221203) (lf 221203)) (lf 13893214411) (lf 7315742763) (lf 3490145)) (node (node (lf 1044936279962468488) (lf 11141382182) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 114912858284177) (lf 141303419363561) (lf 138548666662936)))) (node (node (node (node (lf 2483134469) (lf 123156577386536) (lf 2483134469) (lf 2483134469)) (node (lf 129753781928076) (lf 747687701318516772) (lf 129753781928076) (lf 129753781928076)) (lf 942163) (lf 68727329169461)) (node (node (lf 9597722763) (lf 112163608428616) (lf 9597722763) (lf 9597722763)) (lf 4228276263) (lf 1827019) (lf 9408965512754617893054)) (node (node (lf 99516071190675) (lf 122608298491966) (lf 99516071190675) (lf 99516071190675)) (lf 42336097181701) (lf 7852564517) (lf 3506491)) (node (node (lf 123158188531856) (lf 1044923083607834632) (lf 123158188531856) (lf 123158188531856)) (lf 130305886822541) (lf 139104396091621) (lf 3375485))) (node (node (node (lf 1006706695) (lf 139650862661696) (lf 1006706695) (lf 1006706695)) (node (lf 62126769446953) (lf 1153022671085568042) (lf 62126769446953) (lf 62126769446953)) (lf 9003002017000365523092) (lf 8523800679)) (node (node (lf 13758472325) (lf 139651802185806) (lf 13758472325) (lf 13758472325)) (lf 106115288604825) (lf 8389369933) (lf 3162371)) (node (node (lf 10268893331) (lf 14966636582) (lf 10268893331) (lf 10268893331)) (lf 5302198343) (lf 7449927719) (lf 3375437)) (node (node (lf 15503532199) (lf 127552476479496) (lf 15503532199) (lf 15503532199)) (lf 8781650092566125297806) (lf 13503584177088541573222) (lf 98965710602256))) (node (node (node (lf 22541666230281) (lf 139654889193596) (lf 22541666230281) (lf 22541666230281)) (node (lf 133053390684339) (lf 8707800052675719594040) (lf 133053390684339) (lf 133053390684339)) (lf 2023647) (lf 17114816755)) (node (node (lf 26939175837705) (lf 122604673695752) (lf 26939175837705) (lf 26939175837705)) (lf 1126002723126591642) (lf 2089183) (lf 3375385)) (node (node (lf 101715631349909) (lf 127558314950704) (lf 101715631349909) (lf 101715631349909)) (lf 99135754527527676485861384) (lf 132506789404841) (lf 3473751)) (node (node (lf 57727112224777) (lf 9002812830075578630164) (lf 57727112224777) (lf 57727112224777)) (lf 62128917192781) (lf 62129856946225) (lf 7600977371862391160848))) (node (node (node (lf 92919001391241) (lf 112162266251316) (lf 92919001391241) (lf 92919001391241)) (lf 101716973740197) (lf 15101272265) (lf 1153060609606910172)) (node (node (lf 936836693155217544) (lf 122605076348942) (lf 936836693155217544) (lf 936836693155217544)) (lf 175926223028280) (lf 843877) (lf 3162407)) (node (node (lf 12550627467) (lf 1044957721847988286) (lf 12550627467) (lf 12550627467)) (lf 1679437) (lf 16846266603) (lf 3228003)) (node (node (lf 163834346430474) (lf 127554087092272) (lf 163834346430474) (lf 163834346430474)) (lf 123709085556937) (lf 1153054011731837160) (lf 102264782405656))))))
set_option maxRecDepth 524288 in
private def p18936 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x11f45b74431883a10c25e9c41103312f4625e8bcf82322c1a5e6cafd0e492f2e2be8b8a8da71ce43cc86d297930cfc1ae4ba389822e8a5e3c193156d2f1608d81889603046c58046c5800e1db43624bc3855a0c0a5dac65d17692dbe3178b6e8877108c266843a9783020420780fc976b0bcc5da4bbf883a044421946e98ee21e8c374818a8eaf044405481868e931de43ab46d78e5e1b5a0a8c7af0e91051e0a88449028d2ef63568b88976b137c5da4bbb8922121c0c44bb984e206225dbc14b16aa1c9a5a1c42316852bd62118af4976b1a842e6869a8f231e4c3c84bb3899e169433c4bb182762d6221bc32b086d1c3e21184cd0c5e1c3a5bec47116f92dbe21184cd16dd1dde3bb87790e560c125d7c42316dd2eb658887249757130c08b8b67155302440a546e3898202bc3718aa9030d2c6626c8b18975304ac0918014974f05ec5b34ba5899a1a025d1c0af030d2e861bb84ae973f173435e4b7989aa12d43268b78973b1bbc3bc87a8973711f40b64b8589be1a945c24b998936127416d4b9795f60c025cac11103112e4e0408ab096ef136c3598b76972301dc0358014971f1abc18b47198e321c763d1871c8e2f1ebc38b4b8d8ba22e2a3adc7af0eb6114a5c5c6450c8e144a21dc47d08752e2626d840b08fe13d2396c72f0e592e1e3da874d8f261d32542ca85091e062a5c2c6570d312e0e030814e970318bc266867c96ff090c1824b7d8232052a5bdc2bb062d2de63448b2709cd2dde20884fa96eb0b9417f4b718d622dc25b9c6a316e3132427c4b6f825210ea271c47307ca138a5b6c6590cf92dae1fe83c096d3131c20284f496cf045c0c44b6580c205222cac5950cb619e25b1c47307ce13925b0c0cf15392d7e3d787ad163d2c6e25b8b1a95d7108c5754b5d898e101c27b4b5b895a19f25acc4b708ea2c6c0a58b578ee62d563cc86e296a7193458b4b5189922d3e32e867c962f0ba458b8b1e95f72bec3d64b4d8e460bf25a5c6610cbe144a5a4c4250cbe184a5a3c423099610ea5a2c42308752d0e19384369683108c21b4b3f8ef21dda12ec10b04b92cf609d814a967705ec0c44b398312024657e86e0811f023c0048090966f17442ea8512966b173434b4b01883a2c02599c64f0cdd2cc61278a4e8b87170c2e38512961713645854b2f89862c52596c24f02e52c1e238841d160d2cae43d8b2985fe1ddc3bc872a964f1dbc592c7af0f592c8e26785a50cfd2c863268b1f89b219041748688963b08342894b1b88ea139a58cc689162f1eb43d7872305fd2c2e25a8af916161e8422387a30ee2139a58ac64105d22c2a589c34506e12c463d187a0961f1e943a984328ea30d7c39bc7510f461cda3a9c7990ea52c3620e846d08662abc43d4b0b89b2193457c868916131e843d187b0960f10cc0a58b058ea21e8c3704b0385e61a62580c4330ea61e64375818895ff19bc2738aa395461e8257ec7a30dd12bee3d7872295f319343374ac389b62b0a57bc02503512bd626583270871154e2a9855108d101562a9805495e7146c2c94af1840a144a577c5250ad91e1e12287870de91c1629886348dff15ec57644ff80861bfc0dd84ff0a06069c5748aec8dff1bfc380879b0f3a1bcc38281a70a022bb2277c45708b213ba576c09903fd2bae262843a95d31c0c3794ae785062b9630682608e671db43994ae395961bca570c34900292b7e23d846895bb148c2b64adb8a2616642b6405580aa070a559c03715652b660bf817d00292b5e267867c8d7f1afc0034ad581b20912569c17d05b52b461cf833a959f147421683248e1f11ec21d46e58f361c3a364c14f0d071b24372467b8cf6126c341405180a211a2566c05508d11e1e3ce870a8d8f1b1c3c34acb8f361bfa564c0390a6a06e22c0c5430ad90ee602883b90a9a0d322bfc5b30afe16042574ac78dfe1e6c3844ac58f3a1c12367c7030d9d1dfe01c8535066d1c4601c853506711c0e3cd870287531e7438843a5875212641d246d18eda1b4237bc7970ded1b0e361877f0a091e16381879b0f092b0e262847909ed2b0602181ba957f149c2b547e38a5a19e23efc60d050e18e23edc7db157e1f7c1ed83c50fc51f6e56087df0fba0f243ed4ac1958222741e588a295830f8c1eb8898957f0fa41ee83d111591f7e3ef87e1079e1f6255ec0410a7606ea55dc1f703e214a42b540a5814a12ba55cc60d0a4a18ca277c4db09e213bc34b84a9077515ce2b988428e771e4c39d4ab789b611fc20684f68ae720842ac88548ae315cc2838570956b136c211847908d1269e0e981c7134d2a5626d83ef06ee0ef2333c4dd1529199616f83738cce1994289436d86e6115c1b64ab3886a14c419d45858b0e16142574ab1890605c2557c771155b1e8c3a84aab8ea62aa63cc86ea954f12dc0c384e5154b1ba4551c7a30ee12a861ba8388953f0af4094816e953b13741a2837707da0ef254dc20104712a6632e8a9784020b7254ac34507812a4e331869a9523136c1ff84c709e92a3e32e868085b30afc410417382f60b3a0b4c17308b605a216bc2d9095a0b5a546c5250ad52a2e2cd85ad0a252a2615382e5049e0a82543c24f04f921ee26a846d0962139a400c801055e0aac43d480190020a9c3fe4a8589660f841c44a8389aa0fac23a84ea950311d42714a7f8216098253ec02f0181) (ReplayFast.packedGroup 6 0x1ea265cc2f1062932de330869e996b15a4207836c9967169c110414385d620da083c107028532c62878638995f169c10c4cad806e0cea540c061150132ae09d87f49953151c2a284688ea30f6c3a848c1901211d44604ca78e820e32642c525190928ce53d8a5304de28ca38ac71509c931fe42d87f518fe2142652c3091429328e18d843097d72fac57c4c7f897631fa650c3f909f5327e1768a96993b080410b4c9b84020b7a64cc47f09f1325e09d8c95849e0bac320871997aa1c641504ac5958a1c2a649c17b0986062a648c3eb09d12eae1558baa8f17045c3c547858c5a19ea2c9c5770a32164c3c281fe8f5b05ec0c5471f8e0607fa0a5c11702951c563d6876e826b1bbc38f4131826a0034098427d88661d6438a827c991f0f840578788991b04ec645c1190f151b1636286fb035131fe09d861f18fd322609d878a980f185460345b78d8a16da643c2ef06213216291867a8ecb193458745b78b6e1d92641caa5163518161fc85cf0c0932062e6869a98ff0aac5834c7d893213d263dc2590a25052e155814a98f3173434e4c778d520bbc63ac5cd152531ce176831098e312c42724c6f8b960eea636c61f166529a618d8a6898d715842b3851298d306f40f84c678a5618e2632c5890a25318e02f89a698c314b419b4c5f82a20eba1a6c34d08d1317608d89ea98b7187c08d89e898b30d2c0698a9498af14945468c558a1e18d2629cb3f09cd3146331869e989f0d141dd4c0d95fa2c446064c4d891a0e32625c7a918932cfc2744c4788b2119c0b54c458b4a10243034c43867e2c32607c4b108da0f6418d8c0e982330442194c41867214b41d3477d8b9e1df261fc07f02d1115e22b846502dd1e6e2dc879a987b15a4207836d03f200dc29ac53506752ae61498ab9053930ee3a68774987301240f94c378e9a1ed43464751863612e43a88430986b00cc19b4c338c2229fa5c3c3ad170e1a1a5b3cb67086530c618c8111087130be227814e985b0224615c011025930a63318698977f18545df4c278c9a1a1a612c3a100660ce20c3c4c115fa1d040c38c23891e0e2239dcb05028d082e10582dc88a7114c39d835c8f3b11e43ce4c218052022260fc013025930762928a8d0a1e18ca39bc737085d2bee30a8afa98370d141de4c1986f60e8a60bc33f075d3056016833497fb2d0c1938bfc9827033c07e4aaf955e10ba593cb2709cd3046556877109cd1d5618d8431070e1d0c3aa4c0f88622ab43b884e497cf12e418d8be7086130365dd866e8c7714c419b43b381860cfc1d946378c76142c31b4c0b89ca2abc2194c09887e1dfc14e4c078b1a19ea600c6c50ec92fd6293833696ef17741d64b6b89862cca5b3cb05029117ae2c885ea96c7195c34c4b598cae1a5a586c37507591e0657e878096030e1c246867095ef00dc19b4abd8b720eb2553c52706652a7e0888b46934f0ac460047af805200b421c47a3822210f23cec4c509e91e6e32086868f3318542c6866a8f2f11f45fa4793897a2c023c5c4d516b11e2626a8aa68f0712c4586478189862d9a3bec4dd16d51de626a8b628edb148457b476b83a2269a3b4c1d515791cbe23e8a9e89d7135427543af89ae0eba219c41d086510be20e842e89d31354274468989b21a22345c4d90d151a1e26c86868d1f136434743b389ae0eca1d6c4d707590ec626b83b08e2b1cbc38a47618ef21d82377c7790ddd001e3cb80068db71e5c36d46f58f3a1bd23a1c7930e851b563c986d48d831e6436047138f321c4a3aec7a30eb91d063d187408ebf1ebc3af41058f5e041238dc7af0e351c8639087828e6b1c8439a46cb8eda1b2a36ec78b0db914163cd85048d7f1e6c35f47678f361e22282c77d0a091d963c0850489271dac24947638ece124a3b0c76909251d7e3b184928ebb1d9424944538ebe114a36cc76108a51b063ae8452820b1b6408240078d82001a271c4d509c5139626a84e4968711ec2658b428d1b13643464437899a10da5aec4db16b92dce0cb8b7696e3137c5b94acf89b62dc2011c023159d1f7e29987de9527137c5494613884a184a087c427021d13ee26d84fa89f3136c27c44f789b613da27ac4db09e910fe211843e8873108c21c443d884610f21dec4dd077913f626d84fc877f13741df43bb89ba0eea1e0c4dd07811a7e26f869e8d2f137c34b469b89be1a6a34cc4df0d311a7626f869c97e711fc5f94b498c8a2d22548c47f1521301609f816a98070dd41c34c0182762a0623a84d5029e2d5c5404bff86ee0e9a5fec67507492fee287856c886f108c315843697f315142b74bf784ee09e45164bf582da05c40908b90961f187c5874bf389b6131c1ff84f697e304645d8c4d505622ec25f7c4c316752fb63d487458ef21d12587c41d09862c3a5f5c7490f512da626d8b6897d31934261866e95ff135457f4b0f8cde046c5874b0389be198c5814be78e6e0d6258dc4d51635139e26a84e696732ce40a347a18f461e843374be5897a046459d4be38222051a57dc11116890bf657d82fc8cb7196c32c851297c3127425686808e731e6439c4bdf96ae051a5eec77b16761bc639786f0977b13245de4b358d42195c59a47ad8f5e13643d68688966b137c59a4bd989aa2f6458d4bdb8b4a19ea5ecc76f0f5e1eb45ebc65509b20bac320868897ab19541758b2c96df)) (q (ReplayFast.packedGroup 6 0xce619c8988903f19d435a481d89be136c35a481b8de62b2c1148223045623fc49d89611033010c29f433991d224544c78983086a0ce23e8c53f127d17c62a184dd09be15f42f885d88a7f14fc0dd47cf8b3a144a3e6c5a70d751f2e49980198032083c47a40238a7e177c0114019803223d2374c4dd09b621b41e588688133137426d87cd0f9e1f2c1e985a90fa100664ab891d0356006404c86e909ba206c3de80f3017a03a440c83c712091ba60d584db103d0e0e2368c70813308540d584a30942137c26d849508aa209440f809910260b7c16e8285050e0b8c3408b45070502660d584db103e137440d83d50dd100664a5891d0356128c250801901de026406e881d193e204c374c4db103e05ec25b86e909d1207648e86cd89b6067a1c1c81d104619042368b788133085426d8383033d006648e894b00320bdc04c8215035606dc1c180db11d215dc0ff87030e12091c2ed85df0bce23ac2c088e687070bdc04c86cd0aee25ca00cc4db033e08540d581b7036a136c24a845501ae03cc05e819d10ca0a341458b45067625cc470896f12f225b4488803f07060062432c45d08c211540b78129195a0dac4b988e112de25b41aa838310c9287e02280d48f97137426d87cf0f9a0f1c3e546cd8d9a09124b4c01f034907760ee896912aa076c49844f9890213e2139c2731461077650f895f03ba24ba50fc1d703c624da0aac155020d287629c81a88e6b025c39a41a98a2e202400f81a894370d8c3bf47358af60924366cac503fd008e1248ac70375006600c83550046019c39a86cc94070aac64b49d98902064c5ae48ad83220c3a451c02701ce34421e6c8a3113a0f34456489987be226244dc3c9079e226a44cc3d307ca2262451c3c707b2228a4d5c57d0b650ce61b28527005a0ce23dac473079a13923a6c4731a0d0eb61e985b90e9a1a1c223844d09ca30ec1d6474d8f6a1edc3a68b3f075a111427249a38b722af43208c36934311f403b812702d51f4e25b8b2909cd1c5623983e50e291e26016852706ca0cda31cca1d1406179c50d45ab8b560aa415587fa8b571ff415888608a632e1432386450d4a195c34d831506222f2c0a18d1d19ca16ac2e685d719fe132429886390f12104c3e9862d18ce1f6c53747d38d4a2e1432286471a551e2623184590f1114c629685310cf51e261b7836901ea106231cc6a506220c5467f84c90cae33942d58b851796050c31c89d91342319c1618163039a21843e9886b10e61e2443849a18d4a33945c286470c8a18b469541cd839a076c0e981e5134107364d181df039a26aa4d1ca1f1345347664285c31a3918e632386450c7234ae545867a8c7314cc14686389797195c35284cd17022f2a2d5c4cf0b5619fa694c29d0216098a672cb850d4a195c67249d98d4a195c34d85d1170a191c32286a50cae1a6c5c58a8b0cf614cc4ec4d27801200440974d258be22b72691c2b90621302e2368c0a9a4302bc0724d1f87de13d2567c195159d1e2608d87889a3b32142b64c67862a0c440c8814305852f2e5c284590d4a195c34d8c670cfe1f8c5e54d1b9a160b0a3f1c4cd0c561f8c5a0479382f61e4a50fc1d5143d336666c88309a3322141278890955304ec23a8aa8891300bc099418f898a11e427c4185830a12240c74d178a8a192234ec69b0d3a191c5a54d1589661392689c0331a23027c0604a858ee21d0457e84b71509343e05180c09a1b00d421f4d0b857220c2684c035007210e2653cca70ee1341e25a84e49a0b12341d64d0388f2131467c860d14fe33ea680c52b0c6933de5a08cf7168933fe1868b850cae19143238cfd951619fa67dc6350a6210e267ccb451682042c67bc037025933d624d849d05b933ce100821899e3103c2b4837095eb11ec57a4cef805e00cc21c4c3385ba30cc16b4ced97161a72675c0c90196005203cc07900da0052674cb4b19cf1a64672cb8d0d352a061f38a809013156c39086fc8287202415f82b902861ff2671c6550e29050e0a188090572338c442445b88b611941b74ce390120ae46714bb3874212a45d94ce38276220c1528c8a877b0d2c06683bc905720ac1e3882c99c300341304cb5810632d2652c3071949337e3578b2299bb19045bc4cdb8c3e1e0a608c4b118213366127883699af103c07f4cd584020872404ccd3057e20240a182a51912214a669c2bf0fe9301e17588108f1311b425e83e1015e13943c48771091e1d04556838d180e10ca5d3c13b0f152aa608b84b715522e9a668c3b70831333e01380c087630dd41d849d9844e08620a1c2bf05720a944ec8307061a050a666c5a70cfd330e10082d6997716e43464c7f85ae2c1e0be8260828720c44048c7f0992319c3fa813b160e197442884bd16fa1b8457e8ba70286225a583c13b0cfa185442884bd160d319e5c286570c8a19f4633867e98ff31fc404c117023620224ecccbb057e0ae43fa8cc31106045c4ec4cc3823227625bbc61104c12af61ed8375067e2af23aac3db06ea2ddc3aa4719898e330a0a1c6410276050c41b824f0e312f565ea871d0f622f5a665c3fb09f533261768314998f17342ff4cc588fe103427e445389ae0cfc2294bcf897a04ec5e74cc3880e13ea65fc591197d330605784c1031532fe3278670881711fc20584fc997b0df42574cbb857e0ae409847618ec2) (ReplayFast.packedGroup 6 0x7ac2fc8067007e23fc46980df048900fe26d803f0335019e0f581bd08c211540b7811f024a005201fc0950152137426d80d701f2091405888df06fe00fc033834f0825006e0f985f10475005e00080a9002e006c10b809b0402010204dc017000202a4132821712d608ac1148975126624040d0896901332b8c40c4069837a005200dc0010152005c48e86cd01ae099400d896312721e1c4b4404185d2137c01ec2e510750096497895d12be256c1a98a1c8037137c26d86b919661aea00bc4a30942005c00d827f1935006e00b81b5000202a425184a1004a0b7c1428257123a128c24f84db08c211540ce819f003605bc07680a70029009610080168037136c2308455033a067c035816e803303b45c88203014d005e0d5801709be0bd44b540179026205426f82e71049001617588348007010429f40018f96006413289570002000c00d81a50de61bd4565870b002e009411088f90be2001447b402580321f2c4ab80010006099400d81a50de62b2c37a870b002e084c26f84db007a091412482f70bb6009435d8992807b036c480822d12e9005e02c8219042e01a44ba85f103ea00f400b80db120e1da447e40178afa17c426e84df09b609242ed85d90a6e005c3b485e912860e7448c80f3083100f62f8805909ba117426d8455013609242ed803d017a03a407583711246226444d886c807b026401e409b81ae038c01e85f512dd00f626e809f01aa00f42be84df09b6176429b81bb12860e74668406980d208c44ba406992ea137426f857d0a9e17642ed85f50492036c0718904800700044ab87cb003209940018219042e01a44ba409389ba026a034c0690be225c2034c8e10a2e069c37a870b09ba01a406e80930137027c04d40dd89ba136c1ce85f501e21062049c517034e1bd43858093049217a44a7890509fe250a034c57d09ba137c118854f0bb2176c2fa80930491000e00087cb04ca000c10988f90be223dc28b81a70de62b2c002c005044e23ca002c53b0376010c11688f0800700044ab87cb04ca001437a870b000500160d3851b12e5000e00180d7000a0922001c003000a091a012c5db09ba137c2c482270bb208b429b8543002e179c4848ac1128d005e4a28ac1120d00162ed84dd09be25cc4ba85e70b1217642a189708007000c4ba822b12d5000e17b84db002e01a4470400192ae1f2c13284dd11ea0ce400082130146000c002802501aa0114470402584ca1f2c4ab88f5067200041098003000a009412382f709b6037447081a1002e01a6034891c804b177c01288e8834324fc111896a800b035c00282490bbe23a206ec9731202146c40c8ae3034d024e48080dd12dd01a60b181a0800b035c07880050491009626e84db0bb6177c2f1800508360d9c4c4401785f22592001c21304ca0ce400180050492038c4b740058bca177c4c3400384ca006c0d286fd0d8e1bec36587330146084c19c8003069e001400b80d701d6092403385df007e242200bc265003606943798acb09ba136c20c85db0492036c48080d5044a00f43e84005803613741bf80bd0736001412480670bbe00f401f8016800b006c26e84db01b600140cf819b05ee051412380690bbe00f400bc0d51211001649389210a360c82001c4dd09b6000c1bf80bd0836176c12382f7033e249c2ba8af28007137426d841503fa104a000c2650f96255c47a83390032086400286f30df62b2c38187670e661b2c000896d0a42009400b809300060d544b7839d0591000e26e832106fe0b2400180d701b6038c482809f01aa00f4027853f1285000e12480670bca000c4a7857b03fd0b2626e84db08260c8c0fec5db01ae0922049c05909ba117426d8455069e0dac1b7839d0bf6106406b80f301d6019c01f88fa802f25b401285210b1a0ce400b82c906420da42f281fd073a02f404943698592137426d824901ae0c8c04983d107ce22e42d488aa8647137426d839d0829024e26e80928593137426d837f03fa092406b84150592024e4a788e50af61bfc0ff89050126287a164c4dd09b60f841e583dd114107f626e84db0bb61794209894f11ca15ec37f81ff120a024c04dc0e7143d005e4b6834f06460c8420e84b906fe134c4a5857b0dfe07f40ff8003013a026c29f80170bca0e3439f875f059225ac480822f127d005e269845d08aa092428083c3002e0da2280c38d0e7e05443af86550b8216fc29e83ae802f137426d83e107961ba42b488b8800300141328033073e14b419b834f0a3e156c000400584ca069400b81a6800314b4019839f066e14542bd8ad104ca136c37986f90e061b740ff80930002001428081290182035c122824905ee17940ce89250f120d84472451f84ca0d3c2ad85150af6006c28f8ae9034914564a886f70a29156e28b85e30a7220240d3451f869e099400d81a50df61bf436587210a3e145c2f185390ab5147e28f89510def0d844a785e501c6092228fc34f006607fc049800300ce035c060400580660e7c56883370852001428ac8dd06ca2542002c4db03fe024c002811d028a030406b824505ee00860ce891c802f147c28b85210a2a005c00d802112da0e7c19b85011566262c3c488ec8a0323541b2891286731c3438486f70e061db40d281a70002006c01085150a02145c28f851b0672084c0ff894d121e254c1cf84351959))) (q (q (ReplayFast.packedGroup 6 0x105605980b900290f7623e81211809043e12b810e87a3274421689c4821f04fc08740578282015a1e6c5f9042a07e21e0c3fd18250eae1b8836b0a4e0cea1cec2f316062e7c6284369883a12e43ae43538e6e0d621a7c29d052618341314339828201cc0b54323819e0fdc60d43218c8a0982166c47f07ea13da165c0cf0bae0f02164c4b919450b1625f8cbe829704ec0a5427788de1d42076c2b901d909ce2588c0a849309dc139410588420412123c5431a4909162638d1e82ab011c0aa40d988f20362116c481159d089e23d843683ff19745c041fd84b22d220fac5b91a0a1a2a0f5c6a9062107762118ade8043008414e41a387c20e440d1838283af190434441cf8caa0eb20e6c6b1031d0726178853083830bb418741bb88f213145a041a9895a19fa0d3c675043103d60e680f50ed628840ec89ac834b197433f41a38e861dd20d0c08109060daa0b1c3c514d103e62d3867a81eb07344da8a27039628d2076c1ab03f1038e19f84c108ee0c6c08c843117ce1d3c0a8875481b7080410c828705ad03662628438819308040db8216814f0b3424882ca812b19b42438672812712045b8403f85c63372016c29d0a560086149860d0c65007e019852d15a1006e0368c68803317242e28512802f1b6c38340058946128454b40018002001400d801700320a344ab80d9061a23bc0ec89388033255c00b800500360aec00081c509b6006401082170442007c0168223044a008c2a485230ada0c542fd80f90335008600c8017000a006c00084a30942117c230849508aa06d40db827f0516184c0878b4511c207440f2893f12e200842a4821d038a137422e84db08aa070c02785130b3215f42ce8add04720cec183836f01ee104c3ed89bd03ca2612010c2050406026c2894019802e006c0008021007e06dc13f820f11c2079400c81d1127d006622f84a10c2600040e289710a9215b400c8512807f24cc0ec88e08043005c00d8001038a128422f849508aa085400f802d0a92148c0e1856d001200842cc85a90a260cec3098281168900b601688e703b224da016c1db007d008e2a48098802f255c4be80170cd200040e280050036008c04a84a308c20c2440e80930bee06d413f828b046e08ec0878203008a005200bc001038a001400d8023012a029c00b84a1092a0324184830d005a1a0406d8916805b001425084a3193e00b448f40c9800a006c00b84a10946327c24a867d005a24ac18389808047032400d802300090326053800112e2074c002801b057600040e284a308c224cc49f81b504fe0a2c024810f03860324101809a81bb153c0e140c98092070c043854f0136032411c40a78002001400d81a301c60c3406e4017803600040e2828d12ae005c4998095014d038e0e28917038e076c48c80951249024e04a85f90bee0884049823a81bb071449c81c703b6252404a898c81b708442f88236813317e456e401b80360002016c83909be0bac42f401b838a255c4b281e303c2073c4b888e1012a24fa00cc4a1093e17142c54005923a006400284df00360bd44ac401b813200640028001038a128422f84df01b6006c0b182f5005a238c2a481d9038624d402781b704fe0a342b686130a2608142e2823881b7026400c800509be0bd4000894103a2238c0b1801a81330064002800101b6071426f82f512b2259c0e781e10131036e4ab896503c625c206cc8d703b2245a04dc1c1002901062a481c28043117422a85490bf60dac2b7401989b6008402084a10946080416f825709b6118422a809b050a05b40b78019033d026e25084a304020b7c12c8001038a077410c809b0a46152456d40418946128410082df0002137c26d828304fe036402086b912c624ac49c816303b223ba06cc1c50589029e0ed8970800b128c25082e3152e0012020c4a109be136c24a867d0f9a1a0200cc4a3093e03bc00c400589be0104002883e8137026c4aa892f039224ea04dc09b125a075c49e409b839e071c49840999282238c04ac54900cf01240e140438aee07fa01fc1e511b100b647181e512fd009600f893b11be072c497401f803e071c0e888d8803f236c0ec892c8037136c0ce40179266255c0e3893e8003007c00080a9002e006c10b81ab0942128c64f802512d5007e00b897d0616247200dc01b002e007c4b58023860e0c24495401f8036080c00b800104ca008c00f892f12b2206c4b4401f85ee099401f801f005900fe26e893512d21bd43858ad5048a240c06b80df01aa0114471401f85ee08a4111822b0616007a016c30f122e08a4111822b12d223ec48c80991251008e00d801705ee0004108896b0452088c115802d0616246c47d8927123224a406c8043004500b64b1801f932624344a48819158e2b5200dc01b09be007c00b84a10946327c00d8812804b137c409801f85d6209200dc2e30406005c0d582b9061e007c00d8932803f137411281f101da287a00dc265000225a437a870b0df61b4400f801705720c3c69181ab0152088410182f709be136c00d8227007e07e40338ad512c2257c012809502ba207c14e402592be14e42ed85a90b4617f40d48025069e00b419b4095812a137426d809b01620dfc0cd808301ea25742f083cd075622e204dc4db01ae066a033c8ff120e242c2f18246807f09944b486f50e161bec36586d1003e) (ReplayFast.packedGroup 6 0x33aa22dcac9037214a41b7432d8102120c19689a1024e10f436d845a930702040c880f707ba05a40938cea930302040c880f707ba133401d8cea890b009424280f492ff0204241836b06de103c075856d0a92015a4bec375078e164465384e88dd31ba410e4979954a2fba4bac52903711d46306825e85230a443a8497392e608a410b4973806a1ba4114821c92a70f544a9435d8892113c1ae497188fa2eba4b7c62f17b5099e5288a3104ce296a4b6c47d099633ec5a3496b8d56063a4b4c28d0bc9259e4f989d7085a27c22a9c5530699259632b84c90d4619f24b0c2f710010a8e32082a292bf00642ff495d89660f842744679899a195c33c44ff821204b2042c08509fd1cd668d82c0856f2c6c3bd872d0ee22bf43b78b250e3612dc23a865505ce05ec34582d10fa60c040c582b70e69256e359871892b3003400482610a1e070a4abc2e9172e2c824aac2430eee324217dc2a705f5254e25a84e892770bc449d442f88da10ba1b8c40f06e10b2623782c88673120c19c4069821601a24a8c13b1755253e2388b6681c70f240714589896a162444c494d8c3e223a4a5c2a705fd234e469877a92930bcc62847a18f421c924a3c64d054e2c5a4a2c21d0dd2085a4a1c64d0ce1250632e8cde884b109c2128260877f175c1df493f8a0a18820fac68d089a07d2462c4b5096223120d9c2b9036524d602f8934927b0fac631493b8d52320249ccc490f6d24de03289a6926b0ac40a7493384021c2a47ec3f711f915762b1855c9263120c22d816e8ebb2ae40fc455d8aba144a1f9c75d0edd0efe06783f306ee0efa497c5b10d0124b65518670885f12c4217492b837a015a26ec4dd17410cc6198843883d7342c0f549298bae0fb61bb83ed189d249e1798ce687e30ddc1f88c6e924b03cc3034923868a1df23dacc3b0f69237e15e88de92432b641058014923f195c3508b22923b0464219491b968a10fc23d877e867714b419d49199632245e48382fe922b08a40738216922702f461a44eb87ca13aa488c31b141518ee21c863b1689243e629872a921b133c05e85b1074d043e08f810e9217080411a403b8906049c01d4909972a2d121d7c0f701fe030c1e183ae920f1c9457e8bba920b1324356841109f5240e317881a920306d410b48ff8d76285217cc2f913f523f61a282ca9157100c45548fb8c5e2e923bec0cf0ef923e62d4822091ef08e402781c291eb14b42958b4091e700bc097431f863e3002478c1ab19e50dc623184590ad20dc2477cb9d0ce123b620a821691d7185421e48e980fe03fa473cceb01ed239620183270745238e1808bcd031517e60d5820103e617e410c410f82fa043a470cc410745237e03d812502d123762038ac28a0b14143ca48db849a0b3a46cc06b082a03ea46bc40907492356179883e874f0ddc1f983a691a71cb4180469784860c022e5c2f3198513be67780c087f30e1c3ed866a80770cb43d78cef1a1200ea1ddc4ef0b960fe424c849b0776118c34b44ad8b22130c05783e303161bb437887430f5612b245cc3c5188501be193847b15c201bc1b548ab817a03fa280c64f0a0219ba450c3ef09ed226e19781ba86f30de4106858a913312d42734381870219c2382c4390e0a2d12436c4bf160121a65ce818a90cb08fc182485f88221a9c27e483f840233d20eec14103b90cce296833290770d141fb83aa906b18b43138512904b1ab41fc879c904711fc1fa84f4903f0f2c55048198632016440c438f8fb60e3a40ec6a705e631d240dc47915d5206623f834507ea0daa40ac1b70431204e06a823490131ab466646d78dae1d1a3eec6a718f113be35385cb07f2328427784f4877b0fec1de47db863218540dd47d187f62b0a3e6c37506d11c060d58cb287531c041d482548f9718b43138b368f1f18ac5a2437181060dc2225c37502a21d7c2258b0c8f1303fc1db80f68f0f00c42f2476d8aa6070a286c5070a191dae654856a8ed3088c0f947678102335a3aecb250d1914d601c85348eab0a2c3a8c03503711cde1fb8c128e6706ac14e47219a520a52386c53f00ea07e2242cca915b90cde1b187af066d07761a481dc872307e463586fe87170e2c24283908e1706ac10b45bf8d4a16fa37fc1f903e2152454646fd849a0b4a37dc317061e0bbc35a46f98356088237bc36117e91bd6085828104c11bce08582da8dd314bc0dc46dd8b0616ca36dc52518aa15b2368c5230ad6143628685b28d9b1acc18b46cb8cce3402363c045010d18ce28485110c65178633385e08ce7183428f466d8a5614b421f46678a1614442d9463586920dc22fec3c71a2917de0418c3c819b033407e45f5819e199a2f8c58d0439179629981b88bc314ac31945c18c2a093414b45bf8cae19fa2ccc201046d14fe29f81f88b132a8c599457b8c6e278a2b2c5990a25156e07681ab0a7f30e404443138d520bbc189453b85e20c4229cc6a9190d14de1ec831b155e1392290c24701e9147e29986348a3726ac65b85b2814b137c33180a505b9145e5a2847b181114561ec87dc836706cc14e403d85d200f2280cbad060113fe23f83f51625134e50484f314c510de21b8a04895b1184338445588aa281a251c78d0f1e2c943a0868908c3121c626445f8b22025222aca6109e6297a21bca5709e6297220dc6a316c510662af85651695)) (q (ReplayFast.packedGroup 6 0x12341c74689897a247233bc4c508f20fd4166830d09e90c9605586bf0e620c92336c00f018113ee35884fa8ccb1304057881e8b17133425745878dce2bf459287710d12111c27344038b1a250a1d1c2d705ba05f4572437d8b1a23ba194c5d70d3504260d586fe8177162c41a40b58b0e0df2037c0bb095612742018af511ca00ec08484ff016a01bc5d440bb89561274201832901760e8a148c5330521140e56587031582140c57646138a4616ca2fbc4cb064e0e822d0c42514fe1844257459f97be139a0fbc1f903ee06c40de89208b072ca458d456388ea2c6c3b9854d96aa052a050c0a1018114a64a688948a3720c4284c85b0c3e2142282c8cd110e187c46143b58b0a0ed41be427780ca09da137c50513c109ae137826b04ea28aa137ca2d04de2932282cbf714b513f6177853089a32b64105434d8b3e1e12035c06b0102056c1a64485897a2f12232c4cf0b622a3a226c151164a2c34226868688bb0bb4691407b80f6117202bc071037a015c11d854d1575117609281b10eb9116e26388a0884f0c344fd440b8d66102a1fbcb09058905ce327817287bb243c18043b185661414311429996d60444126861505310dae326836a875b0acc08b83a58c820ba448c43838caa0daa1b7c1fb04350dae1578b1686cb168428940b7816e02fc00a42f994120be450243498cda10fc5a2839f08f630d219ec48109f9070e2d483a480a701540e1805308d10ce61768cc284f30d9416c426d93de27ec0e389f6823b04744ed8a3104e228aa08ec11d13ba09bc4f4411d84f209b45284087801e002c043410182020472196c2af16790b66293856e8513103423f84f4845f11dc5c1407389062b8400a807306d5089e0ca84f8841f1cec164403b8102120c265832715ea100c01d836b02422b8405a8c188397072c0ec8a36834f0d1c1b740cd851229fa01ac035193901a603480cd057620c2066c19100d2083c04088ab019a009405c82d905760afc42980810906136c116840d0c6e0eac232834910a2216c30f81a6841f02040c880ff081a009442941a792ee270452481e503a229d451e8ca903850606084818080d306440408ab102d204fc0a08069082a03dc675812512e622b204cc50d15b901a60668099032202045588141027e1052012c0cd0322020445584e1004a050c5588169027e17dc10780b9016604cc18b81ab061e07c4178806904461ad40d38294841f009406680998322020407b8143156204fc0b4830f028608bc0f881ab035a04ca012c0cd032202044558025027e050420a876701ee03fc06183c307ee12dc04c8855108e2134428846d09ca1dbc0a883b10b72073e0e4885c8133216c46284e10322026437d82bb02ae18dc4288c5b1061026642a88370c9e13540bd8847109a21441628375083a1d82012c1910102120c0b58025017200d4110848301020644012816b017203fc1fb80f70ece00d445584b701322b742868217193a08a4298833881330204241819102d6009401b8b930012026401a80f505b1026602a81c30a920dba012c081032222ac0668b930132120c41d8509057605ac099801306fa009426f8109084e13840e484d1095e198c19640258132141c0c88b9305760204241816b019a04cc00881c3021212dc012850b14fe22ac41d822701862f0407b885d108e213416c885506ea03d40e783ad041e192c16f42278102120c41d819117260aec2418847109a0b644288375078e03d41c1845b0ede0cf462f402583222e4c15d8081090605ac04c85090a0e22ac066883b09c214a42b185230a4a04cc0088013084e04240e1802519e60cb411384b7067321540e7c85d106e211c4268375039d0cb61be84e109a2184a113c6a50cf5009626f80250bb2089c35a8963132626442ef8874844f128424a8680813306445c982bb0102120c0b580cd115632b40dc8099068e0dbc2a482bb0266109c654802505b1084e30f8792813306445c982bb0102120c0b580cd026600440e1810b084e06e44558cad0222084c10c80990cb62a2c2d3856d090a0db41b783c308c60cb204cc19117260aec0dc821304320204241816b019a04cc084810b0cca22ac656883b09c2026431b8a33110621fc44083c70b0502660408483061202641b6836f081e118c28d86b4842706445c982bb010222ac241816b019a32b40998013084e042408582270022070c0dc883b09c2084c19c840f17820eac22e83dd09a233cc102837d0c2712bc325885108da160c4158b0f0e8d160e25b83830ee220dc418885b162231b21eec6af0c0608cc18a43398152064404088ab090605ac0668cad022213842b680f506da0dbc1e184630db6196c578832d8c2618541398870844f06e40c880811156120c066883b0ece08844a2856d0b060dbc1be85130b66118c22e86590c2619dc25740cd832202041ee88ab065a02e4059841515c20ce40a08b93057e1cdc11384cd12fe2acc0408191082a03340a08b93017202cc5708ceb1782015c04d865b0d0219f42cd82130d4a0c242ec82388e8f213c1e38848819b0fdc0664737810206441ee832d082a0ce405c8111015222ac39b8ceb01fa2f041e1884710b6213442a84bf06ea16441c687470e861bc43d3818d092219c236dc87710d621bc43a8873097e25f2196c19101020f743b380f71302260c15d82bf065a) (ReplayFast.packedGroup 6 0x312a2e3c2e5165a26f44a542798d52180c30385c704f10aa61f1859105511b8e08c86e316f9268625b89a68bd70f7c2f548c1977619c2434cb4315ea1854088855c8cd71a8407c442d885a19aa3a2c19711b90b8633182e08ddf02bc3778745184633023c7c2e5106d1afe098892705291986266878e8abb130c606450983762bdc40d42c98236121455582c8882f11dc39c8b55185e0d6a1facac3061a1e721c6cce90bb10aa624784910d7e0e3213ec17b0959099e3188b44812f025c284411d918211b4238880a812f099c3558831023a27444ed817b0986126c04b881f0bae0fd413e811103121bac5aa87f502761f1c4628842812f099c35582f1055204744e889db02f6130c297855d022204c438f879d03121bc43d580970376226c19584168abb20c408e827d8cbe195c24d89e104f914be32f8661166e33b2295c17b098621a45b5441988f233da154c11d05521064284c11d13b620c43fa888310a51066133847913e10dbe054836e855304c4418827d8cc6197c12f86570c6e14243fa811719b2277a10dc009185504764e884c313b6099c10d89a11062198c32f825f04fa1aa433082f10b9a278c676852f0a56047418a427d849e1aa432f86610cae126c2ae84191086208423982a905e2173463c8ced08b227344288509023609f24d0c9f704cd086e13389f710aa27444ed82671062197c32b864b134205ec24d885108fa27740888121024e275c3e3824f08fa05ec26180691086138c3b787710e362bf458882d3031a2ccc33881fb015218542c68b4119d6086c3988ac893af0fac4eb49f78936089c42949d7898613a44eb877093e7097c52947a78016307a133c7a71079047608e826693e31aa4330849b05e217344e68cec925b24b4272411d82be04724f7c3e5126d278e3548cc6939b23d429385fe844f1aac11345278a4e14945a049c1896e1de2447c475055e0b943e947a78d2220c2134c26913d51a463d389d10cae223c214861f0d21223e3d382f7111e278c4b0888f93821e9c4e886570cc6197c325849b111e0a9c4e646918c6e29943488a7a826b2fbc09a8172911f0a940af82ff13ba1c8c392888f0e362bf4588817b059e130c5dc8b6a93c70b044e649c18f4e270450449e188f21c124eec47d0e091e9e17186630cbe097c3d389da8f431e845bf49db8cc620da4ebc4c30c96126c57e8b1103122bec3374289851206624e8c65710b5273652a869114b927160d78217043216bc06049c18d2228524dec71b0e4526ee03f81f886ef0fbc1bb8c2517fd26b60c98c3e92df04c462e489d853a19d401643e78d6e1ad41868bf284eb0d8c60a426f87ce0fac44e424984de09244ed827513d1249e085812e87a30f444e644b98cc6249a1b4c46d06d10d4e25c835292571abc66448f980e224aa398c1910e6110c6238843090131abc4b74537896614da3c2c3090f091a2623886888897135c225470d80121c320d1c4b3034502960bf80a48c7302f447c44eb88e613aa041c08319e1178e264880883db07b44b4433189960cc22efc639135a177c2f18a18935b28042ee89fe9357142c5fd401d858a007242fc1930902217a4d0c46d161d1e5e099801502821e5a4c9c1ab057a07c24c8c1ab157122e6264865d10110a3e06c828f03751b6e661883f019a10e21b4c1191821060e45c874b0e8213041ba84d706361b6c1b481830711263e0cb8cc484d711cc45c815104d526362ac8bc88f1711d43c54939817a16c466a47dd857622b219ec6b308220cf23b0c4b701611c7e0cb818e8d9f044430a831e8c470bc43ee44f98d6613e22fec2e511c516566418be4863f130c5f786f10f562cca18ec64f09ae0dd43b041c3881202f40e140c78c5e1652062c0c5018e0c7418f453788da14da135c76f0bf9099e1358266816324e45eb40978c2a2cca00ec64f0986324c5f78671003a025c05886cf008515de2c681fb04310246157809084a719c412980970aee1464311871f0f29262e08c832c9313129c2508468835312740d44987998222da4bacd0912e9165626685950a2526162668b4089eb131c27a45658b4615924c1c0631375260626484f492ff0dd43af86e719810536237814d059125f61458a7d042d25de3a1838892e704a45cd496384860ba40fa8b4c929b1ab45b4493f8d1210c428e893e919b1954466493583f60b4a2c1c2af0b050eee35383ba923b104456148ab9156257248cc0af12ba2a940c241f5964a05442dc83d703e923be1e485910c9a250c2dc844d0f3d239630a89708ec31d8416248cd972e1a2a462c47716c90cd619a8c1502d1154e566855286a711bc18d83c5067e0d4a461c2af179d22ae5528cc0819b183406648a18e2e2a22441c2ab155121c60148c2c909f06445c74849855e04ec048cbe501222df233cc62f0cf10cd601b8334907704ec49a445380ca114a415c3070a61207e0cb8cca829b2c140a647a785ca2cc23c9c18f17a61e723c5cb5706591e160a18307031d1db60b3876c8ecf11f45a0475d847a2f0a3a7c5a70349134e2698a6686bb1c9c39c8b5506ba08ba3a3c2b30f150fd623f83f518fa313a39dc2e70fa51b6e36d82c8807300e468647378d5e3332398c07f01ed1c0e26785b1034910c608c843087e70fcc58d46db8e9e054445c46bf97da19c21c7c6ed0de21d0c3d58671012a)))) (q (q (q (ReplayFast.packedGroup 6 0xab441b87c7104205ec1218cc10356215442385cf123e216a2d5c4bd10a611b4273877115fa19b43c78b2b054a1dc45888afd0ede1c6c04884bd055a20dc41087ad167606ac03f80a9022226ec2e789930a9216ac42d466d8cc60bcc2ea85cb0402096416e8175031602a40648217166e06ac2e4c8f70b3116ae39982210b3620d22bdc5f11041024604885ab0ffa046c17b82c112c210a409886490af61724407457b885219a430f857a8b5702444b0842902620bdc16081190c9204ec5e885ab10b6172635189e48b5710a4334851a865b18b43e5863d0cfd02463fa864901222074196409182760242196c64910aa0464238832d16aa1c9c2d5885b0b9217c42c688f110410fbe1f78bfe8123024441b46518a5a0db2159c8531062139c15987768c931fd409d82af1916214a31fc4bd16fa2c14218435586aa282a31ecb590b362e2a0eac9f513fe07544cd463984321e1c10e429996220a6214fca4d14720a7c52a401d8c9e05ec18087230e4a1c6c57e8b11003a0b42305c11b19b517f62428bcd05f517c615688648b9f0b9414c45c9823211c425e832d0dc22bf458888c089eb101c27a429982e60a645f745c581521c022d2c60109e617fa00dc1ab057a064c4d6807f0036237c08f85a48b570bcc3518a930f962d422d2c41511cd165e0bd85fc8203080408782bd0a65005e021801702010a261448c9885970bcc1fd85d70596118c628411587d204520d4c1a900ca1b2439e433d83220cf22bac7330cea23c22b7c89d043115a615d855f85da22b2192c325151d155e0d586f902e3343c10c4141828205c2225c19116f50ca617883288013002433643cb8796112a2a3cb55107514ce0d5801b11d912a625484ab193d146614b875704391426355853a8a0707ec2f844fb8b1a1be226ec4b50c9e24b2267c58d06dd0b6617382d889430fac058449791b60a5a24ac30d1411113626785b10b7d112612188d319210d962cb8364884f0a9c18244178c2a1572207c3d318921caa1fcc19f14290ec62ea88f10b9616bc2ce8c7a87531c4431c439b8a2616bc40a435d817e2402192c7df04310bf605e8cd484d702f406487cf19a9092e1cd8220828f290409cc427149504de17482af08ea04da001c65103a20ea4001413784d60c0c243890e822b2dfc39486d50e4e2d541218061049608bc0a380e5082e155c09b8139022a0c9216fc2a705ca1f4c5ba8449088e228439142d98c9a12d423a8b0b11322de43b787710ef618f431f8b2516221cb4345894305fe14642ba83b084d72c7c15782fc849701841ae83048467132427d422b842e088447a86dc82cf059c2628b7310a9059e0b3819712d621720f6c4c508f2315c293850882cf065c56183fb109a065c5618167078607b43a2884683db16e432684bf0b220dd4226873f0f3e0fe20d4c47700ca26320b3c197039a216a0abc4790d9623d428440e9898e1372035c0fd004e03ea019c5a701d2213c3578191062a19ec01986070bfe0ff40ab81a9092a125c0b381ed00d6103a0f6c6950c1619220b3c6af0cf603a40c88b7b109e0c5401985ff057e1e1c0b341a981d21abc0c88b7b062a213c019860707fa055c2ff867b057e19fc2df84a709421964324823300d603dc3c386af006617fc0748191062a059e1158cae80d7059c03541578d5e17242ff40338d5e19ec0f680e9109e0afc0c881a916f632145fc856f1962151c266847d12ea19fc4c481570c7610e40198cb283db03a442782bf03521abc2048c450b4a1f340f6420583220afc61f41ed899e15bc16c8525176506a603480e981d208142d386af0cf606a4657865d034a0b7c26687de81d3081465785a7043a02e4357867b0a0603cc3d7860301d217942e2883481d3081465786af0b4e087428187af0cf614cc074865b0e6e133405c892503da03cc3018197017a0bdc2ed80d7038a06ac2b481e90ea204c412582690b6a173c135426984d2294a281c205195e1abc2d3867b0a66087405c831712d2050c0f6867d12bd103e11980f6846f006411b424b947e290c4ea8a3b0496140c384435384ae2b4a139c1430add081610081c9040a1abc2d3867b0c2a0d4c0a182c3069a189c14686390032180c2ff83c30822103c1fe855504e50d4e10282a50d5e169c33d871f0c5e1cd41a9855f110620da2afc7ff195632544084353901604ec4488c951195081635785a70cf60c4418b8197039208ac10286030bfe0f0c204840f07fa32141a9867d0c5e144c2af88530b56208c4468863111612cc49b48239106218443e8065134116ae3ff8cab0ffa20442d58c9486a71abc2d3867b062208ac2ff85550c060f0c30a827390a20d4c13981190fe91f3630185430c0d1ebe07989250a86180a33ec4cd0cb2189433e4353909621141a988a48e33135c3e6426b910221fc442826b10f9162e2c581d303a226622c5c99503ca27222c0c997138e07544e743db8846162a099c011001204ca1c5c3db06360e2a1ffc6b10e310d8e3ce84c508f2108c26d87af01120ffc411836301b21e9c27f8cbc8adb0bbc2b685810c8e31422eac5d50c8e25220b6c16d027e0d3a2e0c1110b811e3603088168d3f197c305869e8bdb1e342f649bd85ae2ddc16e492f899e24ba4d3c50b037105a613282bb1a16023a03bc19100ee05a21fbc3f717ad0b1625a82c507be) (ReplayFast.packedGroup 6 0x2a41c7444789e629ba074cc5915b203a2215c1930fa110a60d5822a881b080431c44038c2a2a7a1f9c2010b910ea61e28c16874b0bd401e8a66838712dc0e1438b824e0cc2170cad9002a081c170438985ae2c1c16e427d8c9e05ec25b84d504f90e060fe8377966e2522021c2e900860c02047c08f13390b9617285c7120e252a1afc95d123222ac15482e78ee204442488319162223ac33742a9815e2a144ae401785ca193c0bd84c30486165c2e38301015602b439187250e362bf4588817305a22fbc00b867085472ca44ae42a1815e0aa4256413785d2268a089c2e7096e19542c38b3a80871c8c021872480072c6c3b98b550ede2c9438b84750c820ba4157813b026e03941518b1f07e60a840a7811300050d0e24e817512110cb617482af122e2c6417f8451088e2eda195c42311ea15fa13ecb750fa61c94396844115fa2c4424983811925070e1ef84e90ee22bf43a08b1108be18542c8867110da2eec18c87a283170cac21e410395ea1b3c5a140e58f162c6a049c1c317e60ea2042c24311722152003c27d010a024c206818b000e039442d8837084e0bdc17a8bd714ce1ee4356872d0d2e2152072c085106e103425e8b53065a2c82042c18b02060e9442d84030126035c20684bd0852190445c885504860214410842b055a1c8c392872912c62c943a086d5109a2c7c346848d0b6a039442380af07c60d7c1c48d211032210a072c4650b620fb43168376810b22e442a8201057a23c40d5870b0b1a16c40548343108e21341f184a30bde155404281f9108601641c586d701c90e9620684bd164209443d883a51041100e174840c865b1ec4152832c8207099420681030fe90e964788b110805024e049827d84fa1032049c09308de1f1c0c58193090a0e94482885a874b12140c5819313b212042068837108e215442d865509922f1c27b884307860fec1d2884c890b062c206801b04a22082237c18b0126120420687c713b2064c423846f10b613244828bc709ee2154174884307f6268c426446f881a0944080410386d6040a049c40d0fea0dac049418b881a062c13ec27d106110ae3e3875d1041095612a8294884f0b9c41b419f82f620da0c5c40d05ee214c213818b033e21ec3b88afd0ede2c9423684bd05d2337458f83dd16561f1c42d8bbb047a0a9408888210aea28520c5c42710a6103443d877115fa1dbc592846d097a0ba466e8bd7163e0f7444a87d70922090c11e818b11261714431442790a6103443d876f164a2f5c41b8853081a0ba45958649055a040608088208837067c47f41039092040a206c00710b90fbe0658ceb082a06d464e42fd8b520bf2196cafd17ae2c543d886150e3a0fba17dc2e911c60cb418042518c9a0bea081c4d908e21074461813b04a20abc32082e90c7e1b7c3708b550eb6147438b8b25155a0a8c08182a087df05ec32a82e707de2cea081c54102050fbe0888496877716e44664223844607c21d2c5b903050dde263837686bf0f8c23780630ab20c6c69086d306bd0d0e1eb85b903ea17b212acbbf0525040e304847109b212f420e893f0c42194c3ca868f0dca15e412a81030ec5024e26c841d027611c432082510dbe1d6c17482af0e2e0a8c2a088c3054218243708aad164a12f413e8093163d0cb6391849116bd0bee1568b1685931c643d8429997d610ca13ec11b01210946238898a8127194c49f4091854e0e92021cb2515fa2eec58f400785f6024413e8481000e176c42f86a7043e024c4c083c300861f1a049c27d01221204003821f0776217c17d82510f8d001e00388550f8e090c17d883702f60a643c785fc800f0a6400382fb04fa024421489d90326024c31b8a130c3e14a428288b502f60b24453840d141a0f2447e88bc85f709f440e827d06861324351829902360cb442a87c704860fbc42380af030a2bf439282fb05c6069420d8a930b5a2e321f7c27d0d461c0a1a1c429000e0a6408d832d0a36216c42a87c70aba090c3928426865b10a4003809104fa064c04986370a36284a13ec853053209f417c41a1868a068217cc11b097a21ec5ee883684fb0bcc14c885304fa21ec3b88afd090a05d454c4299800e20c213ec0071062214c305885a843f1a9c5b44043897a215441b884707762ef40bd80af1982213442186ed06ea0c6c4bb40078b56001c32b84c90d460cb44b24007843e02442d58481000e010c3e388550d4e0eec5b48251897a107442d8837109a211c0bd864f09ae25fa09ecafd0e3a0a62021c85f10a9001e10f85ab012212f420e878f05f21f1c121830110b620dc39187250e4e05ec32785010b2e09f438d8afd1622185c30d80a9015602b4423817305a22cec33884c704a210ac2c6858f00861c1c00386c3027a190c1a186c109ae0fbc42642f981ae007400d8820803b08fc42d801d106d087e2d58091097a207417c88550177198c10082f305ba05d405d87c7043e12b4423421f8cc6080417982dd02ea172c12c85d507620fa441082ad0be210dc392827f15fa062c054821f0cff16bc3e742f9903a0bcc0c9866d05f22bf415e88550e4a15ea1f4c3e907ae210c494884c8b9f0c6c42144ab8c4e07f205dc2f30cc6080416e84ab0b96096446a85d510b62a2c34087cb017516ae25e885308da139c3b787710e362bf458885ab0cda1e3c1ee8b2b054a)) (q (ReplayFast.packedGroup 6 0x1a4435188370fc612e200dc06f01861f1c42d84c30006064c56183c3098a2f1c215884710aa21341298375070e1c943a5857b161a006c2da815703da177a061c06f0f8e000c17b885510b6130c0ff86b70f3a0fec061885c83ff07fc00182cb109a216c2618855047a131423c88470b220f241ba83870e4a15ec214838f0cd908f611e825d10b908f6423885b10aa000c68182f7058220040ff84c5059608f4426817d04a21b2c20c42518b220f2422a406f8006094403787c705ee000c23c8083080e13d449c890d017a00f417a8bfd000621544268843079e134a12ec7f5075a20c2037c00300de09464ec87c680df07fc03787c683ff216c3fa878f03fe20da037c25100060bdc23c84f50d6e0bcc331806f077e213442a8843079e0972037caf51686033403782da84bb1fd417b800308f213d435b83bf109a0abc23b813b03520ec4410425185ee000c23c84f50d6e0efc40082c11a0610dc426823d00de210c1e78854847b198c17982da8387149c2b5419d82560cc2072c00308f2253417b819908b61f1c42e8855109a109c12183ba818b211c3e3885d108621342608cc109b219541ba86e70dda0f2c3af81510e8616f42dd841f084203940628664827b02bc1f184c116fe1c943958afd0dde30c40c240c3908e23bc4264091996a210a041cb710d4613d40cc40818c5e06ec481812b09921a8c33c828918c101ce35687928007214c003800310a1007620080730bed000e0418837010602040cf800308fa007425b809102521f1c42d88ab108e2d1c57a861510862ccc55187788103020c0018b6f0102000c5b78090803b020c06f8003003a2dbc12e409185be20c2040c1c310f1007606f80c301061e3c001885b05be20c400e8821055a1f4c13e84730122211a00ec85b096e000c00e8081057a210c23984e70ee206ac09e40c3810620da048c03b1085020e061819d01be020c42982e90f8e20c4153809112960a8c088872b108e2cfc57a89c11085067642980c305d212dc06f808300060074418894b0e562cfc27484e708e6210c491803b109a0f1c42341139062251c42d40c390ba037c00e80c30d4213343a740c390a6030c00180df08fa044c25b87c712ba22ac154891905ce216a089c85301860bdc1ce864508c600742ea85cd0106198c06f80030f8e216c42384cb12da0d941f8811106f221345c58953065e1dc420b876680e70dec57a83270802048403940c390a6217400e800301be11f417b85cd176a17541ce82f3022612dc423820107e608e41b880c3019e210c42687b501c9044e2e686450baa198c265840906ca0de43008527171503961ba83a88107000c17b80830d0a037c5b786b907f2020c06f800316de214c174801d10b609445b7885b1042337404084968107039442e4081810204a423e82bd08ae020a072c00301be2dbc00e82f70b9a17541ce82f308ce08041f98a9b0e161cbc1d888a281bf001c42840038fea000c08980e501bd044e001800710a200742ed82cf084e037c25b8475106e0adc08982d90e760f7411e811110b60a94242882081bf0cfc001c2f7033a00740018853096e11d458d82b312c220c43b78771022e1d1c0a88afd0b3e113c0c2818900b2037c054848f0f8e0ebc1e0884c80070b1c13282cf0006214a167c2cf10b90e964418888867f0b3c23740c7818e20c2167c853059e160c3fa42cf8f1e1fd442984b7163612343b88afd0cd9094e426833f108508fe16884cf0ce107fe327817b09860abc00382ff05ca1c8c392871b15fa2c4416782d10f5a094c599401d803a2152080c3d307be210c4268b61108d007617b801d0d76040417b83a48203007442984b710ba0ba422487c7003a040442e82e910a6190425b883112961c8c3958b25167e32ec34684e909d621342da83c30bea210a080c2f7003a07fc20d800710a22dbc42e8305047e0402182c95710b5007642a8305000e21440ff801d16de214c12ec83103870b7c41b401d860a001c42881ff08fa0bdc35e801d10a6070c265825d15ea2d1c21c8c5714ee292c2f485e714e20e6453c425d84ba042666c8a52803b07fc182878f10a612dc224800710a204a423e87c7003a208415e807f000e21440e18af502122d1a207c52f19cd0c160038851060a124c0ff84cd08fa103c3308b450c4a175417986630a26128e1068388881f048409382f3099a198c26f84230402172c1c480a506422b94285876708ca00540ee8af6860b2154003885103fe11f424982f710a6070c265839d060a19144ee41c390b6070c423430585ee1af41798a930bae0e743228463092607fc0038851024e048453f849310a612dc0ff8831054e0c144aa84a319d61f1a182c4b7054e21342078304894708fc179882111f20b8224bc4731085124e0ff82f7000e21445b786bd10a60bcc1ce8a9310aa1914003885102522dbc23e885b166e070c3188b47108d07fe0ff87f4890b18bc39941ff90a607fc447883683ff1fd424281ff091a1fd413282c7000621720ffc1ff090b1fd42428853091b04ec3a38830890b0bdc0ce84850d7a2852242c5d50cc6001c42884ab08bd11be4488383119507fe0ff880a81cb223c072811710f1117e54588fa85cb045c17241ff800e214417b86bb11960dac1d688c903fe22121c3c5910e822c441c387db08bd114632d85e2871f) (ReplayFast.packedGroup 6 0x18f2024c04902b61db20dcc1cd148e29040f389b082cb06e451289b103be291a0acc16502b211a20f1c0bd082507862a5846883a30b54308826282ef05dc0fc405181aa0144026c04d01a907360e689bf03c229620e6c1e503c626e20dcc1b9134a079451741b983b607644df41a7834e0f8413741a7834e0f7c28a41a78fc20f943ec41a58a5a30d20ccc5b30c2619420c9c1b90431009e01386c680c7064c3f880630fd1064e02f878c8313211c2e78850830b05ec2618bd705d61ec457e871d162208fc0c64179825a13fc3794177804e14fa0aec1d114450076053801c807b00f4652817680df11f403740738cba133423e8072820f2b6400a8373041501be0378b44807b281452e830b14a900463598b688007000c008818710a620c4358814502ba045c4f5821b0cfa29fc0838a5319b21ac43ce83c308f2086c3d3867d039a059c4bd84c909b619745a78703034a10d4277859b151629b44e983631952270c01e81a706ae1f0c057884082ef1254533411382322142056c3730225018605485028023000c0c388531062216c26181170022214428d847105322172008c4c3028a131423c81671a0621743e382ab0022018442a8177054221344238677048a0fb454e8231053e0c2c16640618d662e22008c7c7022e051442180ad00c22154359801082ef190432683d70b721e6c0c487b3088a1532056c6410276136408b8477118a254436f86e10d06122c0bb8179164a2bf42ae86d9184e02b40c241898c9a2e1c343848f0f021ec2056c53d0682186430e80ad0b6d00464f588711385000e008800310a501ce10082ed19862a6400283890a16183c3128465168a2614093807315ed060e33e89f28007060c001822d1079060e0c481830d621324100865d05da2d3c16b8c9f0622063e0be8ae68313000c3f7401190a60044078c85d10622f5441b408b85922f5a008c4db04021fd4240818705da065418a8cf505ae0c3c35984f7084a0afc0c48a7f04c20044009800d027e25140b580f101820f9c04541898402143c288860f07e6014c2ec83b70469061e001883c83071fe43f58bd50fd905764b7885082af169c20685a7151d04f6630822081fb236407e41378b6a010a08ac65b08bd044e58e82dc810b129404240e5832a13e206fc19707fd031e1438672818b12f421840bb832e256a053c47d071501ee15e807a81470ae42ad408589320ed2041c3c50305020626284790442086405184ee80e7077456c406f8c1a2772021ccc30402095c1f78238807b111c53b401b8baa0bcc1bb851308ce08340b7828305ad000e00180de800f2f543f34003810601bc003801b01ae000c053804316de00f409b8bbd104a067c0628836807b01bc053803d0106006c12183010e461c945928afd00e605ec5eb898680e701bc003804316de020c00d8003098a11e444680bb10f1010e053800700060bdc039808300de001c00d8003007a020412180c70c5e240c0dd81110632010c04240c7810601bc00d8003098a11e417b8801027a22dc4468805140621fa053c08300de001c00d800308f2195c35187e3033e1e3c4238cc1098202bc57e88e30e4a090c17f8855166a191c32282a7018d020e001800708f22534037808301ca2dbc09b806f0036001c041803d04860c043918b25014e03a65eb8836814f01bc003808301ca2dbc01e83010e461c6c44b888902f62cb41278487014e238c0fd80a90b620872072c00700de020c03780070036035c07288368107000c32b86a301062dbc56b80c38ea20422041c47905ee020a042c8b7119e204405783e3055e061c392830280df030c03780070036000c423885d098202bc04282fa8187000c0038479129a01bc32e801b0846030c1c5885d10aa0ba4001824306021c8c07481f51099030e003865d0b6223ec061406f800e197400184790d461f8c03740bb854e04f2037c0030baa0bcc40e8a930bae17441c640178c62226a003c017000e01bc00d8003098a216c4238837015e193c29585c70c2a25c441840178036001c0ab806f0006215440e80ba800f001c037800308f2005c05dc003098a216c42e811311ca2cba00bc003043e2152003c01b00de0514003885b0176005c41b40bb8036090c182885d0cc6216c261800308f201bc1c580d7098a108c26d83e905e603a442680bb106204541538ac317e62dfc12987230e4a054457e818f022206242ae81750c2a12bc1c981ba8177216c26180bb00050456001842300de006c121830510ba198c23c838b01d20fa442d8831054e2dfc391872502a221a442682f310b6176c001847909b6210c129818f02be057408a88210ae615c44c1418f8986000c262881b13ba185434f87a10b6a341208ac2f30baa108c090815d02a62aec0de855306420b82037c01b0006035c17b8199158604540ab818f00de1a9c42a415790b6130c1508846822b000c20288550006035c17b819917e60dfc00388430fea0abc08a4137919e224c5ea88868103203446783831125006e00182f70036020409b80728103006c0018081026f1f1c0c9891c8103006c00182f70f261a9c037c85b0fea0dac42e401b80de006c04088470006131423c87c710aa10ac0c98bc7109a2dc4421813710b9020600d806f00060bdc0618903010204443fa832d10b9030e00184790fea0974418885d05ca))) (q (q (ReplayFast.packedGroup 6 0x12dc42a87c7032200ec421847309c60f943b787710ee60544588873916d619c430a858d0ece02f418c83a7109a094c1ad835900b217741d980f681d320dc01f84b710b621543fa81031636220c421877110622bf4588825d13de2082068c7ed0ac6209a04ac03f018a11f404a87e711a2225c01d88a908e6033e2c484030415025641b803f012a03143e38409019e2f5441840cf8322029c15d8973027e03f2062c09110b9025642e8091007e20dc3e3803b108611cc0804091896e01b63fa84750155018632e8c9e807f0244428846d096e00fc030800101ae138403680ab012901b63578c7300da24aa055c0ab106d02560cf809500020184357834d10a211b401f885d108e19ac2d38c8f0c2a189c10d81110a6e170c3fa884316b217fc30182bb0906119c1b3816e812b214423684b709ce1dbc592800100c2247c4a080e910b90186030809190a220c4048811b0129024617c883080c302440308095807e21443c1861508da000432e8465193e211c0ba8c8e81232154428803f00c2000408c82ed0fea0aec0488111108e02bc19c8201062215d441f83250ade208433a82150a6a09041e8409180c2000417684650b62036a030c837000207240a4400190a20004132811b0a361e0a027c20107110006418885b00c2031463b80c50122018442e82010576214423684b7007e139c3b88b110e82193404a820105da0aec639833904b2098c11c8599009e0004187810f1242005425380d1013e21344998cd5042e0f541f9804100aa16342d4833b050a15440a6815912610316062885500c200fc42882ef0cc6327c0ba80cf0b96096410085d5108e0ec41cd85d107e5033e1f5846d096e139c3b88741015e164423080ce824b148c10c40cf88da12dc2738771162202bc2c881a3085a323a062c06101220bb427082bb0d6a0c4204ac125036a0252030c06110660184428846d096e139c3b88b110532146c5b54095853a1e6410c406190b6024441b82bb10a211b425b84e70ee22c4457e876f0e360182048c09110a200fc27080d7033606c40e0409190a2024414488388123083441b403f8f8e00fc428846d096e0314019851b0122216c0c8883102361d94587843309221d6455687530de21dc43d2818d09ca025405483c30b1a0e1447480ff10ba211c13c88d6818b00fc0d0885101220314067811b00d2210c6078939108d033e42880c5023600fc0488191034211b425b84e10c6e146c2198759155a1bc43b884e50786216c5878491031a27a405486fb02c203fa062c03f1061024623684b71062139c3b98b5502961fd2036c2bb033500fe3e3803f03420994428806d05de07ac29c82bb054101b62b4885d10a211b425b84d50fea139c3b787710ee62ab45aa80c5063204ec32082a1019e024201fc7c7034200fc036412f840214ca036c56910a20a8c42882a110a221743fa812f0cc60da40068615036601b2097c85110ba1fd4177866306d20d4c30a812f0e6500fe0d0856910a200fc0d8c2a5191a1fd201fc1a110a200fc42d865d08da12dc2738771155a0bb43fa811904362ec4410806d0cba349c0fb825505b606c456c41f784ae06ce479893280db0bb414b81b3053a096412b81b1124233ac03681bd03ee08ec11a854318c900fe0d0885108da084c15d8191007e0c3a109c21305470ae4150c82117e21fd2109c4e10d0a19a435a8c72834320dc0d082a30542214423688310426216a150c1a105420a8e01987c68543068442882a30d520a8415d829f0f8d0a8e42882a10f8e216c15d8191061e0b8c42e82bb096e05ce0b98bd68343068441b4299904e182c41c41a185320a9c428846d034220bc10982a883430a8c15382990392214428d885b08da12dc1098b6b0f7e1ea459f874909ca138c21783c307a620a418c81a110590aa60e48856854f0a8c14c87c705e21f72151c29903922144150c20d05110a7e0c88316853320dc428846d0f8e040442e414982922172080c655096e215432082eb19c61c54080420d841a1fd20a4c14910a10a262ca87f680c312dc030820a850f12dc1af427d87b21d320b8c171044100ae015801484eb1164322870484e70c340fc4207840e26f209ec77f0279087e05e821e84df12745ad42638be6205400c406180c22daa0b9c7b115fa1c74588817280c31704030425d9926193c33880a909f501860bd8c930c9e19c403082d284a3090409c418989860622024c2bf0091079e19b827481cf1aac0f34085893e0212013c0e7004d06961cf81a4848b1e5c09641a988ee06a2049c8dd0125090e2c58580847f1494139421b8c2a18bc10d423d836a0a740178216843f19fc11041738c9a05ec0b98af912860b4412686150b1a07ec28c421b86d221420a4c46d096e02aa067c41d023203143ad8351029102ae5938bd6809705ec26182eb0c9a2f5c3d88afd0e3a2c446608c9300962fa433880ab0b2501ae1fe877d019e0f04035834b011908362368119041725e444c41ff896a2bfa0fac4bf0639073635485cd12760bc463c840f093607320c5c47b031507b6344885083cf24ec24d8b888313193c0bd875e81132a9c1998606808f011c044404b8caa0b42023c04700962ad207ecceb01f905360c4884680cb01940a641df933627fc0ef89ec83cb211c1fb8836831321340c48c02839b11644e6415b8b5a) (ReplayFast.packedGroup 6 0x1360da800b08f213140ce8148806f1384001402f90b6009c35581c505e20c540ca82c3005e002415284c3106e05ec3e3803700be2ce408881130d560bc423c84c504ce103a01bc315032a1fcc1208a4a805f0bc418a80e712761734311865f0d3a116432381cd0aca06dc5b485a5044208640b8823f005e00340e8829a804f00dc01380228093151c3d9402380120a9444880231195009e02482bb006e009c09f4049806e025c49d813e806f0024012402785e21aa40cd831480470bac01e400985da009c004865d02a10026176802715322f840be8cc3040219740078009009e008c161825904fe327405c803707de08d201bc09b1515008e0138a9917c2166c13786b1061a05f4100865d001e24bc004803309fa013c15d80690712008c199850f07e617645c88789091208540c788510ae205ba018c0b9025a0d22011c65d125e13343b3843b151e069400fc037027900260048027003e13243588023169d007e00f8009009e04040c7401f8012007c011c2830671007e17680090202002415d819b062a009c32e800f125e013c4288a990402330c5f0897d04fe085c00f8ccf02de008c1238598805706340b081cb02b90026013865d09fa013c1768a990402330c0a882c3001e12740be838902ae24bc137822d0a1e14444d5830d07e617640048235076e034c49088210062085c564802b04860db406b81d501c2069c3e240318062333c07a400981ba25640048944804f013c41082ed04020b5c67a84a901fa009c0cb8b73033e012412b827f07de010c10b8219121610542be854f077a1762024c0fd05da080467a8b73032e059c16b84db009e0b0c212848113b2012427b80eb19aa2514020c66719c1009e176820105ae03f40278159009a015412b825904fe085c10c8053013e009c07280d50d660102072c2310a41035610083f30b3214341ae809a80ab01340c54041813e16a42d18009046e0354020860480a708e402985a30031014e11c82350a9e15f402a80dd0bb22a54004404d85da080416b8cf501fa136c02782bb032a1204072811b084a13dc0878049009a116c1db83f30b32141c28689590325013606a804d143e04cc0b54049857608e411a854f009203740298133188d0566176820119ea03f402786630d561754194822718521a6c00782c30c8a174459b839b02b203220cfc2ef0d560c520c6c1611352071c4d74161936e072c514415f8732092a08dc17f0026081a07ec0fd02360584001411b81fa000408d81010315046e08082ed04020b5c67a804f023601bc10c815f0dea0c5428786b50be60fca0c5c04f058505d642c87f9127a1f2207ec2ef01fa30a4322866304020e240b0c1010002214a098c8510c6e04c40c540fd8d520c341778663009e05d40b082010202175464f83f302a20244161817d0bae049c03480fc82c305d418682ef0cc6013c42882010baa327c1f9815105ae05f4349818d05860e041f7828104fe0324485821900ce007c123896702c2063a0c6c2ef0baa013c1f985d70cc6327c0be820105ae0544354830d001e0aec0348b910712142c07e8959031a063e01f887281fb03f40f18944831b1aa4027857110a203d43aa818b807e232462d888482eb1aa4177804f02ea040408782c282eb1aa4027803f10e604fe46382510fc9046e23e813f0235003e007800b09a105be4b3816183be076c0ec899e82b3002406e8812809f0bb4027815902c21e144294161857e0ae40a1816102b2214a0b0cd031985056615f8d0b054a05320a8c201193e063c16b414d974e1fd20a5ccf915a633da027c143099a197415f82b9009e2a3c497814b0422040a0a5c65d029605e40178c9c8297133454783491939013e32e8625009d0526277822a827f2b2414885e5087200345728b98823711f45648767087a2e6409389a714fd043e23e8005040233d416b80e9019a1834572851f0c7210e40be8217073e0caa074ccf508fa1d9c5a28ac9006e30cc10b80e9043103be050832a818f080417e82d701de031c08140ef993a33cc07783cc820733d40d6891b09fe30ca048c20119ea024206dc0c70c1a0e42048c43f15920242067c0391939029615d812908fa0bb46398201067220fc2b4825912e210e413180db018e08e42d48d13042d023e2b8856d0a0e033a00dc2bb025211f421182ed06720c4441f856904b225c413386b501b6031c00d85d5014a19fc667808e82030bb41008339107e0a0c140827f168a10fc10c821708f6069207bc2ed18e60704100833903360964131804281d30e7c05040d7942e27e40e989fc819f15b4577818a812310fc5a28c9d19e614b423d8912811f085c11082090b6500ee31481fc804b216c04888370076023c01f847d1062211c327817b11561f1c012884308e609f41ec820b0b121dbc3b884dd02221854138871b15fa1634102843d05a6324c564836e811f02440478836812320dc0bd803b096e211c16288ab10aa1f1c04880250896210c354847301562172048c03f0122073442e4095874a2042031c7eb17aa1fe201dc83710b600ec01f847d0206018a01dc03b011f20c444187f48077216c01d803f025211f457a883700c7125c067403b90b620dc01f803b0206138406b819b096e1fd458d877115fa2c4412e8063011d00ee01f803b039a025201dc0e9106e216c327803f0996)) (q (ReplayFast.packedGroup 6 0x109408d820108fe136c0d681ef03d201d41d58599046a0d1402840758ace158466184250236080423f84db035a07a42cc823500a201c662c805680a3176402885111a2d01be03a863480af046c1b98ad9002a0b6c12d80ac805f001c0178004809f01c40a0402f832a070200ec64f003a0df45f7401d8c9e05ec0d580070df2086405481fb0a56324c30a86e7052a1c6c37e401b826a0c7c126861505290016002802b000e006c01281ab098622440bd864f003a044418f8bef0c2a1b9c37882950e361eac12682d30aee19c200ec64f02f606ac149829d049a18545b5852b0f3e02a438d89350e15006e1768005003600ac0038d2301121ad200dc0050056013c331819b003601ec4998c9f0762028200dc0070a72006a002c057005e015c001802300de015c0cd82ed007e11f426187c7050e2174423864d0b520074265884308e627040ff87710c2a2bf42548cc3000a2d141a185a080df017c02bc853012e137c0158007004a00fc0278c7705de108c0cd847d0402330c64f8cf5071201bc0be850b0c8a049c0a98921129211a404583b900ad022e26f817d1242077432284a31715022666185f911e209640df8564810f00ac0d580070e422d0c3338556810b0a740858294810706bc0d6810680d704a40b6405f8d6a0172029c6a900a500ae015882080bb001c6394053800e14ea015c05d05621f1c029806500be00ac0038a5d06161acc41b8a4114aa0904175885880cb001c284405f80a60bb400383110d661f1c02f824110a9017e02e82b1028d0176029802b032a1fd202dc2ef0d560c42029c02b0336214c012803f05da0804661805319ea029407480cd00dd014e00d810e809f001c18986fa808b0ac43fa402b8056008c00384e1106e216c261804505c60bc442e817300050116003830e8057009c011c007038100261778663001d001e00380230286059c15c800900560c34013867d04be0422015c02302860afc68582b9001200ac022804b00050116068888317aa093c0c186a5102100ae00480070046050c0b380268047001c011816710a2065c00482a50056218c022822d09921ac401980df0ff62adc40f887510d6219c071886e808b05ec20e819702ce27ec022886b009e0cf4359841108161fec0448a0d10ce04641aa820e809f21ac43b88750b22284404c8a0f0bd207d450683fb10dd0116049840717e615c443a8a0d0bd2283a015c0070046059c4288197054a013c015805b0232011405d840b0276210c0328846808b016c2388119083a065c152804509921ac406f823303922adc40f83c300be22dc459889f115e04ec320855908a5011602d82bb032e014c022805c80bf04ec032884280bb046442188470ae609dc42a4053823205ec0cb898f156e2fcc18486ab09320c8c02f805d11a2014c45e405d823205ec20e805d119e07d445f405f916a22dc02ec64f05d6061414589e680b70aec0cb816700b61acc05d841108162014044880302c601ac403405b8576065c406805b101e132435880df03922adc40f88051022200c40386550b72020a02dc2bb101a065c0b3805b0ae2200c0228559100a164418d8a73066629aa02dc197131e2fcc355880507ee2042022c407017a03ec07f8045011a06d41ae822504d9014e32a808a8057001c01184e10006065c3558cb88047014c015802280a700ac00480c500120aec078402b839200aa017c025000500ae0048027804a214a003c007001200ac0a182b91a161e1401386b10a6219f412f8837049e293c175885c804f001c015814307ea1e1415f82b9001200dc262842309b61aac04b86990d3609d43d38181095e1614042839517160e5c0d78220800f001c68582b900a6009c1528ba7005d001e0298145004e001c15282c30f7a21cc09d803f096e2a0464481110e1e205a02ac6571701014e669802a80971a9450a402f80061a944158a148057001c4104027800e00240128027057221ca013c025004e0a940158d0b022e04ec3f28891119234640bd84c30c9e2fbc4a88b390dce1bac221844100ba016c38d81050e2606241698a8704f6027430e86c4805700944394027804e00944054027804a0afc4394007804e001c01786b1005621540138007005e014c3e3804b00be1ac426481c50012090415d883705d601542b881690ae626d202acc9915220c1c42389b3015e021c66789ca80932e8c371804880a7073c01340498222240c428402b8b4e178c5de834d01f219640b4828d08a2257c2a4802a805f001c01382a5005e1abc07c86150c5e21445e7862f007e0aec405402f800e0aec0138009054a012402588370f8e017c0178bd708d604743d984cd0c5e2d545f18b4480970aec3fa4049804e001c0e482bb119612dc0ba4007804e0714003822d0585001e01380490012001c35785a7018619ea003c837000e22143ea8887111212dc2504007800e04e41208bd5119d01260e48027804e216a017c04917ad009e261802f004e0a9401b87c7009e05ec029804b00be2ce4088811910a211e426283f5051e206c133828d02be079c040816506c217ec368404b85761fe452582410095014e027817b0f8e009c01780370576130c359830900a6301c40682411489014e18680270d660aec0e282a500be2ce44ce811902d2021c428847f17e613141fa828f14360522027c009106d) (q (ReplayFast.packedGroup 6 0x22005c009000a001c0cb86cc80130024006800b10a500360028007032e1ac418b400b801a002c004803f096e20c45b7806d007e21743528054801b002401f84cd0cba0014003800d0c5e23ec23285170b5a04ac091806105da08046618ceb02fe08d412c809b02290036004803f099a005432e800512720184176820102fa0e8c5478031193a040c01c86e88017003c342800b001a0994068888300c5003e132803f0016002400b800d001e001c18882e30cfa133413284df0cae11342df80130b5a00f43d381810022056c1ed85d30169005e006800b00120994352800f812a225a006c00718e6008c004865d007e002c1328005000e0c2c49c8061040205f41d1865d099a0994547800d0062033c0bc400b801200fc2668265000a001c0c8829f061e01a400780170032007c3b38675043a088400582290e61006623e8005000e01dc31d401788fa02e431d8121002d003e0028191099a02f42d880a70442002c102807f001d005e0598244801f04844734009801e00140038009002e00740138197061e216c00d801910b9006e00d80bd080e1c2c11480fa803702f45f9840701f603fc48a80cb003500760048005000e017c0cb81c0803706d404640178012003c0028007032201a422586b502ce2764428801510b60cd400b801983ca215200bc8b7122222a200ac005000e157a004c065004e003c002800705de198c1a98009025e01944638005000e1bec0c887f502760bbc331835310e601141008cc30baa010c1f7823504b209ac2eb85d1166e019c45888bb036e03241e481a919e603cc0cc88a48013216c0328005000e1bec0c887f516361dd43c88001007604ec177866306a6002442a8017035601e407681f10aaa152410f8015108d005e58d877316aa11d40008005000e1bec0c88821008a2ec40a7811100b2023c0dc4015826e17aa007c831001e001400383170322297415587f4801f010401386b5012e0bbc00782010745003e00a8005000e1bec0c886b505de025c0078131193e08042ea849d02fa0e240a580790a1611ec55d856b037a020c13940158d6a001400386fb03220bbc04b8131012205e405c803480271d445b6825e8023196c67e400b88fa2b2468485e50ecd0016009800b000a001c0088015002e132435888370fea1f1c42e8cab17aa05ec5eb88310f621ecc57e8aad16aa007415888210356006400d401d8d62012411788471522210a00dcb6d0e41005e0058013002a004400280170fe9006630a862f03d9005e41b87c710a621745eb8a0308ea1edc41880ab167e12cc2588a83108e21444048854802b001402e86b10335004e002822d10a60014009803f0cfa133425b800706220b8c02e81c9002a169c39b867b0c9618ac00c8603078613a43b78b2503ae2172009c0050d5e1a9401f8013002b215425b87c707d62174058883680272dbc039400b8026001400588528027004c0038005171e07240e0885507d621743b08836802700140038013062e1ac43e240138026001400381c10f8200fc5ea8bd90f7e2dbc3dd40138f92012c002400b8d62002a008c1c90009003648d82488017001c18b400590b600140158007005e00dc0d58013002a006c3ce800d0256002c3ce84c508f206ac0088b89010217ec051400b825600ac3ce8479084606ac26d800b1522005c0af80210375003626284790356001c1a780d904ce00340af86f703ce03b200dc005005e00dc009801d0c2a00ac26d8479000e06ac00a86b3009a002c00b801b02220c7c41b40218356001c051876b02aa1bfa00ec02b0d66013400381ab002a06ec39080870a1e2afc051401b884606ac0038293069e2bd4086876b0145005623c819500d5004e0158005000e00541888037062e065442881ab005e01940098111003a185400d86890eb21bc45f78836803b06ac35f823d0052088a009c1ab069e00844c88013001a1da44e2401590a212ec01b802b002a044400e802f106d006e3f68c0700350056002802f006e0054003802b03561acc42884bb05260a7401686150c66036c37c8059015214ac3f681190276253a00ac0070d6600ac0d581950902237c0b6804f023e011c00a80b704061c2a023c02b0356001c2ab86670bc21c8201bc005006e019400240418d5600da005c4c508f2015c0058148807b09a401e402f800a00ac0178041008e1acc22e4047805606ac003805100b611e4262804d0146070c2a28549008e07c202dc02b0356001c02d80ed0e1a05dc610802d0df1016e0d58991183a02140d94051805606ac23f8051009a015c5f98a9116860c9c18586da80af131426d808101de08aa028c02b08ba06ac003805101da01f417682011986249c2b74051800e264417681f71985010600280410d660172020c023005e001426d802b000e0104176805d09520804661811b09e213b427984251a06014402b81af035a016c060821d0afe199c63f405b8e220e8410a88e080af05dc10b405189b601440d7812480a315ac287842504c204343b54041800a008c01780070056016c26d847f05da0174661811b09e61094020806f00a206bc0d68057002a06fc1a3810d03c21662028c11b040207cc0fc8219042e06fc66785af00e101066618d03023608042b0856700a2086410b807100820302038c59d017e01c42ec8057037a1662028c5611986) (ReplayFast.packedGroup 2 0x1870002002c4294001800a002401980250002001c004800b002a03da000c00d000600140048033002200940038001001e01740e082ed018d0046002800900660054012400f801e0034001400f800e00140048033004a157c41887f5029a0ad4410400d80a6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18936 : (runProg 6 (evenMask 217) (s18936,get4 s18936 0) p18936).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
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
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2628 := (m.sepC 51 (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [15, 33] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  intro h15 h16 h22 h27 h30 h60 h64 h78 h79 h87 h88 h91 h94 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u17 := (R (R (R (R Z4241 u15 15) u60 60) u79 79) u124 124)
  have u81 := (R (R (R (R Z4242 u15 15) u60 60) u79 79) u124 124)
  have u33 := (R (R (R (R Z4243 u15 15) u60 60) u79 79) u124 124)
  have u97 := (R (R (R (R Z4244 u15 15) u60 60) u79 79) u124 124)
  have u14 := (R (R (R (R (R Z5070 u15 15) u60 60) u78 78) u79 79) u124 124)
  have u86 := (R (R (R (R (R Z5219 u15 15) u22 22) u60 60) u79 79) u124 124)
  have good : Claims4 f s18936 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5018 u60 60) u124 124),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 (R u86 Z1070 86) 87),(R (R Z7339 u16 16) u88 88),(R u87 (R u86 Z1070 86) 87),(R u87 (R u86 Z1070 86) 87)⟩,Z2087,(R Z2889 u88 88)⟩,⟨⟨Z185,(R (R Z5635 u60 60) u124 124),Z185,Z185⟩,Z1336,(R u107 Z2275 107),(R Z3209 u94 94)⟩,⟨⟨(R u1 Z414 1),(R (R Z6136 u30 30) u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u49 Z2491 49),Z3500⟩,⟨⟨(R (R Z665 u78 78) u79 79),(R Z6628 u64 64),(R (R Z665 u78 78) u79 79),(R (R Z665 u78 78) u79 79)⟩,Z1953,(R u113 Z2713 113),Z3773⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R (R Z5205 u15 15) u60 60) u79 79) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R u86 Z1147 86) u88 88) u94 94),Z7406,(R (R (R u86 Z1147 86) u88 88) u94 94),(R (R (R u86 Z1147 86) u88 88) u94 94)⟩,(R u45 (R u43 Z2115 43) 45),(R Z2968 u60 60)⟩,⟨⟨(R u65 Z225 65),Z5797,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u27 Z1383 27),(R u109 Z2320 109),Z3292⟩,⟨⟨Z489,(R Z6268 u16 16),Z489,Z489⟩,(R Z1754 u33 33),(R u49 Z2532 49),Z3613⟩,⟨⟨(R Z828 u79 79),Z6779,(R Z828 u79 79),(R Z828 u79 79)⟩,Z1990,Z2772,Z3874⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5277 u15 15) u79 79),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1220,(R (R (R Z7643 u30 30) u88 88) u94 94),Z1220,Z1220⟩,(R u43 Z2210 43),(R u43 (R u27 Z3018 27) 43)⟩,⟨⟨(R Z295 u78 78),(R (R Z5854 u60 60) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,(R (R Z1462 u91 91) u124 124),(R u45 (R u14 Z2338 14) 45),Z3321⟩,⟨⟨(R u107 Z547 107),Z6372,(R u107 Z547 107),(R u107 Z547 107)⟩,(R u43 Z1793 43),(R u49 Z2591 49),Z3672⟩,⟨⟨(R u87 Z981 87),(R (R Z6854 u30 30) u94 94),(R u87 Z981 87),(R u87 Z981 87)⟩,Z2047,(R Z2811 u23 23),(R (R Z4773 u15 15) u79 79)⟩⟩,⟨⟨⟨Z159,(R (R Z5349 u60 60) u124 124),Z159,Z159⟩,⟨(R (R Z1304 u81 81) u91 91),(R Z7765 u64 64),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,(R u107 Z2237 107),(R u109 Z3145 109)⟩,⟨⟨Z369,(R (R Z5996 u30 30) u94 94),Z369,Z369⟩,Z1518,Z2435,Z3433⟩,⟨⟨Z605,(R Z6484 u88 88),Z605,Z605⟩,Z1875,Z2664,Z3724⟩,⟨⟨Z1006,(R (R Z7248 u30 30) u94 94),Z1006,Z1006⟩,Z2064,Z2846,Z4879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5044 u60 60) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u86 Z1077 86),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u86 Z1077 86),(R u86 Z1077 86)⟩,Z2091,(R u49 Z2902 49)⟩,⟨⟨Z189,(R (R Z5651 u60 60) u124 124),Z189,Z189⟩,Z1343,(R u45 Z2301 45),(R Z3234 u64 64)⟩,⟨⟨(R u65 Z437 65),Z6156,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1658,(R u113 Z2507 113),Z3545⟩,⟨⟨(R (R (R u14 Z694 14) u16 16) u30 30),Z6676,(R (R (R u14 Z694 14) u16 16) u30 30),(R (R (R u14 Z694 14) u16 16) u30 30)⟩,Z1965,(R u113 Z2720 113),Z3818⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5238 u15 15) u79 79),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1188 87),(R (R Z7433 u64 64) u88 88),(R u87 Z1188 87),(R u87 Z1188 87)⟩,Z2155,Z2982⟩,⟨⟨Z247,(R (R Z5815 u60 60) u124 124),Z247,Z247⟩,(R u27 Z1415 27),(R u109 Z2325 109),Z3299⟩,⟨⟨Z501,(R Z6284 u16 16),Z501,Z501⟩,Z1770,(R u113 Z2552 113),Z3617⟩,⟨⟨(R (R Z906 u17 17) u22 22),(R Z6792 u64 64),(R (R Z906 u17 17) u22 22),(R (R Z906 u17 17) u22 22)⟩,Z1995,(R u86 Z2776 86),Z3878⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5290 u15 15) u79 79),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z1224 u22 22) u23 23),(R (R (R Z7658 u30 30) u88 88) u94 94),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,(R u43 Z2214 43),(R (R Z3047 u91 91) u124 124)⟩,⟨⟨(R u87 Z329 87),(R (R Z5866 u60 60) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,Z1481,(R u109 Z2358 109),Z3339⟩,⟨⟨(R Z587 u16 16),(R Z6400 u64 64),(R Z587 u16 16),(R Z587 u16 16)⟩,(R u107 Z1819 107),(R u113 Z2605 113),Z3680⟩,⟨⟨Z991,Z6954,Z991,Z991⟩,Z2052,(R u87 Z2820 87),(R (R Z4783 u15 15) u79 79)⟩⟩,⟨⟨⟨Z165,Z5392,Z165,Z165⟩,⟨Z1310,(R (R Z7776 u30 30) u94 94),Z1310,Z1310⟩,(R u107 Z2241 107),Z3158⟩,⟨⟨Z381,Z6016,Z381,Z381⟩,(R u27 Z1579 27),(R (R Z2459 u16 16) u64 64),Z3452⟩,⟨⟨Z612,Z6552,Z612,Z612⟩,Z1884,Z2673,Z3739⟩,⟨⟨Z1019,(R (R Z7263 u30 30) u94 94),Z1019,Z1019⟩,Z2068,Z2859,(R (R Z4921 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5055 u60 60) u124 124),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 Z1128 86),(R (R (R Z7366 u16 16) u30 30) u94 94),(R u86 Z1128 86),(R u86 Z1128 86)⟩,Z2095,(R u113 Z2937 113)⟩,⟨⟨Z193,(R (R Z5744 u60 60) u124 124),Z193,Z193⟩,Z1353,(R u45 Z2311 45),Z3241⟩,⟨⟨Z459,(R (R Z6200 u30 30) u94 94),Z459,Z459⟩,(R (R Z1673 u88 88) u94 94),(R u113 Z2515 113),Z3555⟩,⟨⟨Z820,(R Z6700 u64 64),Z820,Z820⟩,Z1969,Z2748,Z3829⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5244 u15 15) u60 60) u79 79) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1193 87),(R (R Z7459 u30 30) u94 94),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2177,Z2992⟩,⟨⟨(R Z270 u22 22),(R (R Z5829 u60 60) u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,(R u27 Z1421 27),(R u45 Z2330 45),Z3306⟩,⟨⟨(R Z508 u78 78),Z6312,(R Z508 u78 78),(R Z508 u78 78)⟩,Z1775,(R u113 Z2556 113),Z3632⟩,⟨⟨Z923,(R (R (R Z6820 u30 30) u88 88) u94 94),Z923,Z923⟩,Z2020,(R u86 Z2780 86),Z3882⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z5300 u15 15) u60 60) u79 79) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u27 Z1266 27),(R (R Z7703 u30 30) u94 94),(R u27 Z1266 27),(R u27 Z1266 27)⟩,(R u43 Z2224 43),(R u45 Z3117 45)⟩,⟨⟨(R u87 Z342 87),(R (R Z5872 u60 60) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,(R Z1490 u30 30),(R Z2381 u78 78),Z3378⟩,⟨⟨(R Z591 u16 16),Z6432,(R Z591 u16 16),(R Z591 u16 16)⟩,Z1841,(R u113 Z2616 113),Z3708⟩,⟨⟨Z995,(R Z6980 u88 88),Z995,Z995⟩,Z2056,(R u87 Z2828 87),Z4795⟩⟩,⟨⟨⟨Z175,(R (R Z5405 u60 60) u124 124),Z175,Z175⟩,⟨Z1317,(R (R (R Z7786 u30 30) u64 64) u94 94),Z1317,Z1317⟩,(R u43 Z2246 43),(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z392,Z6032,Z392,Z392⟩,(R u87 Z1607 87),Z2480,Z3458⟩,⟨⟨Z616,(R (R Z6584 u30 30) u94 94),Z616,Z616⟩,Z1888,(R Z2679 u124 124),Z3759⟩,⟨⟨(R Z1036 u88 88),(R Z7300 u16 16),(R Z1036 u88 88),(R Z1036 u88 88)⟩,Z2078,Z2867,(R (R Z4928 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5200 u15 15) u79 79),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R u86 Z1143 86) u88 88) u94 94),(R Z7388 u16 16),(R (R (R u86 Z1143 86) u88 88) u94 94),(R (R (R u86 Z1143 86) u88 88) u94 94)⟩,Z2099,Z2953⟩,⟨⟨(R u1 Z206 1),Z5789,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1357,(R u109 Z2315 109),Z3260⟩,⟨⟨(R u14 Z472 14),(R Z6240 u16 16),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1731,(R u49 Z2527 49),Z3574⟩,⟨⟨(R (R Z824 u78 78) u79 79),Z6726,(R (R Z824 u78 78) u79 79),(R (R Z824 u78 78) u79 79)⟩,Z1981,(R u86 Z2764 86),Z3861⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5266 u15 15) u79 79),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u87 Z1198 87) u88 88),(R (R Z7522 u30 30) u94 94),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,Z2203,(R Z2996 u124 124)⟩,⟨⟨(R u86 Z285 86),Z5843,(R u86 Z285 86),(R u86 Z285 86)⟩,Z1450,(R u45 Z2334 45),(R Z3313 u124 124)⟩,⟨⟨(R u43 Z521 43),(R Z6348 u64 64),(R u43 Z521 43),(R u43 Z521 43)⟩,(R Z1781 u97 97),(R u49 Z2576 49),Z3654⟩,⟨⟨(R Z933 u81 81),(R (R Z6839 u30 30) u94 94),(R Z933 u81 81),(R Z933 u81 81)⟩,Z2041,Z2795,Z3886⟩⟩,⟨⟨⟨Z141,(R (R Z5309 u15 15) u79 79),Z141,Z141⟩,⟨Z1287,(R (R Z7736 u30 30) u94 94),Z1287,Z1287⟩,(R u107 Z2229 107),(R u109 Z3137 109)⟩,⟨⟨Z356,Z5972,Z356,Z356⟩,(R Z1514 u94 94),(R u45 (R u43 Z2394 43) 45),Z3401⟩,⟨⟨Z596,(R Z6464 u88 88),Z596,Z596⟩,Z1858,Z2647,Z3715⟩,⟨⟨Z1001,(R (R (R Z7179 u16 16) u30 30) u94 94),Z1001,Z1001⟩,Z2060,Z2834,Z4868⟩⟩,⟨⟨⟨Z179,(R (R Z5605 u60 60) u124 124),Z179,Z179⟩,⟨Z1327,(R (R (R Z7793 u30 30) u64 64) u94 94),Z1327,Z1327⟩,(R u107 Z2269 107),Z3205⟩,⟨⟨(R Z402 u88 88),Z6092,(R Z402 u88 88),(R Z402 u88 88)⟩,Z1630,Z2484,Z3493⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R (R Z6596 u30 30) u94 94),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,(R u109 Z1924 109),(R u49 Z2693 49),Z3763⟩,⟨⟨(R Z1041 u88 88),(R Z7314 u16 16),(R Z1041 u88 88),(R Z1041 u88 88)⟩,Z2083,Z2877,(R (R Z4936 u15 15) u79 79)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5026 u60 60) u124 124),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 (R u86 Z1071 86) 87),(R (R Z7340 u16 16) u88 88),(R u87 (R u86 Z1071 86) 87),(R u87 (R u86 Z1071 86) 87)⟩,Z2088,(R Z2890 u88 88)⟩,⟨⟨Z186,(R (R Z5640 u60 60) u124 124),Z186,Z186⟩,Z1337,(R u107 Z2277 107),(R Z3210 u94 94)⟩,⟨⟨(R u1 Z423 1),Z6140,(R u1 Z423 1),(R u1 Z423 1)⟩,(R (R Z1650 u16 16) u64 64),(R u49 Z2495 49),Z3517⟩,⟨⟨(R u14 Z676 14),Z6640,(R u14 Z676 14),(R u14 Z676 14)⟩,Z1955,(R u113 Z2714 113),Z3800⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5206 u15 15) u79 79),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1185 87),(R Z7410 u64 64),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u109 (R u107 Z2129 107) 109),(R Z2970 u60 60)⟩,⟨⟨(R u65 Z226 65),Z5798,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u27 Z1385 27),(R u109 Z2321 109),Z3293⟩,⟨⟨Z495,(R Z6272 u16 16),Z495,Z495⟩,(R Z1755 u33 33),(R u113 Z2549 113),Z3614⟩,⟨⟨Z883,(R Z6781 u88 88),Z883,Z883⟩,Z1991,(R u86 Z2773 86),Z3875⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5282 u15 15) u60 60) u79 79) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1221,(R (R Z7651 u64 64) u88 88),Z1221,Z1221⟩,(R u43 Z2211 43),(R u43 (R u27 Z3019 27) 43)⟩,⟨⟨Z300,(R (R Z5857 u60 60) u124 124),Z300,Z300⟩,(R (R Z1463 u91 91) u124 124),(R u45 (R u14 Z2339 14) 45),Z3322⟩,⟨⟨(R (R Z559 u79 79) u91 91),Z6380,(R (R Z559 u79 79) u91 91),(R (R Z559 u79 79) u91 91)⟩,(R u43 Z1804 43),(R u113 Z2602 113),Z3675⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R (R (R Z6855 u30 30) u64 64) u94 94),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,Z2049,Z2815,(R (R Z4775 u15 15) u79 79)⟩⟩,⟨⟨⟨Z160,(R (R Z5370 u60 60) u124 124),Z160,Z160⟩,⟨(R (R Z1306 u81 81) u91 91),(R (R Z7770 u30 30) u94 94),(R (R Z1306 u81 81) u91 91),(R (R Z1306 u81 81) u91 91)⟩,(R u107 Z2238 107),(R u109 Z3147 109)⟩,⟨⟨Z372,Z6000,Z372,Z372⟩,Z1572,(R Z2456 u64 64),Z3434⟩,⟨⟨Z608,(R (R Z6492 u64 64) u88 88),Z608,Z608⟩,Z1876,Z2666,Z3733⟩,⟨⟨Z1007,Z7255,Z1007,Z1007⟩,Z2065,Z2847,Z4885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5048 u60 60) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1082 87),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2092,(R u113 Z2921 113)⟩,⟨⟨Z190,(R (R Z5722 u60 60) u124 124),Z190,Z190⟩,Z1347,(R u45 Z2308 45),(R Z3235 u64 64)⟩,⟨⟨(R u65 Z440 65),Z6160,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1661,(R u113 Z2508 113),Z3546⟩,⟨⟨(R (R (R u14 Z695 14) u16 16) u30 30),Z6684,(R (R (R u14 Z695 14) u16 16) u30 30),(R (R (R u14 Z695 14) u16 16) u30 30)⟩,Z1966,Z2731,Z3823⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5239 u15 15) u79 79),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u87 Z1189 87),(R (R Z7435 u30 30) u94 94),(R u87 Z1189 87),(R u87 Z1189 87)⟩,Z2171,Z2989⟩,⟨⟨(R u14 Z249 14),Z5818,(R u14 Z249 14),(R u14 Z249 14)⟩,(R u27 Z1416 27),(R u109 Z2326 109),Z3300⟩,⟨⟨Z505,(R (R Z6292 u16 16) u64 64),Z505,Z505⟩,Z1771,(R u113 Z2553 113),Z3618⟩,⟨⟨(R u86 Z920 86),(R Z6794 u88 88),(R u86 Z920 86),(R u86 Z920 86)⟩,Z2006,Z2777,Z3879⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5293 u15 15) u79 79),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1227 u22 22),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u94 94),(R Z1227 u22 22),(R Z1227 u22 22)⟩,(R u43 Z2216 43),Z3105⟩,⟨⟨(R u87 Z332 87),(R (R Z5867 u60 60) u124 124),(R u87 Z332 87),(R u87 Z332 87)⟩,(R Z1487 u30 30),(R u109 Z2360 109),Z3357⟩,⟨⟨(R Z588 u16 16),(R (R Z6416 u30 30) u94 94),(R Z588 u16 16),(R Z588 u16 16)⟩,(R u107 Z1828 107),(R u113 Z2612 113),Z3682⟩,⟨⟨Z992,(R Z6974 u88 88),Z992,Z992⟩,Z2053,Z2821,Z4791⟩⟩,⟨⟨⟨Z172,(R (R Z5394 u60 60) u124 124),Z172,Z172⟩,⟨Z1311,(R (R Z7777 u30 30) u94 94),Z1311,Z1311⟩,Z2242,(R Z3179 u64 64)⟩,⟨⟨Z383,Z6020,Z383,Z383⟩,(R u27 Z1585 27),(R (R Z2460 u16 16) u64 64),Z3454⟩,⟨⟨Z613,(R (R Z6572 u30 30) u94 94),Z613,Z613⟩,Z1885,(R Z2675 u124 124),Z3741⟩,⟨⟨Z1025,(R (R (R Z7264 u30 30) u64 64) u94 94),Z1025,Z1025⟩,Z2069,(R Z2861 u64 64),(R (R Z4924 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5197 u15 15) u79 79),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1131 86),(R (R (R Z7368 u16 16) u30 30) u94 94),(R u86 Z1131 86),(R u86 Z1131 86)⟩,Z2096,Z2942⟩,⟨⟨Z194,(R (R Z5747 u60 60) u124 124),Z194,Z194⟩,(R Z1354 u94 94),(R u45 Z2312 45),Z3242⟩,⟨⟨(R u14 Z460 14),Z6216,(R u14 Z460 14),(R u14 Z460 14)⟩,(R Z1674 u94 94),(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3566⟩,⟨⟨Z821,(R Z6708 u64 64),Z821,Z821⟩,Z1970,(R Z2757 u22 22),Z3830⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5245 u15 15) u79 79),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1194 87),(R (R (R Z7460 u30 30) u64 64) u94 94),(R u87 Z1194 87),(R u87 Z1194 87)⟩,Z2178,(R Z2993 u124 124)⟩,⟨⟨(R u86 Z276 86),(R (R Z5832 u60 60) u124 124),(R u86 Z276 86),(R u86 Z276 86)⟩,Z1425,(R u45 Z2331 45),Z3310⟩,⟨⟨(R Z510 u78 78),(R (R Z6316 u30 30) u94 94),(R Z510 u78 78),(R Z510 u78 78)⟩,(R Z1778 u97 97),(R u113 Z2557 113),Z3639⟩,⟨⟨Z924,(R Z6821 u88 88),Z924,Z924⟩,Z2021,Z2781,Z3883⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R (R (R Z5304 u15 15) u60 60) u79 79) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u27 Z1267 27),(R (R (R Z7704 u30 30) u64 64) u94 94),(R u27 Z1267 27),(R u27 Z1267 27)⟩,(R u43 Z2225 43),(R u45 Z3119 45)⟩,⟨⟨(R u87 Z345 87),Z5960,(R u87 Z345 87),(R u87 Z345 87)⟩,(R Z1491 u30 30),Z2382,Z3394⟩,⟨⟨Z592,Z6444,Z592,Z592⟩,Z1849,(R u113 Z2617 113),Z3710⟩,⟨⟨Z996,(R (R (R Z7008 u30 30) u64 64) u94 94),Z996,Z996⟩,Z2057,Z2830,(R (R Z4796 u60 60) u124 124)⟩⟩,⟨⟨⟨Z176,(R (R Z5409 u60 60) u124 124),Z176,Z176⟩,⟨Z1321,(R (R Z7787 u30 30) u94 94),Z1321,Z1321⟩,(R u43 Z2247 43),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z394,Z6048,Z394,Z394⟩,(R u87 Z1613 87),Z2481,Z3488⟩,⟨⟨Z617,(R (R Z6588 u30 30) u94 94),Z617,Z617⟩,Z1889,(R Z2680 u124 124),Z3760⟩,⟨⟨(R Z1037 u88 88),(R Z7305 u16 16),(R Z1037 u88 88),(R Z1037 u88 88)⟩,Z2079,Z2868,(R (R Z4933 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z5201 u15 15) u79 79),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R u86 Z1144 86) u88 88),(R Z7389 u16 16),(R (R u86 Z1144 86) u88 88),(R (R u86 Z1144 86) u88 88)⟩,Z2100,Z2963⟩,⟨⟨(R u1 Z211 1),Z5791,(R u1 Z211 1),(R u1 Z211 1)⟩,(R Z1358 u94 94),(R u109 Z2316 109),Z3261⟩,⟨⟨(R u14 Z478 14),(R (R Z6248 u16 16) u88 88),(R u14 Z478 14),(R u14 Z478 14)⟩,Z1742,(R u49 Z2529 49),Z3589⟩,⟨⟨(R (R Z825 u78 78) u79 79),(R (R Z6767 u16 16) u88 88),(R (R Z825 u78 78) u79 79),(R (R Z825 u78 78) u79 79)⟩,Z1982,(R u86 Z2769 86),Z3866⟩⟩,⟨⟨⟨Z87,(R (R Z5267 u15 15) u79 79),Z87,Z87⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z7530 u64 64),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,Z2204,(R Z2998 u124 124)⟩,⟨⟨Z286,(R (R Z5844 u60 60) u124 124),Z286,Z286⟩,Z1451,(R u45 Z2335 45),(R Z3315 u124 124)⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z6356 u88 88),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,(R Z1782 u97 97),(R u49 Z2579 49),Z3656⟩,⟨⟨(R (R Z959 u17 17) u23 23),Z6843,(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,Z2043,Z2801,(R (R Z4734 u15 15) u79 79)⟩⟩,⟨⟨⟨Z146,(R (R (R (R Z5310 u15 15) u60 60) u79 79) u124 124),Z146,Z146⟩,⟨Z1299,(R (R Z7739 u30 30) u94 94),Z1299,Z1299⟩,(R u107 Z2230 107),(R u109 Z3139 109)⟩,⟨⟨Z359,Z5976,Z359,Z359⟩,(R Z1515 u94 94),(R u109 (R u107 Z2409 107) 109),Z3415⟩,⟨⟨Z599,(R Z6468 u88 88),Z599,Z599⟩,Z1859,Z2651,Z3716⟩,⟨⟨Z1002,(R (R Z7193 u30 30) u94 94),Z1002,Z1002⟩,Z2061,Z2840,Z4869⟩⟩,⟨⟨⟨Z181,(R (R Z5614 u60 60) u124 124),Z181,Z181⟩,⟨(R Z1328 u30 30),(R (R (R Z7796 u30 30) u64 64) u94 94),(R Z1328 u30 30),(R Z1328 u30 30)⟩,(R u107 Z2270 107),(R Z3206 u94 94)⟩,⟨⟨(R Z403 u88 88),(R Z6108 u16 16),(R Z403 u88 88),(R Z403 u88 88)⟩,(R (R Z1646 u16 16) u30 30),Z2485,Z3495⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u45 (R u14 Z628 14) 45),(R u45 (R u14 Z628 14) 45)⟩,(R u109 Z1925 109),(R u49 Z2694 49),Z3764⟩,⟨⟨Z1042,(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),Z1042,Z1042⟩,Z2084,Z2878,(R (R Z4949 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5033 u60 60) u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u87 (R u86 Z1072 86) 87),(R (R (R Z7353 u16 16) u30 30) u94 94),(R u87 (R u86 Z1072 86) 87),(R u87 (R u86 Z1072 86) 87)⟩,Z2089,(R Z2891 u88 88)⟩,⟨⟨Z187,(R (R Z5644 u60 60) u124 124),Z187,Z187⟩,Z1341,(R u45 Z2299 45),Z3211⟩,⟨⟨Z429,Z6148,Z429,Z429⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3519⟩,⟨⟨(R (R (R u14 Z692 14) u16 16) u30 30),Z6656,(R (R (R u14 Z692 14) u16 16) u30 30),(R (R (R u14 Z692 14) u16 16) u30 30)⟩,Z1959,(R u113 Z2718 113),Z3810⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5207 u15 15) u79 79),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1186 87),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u109 (R u107 Z2140 107) 109),Z2978⟩,⟨⟨(R u65 Z239 65),(R (R Z5808 u60 60) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,Z1413,(R u109 Z2322 109),Z3294⟩,⟨⟨Z499,(R Z6276 u16 16),Z499,Z499⟩,(R Z1756 u33 33),(R u113 Z2550 113),Z3615⟩,⟨⟨(R (R Z904 u17 17) u22 22),(R (R Z6784 u30 30) u94 94),(R (R Z904 u17 17) u22 22),(R (R Z904 u17 17) u22 22)⟩,Z1992,Z2774,Z3876⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5287 u15 15) u79 79),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1222 u22 22) u23 23),(R (R (R Z7652 u30 30) u88 88) u94 94),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,(R u43 Z2212 43),(R u107 Z3037 107)⟩,⟨⟨Z304,(R (R Z5860 u60 60) u124 124),Z304,Z304⟩,(R (R Z1464 u91 91) u124 124),(R u109 Z2356 109),Z3325⟩,⟨⟨Z565,Z6384,Z565,Z565⟩,(R u107 Z1815 107),(R u113 Z2603 113),Z3677⟩,⟨⟨Z989,(R Z6905 u88 88),Z989,Z989⟩,Z2050,(R u87 Z2817 87),(R (R Z4779 u15 15) u79 79)⟩⟩,⟨⟨⟨Z161,Z5382,Z161,Z161⟩,⟨Z1307,(R (R Z7774 u30 30) u94 94),Z1307,Z1307⟩,(R u107 Z2239 107),(R u109 Z3150 109)⟩,⟨⟨(R Z379 u16 16),Z6008,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u27 Z1573 27),(R Z2457 u16 16),Z3439⟩,⟨⟨Z609,(R (R Z6536 u30 30) u94 94),Z609,Z609⟩,Z1879,Z2667,Z3735⟩,⟨⟨Z1008,(R Z7256 u64 64),Z1008,Z1008⟩,Z2066,Z2850,(R (R Z4895 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5051 u60 60) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1083 87),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2093,(R u113 Z2928 113)⟩,⟨⟨Z191,(R (R Z5729 u60 60) u124 124),Z191,Z191⟩,Z1348,(R u45 Z2309 45),(R Z3236 u64 64)⟩,⟨⟨(R u65 Z446 65),(R Z6168 u64 64),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1670,(R u113 Z2511 113),Z3547⟩,⟨⟨(R (R u14 Z696 14) u30 30),(R Z6688 u64 64),(R (R u14 Z696 14) u30 30),(R (R u14 Z696 14) u30 30)⟩,Z1967,Z2734,Z3826⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5240 u15 15) u79 79),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u87 Z1190 87),(R (R Z7444 u30 30) u94 94),(R u87 Z1190 87),(R u87 Z1190 87)⟩,Z2175,Z2990⟩,⟨⟨(R u14 Z258 14),Z5819,(R u14 Z258 14),(R u14 Z258 14)⟩,(R u27 Z1418 27),(R u109 Z2327 109),Z3304⟩,⟨⟨(R Z506 u78 78),Z6296,(R Z506 u78 78),(R Z506 u78 78)⟩,Z1772,(R u113 Z2554 113),Z3619⟩,⟨⟨(R u86 Z921 86),Z6801,(R u86 Z921 86),(R u86 Z921 86)⟩,Z2017,(R u86 Z2778 86),Z3880⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R (R (R Z5295 u15 15) u60 60) u79 79) u124 124),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1254,(R (R Z7688 u30 30) u94 94),Z1254,Z1254⟩,(R u43 Z2222 43),(R u45 Z3108 45)⟩,⟨⟨Z333,(R (R Z5869 u60 60) u124 124),Z333,Z333⟩,(R Z1488 u30 30),(R u109 Z2361 109),Z3359⟩,⟨⟨Z589,Z6424,Z589,Z589⟩,(R Z1833 u97 97),(R u113 Z2613 113),Z3684⟩,⟨⟨Z993,(R Z6975 u88 88),Z993,Z993⟩,Z2054,(R u87 Z2822 87),Z4792⟩⟩,⟨⟨⟨Z173,Z5398,Z173,Z173⟩,⟨Z1315,(R (R (R Z7781 u30 30) u64 64) u94 94),Z1315,Z1315⟩,(R u43 Z2243 43),(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z384,Z6024,Z384,Z384⟩,(R u87 Z1600 87),Z2477,Z3455⟩,⟨⟨Z614,(R (R Z6576 u30 30) u94 94),Z614,Z614⟩,Z1886,(R Z2676 u124 124),Z3756⟩,⟨⟨Z1030,(R (R Z7295 u16 16) u88 88),Z1030,Z1030⟩,Z2076,(R Z2864 u64 64),(R (R Z4926 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5198 u15 15) u79 79),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R u86 Z1140 86),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u94 94),(R u86 Z1140 86),(R u86 Z1140 86)⟩,Z2097,Z2946⟩,⟨⟨(R u1 Z195 1),(R (R Z5750 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1355 u94 94),(R u109 Z2313 109),Z3255⟩,⟨⟨(R u14 Z470 14),Z6220,(R u14 Z470 14),(R u14 Z470 14)⟩,(R (R Z1675 u88 88) u94 94),Z2522,Z3570⟩,⟨⟨Z822,Z6717,Z822,Z822⟩,Z1972,Z2762,Z3842⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5258 u15 15) u79 79),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z7507 u88 88),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,Z2201,(R Z2994 u124 124)⟩,⟨⟨Z277,(R (R Z5835 u60 60) u124 124),Z277,Z277⟩,Z1427,(R u45 Z2332 45),(R Z3311 u124 124)⟩,⟨⟨(R Z511 u78 78),Z6320,(R Z511 u78 78),(R Z511 u78 78)⟩,(R Z1779 u97 97),(R u113 Z2558 113),Z3641⟩,⟨⟨(R u86 Z926 86),(R Z6824 u88 88),(R u86 Z926 86),(R u86 Z926 86)⟩,Z2025,Z2787,Z3884⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R (R Z5307 u15 15) u60 60) u79 79) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1279 u17 17),(R (R Z7733 u30 30) u94 94),(R Z1279 u17 17),(R Z1279 u17 17)⟩,(R u107 Z2227 107),(R u45 Z3121 45)⟩,⟨⟨(R Z348 u79 79),Z5964,(R Z348 u79 79),(R Z348 u79 79)⟩,Z1510,(R u45 (R u43 Z2383 43) 45),Z3395⟩,⟨⟨Z593,(R Z6456 u88 88),Z593,Z593⟩,Z1850,Z2628,Z3712⟩,⟨⟨Z999,(R Z7136 u64 64),Z999,Z999⟩,Z2058,(R u87 Z2831 87),(R (R Z4835 u60 60) u124 124)⟩⟩,⟨⟨⟨Z177,(R (R Z5412 u60 60) u124 124),Z177,Z177⟩,⟨Z1322,(R (R Z7789 u30 30) u94 94),Z1322,Z1322⟩,(R u43 Z2249 43),Z3195⟩,⟨⟨Z397,(R (R Z6068 u30 30) u94 94),Z397,Z397⟩,(R (R Z1621 u79 79) u91 91),Z2482,Z3489⟩,⟨⟨Z618,(R (R Z6592 u30 30) u94 94),Z618,Z618⟩,(R u45 Z1892 45),(R u49 Z2682 49),Z3761⟩,⟨⟨(R Z1038 u88 88),(R (R Z7308 u16 16) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,Z2080,Z2869,(R (R (R (R Z4934 u15 15) u60 60) u79 79) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R (R Z5202 u15 15) u79 79),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R u86 Z1145 86) u88 88) u94 94),(R Z7392 u16 16),(R (R (R u86 Z1145 86) u88 88) u94 94),(R (R (R u86 Z1145 86) u88 88) u94 94)⟩,(R u45 (R u43 Z2103 43) 45),Z2964⟩,⟨⟨(R u1 Z213 1),Z5792,(R u1 Z213 1),(R u1 Z213 1)⟩,(R Z1359 u94 94),(R u109 Z2317 109),Z3262⟩,⟨⟨Z483,(R (R (R Z6260 u16 16) u30 30) u94 94),Z483,Z483⟩,Z1743,(R u49 Z2530 49),Z3591⟩,⟨⟨(R (R Z826 u78 78) u79 79),(R (R (R Z6770 u16 16) u30 30) u94 94),(R (R Z826 u78 78) u79 79),(R (R Z826 u78 78) u79 79)⟩,Z1985,(R u86 Z2770 86),Z3868⟩⟩,⟨⟨⟨Z88,(R (R (R (R Z5274 u15 15) u60 60) u79 79) u124 124),Z88,Z88⟩,⟨Z1218,(R (R Z7537 u30 30) u94 94),Z1218,Z1218⟩,Z2205,(R u43 Z3011 43)⟩,⟨⟨(R u86 Z289 86),(R (R Z5850 u60 60) u124 124),(R u86 Z289 86),(R u86 Z289 86)⟩,Z1453,(R u45 (R u14 Z2336 14) 45),(R Z3316 u124 124)⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z6364,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,Z1784,(R u49 Z2587 49),Z3660⟩,⟨⟨(R u87 Z968 87),(R (R Z6850 u30 30) u94 94),(R u87 Z968 87),(R u87 Z968 87)⟩,Z2044,Z2804,(R (R Z4768 u15 15) u79 79)⟩⟩,⟨⟨⟨Z152,(R (R (R (R Z5311 u15 15) u60 60) u79 79) u124 124),Z152,Z152⟩,⟨(R (R Z1301 u81 81) u91 91),(R (R (R Z7740 u30 30) u64 64) u94 94),(R (R Z1301 u81 81) u91 91),(R (R Z1301 u81 81) u91 91)⟩,(R u107 Z2235 107),(R u109 Z3141 109)⟩,⟨⟨Z363,Z5980,Z363,Z363⟩,(R Z1516 u94 94),(R u109 (R u107 Z2419 107) 109),Z3417⟩,⟨⟨Z602,(R Z6472 u88 88),Z602,Z602⟩,Z1862,Z2660,Z3719⟩,⟨⟨Z1004,(R (R Z7239 u30 30) u94 94),Z1004,Z1004⟩,Z2062,Z2841,Z4872⟩⟩,⟨⟨⟨Z183,(R (R Z5622 u60 60) u124 124),Z183,Z183⟩,(R Z1330 u30 30),(R u107 Z2272 107),(R Z3207 u94 94)⟩,⟨⟨(R Z404 u88 88),Z6116,(R Z404 u88 88),(R Z404 u88 88)⟩,(R (R Z1647 u30 30) u64 64),Z2486,Z3496⟩,⟨⟨(R u109 Z663 109),(R (R (R Z6600 u30 30) u64 64) u94 94),(R u109 Z663 109),(R u109 Z663 109)⟩,(R Z1939 u97 97),(R u113 Z2708 113),Z3765⟩,⟨⟨(R (R (R Z1064 u17 17) u22 22) u23 23),(R (R Z7337 u16 16) u88 88),(R (R (R Z1064 u17 17) u22 22) u23 23),(R (R (R Z1064 u17 17) u22 22) u23 23)⟩,Z2085,Z2880,(R (R Z4988 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5039 u60 60) u124 124),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u86 Z1076 86),(R Z7358 u16 16),(R u86 Z1076 86),(R u86 Z1076 86)⟩,Z2090,(R Z2892 u88 88)⟩,⟨⟨Z188,(R (R Z5647 u60 60) u124 124),Z188,Z188⟩,Z1342,(R u45 Z2300 45),(R Z3232 u64 64)⟩,⟨⟨(R u65 Z434 65),Z6152,(R u65 Z434 65),(R u65 Z434 65)⟩,Z1657,(R u113 Z2506 113),Z3521⟩,⟨⟨(R (R u14 Z693 14) u16 16),Z6660,(R (R u14 Z693 14) u16 16),(R (R u14 Z693 14) u16 16)⟩,Z1964,(R u113 Z2719 113),Z3817⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5236 u15 15) u79 79),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1187 87),(R Z7429 u88 88),(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u109 (R u107 Z2141 107) 109),Z2979⟩,⟨⟨Z244,(R (R Z5814 u60 60) u124 124),Z244,Z244⟩,(R u27 Z1414 27),(R u109 Z2323 109),Z3298⟩,⟨⟨Z500,(R Z6280 u16 16),Z500,Z500⟩,Z1768,(R u113 Z2551 113),Z3616⟩,⟨⟨(R (R Z905 u17 17) u22 22),Z6788,(R (R Z905 u17 17) u22 22),(R (R Z905 u17 17) u22 22)⟩,Z1993,(R u86 Z2775 86),Z3877⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R (R Z5289 u15 15) u60 60) u79 79) u124 124),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R (R Z7655 u30 30) u88 88) u94 94),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,(R u43 Z2213 43),(R u107 Z3042 107)⟩,⟨⟨Z307,(R (R Z5863 u60 60) u124 124),Z307,Z307⟩,Z1466,(R u109 Z2357 109),Z3328⟩,⟨⟨(R Z586 u16 16),Z6388,(R Z586 u16 16),(R Z586 u16 16)⟩,(R u107 Z1818 107),(R u113 Z2604 113),Z3679⟩,⟨⟨Z990,(R Z6947 u88 88),Z990,Z990⟩,Z2051,Z2818,(R (R (R (R Z4781 u15 15) u60 60) u79 79) u124 124)⟩⟩,⟨⟨⟨Z164,(R (R Z5387 u60 60) u124 124),Z164,Z164⟩,⟨Z1309,(R (R (R Z7775 u30 30) u64 64) u94 94),Z1309,Z1309⟩,(R u107 Z2240 107),(R u109 Z3151 109)⟩,⟨⟨Z380,Z6012,Z380,Z380⟩,Z1576,(R (R Z2458 u16 16) u64 64),Z3451⟩,⟨⟨Z611,Z6540,Z611,Z611⟩,Z1882,Z2670,Z3737⟩,⟨⟨Z1009,(R (R Z7257 u30 30) u94 94),Z1009,Z1009⟩,Z2067,Z2853,(R (R Z4902 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5054 u60 60) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 Z1127 86),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u86 Z1127 86),(R u86 Z1127 86)⟩,Z2094,(R u113 Z2934 113)⟩,⟨⟨Z192,(R (R Z5740 u60 60) u124 124),Z192,Z192⟩,Z1349,(R u45 Z2310 45),Z3237⟩,⟨⟨Z455,Z6184,Z455,Z455⟩,(R (R Z1672 u88 88) u94 94),(R u113 Z2512 113),Z3553⟩,⟨⟨(R (R (R u14 Z697 14) u16 16) u30 30),Z6696,(R (R (R u14 Z697 14) u16 16) u30 30),(R (R (R u14 Z697 14) u16 16) u30 30)⟩,Z1968,Z2736,Z3827⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5243 u15 15) u79 79),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u87 Z1191 87),(R (R Z7456 u30 30) u94 94),(R u87 Z1191 87),(R u87 Z1191 87)⟩,Z2176,Z2991⟩,⟨⟨(R u14 Z262 14),(R (R Z5820 u60 60) u124 124),(R u14 Z262 14),(R u14 Z262 14)⟩,(R u27 Z1419 27),(R u109 Z2328 109),Z3305⟩,⟨⟨(R Z507 u78 78),(R Z6304 u88 88),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1774,(R u113 Z2555 113),Z3620⟩,⟨⟨(R u86 Z922 86),(R Z6805 u64 64),(R u86 Z922 86),(R u86 Z922 86)⟩,Z2018,(R u86 Z2779 86),Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5296 u15 15) u79 79),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u27 Z1255 27),(R (R Z7697 u30 30) u94 94),(R u27 Z1255 27),(R u27 Z1255 27)⟩,(R u43 Z2223 43),(R u45 Z3115 45)⟩,⟨⟨(R u87 Z336 87),(R (R Z5870 u60 60) u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,(R Z1489 u30 30),(R u109 Z2363 109),Z3372⟩,⟨⟨(R Z590 u16 16),Z6428,(R Z590 u16 16),(R Z590 u16 16)⟩,Z1837,(R u113 Z2614 113),Z3707⟩,⟨⟨Z994,(R Z6977 u88 88),Z994,Z994⟩,Z2055,(R u87 Z2823 87),Z4794⟩⟩,⟨⟨⟨Z174,(R (R Z5400 u60 60) u124 124),Z174,Z174⟩,⟨Z1316,(R (R Z7782 u30 30) u94 94),Z1316,Z1316⟩,(R u43 Z2244 43),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z390,(R Z6028 u64 64),Z390,Z390⟩,Z1602,Z2479,Z3456⟩,⟨⟨Z615,(R (R Z6580 u30 30) u94 94),Z615,Z615⟩,Z1887,(R Z2678 u124 124),Z3758⟩,⟨⟨Z1031,(R (R (R Z7298 u16 16) u30 30) u94 94),Z1031,Z1031⟩,Z2077,(R Z2866 u64 64),(R (R Z4927 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z5199 u15 15) u79 79),Z35,Z35⟩,⟨(R (R (R u86 Z1142 86) u88 88) u94 94),(R Z7383 u16 16),(R (R (R u86 Z1142 86) u88 88) u94 94),(R (R (R u86 Z1142 86) u88 88) u94 94)⟩,Z2098,Z2952⟩,⟨⟨(R u1 Z200 1),(R (R Z5751 u60 60) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1356 u94 94),(R u109 Z2314 109),Z3258⟩,⟨⟨(R u14 Z471 14),(R Z6236 u16 16),(R u14 Z471 14),(R u14 Z471 14)⟩,(R (R Z1677 u88 88) u94 94),(R u49 Z2526 49),Z3572⟩,⟨⟨Z823,(R Z6719 u88 88),Z823,Z823⟩,Z1973,Z2763,Z3854⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R (R Z5265 u15 15) u60 60) u79 79) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z7511 u64 64) u88 88),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,Z2202,(R Z2995 u124 124)⟩,⟨⟨(R u86 Z283 86),(R (R Z5836 u60 60) u124 124),(R u86 Z283 86),(R u86 Z283 86)⟩,Z1430,(R u45 (R u14 Z2333 14) 45),(R Z3312 u124 124)⟩,⟨⟨(R u43 Z516 43),Z6332,(R u43 Z516 43),(R u43 Z516 43)⟩,(R Z1780 u97 97),Z2575,Z3653⟩,⟨⟨(R u86 Z927 86),(R (R Z6828 u64 64) u88 88),(R u86 Z927 86),(R u86 Z927 86)⟩,Z2032,Z2789,Z3885⟩⟩,⟨⟨⟨Z139,(R (R Z5308 u15 15) u79 79),Z139,Z139⟩,⟨Z1286,(R (R Z7735 u30 30) u94 94),Z1286,Z1286⟩,(R u107 Z2228 107),(R u109 Z3134 109)⟩,⟨⟨Z353,(R Z5968 u16 16),Z353,Z353⟩,(R Z1513 u94 94),(R u45 (R u43 Z2393 43) 45),Z3399⟩,⟨⟨Z594,(R (R (R Z6460 u30 30) u88 88) u94 94),Z594,Z594⟩,Z1853,Z2640,Z3713⟩,⟨⟨Z1000,(R Z7173 u16 16),Z1000,Z1000⟩,Z2059,(R u87 Z2833 87),(R (R Z4856 u60 60) u124 124)⟩⟩,⟨⟨⟨Z178,(R (R Z5415 u60 60) u124 124),Z178,Z178⟩,⟨Z1323,(R (R (R Z7790 u30 30) u64 64) u94 94),Z1323,Z1323⟩,(R u43 Z2251 43),Z3201⟩,⟨⟨(R Z400 u88 88),Z6084,(R Z400 u88 88),(R Z400 u88 88)⟩,Z1625,Z2483,Z3491⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z6594 u30 30) u94 94),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,(R u109 Z1918 109),(R u49 Z2688 49),Z3762⟩,⟨⟨(R Z1040 u88 88),(R (R (R Z7311 u16 16) u30 30) u94 94),(R Z1040 u88 88),(R Z1040 u88 88)⟩,Z2082,Z2871,(R (R Z4935 u15 15) u79 79)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R (R Z5203 u15 15) u79 79),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R u86 Z1146 86) u94 94),(R Z7399 u88 88),(R (R u86 Z1146 86) u94 94),(R (R u86 Z1146 86) u94 94)⟩,(R u45 (R u43 Z2114 43) 45),Z2965⟩,⟨⟨(R u65 Z221 65),(R (R Z5793 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u27 Z1371 27),(R u109 Z2319 109),Z3263⟩,⟨⟨Z488,(R Z6264 u16 16),Z488,Z488⟩,Z1744,(R u49 Z2531 49),Z3595⟩,⟨⟨(R (R Z827 u78 78) u79 79),(R Z6774 u16 16),(R (R Z827 u78 78) u79 79),(R (R Z827 u78 78) u79 79)⟩,Z1988,Z2771,Z3873⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5276 u15 15) u79 79),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1219,(R Z7596 u64 64),Z1219,Z1219⟩,Z2206,(R u43 Z3016 43)⟩,⟨⟨(R u86 Z292 86),(R (R Z5851 u60 60) u124 124),(R u86 Z292 86),(R u86 Z292 86)⟩,Z1456,(R u45 Z2337 45),Z3317⟩,⟨⟨(R u107 Z542 107),(R (R Z6368 u30 30) u94 94),(R u107 Z542 107),(R u107 Z542 107)⟩,(R u43 Z1789 43),(R u49 Z2588 49),Z3671⟩,⟨⟨(R u87 Z969 87),(R (R Z6851 u30 30) u94 94),(R u87 Z969 87),(R u87 Z969 87)⟩,Z2046,(R Z2809 u23 23),(R (R Z4771 u15 15) u79 79)⟩⟩,⟨⟨⟨Z158,(R (R Z5312 u15 15) u79 79),Z158,Z158⟩,⟨(R (R Z1302 u81 81) u91 91),Z7755,(R (R Z1302 u81 81) u91 91),(R (R Z1302 u81 81) u91 91)⟩,(R u107 Z2236 107),(R u109 Z3143 109)⟩,⟨⟨Z365,(R Z5984 u88 88),Z365,Z365⟩,(R Z1517 u94 94),(R u109 (R u107 Z2420 107) 109),Z3432⟩,⟨⟨Z603,(R Z6476 u88 88),Z603,Z603⟩,Z1863,Z2661,Z3721⟩,⟨⟨Z1005,Z7246,Z1005,Z1005⟩,Z2063,Z2844,Z4876⟩⟩,⟨⟨⟨Z184,(R (R Z5629 u60 60) u124 124),Z184,Z184⟩,Z1335,(R u107 Z2273 107),(R Z3208 u94 94)⟩,⟨⟨(R Z405 u88 88),(R Z6124 u88 88),(R Z405 u88 88),(R Z405 u88 88)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u49 Z2490 49),Z3498⟩,⟨⟨(R u109 Z664 109),Z6612,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1943,(R u113 Z2712 113),Z3769⟩,⟨⟨(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R Z7338 u16 16) u88 88),(R (R (R Z1065 u17 17) u22 22) u23 23),(R (R (R Z1065 u17 17) u22 22) u23 23)⟩,Z2086,(R Z2888 u88 88),(R (R Z5009 u60 60) u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18936 ok18936)
